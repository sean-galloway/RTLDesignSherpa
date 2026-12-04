#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Host driver for the jet Genesys2 pair-rig bring-up harness.

This is the named-register API that both the board CLI and the cocotb cosim
import. The transport is injected (a UARTAxiBridge over pyserial in board
mode, or over a CocotbUartChannel in sim), so the SAME code drives silicon
and simulation.

Marginal-UART hardening is supplied by MarginalUartChannel, a ByteChannel
decorator that lives in this file's directory and is used only on the real
board -- the FT232R on Genesys2 drops whole transactions, and the retry/junk
logic belongs below the ASCII command interpreter, not inside the bridge
protocol.
"""

from __future__ import annotations

import argparse
import logging
import os
import sys
import time
from typing import List, Optional, Tuple

import jet_env  # noqa: F401  (path setup before shared-layer imports)

from boards import get_board
from marginal_uart_channel import MarginalUartChannel
from TBClasses.harness.device import Device, DeviceBus
from uart_axi_bridge import UARTAxiBridge
from uart_link import UartLink, find_port, scratch_probe


# Apertures exported by bridge_jet_axil (matches bridge_jet_axil.toml).
HARNESS_CSR_BASE = 0x0001_0000
CYCLE_INJECTOR0_BASE = 0x0002_0000
CYCLE_INJECTOR1_BASE = 0x0003_0000
TALLY_CNT_BASE = 0x0004_0000
TALLY_CFGW_BASE = 0x0005_0000
TALLY_CFGR_BASE = 0x0006_0000


def _here_dir() -> str:
    return os.path.dirname(os.path.abspath(__file__))


def _regmap_path(name: str) -> str:
    """Absolute path to a hand-authored regmap in this directory."""
    return os.path.join(_here_dir(), name)


HARNESS_CSR_REGMAP = _regmap_path("jet_harness_csr_regmap.py")
CYCLE_INJECTOR_REGMAP = _regmap_path("jet_cycle_injector_regmap.py")
TALLY_CNT_REGMAP = _regmap_path("jet_tally_cnt_regmap.py")
# the count regmap per built N_PROFILE (the tally's SIZING word): 32 on the
# pair rigs, 48 on the cache-ip reference rig (basalt's observer, ref-l2)
TALLY_CNT_REGMAPS = {32: TALLY_CNT_REGMAP, 48: _regmap_path("jet_tally_cnt48_regmap.py")}
TALLY_ID_REGMAP = _regmap_path("jet_tally_id_regmap.py")
TALLY_CFGW_REGMAP = _regmap_path(
    os.path.join("..", "..", "..", "..", "..", "components",
                 "utility-ip", "misc", "rtl", "regs", "generated",
                 "tally_regs_top_regmap.py")
)


def harness_probe():
    """Return a UartLink probe that round-trips the harness CSR CTRL register.

    The jet harness has no BUILD_ID constant, but CTRL is a plain RW storage
    register, so a scratch round-trip is safe and proves the bridge is alive.
    The magic must keep bits [1:0] clear: CTRL[0] is the tally_clear W1P
    strobe (self-clears, so it would break the readback match AND clear the
    tally) and CTRL[1] is tally_freeze (a level that would stick).
    """
    return scratch_probe(HARNESS_CSR_BASE, magic=0xC0FFEE58)


class CycleInjector(Device):
    """One amber_cycle_injector instance, addressed entirely by name."""

    def configure(self, *, seed: int, addr_base: int, addr_mask: int,
                  count: int, we_mix: int, outstanding: int = 1) -> int:
        """Program configuration registers with run held low.

        outstanding = requests the injector keeps in flight (1..16; the RTL
        reads 0 as 1 and clamps above MAX_OUTSTANDING). 1 is the original
        blocking behaviour.

        Returns the CTRL word that was staged, so the caller can start the
        injector later without a read-modify-write.
        """
        if not 0 <= outstanding <= 255:
            raise ValueError(f"outstanding {outstanding} outside 0..255")
        # Marginal-UART hardening: run=0 goes down FIRST, then config, then
        # TRANS_COUNT twice (a dropped first write could otherwise leave 0,
        # which some injector semantics treat as "run forever").
        self.write("CTRL", run=0, we_mix=we_mix, outstanding=outstanding)
        self.write_word("SEED", seed)
        self.write_word("ADDR_BASE", addr_base)
        self.write_word("ADDR_MASK", addr_mask)
        self.write_word("TRANS_COUNT", count)
        self.write_word("TRANS_COUNT", count)
        self.write("CTRL", run=0, we_mix=we_mix, outstanding=outstanding)
        return ((outstanding & 0xFF) << 16) | ((we_mix & 0xFF) << 8)

    def start(self, ctrl_shadow: int) -> None:
        """Set the run bit using the config-time CTRL shadow."""
        self.write_word("CTRL", ctrl_shadow | 1)

    def status(self) -> dict:
        return {
            "status": self.read("STATUS"),
            "acc_count": self.read("ACC_COUNT"),
            "rsp_count": self.read("RSP_COUNT"),
            "err_flag": self.read("ERR_FLAG"),
        }

    def crcs(self) -> dict:
        lo = self.read("RSP_CRC_LO")
        hi = self.read("RSP_CRC_HI")
        rsp_crc = (hi << 32) | lo
        lo = self.read("WDATA_CRC_LO")
        hi = self.read("WDATA_CRC_HI")
        wdata_crc = (hi << 32) | lo
        return {"rsp_crc": rsp_crc, "wdata_crc": wdata_crc}

    def latency(self) -> dict:
        """Per-run latency/occupancy stats (TASK-001 item 2).

        Latency is cycles from request accept to response handshake;
        buckets are log2 (bucket b = [2^b, 2^(b+1)-1], bucket 7 = >=128)."""
        lo = self.read("LAT_SUM_LO")
        hi = self.read("LAT_SUM_HI")
        olo = self.read("OUTST_SUM_LO")
        ohi = self.read("OUTST_SUM_HI")
        return {
            "lat_min": self.read("LAT_MIN"),
            "lat_max": self.read("LAT_MAX"),
            "lat_sum": (hi << 32) | lo,
            "run_cycles": self.read("RUN_CYCLES"),
            "lat_hist": [self.read(f"LAT_HIST{i}") for i in range(8)],
            # TASK-002 parallelism counters
            "outst_max": self.read("OUTST_MAX"),
            "outst_sum": (ohi << 32) | olo,
            "stall_cycles": self.read("STALL_CYCLES"),
            "credit_stall": self.read("CREDIT_STALL"),
        }


class JetDriver:
    """Unified named-register driver for the jet pair-rig harness."""

    def __init__(self, bridge, *, log: Optional[logging.Logger] = None):
        self.bridge = bridge
        self.log = log or logging.getLogger("jet_driver")
        self.bus = self._build_bus()
        self._ctrl_shadow: dict[str, int] = {}

    def _build_bus(self) -> DeviceBus:
        bus = DeviceBus(self.bridge, log=self.log)
        bus.add("harness", base=HARNESS_CSR_BASE,
                regmap_file=HARNESS_CSR_REGMAP)
        bus.add("ci0", base=CYCLE_INJECTOR0_BASE,
                regmap_file=CYCLE_INJECTOR_REGMAP, cls=CycleInjector)
        bus.add("ci1", base=CYCLE_INJECTOR1_BASE,
                regmap_file=CYCLE_INJECTOR_REGMAP, cls=CycleInjector)
        bus.add("tally_cfgw", base=TALLY_CFGW_BASE,
                regmap_file=TALLY_CFGW_REGMAP)
        bus.add("tally_cfgr", base=TALLY_CFGR_BASE,
                regmap_file=TALLY_CFGW_REGMAP)
        # the count aperture's map follows the built N_PROFILE: UNEXPECTED
        # is bin N_PROFILE, so a 32-bin map on a 48-bin tally reads a legal
        # (empty) bin as UNEXPECTED.  A stubbed tally reads 0: the 32-bin map.
        bus.add("tally_id", base=TALLY_CFGR_BASE, regmap_file=TALLY_ID_REGMAP)
        n_profile = bus["tally_id"].field("SIZING", "n_profile",
                                          bus["tally_id"].read("SIZING"))
        if n_profile and n_profile not in TALLY_CNT_REGMAPS:
            raise RuntimeError(f"tally N_PROFILE {n_profile}: no count regmap for it "
                               f"(known: {sorted(TALLY_CNT_REGMAPS)})")
        self.tally_bins = n_profile or 32
        bus.add("tally_cnt", base=TALLY_CNT_BASE,
                regmap_file=TALLY_CNT_REGMAPS[self.tally_bins])
        return bus

    # ------------------------------------------------------------------
    # Tally
    # ------------------------------------------------------------------
    def clear_and_load_profile(self, profile: List[Tuple[int, int]]) -> None:
        cfgw = self.bus["tally_cfgw"]
        cfgw.write("CAM_CLEAR", CLEAR=1)
        for key, idx in profile:
            cfgw.write_word("CAM_KEY", key & 0xFFFF_FFFF)
            cfgw.write("CAM_LOAD", VALID=1, INDEX=idx & 0xFF)

    # ------------------------------------------------------------------
    # Tally window control (harness CSR CTRL: [0]=clear W1P, [1]=freeze level)
    # ------------------------------------------------------------------
    def tally_freeze(self, on: bool = True) -> None:
        """Hold/release bin counting. Host protocol per monbus_pkt_tally:
        freeze, read the bins, then clear."""
        self.bus["harness"].write("CTRL", tally_freeze=1 if on else 0)

    def tally_clear(self) -> None:
        """Zero every tally bin and re-arm the first-event latches.

        Read-modify-write so the freeze level is preserved: the W1P clear
        bit always reads back 0, so the read half never re-pulses it.

        Protocol: the MonBus path must be drained first (settle, then
        freeze). A clear landing while the upstream group holds a partial
        record phase-shifts the 3-beat record stream and sends every later
        packet to UNEXPECTED."""
        self.bus["harness"].write("CTRL", tally_clear=1, rmw=True)

    # ------------------------------------------------------------------
    # Cycle injectors
    # ------------------------------------------------------------------
    def configure_ci(self, name: str, *, seed: int, addr_base: int,
                     addr_mask: int, count: int, we_mix: int,
                     outstanding: int = 1) -> None:
        shadow = self.bus[name].configure(
            seed=seed, addr_base=addr_base, addr_mask=addr_mask,
            count=count, we_mix=we_mix, outstanding=outstanding)
        self._ctrl_shadow[name] = shadow

    def start_ci(self, name: str) -> None:
        self.bus[name].start(self._ctrl_shadow[name])

    def start_all(self) -> None:
        """Start both injectors in the SAME cycle: their configurations are
        staged by configure_ci (CTRL with run=0), and one harness GO write
        pulses both starts.  Two start_ci calls would be two UART writes
        >= 16 ms apart, longer than a whole run, so the injectors would
        never overlap (cache-ip common-ip BUG-001)."""
        self.bus["harness"].write("GO", ci0=1, ci1=1)

    def wait_done(self, timeout: float = 120.0, poll: float = 0.1,
                  sleep_fn=None) -> bool:
        """Poll harness STATUS until both injectors report done."""
        sleep_fn = sleep_fn or time.sleep
        deadline = time.time() + timeout
        harness = self.bus["harness"]
        while time.time() < deadline:
            status = harness.read("STATUS")
            if harness.field("STATUS", "ci0_done", status) and \
               harness.field("STATUS", "ci1_done", status):
                return True
            sleep_fn(poll)
        return False

    def ci_status(self, name: str) -> dict:
        return self.bus[name].status()

    def ci_crcs(self, name: str) -> dict:
        return self.bus[name].crcs()

    def ci_latency(self, name: str) -> dict:
        return self.bus[name].latency()

    # ------------------------------------------------------------------
    # The IO doorbell (onyx TASK-001 step 7): one single-beat access on
    # onyx's ACE-Lite IO port.  REF_CACHE_SEL 4 / 5 only; IO_STATUS.absent
    # reads 1 elsewhere.
    # ------------------------------------------------------------------
    def io_present(self) -> bool:
        h = self.bus["harness"]
        return h.field("IO_STATUS", "absent", h.read("IO_STATUS")) == 0

    def io_access(self, *, write: bool, shareable: bool, addr: int,
                  wdata: int = 0, wstrb: int = 0xFF, timeout: float = 5.0,
                  sleep_fn=None) -> dict:
        """One IO read or write; returns resp and (for a read) the 64-bit data.

        shareable=True is ReadOnce / WriteUnique (the caches are snooped;
        a dirty holder's line is absorbed first), False is ReadNoSnoop /
        WriteNoSnoop (straight to memory)."""
        sleep_fn = sleep_fn or time.sleep
        h = self.bus["harness"]
        h.write_word("IO_ADDR", addr & 0xFFFF_FFFF)
        h.write_word("IO_WDATA_LO", wdata & 0xFFFF_FFFF)
        h.write_word("IO_WDATA_HI", (wdata >> 32) & 0xFFFF_FFFF)
        h.write("IO_CTRL", go=1, write=1 if write else 0,
                shareable=1 if shareable else 0, wstrb=wstrb & 0xFF)
        deadline = time.time() + timeout
        while True:
            st = h.read("IO_STATUS")
            if h.field("IO_STATUS", "done", st):
                break
            if time.time() > deadline:
                return {"ok": False, "reason": "timeout", "status": st}
            sleep_fn(0.001)
        resp = h.field("IO_STATUS", "resp", st)
        out = {"ok": resp == 0, "resp": resp}
        if not write:
            out["data"] = (h.read("IO_RDATA_HI") << 32) | h.read("IO_RDATA_LO")
        return out


# ----------------------------------------------------------------------
# Default legal-set profile
# ----------------------------------------------------------------------
def _key(agent: int, protocol: int, pkt_type: int, event: int) -> int:
    return ((agent & 0xFFFF) << 16) | ((protocol & 0xF) << 12) | \
           ((pkt_type & 0xF) << 8) | (event & 0xFF)


def build_default_profile() -> List[Tuple[int, int]]:
    """Legal-set profile for the jet pair-rig, keyed from WIRE TRUTH.

    Jet has three distinct MonBus agent IDs on this harness (verified against
    the RTL source tree):

      * 0x00A0 -- l1_monlite inside jet_coh_core (l1_monlite.sv default AGENT_ID).
                  Emits CORE/PktTypePerf events 0x00-0x08 and a PktTypeError
                  drop report with code 0x09.
      * 0x00A1 -- l1_axi4_plane transport observer (jet_top.sv AGENT_ID override).
                  Emits an AXI/PktTypeError drop report with code 0x0E.
      * 0x00A2 -- jet_monlite J7 perf events (jet_monlite.sv default AGENT_ID).
                  Emits CORE/PktTypePerf MSHR/WB/stall events 0x10-0x15 and a
                  PktTypeError drop report (code 0x09) when its output queue
                  overflows (more than two candidate events in a cycle).

    The CAM key does not carry unit_id, so the AXI rd/wr monlites merge into
    one bin.
    """
    return [
        # Core l1_monlite (agent 0x00A0)
        (_key(0x00A0, 4, 4, 0x00), 0),   # hit
        (_key(0x00A0, 4, 4, 0x01), 1),   # miss
        (_key(0x00A0, 4, 4, 0x02), 2),   # snoop accepted
        (_key(0x00A0, 4, 4, 0x03), 3),   # evict
        (_key(0x00A0, 4, 4, 0x04), 5),   # tag state transition
        (_key(0x00A0, 4, 4, 0x05), 6),   # fill start
        (_key(0x00A0, 4, 4, 0x06), 7),   # fill end
        (_key(0x00A0, 4, 4, 0x07), 8),   # drain start
        (_key(0x00A0, 4, 4, 0x08), 9),   # drain end
        (_key(0x00A0, 4, 0, 0x09), 10),  # core monlite drop report

        # AXI transport observer (agent 0x00A1)
        (_key(0x00A1, 0, 0, 0x0E), 4),   # AXI monlite drop report (backpressure health)

        # J7 perf events (agent 0x00A2)
        (_key(0x00A2, 4, 4, 0x10), 11),  # MSHR alloc
        (_key(0x00A2, 4, 4, 0x11), 12),  # MSHR merge
        (_key(0x00A2, 4, 4, 0x12), 13),  # MSHR retire
        (_key(0x00A2, 4, 4, 0x13), 14),  # MSHR occupancy
        (_key(0x00A2, 4, 4, 0x14), 15),  # WB occupancy
        (_key(0x00A2, 4, 4, 0x15), 16),  # stall tag-full
        (_key(0x00A2, 4, 0, 0x09), 17),  # jet_monlite drop report (queue overflow)
    ]


def build_ref_onyx_profile() -> List[Tuple[int, int]]:
    """Profile for the cache-ip reference rig with onyx in the manager slot
    (REF_CACHE_SEL 4 / 5, onyx TASK-001 step 6).

    Bins 0-10 keep the pair-rig profile's meaning for the two jet-prime
    caches' core and transport observers (agents 0x00A0 / 0x00A1), so the
    sweep's printout (acc / miss / snoop / evict / drop / fill_end /
    drain_end) reads the same. Bins 11-18 are onyx's observer (agent
    0x00A3, onyx_pkg codes 0x20-0x27; 0x21 is retired). Bin 17 is onyx's
    drop report, which the sweep records as jmon_drops; bin 18 is
    LOCK_WAIT, added after bins 11-17 so their indices did not move.
    Bins 19-25 are the jet-prime caches' J7 observer (agent 0x00A2), which
    the caches emit whatever this profile says: the profile's first cut
    left them, and LOCK_WAIT, out of the legal set, so every one of them
    counted as UNEXPECTED (11,030 in the board's smoke4k_we64 cell at
    depth 1; 11,114 in sim from reset, 10,870 of them J7 and 244
    LOCK_WAIT). Every key the rig emits has a bin here: UNEXPECTED reads 0.
    The D6 elision measure: bin 13 (gathers) with the DataTransfer flag is
    not binned separately -- the tally keys on code only -- so the pair to
    read is bin 12 (memory reads taken) against bin 11 (transactions) and
    bin 14 (reads wasted: issued, then the line was supplied).
    """
    return [
        (_key(0x00A0, 4, 4, 0x00), 0),   # hit
        (_key(0x00A0, 4, 4, 0x01), 1),   # miss
        (_key(0x00A0, 4, 4, 0x02), 2),   # snoop accepted
        (_key(0x00A0, 4, 4, 0x03), 3),   # evict
        (_key(0x00A1, 0, 0, 0x0E), 4),   # AXI monlite drop report
        (_key(0x00A0, 4, 4, 0x04), 5),   # tag state transition
        (_key(0x00A0, 4, 4, 0x05), 6),   # fill start
        (_key(0x00A0, 4, 4, 0x06), 7),   # fill end
        (_key(0x00A0, 4, 4, 0x07), 8),   # drain start
        (_key(0x00A0, 4, 4, 0x08), 9),   # drain end
        (_key(0x00A0, 4, 0, 0x09), 10),  # core monlite drop report
        # onyx (agent 0x00A3)
        (_key(0x00A3, 4, 4, 0x20), 11),  # TXN_START: a grant
        (_key(0x00A3, 4, 4, 0x23), 12),  # MEM_READ: a memory AR taken
        (_key(0x00A3, 4, 4, 0x22), 13),  # GATHER_DONE: a slot's last CR
        (_key(0x00A3, 4, 4, 0x24), 14),  # READ_WASTED: a read issued, then the line supplied
        (_key(0x00A3, 4, 4, 0x25), 15),  # ABSORB: a PassDirty line written to memory
        (_key(0x00A3, 4, 4, 0x26), 16),  # WRITEBACK: a cache write-back taken
        (_key(0x00A3, 4, 0, 0x09), 17),  # onyx monlite drop report
        (_key(0x00A3, 4, 4, 0x27), 18),  # LOCK_WAIT: a candidate waited behind a held line (on release)
        # the jet-prime caches' J7 observer (agent 0x00A2)
        (_key(0x00A2, 4, 4, 0x10), 19),  # MSHR alloc
        (_key(0x00A2, 4, 4, 0x11), 20),  # MSHR merge
        (_key(0x00A2, 4, 4, 0x12), 21),  # MSHR retire
        (_key(0x00A2, 4, 4, 0x13), 22),  # MSHR occupancy
        (_key(0x00A2, 4, 4, 0x14), 23),  # WB occupancy
        (_key(0x00A2, 4, 4, 0x15), 24),  # stall tag-full
        (_key(0x00A2, 4, 0, 0x09), 25),  # jet_monlite drop report (queue overflow)
    ]


def build_ref_l2_profile() -> List[Tuple[int, int]]:
    """Profile for the cache-ip reference rig with onyx and basalt
    (REF_CACHE_SEL 6, basalt TASK-001; a 48-bin tally).

    Bins 0-25 are ref-onyx's, unchanged.  Bins 26-36 are basalt's observer
    (agent 0x00A4, basalt_pkg codes 0x30-0x3A, bin 26 + code[3:0]): RD_HIT,
    RD_MISS, WR_ALLOC, WR_MERGE, PASS, EVICT, FILL, VICTIM, VICT_ERR,
    MSHR_FULL, VICT_FULL.  Bin 37 is basalt's drop report.  Every key the
    rig emits has a bin (the sim's onyx_profile_unbinned_test at SEL 6).
    """
    return build_ref_onyx_profile() + [
        (_key(0x00A4, 4, 4, 0x30 + i), 26 + i) for i in range(len(L2_MON_CLASSES))
    ] + [(_key(0x00A4, 4, 0, 0x09), 37)]


# basalt's observer classes in code order (basalt_pkg 0x30 + index; the
# index is the class's bit in L2_MON_CTRL.perf_mask)
L2_MON_CLASSES = ("RD_HIT", "RD_MISS", "WR_ALLOC", "WR_MERGE", "PASS", "EVICT", "FILL",
                  "VICTIM", "VICT_ERR", "MSHR_FULL", "VICT_FULL")


def profile_bin_count(profile: str) -> int:
    """How many bins `profile` fills: one past its highest index."""
    return 1 + max(idx for _, idx in PROFILES[profile]())


PROFILES = {"jet": build_default_profile, "ref-onyx": build_ref_onyx_profile,
            "ref-l2": build_ref_l2_profile}


def smoke(driver: JetDriver, *, count: int = 20000, blind: bool = False,
          sleep_fn=None, say=print) -> dict:
    """Both injectors hammer the same 4KB region, then dump tallies.

    blind=True is write-only: for boards whose read path is still being
    debugged. The run/done evidence is LED LD7 (busy).
    """
    sleep_fn = sleep_fn or time.sleep

    say(f"[smoke] configuring both cycle injectors for {count} "
        f"transactions each")

    driver.clear_and_load_profile(build_default_profile())

    mask = 0x0000_0FFF
    base = 0x0000_0000
    driver.configure_ci("ci0", seed=0x1234_5678, addr_base=base,
                        addr_mask=mask, count=count, we_mix=64)
    driver.configure_ci("ci1", seed=0xDEAD_BEEF, addr_base=base,
                        addr_mask=mask, count=count, we_mix=64)

    say("[smoke] starting cycle injectors")
    driver.start_all()

    if blind:
        # Sim-friendly: if no real wall-clock sleep is available, just return
        # after starting; the caller is responsible for not using blind mode
        # in a cosim that cannot wall-clock sleep.
        if sleep_fn is not None:
            say("[smoke] BLIND mode (write-only): watch LED LD7 (busy) - "
                "lit while the injectors run, OFF when both are done. "
                "Status/tally dumps require the read path and are skipped.")
            sleep_fn(30.0)
            say("[smoke] run window elapsed - LD7 should be OFF now.")
        else:
            say("[smoke] BLIND mode requested but no sleep function; "
                "skipping wall-clock wait.")
        return {"blind": True}

    if not driver.wait_done(timeout=120.0, sleep_fn=sleep_fn):
        say("[smoke] ERROR: timed out waiting for done")
        return {"ok": False, "reason": "timeout"}

    say("[smoke] dumping cycle injector status")
    say(f"  ci0: {driver.ci_status('ci0')}")
    say(f"  ci1: {driver.ci_status('ci1')}")

    say("[smoke] dumping cycle injector CRCs")
    crc0 = driver.ci_crcs("ci0")
    crc1 = driver.ci_crcs("ci1")
    say(f"  ci0: {crc0}")
    say(f"  ci1: {crc1}")
    if crc0["rsp_crc"] == crc1["rsp_crc"]:
        say("[smoke] ci0/ci1 read CRCs MATCH")
    else:
        say("[smoke] ci0/ci1 read CRCs MISMATCH "
            "(expected; interleaving is racy)")

    say("[smoke] dumping tally bins")
    tally = driver.bus["tally_cnt"]
    bins = [tally.read(f"COUNT{i}") for i in range(8)]
    for i, c in enumerate(bins):
        say(f"  bin[{i}] = {c}")
    unexpected = tally.read("UNEXPECTED")
    say(f"  UNEXPECTED = {unexpected}")

    return {
        "ok": True,
        "crc0": crc0,
        "crc1": crc1,
        "bins": bins,
        "unexpected": unexpected,
    }


def io_check(driver: JetDriver, *, sleep_fn=None, say=print) -> dict:
    """The IO port against the caches (onyx TASK-001 step 7, D1).

    Runs after smoke, with the caches warm on the 4 KB region the injectors
    hammered.  (1) WriteNoSnoop / ReadNoSnoop / ReadOnce of a line outside
    the region: the IO's own bytes back each way.  (2) On a line inside the
    region: ReadOnce (whatever the caches or the memory hold -- a dirty
    holder passes it and is absorbed), WriteUnique of a known pattern (the
    caches invalidate), then ReadOnce AND ReadNoSnoop read the pattern: the
    write landed in memory and no cache kept a copy.  (3) The onyx
    counters moved by the shareable accesses.
    """
    if not driver.io_present():
        say("[io] no IO port in this selection (IO_STATUS.absent): skipped")
        return {"ok": True, "present": False}
    sleep_fn = sleep_fn or time.sleep
    h = driver.bus["harness"]
    fails = []

    def chk(name, got, exp):
        ok = got == exp
        say(f"[io] {'ok  ' if ok else 'FAIL'} {name}: got {got:#x} exp {exp:#x}" if isinstance(got, int)
            else f"[io] {'ok  ' if ok else 'FAIL'} {name}: got {got!r} exp {exp!r}")
        if not ok:
            fails.append(name)

    txn0 = h.read("ONYX_CNT_TXN")
    # (1) a line of its own, outside the injectors' region
    a_out = 0x0002_0040
    p1 = 0x0123_4567_89AB_CDEF
    r = driver.io_access(write=True, shareable=False, addr=a_out, wdata=p1, sleep_fn=sleep_fn)
    chk("WriteNoSnoop resp", r.get("resp", -1), 0)
    r = driver.io_access(write=False, shareable=False, addr=a_out, sleep_fn=sleep_fn)
    chk("ReadNoSnoop reads it back", r.get("data", -1), p1)
    r = driver.io_access(write=False, shareable=True, addr=a_out, sleep_fn=sleep_fn)
    chk("ReadOnce reads it back (no holder)", r.get("data", -1), p1)
    # (2) a line the caches hold
    a_in = 0x0000_0440
    r = driver.io_access(write=False, shareable=True, addr=a_in, sleep_fn=sleep_fn)
    chk("ReadOnce of a cached line resp", r.get("resp", -1), 0)
    before = r.get("data", -1)
    say(f"[io] cached line {a_in:#x} read {before:#018x} through the caches")
    p2 = 0xFEED_FACE_0BAD_F00D
    r = driver.io_access(write=True, shareable=True, addr=a_in, wdata=p2, sleep_fn=sleep_fn)
    chk("WriteUnique resp", r.get("resp", -1), 0)
    r = driver.io_access(write=False, shareable=True, addr=a_in, sleep_fn=sleep_fn)
    chk("ReadOnce after WriteUnique", r.get("data", -1), p2)
    r = driver.io_access(write=False, shareable=False, addr=a_in, sleep_fn=sleep_fn)
    chk("ReadNoSnoop after WriteUnique (memory has it)", r.get("data", -1), p2)
    # a partial WriteUnique (the low word strobed): the rig's memory is block
    # RAM with write strobes disabled (USE_WSTRB 0), so only the strobed
    # bytes are checked; the byte merge is the pair rig's to prove
    p3 = 0x0000_0000_CAFE_1234
    r = driver.io_access(write=True, shareable=True, addr=a_in, wdata=p3, wstrb=0x0F, sleep_fn=sleep_fn)
    chk("partial WriteUnique resp", r.get("resp", -1), 0)
    r = driver.io_access(write=False, shareable=True, addr=a_in, sleep_fn=sleep_fn)
    chk("ReadOnce after the partial write (strobed word)", r.get("data", -1) & 0xFFFF_FFFF, p3 & 0xFFFF_FFFF)
    # (3) the shareable accesses took slots
    txn1 = h.read("ONYX_CNT_TXN")
    chk("onyx transactions moved by the shareable accesses (>= 6)", txn1 - txn0 >= 6, True)
    ok = not fails
    say(f"[io] {'PASS' if ok else 'FAIL'}: {len(fails)} failures {fails}")
    return {"ok": ok, "present": True, "fails": fails, "txn_delta": txn1 - txn0}


# ----------------------------------------------------------------------
# Board transport construction
# ----------------------------------------------------------------------
def open_jet_link(port: Optional[str] = None, *, board_name: str = "genesys2",
                    baudrate: int = 115200, timeout: float = 1.0) -> UartLink:
    """Open a UartLink to the jet harness, with optional port discovery."""
    board = get_board(board_name)
    if port and port != "auto":
        return UartLink(port, baudrate=baudrate, timeout=timeout)
    port = board.find_uart_port(probe=harness_probe(), want=port,
                                baudrate=baudrate, timeout=0.4,
                                label="jet Genesys2 harness")
    return UartLink(port, baudrate=baudrate, timeout=timeout)


def build_jet_bridge(link: UartLink) -> UARTAxiBridge:
    """Wrap a UartLink with the marginal-UART decorator and build the bridge."""
    channel = MarginalUartChannel(link, log=logging.getLogger("jet_bridge"))
    return UARTAxiBridge(channel=channel)


# ----------------------------------------------------------------------
# CLI
# ----------------------------------------------------------------------
def main(argv=None) -> int:
    ap = argparse.ArgumentParser(
        description="Host driver for the jet Genesys2 pair-rig harness")
    ap.add_argument("--port", default=None,
                    help="UART device path; omit to auto-detect")
    ap.add_argument("--baud", type=int, default=115200)
    ap.add_argument("--board", default="genesys2")
    ap.add_argument("--smoke", action="store_true",
                    help="run coherence smoke test and dump tallies")
    ap.add_argument("--count", type=int, default=20000)
    ap.add_argument("--blind", action="store_true",
                    help="write-only smoke (no reads); watch LED LD7")

    args = ap.parse_args(argv)

    link = open_jet_link(args.port, board_name=args.board,
                           baudrate=args.baud)
    bridge = build_jet_bridge(link)
    driver = JetDriver(bridge)

    try:
        if args.smoke:
            result = smoke(driver, count=args.count, blind=args.blind,
                           sleep_fn=time.sleep)
            return 0 if result.get("ok") or result.get("blind") else 1
        else:
            print("Use --smoke to run the board smoke test.")
    finally:
        bridge.close()

    return 0


if __name__ == "__main__":
    raise SystemExit(main())

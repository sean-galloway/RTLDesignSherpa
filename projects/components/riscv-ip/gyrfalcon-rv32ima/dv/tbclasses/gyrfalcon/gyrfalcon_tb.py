# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: gyrfalcon_tb
# Purpose: cocotb TB class for gyrfalcon_core on gyrfalcon_tb_top.  It is
#          peregrine's TB (the same memory, pins and RVFI retire trace up to
#          the tohost store), with the one check an out-of-order core
#          changes: memory side effects.
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-29

"""cocotb TB class for gyrfalcon_core.

PRD §5: peregrine's batteries carry over unchanged, so the battery runner
(``battery.py``) and the TB base class (``peregrine_tb.py``) are loaded
from peregrine's dv tree by path, not copied.  ``load_peregrine`` names
them ``peregrine_battery`` and ``peregrine_tb_base`` so they cannot collide
with this tree's ``tbclasses`` package.

What differs on an out-of-order core:

* A load may read memory on a wrong path and never retire, so peregrine's
  "every data request belongs to a retired access" does not hold for
  reads.  It must hold for writes: the store buffer writes memory only
  after a store commits.  ``check_mem_side_effects`` counts the write
  requests and requires exactly one per retired store.
* The cached build (gyrfalcon_sys_tb_top, stage 5) has the same ports;
  the core sits at ``u_top.u_core`` instead of ``u_gyrfalcon_core``
  (``core_of``).  A store whose drain issued but was not yet accepted waits
  in the LSU's request skid, and counts as pending.  ``GyrfalconSysTB``
  adds the D$ clean hook and the request-stability monitor of peregrine's
  system TB; ``GyrfalconArchSysTB`` cleans after the tohost store.
* gyrfalcon-A (stage 6): ``check_atomics`` holds every retired LR, SC and
  AMO to a reference model of the reservation (LR sets it, any SC, trap or
  mret clears it: PRD §4.9) and of the AMO arithmetic, off the RVFI memory
  fields.  It checks values spike cannot: spike keeps a reservation across
  a trap and drops it every 5000 steps (its hart interleave), so its SC
  results are not the core's rule.
* Each retire beat also carries ``rob_idx``, ``iss_seq`` and ``dsp_lat``
  (G19), and ``slot``: the core retires up to two a cycle (RVFI NRET = 2,
  stage 3), sampled here oldest first so the trace stays in program order.
"""

import importlib.util
import sys
from pathlib import Path

import cocotb
from cocotb.triggers import FallingEdge, ReadOnly, Timer

_PEREGRINE_DV = Path(__file__).resolve().parents[4] / "peregrine-rv32im" / "dv" / "tbclasses" / "peregrine"


def load_peregrine(module: str):
    """Import one of peregrine's TB modules by path (``battery``, ``peregrine_tb``)."""
    name = {"battery": "peregrine_battery", "peregrine_tb": "peregrine_tb_base"}[module]
    if name in sys.modules:
        return sys.modules[name]
    spec = importlib.util.spec_from_file_location(name, _PEREGRINE_DV / f"{module}.py")
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def peregrine_package():
    """Make peregrine's TB package importable as ``tbclasses.peregrine``.

    Its modules import each other by package (``.mdu_tb``,
    ``tbclasses.peregrine.battery``), and ``tbclasses`` here is gyrfalcon's
    own package, so the package is registered under that name by path.  The
    M-unit stress generator and the trap-CSR shadow come in this way,
    unchanged (PRD section 5).
    """
    name = "tbclasses.peregrine"
    if name in sys.modules:
        return sys.modules[name]
    import tbclasses   # noqa: F401  (gyrfalcon's package, the parent)
    spec = importlib.util.spec_from_file_location(
        name, _PEREGRINE_DV / "__init__.py", submodule_search_locations=[str(_PEREGRINE_DV)])
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


PeregrineTB = load_peregrine("peregrine_tb").PeregrineTB


UC_BASE, UC_MASK = 0x1000_0000, 0xF000_0000     # gyrfalcon_top's defaults


def is_uncached(addr: int) -> bool:
    """The uncached window, less the CLINT (whose decode wins)."""
    return (addr & UC_MASK) == UC_BASE and (addr >> 16) != 0x0200


def core_held(dut) -> bool:
    """The core holds this cycle: mem_wait on the cacheless top (it is the
    core's hold there).  On the cached top mem_wait stalls the memory only
    and the core runs, so event counters must count every cycle."""
    return not hasattr(dut, "u_top") and bool(int(dut.mem_wait.value))


def core_of(dut):
    """gyrfalcon_core inside either TB top (cacheless or cached)."""
    if hasattr(dut, "u_top"):
        return dut.u_top.u_core
    return dut.u_gyrfalcon_core


# ---- gyrfalcon-A (stage 6) -------------------------------------------------
OPC_AMO = 0x2F
F5_LR, F5_SC = 0b00010, 0b00011
MRET = 0x3020_0073
MASK32 = 0xFFFF_FFFF


def is_amo(insn: int) -> bool:
    """An A-extension instruction (LR, SC or an AMO)."""
    return (insn & 0x7F) == OPC_AMO


def _s32(v: int) -> int:
    return v - (1 << 32) if v & 0x8000_0000 else v


# funct5 -> the AMO's new memory value from (old, rs2)
AMO_OPS = {
    0b00000: ("amoadd", lambda a, b: (a + b) & MASK32),
    0b00001: ("amoswap", lambda a, b: b),
    0b00100: ("amoxor", lambda a, b: a ^ b),
    0b01100: ("amoand", lambda a, b: a & b),
    0b01000: ("amoor", lambda a, b: a | b),
    0b10000: ("amomin", lambda a, b: a if _s32(a) < _s32(b) else b),
    0b10100: ("amomax", lambda a, b: b if _s32(a) < _s32(b) else a),
    0b11000: ("amominu", lambda a, b: a if a < b else b),
    0b11100: ("amomaxu", lambda a, b: b if a < b else a),
}


def a_name(insn: int) -> str:
    f5 = insn >> 27
    return {F5_LR: "lr", F5_SC: "sc"}.get(f5) or AMO_OPS[f5][0]


def check_atomics(trace: list) -> dict:
    """Hold every retired A op to the reference model (PRD §4.9, G20).

    The reservation: one word, set by an LR, cleared by any SC, any trap
    (interrupts included) and mret.  An SC succeeds exactly when it holds
    its word: it then writes rs2 there (wmask 1111) and rd = 0, else it
    writes nothing and rd = 1.  An LR reads its word into rd.  An AMO reads
    the word into rd and writes op(old, rs2).  Returns counts by kind
    (``sc_ok`` / ``sc_fail`` for the SCs, ``aqrl`` for ops with aq or rl).
    """
    counts: dict = {}
    resv = None

    def bump(k: str) -> None:
        counts[k] = counts.get(k, 0) + 1

    for i, b in enumerate(trace):
        insn = b["insn"]
        where = f"beat {i} pc 0x{b['pc']:x} insn 0x{insn:08x}"
        if b["trap"]:
            resv = None
            continue
        if insn == MRET:
            resv = None
            continue
        if not is_amo(insn):
            continue
        f5 = insn >> 27
        addr = b["rs1_rdata"]
        rd = b["rd_addr"]
        if (insn >> 25) & 0x3:
            bump("aqrl")
        assert addr & 0x3 == 0, f"{where}: a misaligned A op retired"
        if f5 == F5_LR:
            assert (b["mem_rmask"], b["mem_wmask"], b["mem_addr"]) == (0xF, 0, addr),                 f"{where}: LR memory fields {b['mem_rmask']:x}/{b['mem_wmask']:x}"
            assert not rd or b["rd_wdata"] == b["mem_rdata"], f"{where}: LR rd != word read"
            resv = addr >> 2
            bump("lr")
        elif f5 == F5_SC:
            ok = resv == (addr >> 2)
            assert b["mem_rmask"] == 0, f"{where}: an SC read memory"
            if ok:
                assert (b["mem_wmask"], b["mem_addr"]) == (0xF, addr),                     f"{where}: SC held the reservation but did not write its word"
                assert b["mem_wdata"] == b["rs2_rdata"], f"{where}: SC wrote != rs2"
            else:
                assert b["mem_wmask"] == 0, f"{where}: SC without the reservation wrote memory"
            assert not rd or b["rd_wdata"] == (0 if ok else 1),                 f"{where}: SC rd {b['rd_wdata']} (reservation {'held' if ok else 'not held'})"
            resv = None
            bump("sc_ok" if ok else "sc_fail")
        else:
            name, op = AMO_OPS[f5]
            assert (b["mem_rmask"], b["mem_wmask"], b["mem_addr"]) == (0xF, 0xF, addr),                 f"{where}: {name} memory fields"
            want = op(b["mem_rdata"], b["rs2_rdata"])
            assert b["mem_wdata"] == want,                 (f"{where}: {name}(0x{b['mem_rdata']:x}, 0x{b['rs2_rdata']:x}) wrote "
                 f"0x{b['mem_wdata']:x}, want 0x{want:x}")
            assert not rd or b["rd_wdata"] == b["mem_rdata"], f"{where}: {name} rd != old word"
            bump(name)
    return counts


def younger_done(c, rw: int) -> bool:
    """An instruction younger than the A op in flight completes this cycle
    (``c`` is gyrfalcon_core, A_EXT = 1): younger work executing around an
    A op, the point of dispatching it without serializing."""
    if not int(c.am_inflight.value):
        return False
    n = 1 << rw
    head = int(c.rob_head_idx.value)
    arob = (int(c.g_amo.r_arob.value) - head) % n
    valid, idx = int(c.cmp_valid.value), int(c.cmp_idx.value)
    return any((valid >> p) & 1 and ((((idx >> (rw * p)) & (n - 1)) - head) % n) > arob
               for p in range(3))

class GyrfalconTB(PeregrineTB):
    """Drive gyrfalcon_tb_top and capture the core's RVFI retire trace."""

    def __init__(self, dut, reset_addr: int = 0) -> None:
        super().__init__(dut, reset_addr)
        self.mem_writes = 0
        self.sb_pending = 0
        self.uc_reads = 0
        self.atomic_counts: dict = {}
        self._write_monitor = None

    async def ensure_clock(self) -> None:
        await super().ensure_clock()
        if self._write_monitor is None:
            self._write_monitor = cocotb.start_soon(self._count_writes())

    async def _count_writes(self) -> None:
        dut = self.dut
        while True:
            # After the falling-edge drives (mem_wait), as the base TB samples:
            # the values the next rising edge acts on.  dmem_req is gated by
            # mem_wait inside the core, so high means taken.
            await FallingEdge(dut.clk)
            await ReadOnly()
            if not int(dut.rst_n.value):
                continue
            req = int(dut.dmem_req.value)
            write = req and int(dut.dmem_wstrb.value)
            if write:
                self.mem_writes += 1
            elif req and is_uncached(int(dut.dmem_addr.value)):
                self.uc_reads += 1
            # Committed stores not yet in memory once this cycle's edge
            # lands: the buffer's committed span, plus the stores
            # committing now (already in the trace this cycle), less the
            # one draining now (already counted above).  A cycle the core
            # is held (mem_wait, cacheless) commits nothing and retires no
            # beat, though sq_commit may read 1: count it only when the core
            # advances (a run that stopped on a held cycle over-counted by
            # one; found by a_resv.s, 2026-12-01).
            core = core_of(dut)
            lsu = core.u_lsu
            span = 1 << len(lsu.r_sq_cmt)
            committed = (int(lsu.r_sq_cmt.value) - int(lsu.r_sq_head.value)) % span
            # a drain issued earlier and still in the request skid (cached
            # build): out of the buffer, not yet in memory
            skid = 1 if (int(lsu.r_req_v.value) and int(lsu.r_req_strb.value)) else 0
            commit_now = int(lsu.sq_commit.value) if int(core.adv.value) else 0
            self.sb_pending = committed + skid + commit_now - (1 if write else 0)

    async def run_to_tohost(self, tohost: int, **kwargs) -> int:
        self.mem_writes = 0
        self.sb_pending = 0
        self.uc_reads = 0
        return await super().run_to_tohost(tohost, **kwargs)

    # RVFI fields and their per-slot widths (NRET slots packed, slot 0 in
    # the low bits).
    _FIELDS = (("order", "rvfi_order", 64), ("pc", "rvfi_pc_rdata", 32),
               ("insn", "rvfi_insn", 32), ("trap", "rvfi_trap", 1),
               ("trap_cause", "rvfi_trap_cause", 32), ("rs1_rdata", "rvfi_rs1_rdata", 32),
               ("rs2_rdata", "rvfi_rs2_rdata", 32), ("rd_addr", "rvfi_rd_addr", 5),
               ("rd_wdata", "rvfi_rd_wdata", 32), ("pc_wdata", "rvfi_pc_wdata", 32),
               ("mem_addr", "rvfi_mem_addr", 32), ("mem_rmask", "rvfi_mem_rmask", 4),
               ("mem_wmask", "rvfi_mem_wmask", 4), ("mem_rdata", "rvfi_mem_rdata", 32),
               ("mem_wdata", "rvfi_mem_wdata", 32), ("bp_pred_taken", "rvfi_bp_pred_taken", 1),
               ("bp_pred_target", "rvfi_bp_pred_target", 32),
               ("bp_mispredict", "rvfi_bp_mispredict", 1),
               ("iss_seq", "rvfi_iss_seq", 16), ("dsp_lat", "rvfi_dsp_lat", 16))

    def _sample_beats(self, cycle: int) -> list:
        """Up to NRET retirements this cycle, slot 0 (older) first."""
        d = self.dut
        valid = int(d.rvfi_valid.value)
        if not valid:
            return []
        nret = len(d.rvfi_valid)
        rw = len(d.rvfi_rob_idx) // nret
        raw = {sig: int(getattr(d, sig).value) for _, sig, _ in self._FIELDS}
        rob = int(d.rvfi_rob_idx.value)
        beats = []
        for k in range(nret):
            if not (valid >> k) & 1:
                continue
            beat = {key: (raw[sig] >> (w * k)) & ((1 << w) - 1) for key, sig, w in self._FIELDS}
            beat["rob_idx"] = (rob >> (rw * k)) & ((1 << rw) - 1)
            beat["slot"] = k
            beat["cycle"] = cycle
            beats.append(beat)
        return beats

    def check_mem_side_effects(self) -> None:
        """Every retired store is in memory exactly once or still waiting in
        the store buffer: no squashed store (wrong path, or younger than a
        trap) reached memory, and no committed one was dropped or written
        twice.

        Sampled at the run's stop, a few cycles after the tohost store was
        written.  The riscv-tests spin after it keeps storing to tohost,
        and two stores can commit in a cycle while the buffer drains one,
        so a store retired in the last cycles may not have drained yet:
        ``sb_pending`` is that backlog, read from the buffer's pointers in
        the same cycle the trace and the write count were sampled.
        """
        stores = sum(1 for b in self.trace if b["mem_wmask"])
        assert self.sb_pending >= 0, f"store buffer backlog {self.sb_pending} < 0"
        assert self.mem_writes + self.sb_pending == stores, \
            (f"{self.mem_writes} data-memory writes + {self.sb_pending} committed in the "
             f"buffer, {stores} retired stores")
        # Every retired A op against the reservation / AMO model (an SC or
        # AMO that wrote is among the stores above: it commits only after
        # its write was answered).
        self.atomic_counts = check_atomics(self.trace)


class GyrfalconSysTB(GyrfalconTB):
    """GyrfalconTB on gyrfalcon_sys_tb_top: the D$ clean hook, and the
    D-side request contract (once presented and not taken, a request stays
    presented with the same address, strobes and data until it is taken;
    amber's port and the uncached port need it, and the LSU's skid exists
    for it)."""

    def __init__(self, dut, reset_addr: int = 0) -> None:
        super().__init__(dut, reset_addr)
        self.dport_violations: list = []
        self.dport_waits = 0
        self._dport_started = False
        dut.tb_dc_clean_req.value = 0

    async def ensure_clock(self) -> None:
        await super().ensure_clock()
        if not self._dport_started:
            cocotb.start_soon(self._dport_monitor())
            self._dport_started = True

    async def dc_clean(self, max_cycles: int = 200_000) -> int:
        """Clean amber through the hook; return the cycles it took."""
        d = self.dut
        d.tb_dc_clean_req.value = 1
        for cycle in range(1, max_cycles + 1):
            await FallingEdge(d.clk)
            if int(d.tb_dc_clean_done.value):
                d.tb_dc_clean_req.value = 0
                await FallingEdge(d.clk)
                return cycle
        raise AssertionError(f"D$ clean not done after {max_cycles} cycles")

    async def _dport_monitor(self) -> None:
        top = self.dut.u_top
        held = None
        cycle = 0
        while True:
            await FallingEdge(self.dut.clk)
            await Timer(1, unit="ps")
            await ReadOnly()
            cycle += 1
            if not int(self.dut.rst_n.value):
                held = None
                continue
            valid = int(top.w_dreq.value)
            ready = int(top.w_dready.value)
            req = (int(top.w_daddr.value), int(top.w_dwstrb.value), int(top.w_dwdata.value))
            if held is not None:
                if not valid:
                    self.dport_violations.append(f"cycle {cycle}: request 0x{held[0]:x} "
                                                 f"dropped before it was taken")
                elif req != held:
                    self.dport_violations.append(f"cycle {cycle}: request changed "
                                                 f"while waiting ({held} -> {req})")
            held = req if (valid and not ready) else None
            if held is not None:
                self.dport_waits += 1

    def check_dport(self) -> None:
        assert not self.dport_violations, \
            f"{len(self.dport_violations)} D-side request violations: {self.dport_violations[:3]}"

    def check_mem_side_effects(self) -> None:
        super().check_mem_side_effects()
        self.check_dport()
        self.check_uc_reads()

    def check_uc_reads(self) -> None:
        """An uncached read has side effects, so it is never speculative
        (G15): every read the uncached window took belongs to a retired load
        or to a load access fault there (the fault is its response)."""
        expected_tval = load_peregrine("battery").expected_tval
        loads = sum(1 for b in self.trace if b["mem_rmask"] and is_uncached(b["mem_addr"]))
        # an LR's failed read is a load access fault (5), an AMO's a store /
        # AMO access fault (7): both read the window once
        faults = sum(1 for b in self.trace if b["trap"] and
                     (b["trap_cause"] == 5 or (b["trap_cause"] == 7 and is_amo(b["insn"])))
                     and is_uncached(expected_tval(b)))
        assert self.uc_reads == loads + faults, \
            (f"{self.uc_reads} uncached reads, {loads} retired uncached loads + {faults} "
             f"uncached load faults: a speculative or repeated uncached read")


class GyrfalconArchSysTB(GyrfalconSysTB):
    """For riscv-arch-test on the cached build: the signature is read from
    the memory array after the tohost store, so clean the D$ first."""

    async def run_to_tohost(self, tohost: int, **kwargs) -> int:
        value = await super().run_to_tohost(tohost, **kwargs)
        self.clean_cycles = await self.dc_clean()
        return value


def tb_class(dut, arch: bool = False):
    """The TB class for whichever top this simulation built."""
    if hasattr(dut, "u_top"):
        return GyrfalconArchSysTB if arch else GyrfalconSysTB
    return GyrfalconTB

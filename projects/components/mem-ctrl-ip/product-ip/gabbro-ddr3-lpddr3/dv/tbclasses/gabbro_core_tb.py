# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""AXI-to-DFI testbench for `gabbro_core`, through the real DDR3 DFI plane.

Follows scoria's `ScoriaCoreTB` (and NOT granite's private replay model, which
carries no JEDEC checks). Everything on both edges is a framework BFM:

    AXI4MasterWrite / AXI4MasterRead   host traffic on s_axi_*
    DFISlavePHY + MemoryModel          the DRAM side, bound to phy_dfi_*
                                       (DDR3 MRS capture, ZQCS/ZQCL decode and
                                       the on-the-wire JEDEC audit are the
                                       framework's, RDS-DV 51fbe83)

The DFI slave's `jedec_timings` audit is the independent observer: it watches
the wire downstream of the scheduler, the command path and the CDC, so a spacing
the scheduler thinks it enforced but the path compressed still shows. Its
`jedec_checks` counter says how many commands it actually audited -- "zero
violations" is only meaningful beside that.

Timing contract. The CSR values driven and the spacings audited both come from
the T_* defaults in gabbro_core.sv's header (parsed from the source, so they
cannot drift from it): the part is the Genesys2 MT41J256M16 at 80 MHz, 4 CK per
mc cycle, DDR3-640. The audit requires exactly the programmed number of mc
cycles between commands, i.e. the controller must deliver what its own
documented defaults promise on the wire.

Init waits are scaled down (tINIT 500 us would be 40,000 idle cycles): the
RESET# / CKE windows are short, but tDLLK and tZQinit are kept at their real
512 CK = 128 mc cycles, because the cell checks that init_done is held for them.
The ORDER is what the init cell checks.
"""

from __future__ import annotations

import logging
import os
import random
import re
import subprocess
import sys
from typing import Dict, List, Optional

import cocotb
from cocotb.clock import Clock
from cocotb.triggers import FallingEdge, RisingEdge, with_timeout

_repo_root = subprocess.check_output(
    ['git', 'rev-parse', '--show-toplevel']
).decode().strip()
if _repo_root not in sys.path:
    sys.path.insert(0, _repo_root)
_BIN = os.path.join(_repo_root, "bin")
if _BIN not in sys.path:
    sys.path.insert(0, _BIN)

from CocoTBFramework.components.axi4.axi4_interfaces import (  # noqa: E402
    AXI4MasterRead, AXI4MasterWrite,
)
from CocoTBFramework.components.dfi.dfi_base import DFIBase  # noqa: E402
from CocoTBFramework.components.dfi.dfi_signals import (  # noqa: E402
    DFIVersion, MemoryType,
)
from CocoTBFramework.components.dfi.dfi_slave_phy import DFISlavePHY  # noqa: E402
from CocoTBFramework.components.dfi.dram_state import (  # noqa: E402
    AddressMapping, DramStateModel, ViolationPolicy,
)
from CocoTBFramework.components.dfi.dfi_packet import DRAMCommand  # noqa: E402
from CocoTBFramework.components.dfi.jedec_timings import (  # noqa: E402
    timings_from_params,
)
from CocoTBFramework.components.shared.memory_model import MemoryModel  # noqa: E402

_CORE_SV = os.path.join(
    _repo_root, "projects/components/mem-ctrl-ip/product-ip/gabbro-ddr3-lpddr3/"
                "rtl/top/gabbro_core.sv")

MC_NS = 12.5      # 80 MHz: GABBRO_ACLK_MHZ in gabbro_pkg
CK_NS = 3.125     # DDR3-640: 320 MHz DRAM CK, 4 CK per mc cycle
CL, CWL = 6, 5    # as scoria's TB: the BFM's read/write latency, MR0/MR2 below match
MRS_ORDER = (2, 3, 1, 0)           # JESD79-3F: MR2, MR3, MR1, MR0
DDR3_DLL_RESET = 0x100             # MR0 A8, forced high on the wire by the init sequencer
T_DLLK_MC = T_ZQINIT_MC = 128      # 512 CK / 4


def core_default_timings() -> Dict[str, int]:
    """The T_* defaults from gabbro_core.sv's parameter list, as ints."""
    src = open(_CORE_SV).read()
    out = {}
    for name, val in re.findall(r"parameter\s+int\s+(T_[A-Z]+)\s*=\s*(\d+)", src):
        out[name] = int(val)
    need = {"T_RCD", "T_RP", "T_RAS", "T_RC", "T_WR", "T_RTP", "T_FAW", "T_RRD",
            "T_WTR", "T_RTW", "T_CCD", "T_REFI", "T_RFC"}
    missing = need - set(out)
    if missing:
        raise RuntimeError(f"gabbro_core.sv T_* parse missed {sorted(missing)}")
    return out


class GabbroCoreTB:
    def __init__(self, dut, *, row_width=15, col_width=10, num_banks=8,
                 axi_id_width=8, axi_addr_width=32, dram_beat_width=64,
                 dram_device_width=32, dfi_rate=4, dram_bl=8,
                 overrides: Optional[Dict[str, int]] = None):
        """`overrides` is the cell's knob set (t_refi, zq_en, zq_interval,
        t_zqcs ...), passed explicitly by the test; nothing is patched."""
        self.dut = dut
        self.log = logging.getLogger("gabbro_core_tb")
        self.log.setLevel(logging.INFO)
        self.t = core_default_timings()
        self.knobs = dict(overrides or {})

        self.num_banks, self.row_width, self.col_width = (
            num_banks, row_width, col_width)
        self.axi_id_width, self.axi_addr_width = axi_id_width, axi_addr_width
        self.dfi_rate, self.dram_bl = dfi_rate, dram_bl
        # AXI beat == the DFI word == DRAM_BEAT_WIDTH x DFI_RATE (64 x 4 = 256).
        self.dram_beat_bytes = dram_beat_width // 8
        self.dram_device_bytes = dram_device_width // 8
        self.axi_data_width = dram_beat_width * dfi_rate
        self.bytes_per_beat = self.axi_data_width // 8

        self.mapping = AddressMapping(
            num_ranks=1, num_banks=num_banks,
            num_rows=1 << row_width, num_cols=1 << col_width,
            mapping="row|bank|col")
        self.memory = MemoryModel(
            num_lines=num_banks * (1 << row_width) * (1 << col_width),
            bytes_per_line=self.dram_device_bytes, log=self.log)

        # MODE REGISTERS: distinctive values, so mode_regs[] matching them is
        # information. MR0 carries CL (A6:A4 = CL-4, JESD79-3F) and BL8 (A1:A0
        # = 00); MR2 carries CWL (A5:A3 = CWL-5). MR1 sets RTT_nom/ODS bits but
        # leaves A7 (write leveling) clear: the training plane owns leveling.
        self.mr = {
            0: (((CL - 4) & 0x7) << 4) | (0b010 << 9),   # CL, WR field nonzero
            1: 0x0044,                                   # RTT_nom A6, ODS A2
            2: ((CWL - 5) & 0x7) << 3,
            3: 0x0000,
        }

        self.wait = {   # init waits, mc cycles
            "t_init": 40, "t_xpr": 22, "t_mrd": 4,
            "t_dll": T_DLLK_MC, "t_zqinit": T_ZQINIT_MC,
        }
        self.t_zqcs = int(self.knobs.get("t_zqcs", 16))   # 64 CK

        # What the wire is audited against (mc cycles, command to command).
        self.jedec = {
            "tRP": self.t["T_RP"], "tRCD": self.t["T_RCD"],
            "tRAS": self.t["T_RAS"], "tRFC": self.t["T_RFC"],
            "tRTW": self.t["T_RTW"], "tWTR": self.t["T_WTR"],
            "tZQCS": self.t_zqcs,
            "tZQCL": max(self.wait["t_dll"], self.wait["t_zqinit"]),
        }
        self.dfi_base = DFIBase(
            dfi_version=DFIVersion.V3_1, memory_type=MemoryType.DDR3,
            timings=timings_from_params(
                tCK_ns=CK_NS, tRCD_ns=13.75, tRP_ns=13.75, tRAS_min_ns=35.0,
                tRC_ns=48.75, tWR_ns=15.0, tWTR_ns=12.5, tRTP_ns=12.5,
                tRRD_ns=12.5, tFAW_ns=50.0, tREFI_ns=7800.0, tRFC_ns=260.0,
                CL=CL, CWL=CWL, BL=dram_bl),
            mapping=self.mapping, beats_per_burst=dram_bl)

        self.axi_wr: Optional[AXI4MasterWrite] = None
        self.axi_rd: Optional[AXI4MasterRead] = None
        self.dfi_slave: Optional[DFISlavePHY] = None
        self.pins: Dict[str, Optional[int]] = {}

    # ---- bring-up ---------------------------------------------------------
    async def start(self):
        d = self.dut
        cocotb.start_soon(Clock(d.aclk, MC_NS, unit="ns").start())
        cocotb.start_soon(Clock(d.dfi_clk, MC_NS, unit="ns").start())
        d.aresetn.value = 0
        d.dfi_rstn.value = 0
        self._drive_config()
        self._idle_axi()
        for _ in range(8):
            await RisingEdge(d.aclk)
        d.aresetn.value = 1
        d.dfi_rstn.value = 1
        for _ in range(4):
            await RisingEdge(d.aclk)

        kw = dict(data_width=self.axi_data_width, id_width=self.axi_id_width,
                  addr_width=self.axi_addr_width, log=self.log)
        self.axi_wr = AXI4MasterWrite(d, d.aclk, prefix="s_axi", **kw)
        self.axi_rd = AXI4MasterRead(d, d.aclk, prefix="s_axi", **kw)
        self.dfi_slave = DFISlavePHY(
            d, d.dfi_clk, base=self.dfi_base, memory=self.memory,
            dfi_phase_bytes=self.dram_beat_bytes,
            jedec_timings=self.jedec, log=self.log)
        # The slave's own DramStateModel counts its violations in CK units on a
        # whole-cycle tick, which is not the unit the controller is spaced in:
        # demote it to soft (as scoria does) so a case fails on the wire audit
        # and the data, both of which are in mc cycles.
        self.dfi_slave.dram = DramStateModel(
            timings=self.dfi_base.timings, num_banks=self.num_banks,
            policy=ViolationPolicy(hard=frozenset()))
        self.pin_events = {}
        cocotb.start_soon(self._watch_init_pins())
        self.log.info(
            f"gabbro core TB: AXI {self.axi_data_width}b, beat "
            f"{self.dram_beat_bytes}B, device {self.dram_device_bytes}B, "
            f"BL{self.dram_bl}, row {self.row_width}/col {self.col_width}/"
            f"{self.num_banks} banks, MC {MC_NS} ns, knobs {self.knobs}")
        self.log.info(f"JEDEC audit (mc cycles): {self.jedec}")

    def _idle_axi(self):
        for s in ('s_axi_awvalid', 's_axi_wvalid', 's_axi_bready',
                  's_axi_arvalid', 's_axi_rready'):
            getattr(self.dut, s).value = 0

    def _drive_config(self):
        """Direct config ports: the CSR block is a later step."""
        d, t, k = self.dut, self.t, self.knobs
        d.page_policy_i.value = 0
        d.page_mode_i.value = 0
        d.page_tr_init_i.value = 0
        for s in ('sched_order_mode_i', 'sched_row_sel_i', 'sched_col_sel_i',
                  'sched_access_pref_i', 'sched_wr_high_wm_i',
                  'sched_wr_batch_max_i', 'sched_wr_low_wm_i',
                  'sched_rd_prio_en_i', 'sched_wr_starve_i', 'sched_wr_burst_i',
                  'sched_prio_sub_i', 'sched_qos_en_i', 'sched_age_thresh_i'):
            getattr(d, s).value = 0
        d.bank_lsb_i.value = self.col_width      # ROW_MAJOR [row|bank|col]
        d.hash_en_i.value = 0
        d.hash_seed_i.value = 0
        d.t_rcd_i.value = t["T_RCD"]
        d.t_rp_i.value = t["T_RP"]
        d.t_ras_i.value = t["T_RAS"]
        d.t_rc_i.value = t["T_RC"]
        d.t_wr_i.value = t["T_WR"]
        d.t_rtp_i.value = t["T_RTP"]
        d.t_rp_ap_rd_i.value = t["T_RP"]
        d.t_rp_ap_wr_i.value = t["T_RP"]
        d.t_faw_i.value = t["T_FAW"]
        d.t_rrd_i.value = t["T_RRD"]
        d.t_wtr_i.value = t["T_WTR"]
        d.t_rtw_i.value = t["T_RTW"]
        d.t_ccd_i.value = t["T_CCD"]
        d.t_refi_i.value = int(k.get("t_refi", t["T_REFI"]))
        d.refi_reload_i.value = 0
        d.t_rfc_i.value = t["T_RFC"]
        d.refresh_burst_i.value = 1
        d.ref_postpone_i.value = 0
        d.ref_pullin_i.value = 0
        d.ref_elastic_en_i.value = 0
        d.ref_pullin_idle_streak_i.value = 0
        d.ref_postpone_demand_streak_i.value = 0
        d.ref_tcr_en_i.value = 0
        d.ref_trefi_derate_i.value = 0
        w = self.wait
        d.t_init_wait_i.value = w["t_init"]
        d.t_dll_wait_i.value = w["t_dll"]
        d.t_mrd_wait_i.value = w["t_mrd"]
        d.t_xpr_wait_i.value = w["t_xpr"]
        d.t_zqinit_wait_i.value = w["t_zqinit"]
        d.mr0_i.value = self.mr[0]
        d.mr1_i.value = self.mr[1]
        d.mr2_i.value = self.mr[2]
        d.mr3_i.value = self.mr[3]
        d.init_restart_i.value = 0
        d.rd_phase_i.value = 0
        d.wr_phase_i.value = 0
        d.t_phy_wrlat_i.value = 0
        d.t_rddata_en_i.value = 0
        d.gear_i.value = 2                      # log2(DFI_RATE)
        d.bl_i.value = self.dram_bl
        d.zq_en_i.value = int(k.get("zq_en", 0))
        d.zq_interval_i.value = int(k.get("zq_interval", 0))
        d.t_zqcs_i.value = self.t_zqcs
        d.zq_placement_i.value = 0
        d.zq_overdue_max_i.value = 0
        d.wrlvl_strobe_i.value = 0
        d.wrlvl_cs_sel_i.value = 0
        d.t_wldqsen_i.value = 4
        d.t_wlmrd_i.value = 4
        d.t_wlmrd_max_i.value = 0
        d.t_wlo_i.value = 4
        d.t_wloe_i.value = 4
        d.dfi_prime_dq_i.value = 0
        d.dfi_phylvl_ack_cs_n_i.value = 1

    async def _watch_init_pins(self):
        """Record the first rise of RESET# and CKE on the DFI pins, in the
        slave's cycle base (so they order against mrs_log), plus their level at
        the first sample. A pin that was never seen LOW cannot be said to have
        'risen'."""
        ev = self.pin_events
        prev = {"reset_n": None, "cke": None}
        while True:
            await FallingEdge(self.dut.dfi_clk)
            cur = {"reset_n": int(self.dut.phy_dfi_reset_n.value),
                   "cke": int(self.dut.phy_dfi_cke.value) & 1}
            cyc = self.dfi_slave.dram.cycle
            for n, v in cur.items():
                if prev[n] is None:
                    ev[f"{n}_initial"] = v
                elif prev[n] == 0 and v == 1 and f"{n}_rise" not in ev:
                    ev[f"{n}_rise"] = cyc
                prev[n] = v
            if int(self.dut.init_done_o.value) and "init_done" not in ev:
                ev["init_done"] = cyc
                ev["counts_at_init_done"] = dict(self.dfi_slave.cmd_counts)

    async def complete_init(self, max_cycles=3000) -> bool:
        """Tell the PHY it is ready (the BFM leaves dfi_init_complete
        deliberately undriven), then wait for init_done_o."""
        self.dfi_slave.set_init_complete(1)
        for _ in range(max_cycles):
            await RisingEdge(self.dut.aclk)
            if int(self.dut.init_done_o.value):
                for _ in range(2):
                    await RisingEdge(self.dut.aclk)   # let the watcher log it
                return True
        return False

    # ---- address model ----------------------------------------------------
    def decode(self, byte_addr: int):
        """(bank, row, col) the RTL should decode a byte address to."""
        word = byte_addr // self.dram_device_bytes
        col = word & ((1 << self.col_width) - 1)
        bank = (word >> self.col_width) % self.num_banks
        row = word >> (self.col_width + (self.num_banks - 1).bit_length())
        return bank, row & ((1 << self.row_width) - 1), col

    def peek_memory(self, byte_addr: int, length: int) -> bytes:
        """The backing DRAM model at the coordinates `byte_addr` should
        decode to: an address-map error that is self-consistent returns the
        right bytes from the wrong row, so the data compare alone cannot see
        it."""
        out = bytearray()
        step = self.dram_device_bytes
        for off in range(0, length, step):
            bank, row, col = self.decode(byte_addr + off)
            flat = self.mapping.tuple_to_flat(0, bank, row, col)
            out += bytes(self.memory.read(flat * step, step))
        return bytes(out[:length])

    # ---- traffic ----------------------------------------------------------
    def make_addresses(self, rng: random.Random, n: int, rows_per_bank: int = 4):
        """n distinct beat-aligned byte addresses spread over every bank, with
        a few rows per bank so both row hits and row conflicts occur."""
        rows = {b: [rng.randrange(1 << self.row_width)
                    for _ in range(rows_per_bank)] for b in range(self.num_banks)}
        beat_words = self.bytes_per_beat // self.dram_device_bytes
        seen, out = set(), []
        while len(out) < n:
            bank = len(out) % self.num_banks if rng.random() < 0.5 \
                else rng.randrange(self.num_banks)
            row = rng.choice(rows[bank])
            col = rng.randrange(0, 1 << self.col_width, beat_words)
            addr = ((((row << (self.num_banks - 1).bit_length()) | bank)
                     << self.col_width) | col) * self.dram_device_bytes
            if addr not in seen:
                seen.add(addr)
                out.append(addr)
        return out

    async def _write(self, aid, addr, data):
        await self.axi_wr.single_write(addr, data, id=aid)

    async def _read(self, aid, addr):
        return await self.axi_rd.single_read(addr, id=aid)

    async def _batch(self, coros, what, timeout_us=400):
        tasks = [cocotb.start_soon(c) for c in coros]
        out = []
        for t in tasks:
            out.append(await with_timeout(t, timeout_us, "us"))
        return out

    async def run_traffic(self, n: int, seed: int, width: int = 8):
        """Write n beats, mixed read/overwrite, then read everything back.

        Returns (fails, stats). Phases: (1) write all, `width` outstanding on
        distinct ids; (2) batches that read some earlier addresses WHILE
        overwriting others (different addresses within a batch, so the model is
        unambiguous) -- this is what makes the bus turn around and the tWTR /
        tRTW audit fire on real traffic; (3) read every address back and
        compare to the model; (4) peek the DRAM model at the decoded
        coordinates and compare again."""
        rng = random.Random(seed)
        nbytes = self.bytes_per_beat
        addrs = self.make_addresses(rng, n)
        rnd = lambda: int.from_bytes(rng.randbytes(nbytes), "little")
        model, fails = {}, []
        stats = {"writes": 0, "reads": 0, "mismatch": 0}

        # phase 1: all writes
        for i in range(0, n, width):
            grp = addrs[i:i + width]
            vals = [rnd() for _ in grp]
            await self._batch([self._write(j, a, v) for j, (a, v)
                               in enumerate(zip(grp, vals))], "write")
            model.update(zip(grp, vals))
            stats["writes"] += len(grp)

        # phase 2: reads of some addresses beside overwrites of others
        for _ in range(max(1, n // width)):
            pick = rng.sample(addrs, width)
            rds, wrs = pick[:width // 2], pick[width // 2:]
            new = [rnd() for _ in wrs]
            coros = [self._read(j, a) for j, a in enumerate(rds)]
            coros += [self._write(width // 2 + j, a, v)
                      for j, (a, v) in enumerate(zip(wrs, new))]
            res = await self._batch(coros, "mixed")
            for a, got in zip(rds, res[:len(rds)]):
                stats["reads"] += 1
                if got != model[a]:
                    stats["mismatch"] += 1
                    fails.append(f"mixed-phase read 0x{a:08X}: want "
                                 f"0x{model[a]:064X} got 0x{got:064X}")
            model.update(zip(wrs, new))
            stats["writes"] += len(wrs)

        # phase 3: final read-back of everything
        for i in range(0, n, width):
            grp = addrs[i:i + width]
            res = await self._batch([self._read(j, a)
                                     for j, a in enumerate(grp)], "readback")
            for a, got in zip(grp, res):
                stats["reads"] += 1
                if got != model[a]:
                    stats["mismatch"] += 1
                    fails.append(f"readback 0x{a:08X}: want 0x{model[a]:064X} "
                                 f"got 0x{got:064X}")

        # phase 4: the DRAM model, at the decoded coordinates
        bad_where = 0
        for a, v in model.items():
            want = v.to_bytes(nbytes, "little")
            if self.peek_memory(a, nbytes) != want:
                bad_where += 1
                bank, row, col = self.decode(a)
                fails.append(f"0x{a:08X} should be in bank {bank} row 0x{row:X} "
                             f"col 0x{col:X} of the DRAM model and is not")
        stats["bad_placement"] = bad_where
        stats["addresses"] = len(model)
        return fails, stats

    # ---- results ----------------------------------------------------------
    def counts(self) -> Dict[str, int]:
        c = self.dfi_slave.cmd_counts
        g = lambda n: int(c.get(getattr(DRAMCommand, n), 0))
        return {n: g(n) for n in ("ACT", "RD", "RDA", "WR", "WRA", "PRE", "REF",
                                  "MRS", "ZQCS", "ZQCL")}

    def violations(self, rule: Optional[str] = None) -> List[dict]:
        v = self.dfi_slave.jedec_violations
        return [x for x in v if rule is None or x["rule"] == rule]

    def sig(self, name) -> int:
        return int(getattr(self.dut, name).value)

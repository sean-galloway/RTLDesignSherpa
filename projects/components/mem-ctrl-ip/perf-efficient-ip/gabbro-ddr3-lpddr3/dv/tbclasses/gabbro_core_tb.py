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
cannot drift from it): the part is the Genesys2 MT41J256M16 at 100 MHz, 4 CK per
mc cycle, DDR3-800. The audit requires exactly the programmed number of mc
cycles between commands, i.e. the controller must deliver what its own
documented defaults promise on the wire.

Init waits are scaled down (tINIT 500 us would be 50,000 idle cycles): the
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
    AddressMapping, BankState, DramStateModel, ViolationPolicy,
)
from CocoTBFramework.components.dfi.dfi_packet import DRAMCommand  # noqa: E402
from CocoTBFramework.components.dfi.jedec_timings import (  # noqa: E402
    timings_from_params,
)
from CocoTBFramework.components.shared.memory_model import MemoryModel  # noqa: E402

_CORE_SV = os.path.join(
    _repo_root, "projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3/"
                "rtl/top/gabbro_core.sv")

MC_NS = 10.0      # 100 MHz: GABBRO_ACLK_MHZ in gabbro_pkg (the board point)
CK_NS = 2.5       # DDR3-800: 400 MHz DRAM CK, 4 CK per mc cycle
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
    out["T_REFI"] = 624    # a register in every build, not a core parameter; the RDL reset must match
    missing = need - set(out)
    if missing:
        raise RuntimeError(f"gabbro_core.sv T_* parse missed {sorted(missing)}")
    return out


class CkAudit:
    """The DRAM's view of the wire in CK, one command per (cycle, phase):
    t = cycle * DFI_RATE + phase. Independent of the controller's TIMINGS (mc
    cycles) and of the DFI slave's own audit (mc cycles, no tRRD / tFAW, no
    bank-state rules): JESD79-3F minima for the Genesys2 part at DDR3-800
    (2.5 ns CK; MT41J256M16, 2 KB page), checked between every pair the
    standard constrains.

    The rules a row lane can break, and why each is here:
      ACT_open_bank   an ACT to a bank whose row is open -- the lane aimed at
                      the bank its riding column (or any in-flight CAS) uses
      tRRD / tFAW     ACT-to-ACT across banks: the lane adds ACTs the main
                      lane's spacing never saw
      tRP / tRC / tRCD / tRAS / tRTP / tWR / tRFC  per-bank, incl. the
                      auto-precharge close of RDA / WRA (MR0 WR)
      col_closed_bank a column to a bank with no open row (a lost ACT)
      *_bank_open     REF / MRS / ZQ with a row open
      phase_clash     two commands at one CK (cannot be seen after the AND
                      merge, but an ACT merged onto a WR decodes as MRS and
                      trips MRS_bank_open)
    """
    CK = dict(tRCD=6, tRP=6, tRAS=14, tRC=20, tRRD=4, tFAW=20, tRTP=4,
              tWR=6, tRFC=104, tCCD=4, CL=6, CWL=5, BL2=4)

    @staticmethod
    def mr0_wr_ck(mr0: int) -> int:
        """MR0 A11:A9 write recovery in CK (JESD79-3F Table 3)."""
        return {1: 5, 2: 6, 3: 7, 4: 8, 5: 10, 6: 12, 7: 14, 0: 16}[(mr0 >> 9) & 7]

    def __init__(self, dfi_rate: int, num_banks: int, wr_ck: int):
        self.rate, self.wr_ck = dfi_rate, wr_ck
        self.open = [False] * num_banks
        self.act = [None] * num_banks       # CK of the bank's last ACT
        self.closed_at = [None] * num_banks  # CK its precharge (explicit or AP) begins
        self.last_rd = [None] * num_banks
        self.last_wr = [None] * num_banks
        self.acts: List[int] = []            # every ACT, for tRRD / tFAW
        self.last_ref = None
        self.last_t = None
        self.violations: List[dict] = []
        self.checked = 0

    def _v(self, rule, t, bank, gap=None, need=None):
        self.violations.append(dict(rule=rule, ck=t, bank=bank, gap=gap, need=need))

    def _min(self, rule, t, prev, need, bank):
        if prev is not None and t - prev < need:
            self._v(rule, t, bank, t - prev, need)

    def step(self, cyc: int, phase: int, name: str, bank: int, a10: int) -> None:
        c = self.CK
        t = cyc * self.rate + phase
        if self.last_t is not None and t == self.last_t:
            self._v("phase_clash", t, bank)
        self.last_t = t
        self.checked += 1
        if name == "ACT":
            if self.open[bank]:
                self._v("ACT_open_bank", t, bank)
            self._min("tRP", t, self.closed_at[bank], c["tRP"], bank)
            self._min("tRC", t, self.act[bank], c["tRC"], bank)
            self._min("tRRD", t, self.acts[-1] if self.acts else None, c["tRRD"], bank)
            self._min("tFAW", t, self.acts[-4] if len(self.acts) >= 4 else None,
                      c["tFAW"], bank)
            self._min("tRFC", t, self.last_ref, c["tRFC"], bank)
            self.open[bank], self.act[bank] = True, t
            self.acts.append(t)
        elif name in ("RD", "WR"):
            if not self.open[bank]:
                self._v("col_closed_bank", t, bank)
            self._min("tRCD", t, self.act[bank], c["tRCD"], bank)
            if name == "RD":
                self.last_rd[bank] = t
            else:
                self.last_wr[bank] = t
            if a10:                          # RDA / WRA: the bank closes itself
                if name == "RD":
                    close = max(t + c["tRTP"], (self.act[bank] or t) + c["tRAS"])
                else:
                    close = max(t + c["CWL"] + c["BL2"] + self.wr_ck,
                                (self.act[bank] or t) + c["tRAS"])
                self.open[bank], self.closed_at[bank] = False, close
        elif name == "PRE":
            for b in (range(len(self.open)) if a10 else (bank,)):
                if not self.open[b]:
                    continue                 # a PRE to a closed bank is a NOP
                self._min("tRAS", t, self.act[b], c["tRAS"], b)
                self._min("tRTP", t, self.last_rd[b], c["tRTP"], b)
                self._min("tWR", t, self.last_wr[b],
                          c["CWL"] + c["BL2"] + c["tWR"], b)
                self.open[b], self.closed_at[b] = False, t
        elif name in ("REF", "MRS", "ZQ"):
            if any(self.open):
                self._v(f"{name}_bank_open", t, bank)
            for b in range(len(self.open)):
                self._min(f"tRP_{name}", t, self.closed_at[b], c["tRP"], b)
            if name == "REF":
                self.last_ref = t


class GabbroCoreTB:
    def __init__(self, dut, *, row_width=15, col_width=10, num_banks=8,
                 axi_id_width=8, axi_addr_width=32, dram_beat_width=64,
                 dram_device_width=32, dfi_rate=4, dram_bl=8,
                 overrides: Optional[Dict[str, int]] = None):
        """`overrides` is the cell's knob set (t_refi, zq_en, zq_interval,
        t_zqcs ...), passed explicitly by the test; nothing is patched. A
        `T_*` key replaces that timing (core_default_timings' names) on the
        CSR ports AND in the wire audit, which then checks the programmed
        window (memory-controllers ISSUE-010: values above the narrow
        timers' range)."""
        self.dut = dut
        self.log = logging.getLogger("gabbro_core_tb")
        self.log.setLevel(logging.INFO)
        self.knobs = dict(overrides or {})
        self.t = {**core_default_timings(),
                  **{k: int(v) for k, v in self.knobs.items() if k.startswith("T_")}}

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
            "t_init": int(self.knobs.get("t_init", 40)), "t_xpr": 22, "t_mrd": 4,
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
        # rd_strict_lat (a knob): the PHY returns read data `rd_strict_lat`
        # cycles after dfi_rddata_en rather than CL after the command, so a
        # cell may program a long t_rddata_en (the tRTW-floor cell) and still
        # read back. Absent = the command-anchored default every cell used.
        rd_lat = self.knobs.get("rd_strict_lat")
        self.dfi_slave = DFISlavePHY(
            d, d.dfi_clk, base=self.dfi_base, memory=self.memory,
            dfi_phase_bytes=self.dram_beat_bytes,
            jedec_timings=self.jedec,
            strict_read_timing=rd_lat is not None,
            read_latency=int(rd_lat or 0), log=self.log)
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
        d.rd_phase_i.value = int(k.get("rd_phase", 0))
        d.wr_phase_i.value = int(k.get("wr_phase", 0))
        # the DUAL_ISSUE row lane (gabbro TASK-001): off unless the cell asks
        d.row_phase_i.value = int(k.get("row_phase", 0))
        d.dual_issue_en_i.value = int(k.get("dual_issue", 0))
        # SCHED_POLICY.fast_rd_release / fast_rearm_span (MC-063): gabbro_core
        # ports since the fields exist; at their resets (gabbro_sched_cfg.svh
        # CFG_FAST_RD_RELEASE / CFG_FAST_REARM_SPAN), what the core tied before
        d.fast_rd_en_i.value = int(k.get("fast_rd_release", 1))
        d.fast_rearm_span_i.value = int(k.get("fast_rearm_span", 1))
        d.t_phy_wrlat_i.value = 0
        d.t_rddata_en_i.value = 0
        d.t_phy_wrdata_i.value = 0              # data with its enable (the BFM's point)
        d.odt_static_i.value = 1                # gabbro_csr PHY_TIMING.odt_static reset
        d.gear_i.value = 2                      # log2(DFI_RATE)
        d.bl_i.value = self.dram_bl
        d.zq_en_i.value = int(k.get("zq_en", 0))
        d.zq_interval_i.value = int(k.get("zq_interval", 0))
        d.t_zqcs_i.value = self.t_zqcs
        d.zq_placement_i.value = int(k.get("zq_placement", 0))
        d.zq_overdue_max_i.value = int(k.get("zq_overdue_max", 0))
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

    # ---- runtime init restart (the `restart` cell) --------------------------
    # The framework's DFI slave has no RESET# pin: it decodes commands while
    # CKE is high and keeps every bank's open row across a reset. A DDR3 device
    # does neither -- RESET# low aborts whatever is in flight and leaves every
    # bank closed -- so a controller that lets RESET# fall with rows open, or
    # with reads / writes still on the bus, would pass against the bare model.
    # This watcher is the missing pin: at the RESET# falling edge it records
    # what the device still had open or in flight (the cell requires none),
    # then applies the reset to the model -- banks closed, pending bursts
    # dropped -- so a later column to a row the controller still believes open
    # is a no_act_before_rd/wr in the model, and a read dropped by the reset
    # never returns (the aligner hang the review predicted).
    def start_restart_watch(self, core):
        """Arm the restart observers. `core` is the gabbro_core instance
        (its scheduler-plane accept strobe is the demand-side check)."""
        self.rst = {
            "reset_falls": [], "cke_falls": [], "low_cmds": [],
            "open_at_fall": [], "pending_at_fall": [], "counts_at_fall": [],
            "init_done_falls": [], "init_done_rises": [], "counts_at_rise": [],
            "dmd_while_init": [], "soft_at_rise": [],
        }
        cocotb.start_soon(self._restart_pins(self.rst))
        cocotb.start_soon(self._restart_sched(self.rst, core))

    async def _restart_pins(self, rec):
        d, slave = self.dut, self.dfi_slave
        cs_idle = (1 << len(d.phy_dfi_cs_n)) - 1
        prev_r = prev_c = prev_done = 1
        while True:
            await FallingEdge(d.dfi_clk)
            r = int(d.phy_dfi_reset_n.value)
            c = int(d.phy_dfi_cke.value) & 1
            done = int(d.init_done_o.value)
            cyc = slave.dram.cycle
            if prev_r == 1 and r == 0:
                banks = slave.dram.banks
                rec["reset_falls"].append(cyc)
                rec["open_at_fall"].append(
                    [i for i, b in enumerate(banks) if b.row is not None])
                rec["pending_at_fall"].append(
                    (len(slave._pending_reads), len(slave._pending_writes)))
                rec["counts_at_fall"].append(self.counts())
                # the device reset itself
                for b in banks:
                    b.state, b.row = BankState.IDLE, None
                slave._pending_reads.clear()
                slave._pending_writes.clear()
            if prev_c == 1 and c == 0:
                rec["cke_falls"].append(cyc)
            if (r == 0 or c == 0) and int(d.phy_dfi_cs_n.value) != cs_idle:
                rec["low_cmds"].append(cyc)
            if prev_done == 1 and done == 0:
                rec["init_done_falls"].append(cyc)
            if prev_done == 0 and done == 1:
                rec["init_done_rises"].append(cyc)
                rec["counts_at_rise"].append(self.counts())
                rec["soft_at_rise"].append(self.soft_counts())
            prev_r, prev_c, prev_done = r, c, done

    async def _restart_sched(self, rec, core):
        """A demand command (ACT / RD / RDA / WR / WRA, mc_common_pkg op
        codes 1..5) accepted by the scheduler plane while init_done is low."""
        d = self.dut
        while True:
            await RisingEdge(d.aclk)
            if (int(core.w_ev_accept.value)
                    and 1 <= int(core.w_ev_accept_op.value) <= 5
                    and not int(d.init_done_o.value)):
                rec["dmd_while_init"].append(
                    (self.dfi_slave.dram.cycle, int(core.w_ev_accept_op.value)))

    # ---- an independent wire trace -----------------------------------------
    # (ras_n, cas_n, we_n) -> command, JESD79-3F Table 67 (ZQ: A10 not decoded)
    _DECODE = {(0, 1, 1): "ACT", (1, 0, 1): "RD", (1, 0, 0): "WR",
               (0, 1, 0): "PRE", (0, 0, 1): "REF", (0, 0, 0): "MRS",
               (1, 1, 0): "ZQ"}

    def start_wire_trace(self):
        """Record every selected DFI phase as (cycle, phase, cmd, bank, a10),
        in the DFI slave's cycle base. The slave counts commands; the restart
        and tRTW-floor cells need their ORDER (the first command to a bank
        after re-init, the RD -> WR gap), so they decode the bus themselves."""
        self.wire: List[tuple] = []
        cocotb.start_soon(self._wire_trace())

    async def _wire_trace(self):
        d, slave = self.dut, self.dfi_slave
        n = self.dfi_rate
        bw = len(d.phy_dfi_bank) // n
        aw = len(d.phy_dfi_address) // n
        while True:
            await FallingEdge(d.dfi_clk)
            cs = int(d.phy_dfi_cs_n.value)
            if cs == (1 << n) - 1:
                continue
            ras, cas, we = (int(d.phy_dfi_ras_n.value), int(d.phy_dfi_cas_n.value),
                            int(d.phy_dfi_we_n.value))
            bank, addr = int(d.phy_dfi_bank.value), int(d.phy_dfi_address.value)
            for p in range(n):
                if (cs >> p) & 1:
                    continue
                key = ((ras >> p) & 1, (cas >> p) & 1, (we >> p) & 1)
                name = self._DECODE.get(key)
                if name is None:
                    continue
                self.wire.append((slave.dram.cycle, p, name,
                                  (bank >> (p * bw)) & ((1 << bw) - 1),
                                  ((addr >> (p * aw)) >> 10) & 1))

    # ---- the row lane: words that carry two commands, and a CK-exact audit --
    def dual_words(self) -> Dict[str, int]:
        """DFI cycles whose word carried a row command (ACT / PRE) beside a
        column: the lane riding. A lane cell that sees none proves nothing."""
        by_cyc: Dict[int, List[str]] = {}
        for cyc, _p, name, _b, _a in self.wire:
            by_cyc.setdefault(cyc, []).append(name)
        out = {"words": 0, "act": 0, "pre": 0}
        for names in by_cyc.values():
            if len(names) > 1 and any(n in ("RD", "WR") for n in names):
                out["words"] += 1
                out["act"] += names.count("ACT")
                out["pre"] += names.count("PRE")
        return out

    def ck_audit(self) -> "CkAudit":
        """Replay the wire trace through CkAudit (JESD79-3F, DDR3-800, in CK)."""
        a = CkAudit(self.dfi_rate, self.num_banks, wr_ck=CkAudit.mr0_wr_ck(self.mr[0]))
        for ev in self.wire:
            a.step(*ev)
        return a

    def soft_counts(self) -> Dict[str, int]:
        return dict(self.dfi_slave.dram.policy.soft_violation_counts)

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

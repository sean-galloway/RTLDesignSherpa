# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway

"""AXI-to-DFI testbench for `diorite_core`, through the real DDR4 DFI 4.0 plane.

gabbro's `GabbroCoreTB` shape on the DDR4 stack. Everything on both edges is a
framework BFM:

    AXI4MasterWrite / AXI4MasterRead   host traffic on s_axi_*
    DFISlavePHY + MemoryModel          the DRAM side, bound to phy_dfi_*
                                       (MRS capture, ZQCL / ZQCS decode and the
                                       on-the-wire JEDEC audit are the
                                       framework's)

The DFI slave's `jedec_timings` audit is the independent observer: it watches
the wire downstream of the scheduler, the command path and the CDC. Its
`jedec_checks` counter says how many commands it actually audited -- "zero
violations" is only meaningful beside that.

COMMAND DECODE. `DioriteDFISlavePHY` decodes DDR4 commands by the JESD79-4
command truth table (digest: research-ip/andesite-ddr4-lpddr4/docs/
simplified_ddr4/ch03_commands/01_truth_tables.md): ACT_n low is ACTIVATE
whatever RAS/CAS/WE carry, and every other command has ACT_n high. Every cell
therefore sees what a DDR4 device would see: a controller that drove MRS or
REF with ACT_n low (as mc_xddr4_dfi_cmd_formatter did until
memory-controllers BUG-024) fails the init checks of every cell, not only
`ddr4_encoding`. `jedec_encoding()` re-decodes the raw pins by the same
standard, independently of the BFM, and the `ddr4_encoding` cell holds that
re-decode against the controller's own counts.

Timing contract. The CSR values driven and the spacings audited both come from
the T_* defaults in diorite_core.sv's header (parsed from the source): DDR4-1600
x8 at a 200 MHz mc_clk, 4 CK per mc cycle. Init waits are scaled down (tINIT1 /
tINIT3 / tXPR would be 150,000 idle cycles); tDLLK and tZQinit are kept at
their real 150 / 256 mc cycles, because the init cell checks init_done is held
for them.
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
from CocoTBFramework.components.dfi.dfi_monitor import _CMD_DECODE  # noqa: E402
from CocoTBFramework.components.dfi.dfi_packet import DRAMCommand  # noqa: E402
from CocoTBFramework.components.dfi.dfi_signals import (  # noqa: E402
    DFIVersion, MemoryType,
)
from CocoTBFramework.components.dfi.dfi_slave_phy import DFISlavePHY  # noqa: E402
from CocoTBFramework.components.dfi.dram_state import (  # noqa: E402
    AddressMapping, DramStateModel, ViolationPolicy,
)
from CocoTBFramework.components.dfi.jedec_timings import (  # noqa: E402
    timings_from_params,
)
from CocoTBFramework.components.shared.memory_model import MemoryModel  # noqa: E402

_COMMON_TB = os.path.join(_repo_root, "projects", "components", "mem-ctrl-ip",
                          "common-ip", "dv", "tbclasses")
if _COMMON_TB not in sys.path:
    sys.path.insert(0, _COMMON_TB)
from mc_xddr4_dfi_decode import (  # noqa: E402,F401
    DDR4_DEVICE_BANKS, Ddr4ActRowCheckMixin, ddr4_act_row, ddr4_bank_probe,
    ddr4_init_image_errors, ddr4_init_mrs_errors, ddr4_init_wire_image,
)

_CORE_SV = os.path.join(
    _repo_root, "projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/"
                "rtl/top/diorite_core.sv")

MEMTYPE_DDR4 = 0b010              # mc_common_pkg memtype_e
MC_NS = 5.0                       # 200 MHz: DIORITE_ACLK_MHZ in diorite_pkg
CK_NS = 1.25                      # DDR4-1600: 800 MHz CK, 4 CK per mc cycle
CL, CWL = 11, 9                   # DDR4-1600 (11-11-11); MR0 / MR2 below match
MRS_ORDER = (3, 6, 5, 4, 2, 1, 0) # mc_xddr4_init_sequencer (JESD79-4 3.3.1)
T_DLLK_MC = 150                   # 597 CK / 4, rounded up
T_ZQINIT_MC = 256                 # 1024 CK / 4

# (act_n, ras_n, cas_n, we_n) -> command, JESD79-4 Table 17 (ZQ: A10 not
# decoded). With CS_n low: 1111 is NOP, and the one code left, 1011, is
# reserved (it was the DDR3 ACTIVATE).
JEDEC_DDR4 = {(1, 0, 0, 0): "MRS", (1, 0, 0, 1): "REF", (1, 0, 1, 0): "PRE",
              (1, 1, 0, 1): "RD", (1, 1, 0, 0): "WR", (1, 1, 1, 0): "ZQ",
              (1, 1, 1, 1): "NOP"}


def jedec_decode(act_n: int, ras_n: int, cas_n: int, we_n: int) -> str:
    """JESD79-4: ACT_n low is ACTIVATE (RAS/CAS/WE are then A16..A14).
    "RFU" for the reserved code."""
    if act_n == 0:
        return "ACT"
    return JEDEC_DDR4.get((act_n, ras_n, cas_n, we_n), "RFU")


def core_default_timings() -> Dict[str, int]:
    """The T_* defaults from diorite_core.sv's parameter list, as ints."""
    src = open(_CORE_SV).read()
    out = {}
    for name, val in re.findall(r"parameter\s+int\s+(T_[A-Z0-9_]+)\s*=\s*(\d+)", src):
        out[name] = int(val)
    need = {"T_RCD", "T_RP", "T_RAS", "T_RC", "T_WR", "T_RTP", "T_FAW", "T_RRD",
            "T_WTR", "T_RTW", "T_CCD", "T_RRD_L", "T_CCD_L", "T_REFI", "T_RFC", "T_RFC_2X", "T_RFC_4X"}
    out["T_REFI"] = 1560    # a register in every build, not a core parameter; the RDL reset must match
    missing = need - set(out)
    if missing:
        raise RuntimeError(f"diorite_core.sv T_* parse missed {sorted(missing)}")
    return out


class DioriteDFISlavePHY(Ddr4ActRowCheckMixin, DFISlavePHY):
    """DFISlavePHY that decodes DDR4 commands by JESD79-4, with ACT_n.

    Every ACTIVATE's row is rebuilt from the pins (A16/A15/A14 on
    RAS_n/CAS_n/WE_n) and held against dfi_address by the shared mixin: a
    mismatch raises (memory-controllers BUG-025).

    The stock BFM decodes ras_n / cas_n / we_n only and so misses an ACT
    (ACT_n low; RAS/CAS/WE are A16..A14). ACT_n is not in the stock BFM's
    signal set, so it is sampled from the wrapper's phy_dfi_act_n. ACT_n low
    is ACTIVATE and nothing else (until memory-controllers BUG-024 this
    decoder also took ACT_n-low 0000 / 0001 as MRS / REF, the formatter's
    defect); with ACT_n high, 011 is reserved in DDR4, not the DDR3 ACTIVATE
    of the stock table.
    """

    def _decode_command(self):
        if self._uses_ca_bus():
            return super()._decode_command()
        p = self._active_phase()
        act_n_sig = getattr(self.entity, "phy_dfi_act_n", None)
        act_n = 1 if act_n_sig is None else (int(act_n_sig.value) >> p) & 1
        ras_n = (int(self.bus.ras_n.value) >> p) & 1
        cas_n = (int(self.bus.cas_n.value) >> p) & 1
        we_n = (int(self.bus.we_n.value) >> p) & 1
        if act_n == 0:
            return DRAMCommand.ACT
        if (ras_n, cas_n, we_n) == (0, 1, 1):
            return DRAMCommand.NOP
        return _CMD_DECODE.get((ras_n, cas_n, we_n), DRAMCommand.NOP)


class DioriteCoreTB:
    """`overrides` is the cell's knob set (t_refi, zq_en, zq_interval ...),
    passed explicitly by the test; nothing is patched. A `T_*` key replaces
    that timing on the CSR ports AND in the wire audit."""

    def __init__(self, dut, *, row_width=15, col_width=10, num_banks=16,
                 axi_id_width=8, axi_addr_width=32, dram_beat_width=64,
                 dram_device_width=32, dfi_rate=4, dram_bl=8,
                 overrides: Optional[Dict[str, int]] = None):
        self.dut = dut
        self.log = logging.getLogger("diorite_core_tb")
        self.log.setLevel(logging.INFO)
        self.knobs = dict(overrides or {})
        self.t = {**core_default_timings(),
                  **{k: int(v) for k, v in self.knobs.items() if k.startswith("T_")}}

        self.num_banks, self.row_width, self.col_width = (
            num_banks, row_width, col_width)
        self.bank_bits = (num_banks - 1).bit_length()
        self.axi_id_width, self.axi_addr_width = axi_id_width, axi_addr_width
        self.dfi_rate, self.dram_bl = dfi_rate, dram_bl
        # AXI beat == the DFI word == DRAM_BEAT_WIDTH x DFI_RATE (64 x 4 = 256).
        self.dram_beat_bytes = dram_beat_width // 8
        self.dram_device_bytes = dram_device_width // 8
        self.axi_data_width = dram_beat_width * dfi_rate
        self.bytes_per_beat = self.axi_data_width // 8

        self.mapping = AddressMapping(
            num_ranks=1, num_banks=DDR4_DEVICE_BANKS,   # the DEVICE: 4 BG x 4 BA
            num_rows=1 << row_width, num_cols=1 << col_width,
            mapping="row|bank|col")
        self.memory = MemoryModel(
            num_lines=DDR4_DEVICE_BANKS * (1 << row_width) * (1 << col_width),
            bytes_per_line=self.dram_device_bytes, log=self.log)

        # MODE REGISTERS (JESD79-4): distinctive values, so mode_regs[]
        # matching them is information. MR0: BL8 (A1:A0 00), CL 11 (A6:A4,A2 =
        # 001,0), WR 12 (A11:A9 001). MR1: DLL on (A0), RTT_NOM RZQ/4 (A10:A8
        # 001) -- write leveling (A7) clear: the training plane owns it. MR2:
        # CWL 9 (A5:A3 000) with RTT_WR RZQ/2 (A10:A9 01). MR3 0. MR4..MR6
        # nonzero in bits the decode ignores, so their arrival is visible.
        self.mr = {0: 0x0210, 1: 0x0101, 2: 0x0200, 3: 0x0000,
                   4: 0x0010, 5: 0x0420, 6: 0x0400}   # MR5 A10: data mask on

        self.wait = {   # init waits, mc cycles
            "t_init": 40, "t_cke": 20, "t_mrd": 2, "t_mod": 6,
            "t_dll": T_DLLK_MC, "t_zqinit": T_ZQINIT_MC,
        }
        self.t_zqcs = int(self.knobs.get("t_zqcs", 32))   # 128 CK

        # What the wire is audited against (mc cycles, command to command).
        # tCCD / tRRD are the bank-group stand-in's max(plain, _L).
        self.jedec = {
            "tRP": self.t["T_RP"], "tRCD": self.t["T_RCD"],
            "tRAS": self.t["T_RAS"], "tRFC": self.t["T_RFC"],
            "tRTW": self.t["T_RTW"], "tWTR": self.t["T_WTR"],
            "tZQCS": self.t_zqcs,
            "tZQCL": max(self.wait["t_dll"], self.wait["t_zqinit"]),
        }
        self.dfi_base = DFIBase(
            dfi_version=DFIVersion.V4_0, memory_type=MemoryType.DDR4,
            timings=timings_from_params(
                tCK_ns=CK_NS, tRCD_ns=13.75, tRP_ns=13.75, tRAS_min_ns=35.0,
                tRC_ns=48.75, tWR_ns=15.0, tWTR_ns=7.5, tRTP_ns=7.5,
                tRRD_ns=6.0, tFAW_ns=25.0, tREFI_ns=7800.0, tRFC_ns=260.0,
                CL=CL, CWL=CWL, BL=dram_bl),
            mapping=self.mapping, beats_per_burst=dram_bl)

        self.axi_wr: Optional[AXI4MasterWrite] = None
        self.axi_rd: Optional[AXI4MasterRead] = None
        self.dfi_slave: Optional[DFISlavePHY] = None
        self.pin_events: Dict[str, object] = {}
        self.wire: List[tuple] = []

    # ---- clocks and reset (the three mandatory TB methods) ----------------
    async def setup_clocks_and_reset(self):
        d = self.dut
        cocotb.start_soon(Clock(d.aclk, MC_NS, unit="ns").start())
        cocotb.start_soon(Clock(d.dfi_clk, MC_NS, unit="ns").start())
        await self.assert_reset()
        self._drive_config()
        self._idle_axi()
        for _ in range(8):
            await RisingEdge(d.aclk)
        await self.deassert_reset()
        for _ in range(4):
            await RisingEdge(d.aclk)

    async def assert_reset(self):
        self.dut.aresetn.value = 0
        self.dut.dfi_rstn.value = 0

    async def deassert_reset(self):
        self.dut.aresetn.value = 1
        self.dut.dfi_rstn.value = 1

    # ---- bring-up ---------------------------------------------------------
    async def start(self):
        d = self.dut
        await self.setup_clocks_and_reset()
        kw = dict(data_width=self.axi_data_width, id_width=self.axi_id_width,
                  addr_width=self.axi_addr_width, log=self.log)
        self.axi_wr = AXI4MasterWrite(d, d.aclk, prefix="s_axi", **kw)
        self.axi_rd = AXI4MasterRead(d, d.aclk, prefix="s_axi", **kw)
        self.dfi_slave = DioriteDFISlavePHY(
            d, d.dfi_clk, base=self.dfi_base, memory=self.memory,
            dfi_phase_bytes=self.dram_beat_bytes,
            jedec_timings=self.jedec, log=self.log)
        # The slave's own DramStateModel counts in CK on a whole-cycle tick,
        # not the controller's unit: demoted to soft (as gabbro / andesite),
        # so a case fails on the wire audit and the data, both in mc cycles.
        self.dfi_slave.dram = DramStateModel(
            timings=self.dfi_base.timings, num_banks=DDR4_DEVICE_BANKS,
            policy=ViolationPolicy(hard=frozenset()))
        cocotb.start_soon(self._watch_init_pins())
        cocotb.start_soon(self._wire_trace())
        self.log.info(
            f"diorite core TB: AXI {self.axi_data_width}b, beat "
            f"{self.dram_beat_bytes}B, device {self.dram_device_bytes}B, "
            f"BL{self.dram_bl}, row {self.row_width}/col {self.col_width}/"
            f"{self.num_banks} banks (flat BG,BA), MC {MC_NS} ns, knobs {self.knobs}")
        self.log.info(f"JEDEC audit (mc cycles): {self.jedec}")

    def _idle_axi(self):
        for s in ('s_axi_awvalid', 's_axi_wvalid', 's_axi_bready',
                  's_axi_arvalid', 's_axi_rready'):
            getattr(self.dut, s).value = 0

    def _drive_config(self):
        """Direct config ports (diorite_top_geared drives them from the CSRs)."""
        d, t, k = self.dut, self.t, self.knobs
        d.memtype_i.value = MEMTYPE_DDR4
        d.page_policy_i.value = 0
        d.page_mode_i.value = k.get("page_mode", 0)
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
        d.t_ccd_l_i.value = t["T_CCD_L"]
        d.t_ccd_s_i.value = t["T_CCD"]
        d.t_rrd_l_i.value = t["T_RRD_L"]
        d.t_rrd_s_i.value = t["T_RRD"]
        d.t_refi_i.value = int(k.get("t_refi", t["T_REFI"]))
        d.refi_reload_i.value = 0
        d.t_rfc_i.value = t["T_RFC"]
        d.fgr_factor_i.value = int(k.get("fgr_factor", 0))
        d.t_rfc_2x_i.value = int(k.get("t_rfc_2x", t["T_RFC_2X"]))
        d.t_rfc_4x_i.value = int(k.get("t_rfc_4x", t["T_RFC_4X"]))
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
        d.t_cke_wait_i.value = w["t_cke"]
        d.t_mod_wait_i.value = w["t_mod"]
        d.t_zqinit_wait_i.value = w["t_zqinit"]
        for i in range(7):
            getattr(d, f"mr{i}_i").value = self.mr[i]
        d.init_restart_i.value = 0
        d.rd_phase_i.value = int(k.get("rd_phase", 0))
        d.wr_phase_i.value = int(k.get("wr_phase", 0))
        d.fast_rd_en_i.value = int(k.get("fast_rd_release", 1))
        d.fast_rearm_span_i.value = int(k.get("fast_rearm_span", 1))
        d.t_phy_wrlat_i.value = 0
        d.t_rddata_en_i.value = 0
        d.t_phy_wrdata_i.value = 0              # data with its enable (the BFM's point)
        d.odt_static_i.value = 1                # diorite_csr PHY_TIMING.odt_static reset
        d.gear_i.value = (self.dfi_rate - 1).bit_length()   # log2(DFI_RATE)
        d.zq_en_i.value = int(k.get("zq_en", 0))
        d.zq_interval_i.value = int(k.get("zq_interval", 0))
        d.t_zqcs_i.value = self.t_zqcs
        d.zq_placement_i.value = 0
        d.zq_overdue_max_i.value = 0
        d.t_zq_i.value = 16
        d.zq_mpc_opcode_i.value = 0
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
        """First rise of RESET# and CKE on the DFI pins, in the slave's cycle
        base (so they order against mrs_log), plus their level at the first
        sample."""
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

    async def _wire_trace(self):
        """Every selected command as (cycle, act_n, ras_n, cas_n, we_n, bank,
        bg): the raw pins, so the JESD79-4 re-decode does not depend on the
        BFM's decoder. The command rides phase 0 (diorite_core_tb). `bank` is
        the controller's own dfi_bank (ctl_dfi_bank), not the device view the
        DRAM model binds ({dfi_bg, dfi_bank[1:0]}), so the dfi_bg check below
        is not judged against itself."""
        d, slave = self.dut, self.dfi_slave
        while True:
            await FallingEdge(d.dfi_clk)
            if int(d.phy_dfi_cs_n.value) & 1:
                continue
            self.wire.append((slave.dram.cycle,
                              int(d.phy_dfi_act_n.value) & 1,
                              int(d.phy_dfi_ras_n.value) & 1,
                              int(d.phy_dfi_cas_n.value) & 1,
                              int(d.phy_dfi_we_n.value) & 1,
                              int(d.ctl_dfi_bank.value),   # the controller's flat bank
                              int(d.phy_dfi_bg.value) & 0x3,
                              int(d.phy_dfi_address.value)
                              & ((1 << (len(d.phy_dfi_address) // self.dfi_rate)) - 1)))

    def jedec_encoding(self) -> Dict[str, object]:
        """Re-decode the raw pins by the JESD79-4 command truth table, the
        way a DDR4 device does, without the BFM. Returns the command count,
        the per-command counts, the MRS flat banks in wire order, and
        `illegal`: every (cycle, pins) carrying the reserved code, and for
        ACTIVATE the count, the (cycle, pin row, address row) mismatches and
        the set of A14 values seen. The caller
        holds the counts against what the controller meant to send."""
        out = {"commands": 0, "illegal": [], "bg_mismatch": 0, "by_cmd": {},
               "mrs_banks": [], "act_rows": 0, "act_row_mismatch": [],
               "act_row_a14": set()}
        for cyc, a, r, c, w, bank, bg, addr in self.wire:
            std = jedec_decode(a, r, c, w)
            if std == "ACT":
                # The row a device opens: A16/A15/A14 from RAS_n/CAS_n/WE_n,
                # A17 and A13..A0 from the address bus. dfi_address carries
                # the controller's own copy; the two must agree (BUG-025).
                row = ddr4_act_row(addr, r, c, w)
                out["act_rows"] += 1
                out["act_row_a14"].add((row >> 14) & 1)
                if row != addr:
                    out["act_row_mismatch"].append((cyc, row, addr))
            if std == "NOP":
                continue
            if std == "RFU":
                out["illegal"].append((cyc, (a, r, c, w)))
                continue
            out["commands"] += 1
            out["by_cmd"][std] = out["by_cmd"].get(std, 0) + 1
            if std == "MRS":
                out["mrs_banks"].append(bank)
            # dfi_bg must be the flat bank's upper bits (diorite_core header)
            if bg != (bank >> 2) & 0x3:
                out["bg_mismatch"] += 1
        return out

    async def complete_init(self, max_cycles=4000) -> bool:
        """Tell the PHY it is ready (diorite's sequencer does not wait for it,
        MC-066), then wait for init_done_o."""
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
        """(bank, row, col) the RTL should decode a byte address to: ROW_MAJOR
        [row | flat bank {BG, BA} | col], device-word addressed."""
        word = byte_addr // self.dram_device_bytes
        col = word & ((1 << self.col_width) - 1)
        bank = (word >> self.col_width) % self.num_banks
        row = word >> (self.col_width + self.bank_bits)
        return bank, row & ((1 << self.row_width) - 1), col

    def peek_memory(self, byte_addr: int, length: int) -> bytes:
        """The backing DRAM model at the coordinates `byte_addr` should decode
        to (a self-consistent address-map error returns the right bytes from
        the wrong row, so the data compare alone cannot see it)."""
        out = bytearray()
        step = self.dram_device_bytes
        for off in range(0, length, step):
            bank, row, col = self.decode(byte_addr + off)
            flat = self.mapping.tuple_to_flat(0, bank, row, col)
            out += bytes(self.memory.read(flat * step, step))
        return bytes(out[:length])

    def peek_device(self, bg: int, ba: int, row: int, col: int,
                    length: int) -> bytes:
        """The DRAM model at DEVICE coordinates: bank group and bank address
        as on the pins, not a host address run through `decode`."""
        out = bytearray()
        step = self.dram_device_bytes
        for k in range(0, length, step):
            flat = self.mapping.tuple_to_flat(0, (bg << 2) | ba, row,
                                              col + k // step)
            out += bytes(self.memory.read(flat * step, step))
        return bytes(out[:length])

    # ---- traffic ----------------------------------------------------------
    def make_addresses(self, rng: random.Random, n: int, rows_per_bank: int = 4):
        """n distinct beat-aligned byte addresses over every bank, a few rows
        per bank so row hits and row conflicts both occur."""
        rows = {b: [rng.randrange(1 << self.row_width)
                    for _ in range(rows_per_bank)] for b in range(self.num_banks)}
        beat_words = self.bytes_per_beat // self.dram_device_bytes
        seen, out = set(), []
        while len(out) < n:
            # the first num_banks addresses visit every bank (a narrow host
            # gets n / ratio words, too few for a random pick to be sure of
            # reaching all 16); after that half round-robin, half random
            bank = len(out) % self.num_banks \
                if len(out) < self.num_banks or rng.random() < 0.5 \
                else rng.randrange(self.num_banks)
            row = rng.choice(rows[bank])
            col = rng.randrange(0, 1 << self.col_width, beat_words)
            addr = ((((row << self.bank_bits) | bank) << self.col_width) | col) \
                * self.dram_device_bytes
            if addr not in seen:
                seen.add(addr)
                out.append(addr)
        return out

    async def _write(self, aid, addr, data):
        await self.axi_wr.single_write(addr, data, id=aid)

    async def _read(self, aid, addr):
        return await self.axi_rd.single_read(addr, id=aid)

    async def _batch(self, coros, timeout_us=400):
        tasks = [cocotb.start_soon(c) for c in coros]
        return [await with_timeout(t, timeout_us, "us") for t in tasks]

    async def run_traffic(self, n: int, seed: int, width: int = 8):
        """Write n beats, mixed read/overwrite, then read everything back.

        Returns (fails, stats). (1) write all, `width` outstanding on distinct
        ids; (2) batches that read some earlier addresses WHILE overwriting
        others (so the bus turns around and the tWTR / tRTW audit fires);
        (3) read every address back against the model; (4) peek the DRAM
        model at the decoded coordinates."""
        rng = random.Random(seed)
        nbytes = self.bytes_per_beat
        addrs = self.make_addresses(rng, n)

        def rnd():
            return int.from_bytes(rng.randbytes(nbytes), "little")

        model, fails = {}, []
        stats = {"writes": 0, "reads": 0, "mismatch": 0}
        for i in range(0, n, width):
            grp = addrs[i:i + width]
            vals = [rnd() for _ in grp]
            await self._batch([self._write(j, a, v)
                               for j, (a, v) in enumerate(zip(grp, vals))])
            model.update(zip(grp, vals))
            stats["writes"] += len(grp)
        for _ in range(max(1, n // width)):
            pick = rng.sample(addrs, width)
            rds, wrs = pick[:width // 2], pick[width // 2:]
            new = [rnd() for _ in wrs]
            coros = [self._read(j, a) for j, a in enumerate(rds)]
            coros += [self._write(width // 2 + j, a, v)
                      for j, (a, v) in enumerate(zip(wrs, new))]
            res = await self._batch(coros)
            for a, got in zip(rds, res[:len(rds)]):
                stats["reads"] += 1
                if got != model[a]:
                    stats["mismatch"] += 1
                    fails.append(f"mixed-phase read 0x{a:08X}: want "
                                 f"0x{model[a]:064X} got 0x{got:064X}")
            model.update(zip(wrs, new))
            stats["writes"] += len(wrs)
        for i in range(0, n, width):
            grp = addrs[i:i + width]
            res = await self._batch([self._read(j, a) for j, a in enumerate(grp)])
            for a, got in zip(grp, res):
                stats["reads"] += 1
                if got != model[a]:
                    stats["mismatch"] += 1
                    fails.append(f"readback 0x{a:08X}: want 0x{model[a]:064X} "
                                 f"got 0x{got:064X}")
        bad_where = 0
        for a, v in model.items():
            if self.peek_memory(a, nbytes) != v.to_bytes(nbytes, "little"):
                bad_where += 1
                bank, row, col = self.decode(a)
                fails.append(f"0x{a:08X} should be in bank {bank} row 0x{row:X} "
                             f"col 0x{col:X} of the DRAM model and is not")
        stats["bad_placement"] = bad_where
        stats["addresses"] = len(model)
        stats["banks"] = len({self.decode(a)[0] for a in model})
        return fails, stats

    # ---- results ----------------------------------------------------------
    def counts(self) -> Dict[str, int]:
        c = self.dfi_slave.cmd_counts

        def g(n):
            return int(c.get(getattr(DRAMCommand, n), 0))

        return {n: g(n) for n in ("ACT", "RD", "RDA", "WR", "WRA", "PRE", "PREA",
                                  "REF", "MRS", "ZQCS", "ZQCL")}

    def soft_counts(self) -> Dict[str, int]:
        """The slave's DramStateModel rule hits (demoted to soft, see start)."""
        return dict(self.dfi_slave.dram.policy.soft_violation_counts)

    def violations(self, rule: Optional[str] = None) -> List[dict]:
        v = self.dfi_slave.jedec_violations
        return [x for x in v if rule is None or x["rule"] == rule]

    def sig(self, name) -> int:
        return int(getattr(self.dut, name).value)

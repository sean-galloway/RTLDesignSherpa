# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""pumice char perf suite at component-sim speed (Micro Architect, 2026-12-10).

The SAME cells as the ddr2_char harness proxy (test_ddr2_char_perf.py,
PERF_PROFILE=<profile>), without the UART. Every profile, config and scenario
comes from the board host program, unmodified: pumice_char.run_profile drives
the harness's own traffic generators, programs the controller CSRs and reads
the harness_csr first/last stamps, exactly as on the board. What changes is
the host link only -- the UART bridge in ddr2_char_harness is replaced (by
source swap, in this file) with a TB port that the RDS-DV AXIL4 master BFM
drives, one AXIL transaction per host access (dv/tbclasses/pumice_char_perf_host.py).

Why the harness RTL and not Python sequences on pumice_top's AXI port: the
cells are defined by what the char_gen_unit injectors put on the bus (issue
cadence, outstanding limits, id modes, the hash data and its per-reader
integrity check) and by where the harness's timers stamp first/last beat.
A Python re-implementation would have to reproduce all of that to the cycle
to land within 1-2 % per cell; the injectors and timers ARE that definition,
so reusing them gets fidelity by construction. The proxy's cost was the UART
(about 900 cycles and a per-cycle Python byte monitor per register access,
thousands of accesses per cell) and cocotb-test's blanket --public-flat-rw
(the model ran ~8x slower; this build scopes VPI to dv/tb/char_perf_public.vlt),
not the traffic.

Determinism (Micro Architect, 2026-12-10: the same RTL gives the same numbers
on every run, from any tree path and any job split). Three things moved cells
between reruns, and each is pinned:
  1. the AXIL BFM's random valid / ready delays (seeded from the wall clock):
     zero delay on every channel (pumice_char_perf_host.py);
  2. Python / cocotb seeds: COCOTB_RANDOM_SEED and PYTHONHASHSEED fixed;
  3. the refresh phase at each launch: every write of the chargen GO
     register waits for the controller's next REF on the DFI pins and is
     issued PERF_REF_ALIGN cycles after it (default 16; `off` disables). The
     controller is idle there (the previous phase has drained), so the
     refresh grid relative to the launch is the same on every run and does
     not drift with how many cycles the previous phase took -- which is what
     an A/B of two RTL trees needs. Refresh itself is untouched (tREFI 585,
     as the board); pumice has no refi_reload input, so the harness's own
     REF_ALIGN (MC-025, granite only) is not available and the TB aligns the
     launch to the controller instead.
Against the UART proxy, whose launches land at an arbitrary refresh phase,
cells whose window is a few hundred cycles (half_burst / half_burst8 /
half_threads thr1..4, ~280 cycles against tREFI 585) differ by one refresh
(+-20 cycles, ~+-7 %); the proxy itself flips the same way between configs
that are identical (defaults vs open_page). Longer cells agree to ~0.1 %.

Same controller config as the proxy: the board geometry (DFI rate 2, 32-bit
DRAM beat, x16, BL4), 75 MHz period and JEDEC CSRs derived at 75 MHz, tREFI
585, dual issue, the profile's own ControllerConfig per config (page policy,
ADDR_MAP.bank_lsb, ...), NUM_GEN 4 injectors per direction as the board.

Knobs (the Makefile `perf` target and dv/scripts/pumice_char_perf.py set them):
  PERF_PROFILE      one RUN_PROFILES name (required)
  CHAR_CONFIGS / CHAR_FAMILIES / CHAR_THREADS / CHAR_CELLS   narrow the profile
                    (host's own; CHAR_CELLS is a regex on <config>/<scenario>)
  PERF_TXN_SCALE    32 (the proxy's scale)
  PERF_HOST_CLKS_PER_BIT  host spacing per access, in UART clocks per bit:
                    0.25 (default, ~55 cycles per access) is the fastest wall
                    clock; 4 reproduces the proxy's UART spacing (~900 cycles,
                    several times slower, no closer to the proxy: see below)
  PERF_DUMP         JSON results path
  PERF_SIM_BUILD    build dir; PERF_BUILD_ONLY=1 compiles only, PERF_PREBUILT=1
                    runs an existing build without re-invoking Verilator
  PERF_RTL_ROOT     tree whose RTL is compiled (A/B); default REPO_ROOT
  PERF_REF_ALIGN    cycles after the controller's REF at which each GO lands
                    (default 16; `off` = no alignment)
  PERF_ID_TRACE     1: record the AW / AR ids each cell put on the bus (slow)
  PERF_DRAM_BL      4 (the SKU) or 8 (memory-controllers MC-044: the BL8 gate geometry)
  PERF_AGG_DEPTH    MC-044 aggregation CAM entries per direction (0 = not built)
  PERF_RD_ISS_PIPE  MC-048 registered read head-record lookup (0 = the c31 controller)
  PERF_AGG          "enable=1,age=16,bypass_thresh=0": the AGG CSR (unset = resets)
  PERF_CONTROLLER   pumice (default), granite or aplite: which char harness is the DUT
                    (_CONTROLLERS: filelist, TB top, VPI scope, elaboration,
                    the host's CSR regmap). memory-controllers MC-045 runs
                    granite through the same suite as pumice.
  PERF_PARAMS       "NAME=value,...": extra TB-top parameters (a directed A/B;
                    give it its own --tag)
  PERF_AGE_STAT     1 (default): per cell, the controller's pool-age counters
                    (mc_age_perf_counters, the PERF_AGE_* CSRs; memory-
                    controllers MC-058) read through the host port, on a build
                    that carries them (granite with GRANITE_PERF_CNT, which
                    this suite sets when the TB top has the parameter); 0 = no
                    extra host accesses between cells
  PERF_CELL_RESET   1 (default): soft reset + the same setup before EVERY
                    cell, so a cell does not depend on the cells before it
                    (nor on the job split); 0 = the proxy's carried history
Skipped at TEST_LEVEL=GATE.
"""

import json
import os
import sys
import time
from typing import Dict

import pytest
import cocotb
from cocotb._bridge import bridge
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, ReadOnly, RisingEdge, Timer
from cocotb_test.simulator import Verilator

from TBClasses.shared.utilities import get_paths
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_REPO = os.environ["REPO_ROOT"]
_HARNESS_TESTS = os.path.join(_REPO, "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/"
                                     "ddr2_char_framework/dv/tests")
_PUMICE_DV = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
for _p in (_HARNESS_TESTS, os.path.join(_PUMICE_DV, "tbclasses")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

# The proxy's own helpers and constants (one copy): the 75 MHz period, the
# DFISlavePHY + MC-cycle calibrated JEDEC checker, the harness host modules.
import test_ddr2_char_perf as hp                       # noqa: E402
from pumice_char_perf_host import DirectAxilHost       # noqa: E402

dc, pc = hp.dc, hp.pc

_FPGA_CLK_HZ = 75_000_000
_FL_DIR = "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/dv/filelists/"
# Per controller: the harness TB filelist and top, the VPI scope file, the
# host regmap name, and the elaboration beyond the shared board geometry --
# each the controller's BOARD build (granite: granite_char_top passes
# RD_RET_DEPTH 64 and HAS_LPDDR2 0; the combiner is off on the SKU).
_CONTROLLERS = {
    "pumice": {
        "filelist": _FL_DIR + "ddr2_char_uart_tb_top.f",
        "top": "ddr2_char_uart_tb_top",
        "vlt": os.path.join(_PUMICE_DV, "tb", "char_perf_public.vlt"),
        "params": {"SCHED_CORE": "1"},
    },
    "granite": {
        "filelist": _FL_DIR + "granite_char_uart_tb_top.f",
        "top": "granite_char_uart_tb_top",
        "vlt": os.path.join(_PUMICE_DV, "tb", "char_perf_public_granite.vlt"),
        "params": {"RD_RET_DEPTH": "64", "HAS_LPDDR2": "0", "STORE_MERGE_EN": "0"},
    },
    # aplite (memory-controllers MC-051): granite's harness and register map with
    # aplite_top_geared as the controller
    "aplite": {
        "filelist": _FL_DIR + "aplite_char_uart_tb_top.f",
        "top": "granite_char_uart_tb_top",
        "vlt": os.path.join(_PUMICE_DV, "tb", "char_perf_public_granite.vlt"),
        "params": {"HAS_LPDDR2": "0", "STORE_MERGE_EN": "0", "FIXED_TIMINGS": "1"},
        "defines": ["+define+APLITE"],
        "host": "granite",
    },
}
_CTRL = os.environ.get("PERF_CONTROLLER", "pumice")
assert _CTRL in _CONTROLLERS, f"PERF_CONTROLLER must be one of {sorted(_CONTROLLERS)}"
_FILELIST = _CONTROLLERS[_CTRL]["filelist"]
_TOP = _CONTROLLERS[_CTRL]["top"]
# The TB host port's own filelist (registered: pumice's dv/filelists dir in
# bin/filelists.toml); always resolved from THIS tree, never the A/B tree.
_HOST_PORT_F = ("projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/"
                "dv/filelists/char_host_axil_port.f")
_PUBLIC_VLT = _CONTROLLERS[_CTRL]["vlt"]
_UART_BRIDGE_SV = "/uart_to_axil4/uart_axil_bridge.sv"


def _progress_line(msg: str) -> None:
    path = os.environ.get("PERF_PROGRESS", "")
    if path:
        with open(path, "a") as fh:
            fh.write(f"{time.strftime('%H:%M:%S')} {msg}\n")


# =============================================================================
# cocotb side
# =============================================================================
_REF_TIMEOUT_CYCLES = 1 << 17      # far beyond any tREFI the profiles program


def _is_ref(cs_n: int, ras_n: int, cas_n: int, we_n: int, rate: int) -> bool:
    """A DDR2 REFRESH on any DFI phase: CS# RAS# CAS# low, WE# high."""
    for p in range(rate):
        if not (cs_n >> p & 1) and not (ras_n >> p & 1) and not (cas_n >> p & 1) \
                and (we_n >> p & 1):
            return True
    return False


def _make_ref_align(dut, offset: int):
    """Pre-write hook for GO: wait for the controller's next REFRESH on the
    DFI command pins, then `offset` more cycles. Sampled only inside the hook
    (at most one tREFI per launch), so it costs nothing while traffic runs."""
    rate = hp.DFI_RATE

    async def _align():
        for _ in range(_REF_TIMEOUT_CYCLES):
            await RisingEdge(dut.aclk)
            await ReadOnly()
            if _is_ref(int(dut.phy_dfi_cs_n.value), int(dut.phy_dfi_ras_n.value),
                       int(dut.phy_dfi_cas_n.value), int(dut.phy_dfi_we_n.value), rate):
                await ClockCycles(dut.aclk, max(1, offset))   # >= 1: leave ReadOnly
                return
        raise AssertionError(f"refresh alignment: no REFRESH in {_REF_TIMEOUT_CYCLES} cycles "
                             "(refresh off in this config? set PERF_REF_ALIGN=off)")
    return _align


class _CmdTrace:
    """PERF_CMD_TRACE=1: per cell, the DRAM commands on the DFI pins, by phase
    (phase 1 is the row lane's row_phase), and the column direction turns.
    Per-cycle sampling, so opt-in (memory-controllers MC-058: why an RTL A/B
    moved where the model did not)."""

    _CMDS = {(0, 1, 1): "act", (0, 1, 0): "pre", (1, 0, 1): "rd", (1, 0, 0): "wr"}

    def __init__(self, dut):
        self.dut = dut
        self.cnt: Dict[str, int] = {}
        self.last_col = ""
        self.cyc = 0
        self.last_col_cyc = -1
        self.last_bank = -1
        cocotb.start_soon(self._run(dut.aclk))

    def take(self) -> dict:
        out, self.cnt = dict(sorted(self.cnt.items())), {}
        return out

    async def _run(self, clk):
        d, rate = self.dut, hp.DFI_RATE
        while True:
            await RisingEdge(clk)
            await ReadOnly()
            self.cyc += 1
            # AR wait outside the controller: the latency histogram starts at
            # the AR handshake, so a cycle spent here is not in rd_lat.
            m = d.u_dut.u_dut
            if int(m.rd_arvalid.value):
                k = "ar_hs" if int(m.rd_arready.value) else "ar_stall"
                self.cnt[k] = self.cnt.get(k, 0) + 1
            cs, ras = int(d.phy_dfi_cs_n.value), int(d.phy_dfi_ras_n.value)
            cas, we = int(d.phy_dfi_cas_n.value), int(d.phy_dfi_we_n.value)
            bk = int(d.phy_dfi_bank.value)
            bkw = len(d.phy_dfi_bank) // rate
            for p in range(rate):
                if cs >> p & 1:
                    continue
                c = self._CMDS.get((ras >> p & 1, cas >> p & 1, we >> p & 1))
                if c is None:
                    continue
                k = f"{c}_p{p}"
                self.cnt[k] = self.cnt.get(k, 0) + 1
                if c in ("rd", "wr"):
                    if self.last_col and c != self.last_col:
                        self.cnt["turns"] = self.cnt.get("turns", 0) + 1
                    elif self.last_col_cyc >= 0:
                        # same-direction column-to-column gap, cycles (8 = 8 or more)
                        g = min(8, self.cyc - self.last_col_cyc)
                        b = bk >> (p * bkw) & ((1 << bkw) - 1)
                        k = f"{c}_gap{g}{'s' if b == self.last_bank else 'x'}"
                        self.cnt[k] = self.cnt.get(k, 0) + 1
                    self.last_col = c
                    self.last_col_cyc = self.cyc
                    self.last_bank = bk >> (p * bkw) & ((1 << bkw) - 1)


class _AgeStat:
    """Per cell, the store's pool-age counters (mc_age_perf_counters; memory-
    controllers MC-058) through the controller's own PERF_AGE_* registers:
    PERF_CTRL.snap when the cell starts (after its reset and setup) and again
    when the next cell is announced, so the shadows hold exactly that cell.
    Host accesses only, between cells: nothing is sampled per cycle. Inert on
    a controller or build without the registers (pumice; GRANITE_PERF_CNT 0)."""

    _REGS = {"ret": "PERF_AGE_RET", "ret_ooo": "PERF_AGE_RET_OOO",
             "ret_none0": "PERF_AGE_RET_NONE0",
             "ret_h2_0": "PERF_AGE_RET_H2_0", "cyc_h2_0": "PERF_AGE_CYC_H2_0",
             "ret_tie": "PERF_AGE_RET_TIE", "cyc_any0": "PERF_AGE_CYC_ANY0",
             "cyc_multi0": "PERF_AGE_CYC_MULTI0", "heads0_max": "PERF_AGE_HEADS0_MAX"}

    def __init__(self, drv):
        self.regs = drv.pumice.regs
        self.on = ("PERF_AGE_RET" in self.regs.registers
                   and bool(self.regs.field("PERF_INFO", "built")))

    def start(self) -> None:
        if self.on:
            if "PERF_QDEPTH_CFG" in self.regs.registers:
                self.regs.write("PERF_QDEPTH_CFG",
                                wr_thresh=int(os.environ.get("PERF_QD_WR", "8"), 0),
                                rd_thresh=int(os.environ.get("PERF_QD_RD", "8"), 0))
            self.regs.write("PERF_CTRL", snap=1)

    def take(self) -> dict:
        if not self.on:
            return {}
        self.regs.write("PERF_CTRL", snap=1)
        out = {k: int(self.regs.field(reg, "VAL")) for k, reg in self._REGS.items()}
        # bank-queue depth (PERF_QDEPTH_*, 2026-12-26), when the build has it:
        # the deepest queue per direction and the pushes at or over the depth
        # under test (PERF_QDEPTH_CFG, reset 8 / 8; PERF_QD_WR / PERF_QD_RD set it)
        if "PERF_QDEPTH_WR_MAX" in self.regs.registers:
            out["wq_depth_max"] = int(self.regs.field("PERF_QDEPTH_WR_MAX", "VAL"))
            out["rq_depth_max"] = int(self.regs.field("PERF_QDEPTH_RD_MAX", "VAL"))
            out["wq_over"] = int(self.regs.field("PERF_QDEPTH_WR_OVER", "VAL"))
            out["rq_over"] = int(self.regs.field("PERF_QDEPTH_RD_OVER", "VAL"))
            out["wq_thresh"] = int(self.regs.field("PERF_QDEPTH_CFG", "wr_thresh"))
            out["rq_thresh"] = int(self.regs.field("PERF_QDEPTH_CFG", "rd_thresh"))
        return out


class _IdTrace:
    """PERF_ID_TRACE=1: the AXI ids each cell put on the controller's AW / AR
    (ddr2_char_macro wr_aw* / rd_ar*, read-only VPI). Per-cycle sampling, so
    opt-in: it shows an id axis reached the bus, it is not a measurement."""

    def __init__(self, dut):
        self.m = dut.u_dut.u_dut
        self.aw, self.ar = {}, {}
        self.n_aw = self.n_ar = 0
        cocotb.start_soon(self._run(dut.aclk))

    def take(self) -> dict:
        out = {"aw_ids": {f"{k:#04x}": v for k, v in sorted(self.aw.items())},
               "ar_ids": {f"{k:#04x}": v for k, v in sorted(self.ar.items())}}
        self.aw, self.ar = {}, {}
        return out

    async def _run(self, clk):
        m = self.m
        while True:
            await RisingEdge(clk)
            await ReadOnly()
            if int(m.wr_awvalid.value) and int(m.wr_awready.value):
                i = int(m.wr_awid.value)
                self.aw[i] = self.aw.get(i, 0) + 1
            if int(m.rd_arvalid.value) and int(m.rd_arready.value):
                i = int(m.rd_arid.value)
                self.ar[i] = self.ar.get(i, 0) + 1


async def _bringup(dut):
    """Clock, idle inputs, reset (as UartSimHarness.start does), DFI slave,
    then the direct AXIL host on the TB port that replaced the UART bridge."""
    cocotb.start_soon(Clock(dut.aclk, hp.CLK_PERIOD_NS, unit="ns").start())
    dut.i_uart_rx.value = 1
    for name in ("phy_dfi_init_complete", "phy_dfi_ctrlupd_ack",
                 "phy_dfi_phyupd_req", "phy_dfi_phyupd_type"):
        getattr(dut, name).value = 0
    dut.aresetn.value = 0
    await Timer(100, unit="ns")
    dut.aresetn.value = 1
    await ClockCycles(dut.aclk, 10)

    dfi_slave, memory = hp._make_dfi_slave(dut)
    hp._calibrated_checker(dut, dfi_slave)

    async def _assert_init_complete():
        await ClockCycles(dut.aclk, 20)
        dut.phy_dfi_init_complete.value = 1
    cocotb.start_soon(_assert_init_complete())

    host = DirectAxilHost(dut.u_dut.u_uart, dut.aclk,
                          host_clks_per_bit=float(os.environ.get("PERF_HOST_CLKS_PER_BIT", "0.25")),
                          log=dut._log)
    drv = dc.DDR2CharDriver(bridge=host, controller=_CONTROLLERS[_CTRL].get("host", _CTRL))
    ra = os.environ.get("PERF_REF_ALIGN", "16").strip().lower()
    if ra not in ("off", "none", ""):
        host.pre_write[drv.chargen.addr("GO")] = _make_ref_align(dut, int(ra, 0))
    return drv, host, dfi_slave


def _configure(drv, dfi):
    """The proxy's controller setup ahead of run_profile, at its defaults
    (test_ddr2_char_perf.cocotb_test_pumice_perf, prog()): soft reset, DFI
    cmd delay 0, DDR2 + read-path pair, dual issue + DFI phases, the
    part-derived JEDEC timings at 75 MHz, tREFI 585."""
    drv.soft_reset()
    drv.set_dfi_cmd_delay(0)
    drv.set_controller_cfg(memtype=dc.MEMTYPE_DDR2, t_phy_wrlat=0, t_rddata_en=4,
                           rd_in_order=True)
    drv.set_sched_policy(dual_issue=True)
    drv.set_dfi_phase(rd_phase=0, wr_phase=0, gear_ratio=hp.GEAR_RATIO,
                      bl=hp.DRAM_BL, row_phase=1)
    timings = drv.set_jedec_timings(float(_FPGA_CLK_HZ), t_rddata_en=4,
                                    rddata_delay=0, t_phy_wrlat=0, cmd_delay=0)
    dfi.dram.wr_to_pre_cycles = int(timings["tWR"])
    drv.set_refresh_interval(int(os.environ.get("TEST_TREFI", "585"), 0))
    # PERF_AGG="enable=1,age=16,bypass_thresh=0": the MC-044 AGG CSR (a build
    # with AGG_DEPTH > 0); unset keeps the resets, the ruled defaults
    agg = dict(kv.split("=", 1) for kv in filter(None, os.environ.get("PERF_AGG", "").split(",")))
    if agg:
        drv.pumice.set_agg(**{k.strip(): int(v, 0) for k, v in agg.items()})
    return timings


def _record(rec) -> dict:
    return {
        "family": rec.scenario.family, "burst_len": rec.scenario.burst_len,
        "txn": rec.scenario.txn_count, "bytes_moved": int(rec.bytes_moved),
        "ok": bool(rec.ok), "mismatched": int(rec.mismatched),
        "wr_cycles": int(rec.wr_cycles), "rd_cycles": int(rec.rd_cycles),
        "wr_bw_mb_s": round(rec.wr_bw_mb_s, 1), "rd_bw_mb_s": round(rec.rd_bw_mb_s, 1),
        "rd_lat_max": (rec.rd_lat.max if rec.rd_lat is not None else 0),
        **_lat("rd", rec.rd_lat, rec.rd_hist), **_lat("wr", rec.wr_lat, rec.wr_hist),
        "wr_bp": int(rec.wr_meter.bp), "wr_meter_total": int(rec.wr_meter.total),
        "notes": list(rec.notes),
    }


def _lat(side: str, lat, hist) -> dict:
    """Exact mean / min / max of one side's latency, and the log2-bin p99:
    the upper edge (2^(b+1) - 1) of the bin holding the 99th percentile,
    an upper bound. Zeros where the record has no histogram for the side."""
    out = {f"{side}_lat_mean": 0.0, f"{side}_lat_min": 0, f"{side}_lat_p99": 0}
    if lat is not None and lat.total:
        out.update({f"{side}_lat_mean": round(lat.sum / lat.total, 1),
                    f"{side}_lat_min": int(lat.min), f"{side}_lat_max_x": int(lat.max)})
    hist = list(hist or ())
    n = sum(hist)
    if n:
        acc, need = 0, 0.99 * n
        for b, c in enumerate(hist):
            acc += c
            if acc >= need:
                out[f"{side}_lat_p99"] = (1 << (b + 1)) - 1
                break
    return out


@cocotb.test(timeout_time=60000, timeout_unit="ms")
async def cocotb_test_pumice_char_perf(dut):
    if _CTRL == "aplite":
        # a lost APLITE define would measure granite under aplite's name
        assert int(dut.u_dut.u_dut.u_ctrl.u_granite.STORE_QUEUES.value) == 2, "not an aplite build"
    drv, host, dfi = await _bringup(dut)
    prof = os.environ["PERF_PROFILE"]
    clk_mhz = hp.CLK_ACTUAL_HZ / 1e6
    job = os.environ.get("PERF_JOB", prof)
    t0 = time.monotonic()

    cell_reset = os.environ.get("PERF_CELL_RESET", "1") == "1"
    id_trace = _IdTrace(dut) if os.environ.get("PERF_ID_TRACE", "0") == "1" else None
    cmd_trace = _CmdTrace(dut) if os.environ.get("PERF_CMD_TRACE", "0") == "1" else None
    id_seen = {}
    cmd_seen = {}
    cur = {"name": None}
    # the pool-age counters: built in prog() (its first access is a CSR read,
    # which blocks on the host port and so belongs to the bridge thread)
    age = {"stat": None, "name": None}
    age_seen = {}

    def _age_take():
        if age["stat"] is not None and age["name"] is not None:
            age_seen[age["name"]] = age["stat"].take()

    def _progress(name, i, n):
        if cmd_trace is not None:
            if cur["name"] is not None:
                cmd_seen[cur["name"]] = cmd_trace.take()
            else:
                cmd_trace.take()
        if id_trace is not None:
            if cur["name"] is not None:
                id_seen[cur["name"]] = id_trace.take()
            else:
                id_trace.take()
            cur["name"] = name
        if cmd_trace is not None and id_trace is None:
            cur["name"] = name
        _age_take()          # the cell that just ended, before its state is reset
        msg = f"[{job}] cell {i}/{n} {name} (+{time.monotonic() - t0:.0f}s)"
        dut._log.info("%s", msg)
        _progress_line(msg)
        # Every cell starts from the same controller state, whatever ran
        # before it in this job: soft reset (datapath re-init, CSRs to reset)
        # and the same setup as the job start. Without it a cell depends on
        # the cells before it (every bank_interleave/col_major_bl4 read
        # 15 % slower as a job's first cell than after the row_major cells),
        # so the job split would change the numbers.
        if cell_reset:
            _configure(drv, dfi)
        if age["stat"] is not None:
            age["stat"].start()
            age["name"] = name

    def prog():
        timings = _configure(drv, dfi)
        if os.environ.get("PERF_AGE_STAT", "1") == "1":
            age["stat"] = _AgeStat(drv)
        recs = pc.run_profile(drv, prof,
                              txn_scale=int(os.environ.get("PERF_TXN_SCALE", "32"), 0),
                              clk_mhz=clk_mhz, do_leveling=False, timeout_s=600.0,
                              progress=_progress)
        _age_take()
        return timings, recs

    timings, recs = await bridge(prog)()
    _svc = getattr(dfi.dram.policy, "soft_violation_counts", {})
    viol = {k: v for k, v in dict(_svc() if callable(_svc) else _svc).items() if v}
    cells = {f"{r.config}/{r.scenario.name}": _record(r) for r in recs}
    if cmd_trace is not None and cur["name"] is not None:
        cmd_seen[cur["name"]] = cmd_trace.take()
        for name, c in cmd_seen.items():
            if name in cells:
                cells[name]["cmds"] = c
    for name, a in age_seen.items():
        if a and name in cells:
            cells[name]["age"] = a
    if id_trace is not None and cur["name"] is not None:
        id_seen[cur["name"]] = id_trace.take()
        for name, ids in id_seen.items():
            if name in cells:
                cells[name]["ids"] = ids
    out = {"profile": prof, "job": job, "clk_mhz": round(clk_mhz, 4),
           "ref_align": os.environ.get("PERF_REF_ALIGN", "16"),
           "host_clks_per_bit": float(os.environ.get("PERF_HOST_CLKS_PER_BIT", "0.25")),
           "host_accesses": {"wr": host.n_writes, "rd": host.n_reads},
           "timings": timings, "model_violations": viol, "cells": cells}
    dump = os.environ.get("PERF_DUMP", "")
    if dump:
        with open(dump, "w") as fh:
            json.dump(out, fh, indent=2)
    _progress_line(f"[{job}] done {len(cells)} cells in {time.monotonic() - t0:.0f}s")
    for name, c in cells.items():
        dut._log.info("%-40s wr %7.1f rd %7.1f mism %d %s", name, c["wr_bw_mb_s"],
                      c["rd_bw_mb_s"], c["mismatched"], "" if c["ok"] else "NOT OK")

    # Throughput without checked data is not a result.
    assert cells or os.environ.get("CHAR_CELLS"), f"{prof}: the profile produced no cells"
    assert not viol, f"DRAM model violations at the programmed timings: {viol}"
    bad = {n: (c["mismatched"], c["notes"]) for n, c in cells.items()
           if c["mismatched"] or not c["ok"]}
    assert not bad, f"cells with mismatches / incomplete engines: {bad}"


# =============================================================================
# pytest side
# =============================================================================
_WAVES = os.environ.get("PERF_WAVES", "0") == "1"


class _ScopedVerilator(Verilator):
    """cocotb-test's Verilator flow minus its blanket --public-flat-rw: VPI
    visibility comes from dv/tb/char_perf_public.vlt (the TB top and the host
    port only), so the harness and controller compile fully optimized."""

    def build_command(self):
        cmds = super().build_command()
        cmds[0] = [a for a in cmds[0] if a != "--public-flat-rw"]
        return cmds


class _PrebuiltVerilator(Verilator):
    """Runs an existing build without re-invoking Verilator / make, so many
    jobs can share one compiled model concurrently."""

    def build_command(self):
        return [[os.path.join(self.sim_dir, self.toplevel_module)] + self.plus_args]


def _sources(rtl_root: str):
    """The harness TB's filelist from `rtl_root`, with the UART bridge swapped
    for the TB host port. The filelist stays the harness's own closure.

    For an A/B tree every root variable env_python exported for THIS tree
    (CONVERTERS_ROOT, ...) is re-pointed at `rtl_root` for the resolution, so
    no source of the other design leaks in from here."""
    here = os.path.abspath(os.environ["REPO_ROOT"])
    rtl_root = os.path.abspath(rtl_root)
    saved = dict(os.environ)
    try:
        if rtl_root != here:
            for k, v in saved.items():
                if k.endswith("_ROOT") and (v == here or v.startswith(here + os.sep)):
                    os.environ[k] = rtl_root + v[len(here):]
        srcs, incs = get_sources_from_filelist(repo_root=rtl_root, filelist_path=_FILELIST)
    finally:
        os.environ.clear()
        os.environ.update(saved)     # the util also sets REPO_ROOT = rtl_root
    n_before = len(srcs)
    srcs = [s for s in srcs if not s.endswith(_UART_BRIDGE_SV)]
    assert len(srcs) == n_before - 1, "uart_axil_bridge.sv not found exactly once in the filelist"
    leaked = [s for s in srcs if not s.startswith(rtl_root + os.sep)]
    assert not leaked, f"sources outside the RTL root {rtl_root}: {leaked[:4]}"
    port, _ = get_sources_from_filelist(repo_root=here, filelist_path=_HOST_PORT_F)
    os.environ["REPO_ROOT"] = saved["REPO_ROOT"]
    return srcs + port, incs


def test_pumice_char_perf(request):
    if os.environ.get("TEST_LEVEL", "FUNC").upper() == "GATE":
        pytest.skip("perf suite: FUNC/FULL only")
    build_only = os.environ.get("PERF_BUILD_ONLY", "0") == "1"
    prof = os.environ.get("PERF_PROFILE", "")
    if not prof and not build_only:
        pytest.skip("set PERF_PROFILE (make perf runs every profile)")
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    rtl_root = os.path.abspath(os.environ.get("PERF_RTL_ROOT") or repo_root)
    sim_build = os.environ.get("PERF_SIM_BUILD") or os.path.join(tests_dir, "local_sim_build",
                                                                 f"{_CTRL}_char_perf")
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    srcs, incs = _sources(rtl_root)
    print(f"RTL root {rtl_root}: {len(srcs) - 1} sources from it + the TB host port")

    job = os.environ.get("PERF_JOB", prof or "build")
    extra_env = {
        "DUT": _TOP,
        "COCOTB_LOG_LEVEL": os.environ.get("COCOTB_LOG_LEVEL", "INFO"),
        "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_perf_{job}.xml"),
        "PERF_PROFILE": prof, "PERF_JOB": job,
        "PERF_TXN_SCALE": os.environ.get("PERF_TXN_SCALE", "32"),
        "PERF_HOST_CLKS_PER_BIT": os.environ.get("PERF_HOST_CLKS_PER_BIT", "0.25"),
        "PERF_DUMP": os.environ.get("PERF_DUMP", os.path.join(log_dir, f"perf_{job}.json")),
        "PERF_PROGRESS": os.environ.get("PERF_PROGRESS", ""),
        "PERF_REF_ALIGN": os.environ.get("PERF_REF_ALIGN", "16"),
        "PERF_ID_TRACE": os.environ.get("PERF_ID_TRACE", "0"),
        "PERF_CMD_TRACE": os.environ.get("PERF_CMD_TRACE", "0"),
        "PERF_AGE_STAT": os.environ.get("PERF_AGE_STAT", "1"),
        "PERF_QD_WR": os.environ.get("PERF_QD_WR", "8"),
        "PERF_QD_RD": os.environ.get("PERF_QD_RD", "8"),
        "PERF_AGG": os.environ.get("PERF_AGG", ""),
        "PERF_CONTROLLER": _CTRL,
        # fixed seeds: nothing in a cell may depend on the run (see module doc)
        "COCOTB_RANDOM_SEED": "1", "RANDOM_SEED": "1", "PYTHONHASHSEED": "0",
        "CHAR_CONFIGS": os.environ.get("CHAR_CONFIGS", ""),
        "CHAR_FAMILIES": os.environ.get("CHAR_FAMILIES", ""),
        "CHAR_THREADS": os.environ.get("CHAR_THREADS", ""),
        "CHAR_CELLS": os.environ.get("CHAR_CELLS", ""),
        # the generators' seed axis (pumice_char.CHAR_SEED); 0 = the suite of record
        "CHAR_SEED": os.environ.get("CHAR_SEED", "0"),
        "TEST_TREFI": os.environ.get("TEST_TREFI", "585"),
        # the profile path's ControllerConfig re-programs the read-path pair and
        # the JEDEC derivation from these (as the proxy pins them)
        "TEST_RDDATA_DELAY": "0",
        "PUMICE_MC_CLK_HZ": str(_FPGA_CLK_HZ),
        # board geometry, read at import by the harness test modules (DFI BFM)
        "TEST_FPGA_CLK_HZ": str(_FPGA_CLK_HZ),
        "TEST_DFI_RATE": "2", "TEST_DRAM_BL": os.environ.get("PERF_DRAM_BL", "4"),
        "TEST_DRAM_BEAT_BYTES": "4", "TEST_DRAM_DEVICE_BYTES": "2",
        "TEST_STRICT_WRITE_TIMING": "0", "TEST_WRITE_LATENCY": "0",
        "TEST_STRICT_READ_TIMING": "0", "TEST_READ_LATENCY": "8",
    }
    # The proxy's elaboration at its defaults: the shipping SKU (record store,
    # BANK_PICK, dual issue, pool 16), 4 injectors per direction, board geometry.
    params = {"FPGA_CLK_HZ": str(_FPGA_CLK_HZ), "DUAL_ISSUE": "1",
              "NUM_GEN": "4", "UART_BAUD": str(_FPGA_CLK_HZ // 4),
              "DFI_RATE": "2", "DRAM_BL": os.environ.get("PERF_DRAM_BL", "4"), "DRAM_BEAT_WIDTH": "32",
              "DRAM_DEVICE_WIDTH": "16", **_CONTROLLERS[_CTRL]["params"]}
    # The controller's performance counters (PERF_* and the pool-age PERF_AGE_*,
    # memory-controllers MC-058), where the tree's TB top has the parameter (an
    # older A/B tree does not, and -G of an unknown parameter is an error).
    # Observers only: the board build leaves it 0.
    tb_top = [p for p in srcs if p.endswith(f"/{_TOP}.sv")]
    if tb_top and "GRANITE_PERF_CNT" in open(tb_top[0]).read():
        params["GRANITE_PERF_CNT"] = "1"
    # PERF_PARAMS="NAME=value,..." (memory-controllers MC-045): extra TB-top
    # parameters for a directed A/B (give the run its own --tag: a different
    # elaboration is a different model)
    for kv in filter(None, os.environ.get("PERF_PARAMS", "").split(",")):
        k, v = kv.split("=", 1)
        params[k.strip()] = v.strip()
    if params.get("FIXED_TIMINGS", "0") != "0" and "FIXED_T" not in params:
        # granite FIXED_TIMINGS (memory-controllers MC-051): the constants for THIS
        # bench's alignment; the host reads them back and stops on any other set
        import granite_fixed_timings as gft
        params["FIXED_T"] = gft.pack(gft.board_timings(
            _FPGA_CLK_HZ, rddata_delay=int(extra_env["TEST_RDDATA_DELAY"])))
    # memory-controllers MC-044: the aggregation CAM (0 = not built, the SKU)
    if os.environ.get("PERF_AGG_DEPTH", "0") != "0":
        params["AGG_DEPTH"] = os.environ["PERF_AGG_DEPTH"]
    # memory-controllers MC-048: the registered read head-record lookup
    if os.environ.get("PERF_RD_ISS_PIPE", "0") != "0":
        params["RD_ISS_PIPE"] = os.environ["PERF_RD_ISS_PIPE"]
    compile_args = [
        "+define+USE_ASYNC_RESET", FIELD_COMBO_VLT, _PUBLIC_VLT,
        *_CONTROLLERS[_CTRL].get("defines", []),
        "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-WIDTH", "-Wno-CASEINCOMPLETE",
        "-Wno-SELRANGE", "-Wno-DECLFILENAME", "-Wno-UNUSEDSIGNAL", "-Wno-VARHIDDEN",
        "-Wno-IMPLICIT", "-Wno-CASEOVERLAP", "-Wno-MODDUP", "-Wno-PINMISSING",
        "-Wno-MULTITOP",
    ]
    cls = _PrebuiltVerilator if os.environ.get("PERF_PREBUILT", "0") == "1" else _ScopedVerilator
    cls(python_search=[tests_dir], verilog_sources=srcs, includes=incs,
        toplevel=_TOP, module=module, testcase="cocotb_test_pumice_char_perf",
        sim_build=sim_build, extra_env=extra_env, parameters=params,
        compile_args=compile_args, compile_only=build_only,
        # PERF_WAVES=1: an FST of the run (one cell, its own --tag: a traced
        # model is a different build); off for every sweep
        waves=_WAVES, plus_args=(["--trace"] if _WAVES else []),
        keep_files=True, timescale="1ns/1ps",
        make_args=["-j", str(min(16, os.cpu_count() or 1))]).run()

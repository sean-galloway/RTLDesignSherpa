# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""gabbro char perf suite at component-sim speed (memory-controllers MC-046).

The SAME cells as the gabbro board run (host/gabbro_char_profiles.py: granite's
eight profiles through pumice_char, unmodified, against GabbroCharDriver),
without the UART: the method of pumice's suite (handbook
char-perf-at-component-speed), applied to gabbro's own harness. The DUT is
gabbro_char_uart_tb_top -- the board's gabbro_char_harness, char engines,
harness_csr timers and the controller at its board elaboration (256-bit port,
NARROW_EN 1, GABBRO_PERF_CNT 1, one clock) -- with the UART bridge swapped (in
this file's source list) for the TB host port pumice's suite uses
(char_host_axil_port.sv) and the RDS-DV AXIL4 master on it
(pumice dv/tbclasses/pumice_char_perf_host.DirectAxilHost). The PHY is the
board gate's k7ddrphy DFI model (test_gabbro_char_uart._k7ddrphy_bfm).

Determinism, pinned as in pumice's suite:
  1. zero-delay AXIL host (DirectAxilHost);
  2. fixed seeds (COCOTB_RANDOM_SEED, PYTHONHASHSEED);
  3. every write of the chargen GO register waits for the controller's next
     REFRESH on the DFI pins and lands PERF_REF_ALIGN cycles after it (DDR3
     REF: CS# RAS# CAS# low, WE# high, on any of the four phases);
  4. every cell starts from the board bring-up (soft reset, init, the DDR3
     init waits and the k7ddrphy alignment), so a cell does not depend on the
     cells before it or on the job split.

Knobs (dv/scripts/gabbro_char_perf.py sets them):
  PERF_PROFILE       one of granite's eight profiles (required)
  CHAR_CONFIGS / CHAR_FAMILIES / CHAR_THREADS / CHAR_CELLS   the host's narrowing
  PERF_TXN_SCALE     run length (board: 4000)
  PERF_DUMP          JSON results path
  PERF_SIM_BUILD     build dir; PERF_BUILD_ONLY=1 compiles only, PERF_PREBUILT=1
                     runs an existing build
  PERF_RTL_ROOT      tree whose RTL is compiled (A/B); default REPO_ROOT
  PERF_REF_ALIGN     cycles after the controller's REF at which each GO lands
                     (default 16; `off` = no alignment)
  PERF_CELL_RESET    1 (default): the bring-up before every cell
  PERF_PARAMS        "NAME=value,...": extra TB-top parameters (a directed A/B)
Skipped at TEST_LEVEL=GATE.
"""

import json
import os
import sys
import time

import cocotb
import pytest
from cocotb._bridge import bridge
from cocotb.clock import Clock
from cocotb.triggers import ClockCycles, ReadOnly, RisingEdge, Timer
from cocotb_test.simulator import Verilator

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT

_REPO = os.environ["REPO_ROOT"]
_AREA = os.path.join(_REPO, "projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro")
_GATE_TESTS = os.path.join(_AREA, "dv", "tests")
_PUMICE_DV = os.path.join(_REPO, "projects/components/mem-ctrl-ip/research-ip/"
                                 "pumice-ddr2-lpddr2/dv")
for _p in (_GATE_TESTS, os.path.join(_AREA, "host"), os.path.join(_PUMICE_DV, "tbclasses"),
           os.path.join(_REPO, "projects/fpga-systems/bin")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

# the board gate's build constants and k7ddrphy model: ONE definition
from test_gabbro_char_uart import (  # noqa: E402
    AXI_DATA_WIDTH, CLK_HZ, DFI_RATE, MC_NS, _k7ddrphy_bfm)
from gabbro_char import GabbroCharDriver  # noqa: E402
from gabbro_char_profiles import bring_up, run_profiles  # noqa: E402
from pumice_char_perf_host import DirectAxilHost  # noqa: E402

_FILELIST = "projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/dv/filelists/gabbro_char_uart_tb_top.f"
_TOP = "gabbro_char_uart_tb_top"
# pumice's TB host port (registered in bin/filelists.toml); always from THIS tree
_HOST_PORT_F = ("projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/"
                "dv/filelists/char_host_axil_port.f")
_PUBLIC_VLT = os.path.join(_AREA, "dv", "tb", "char_perf_public_gabbro.vlt")
_UART_BRIDGE_SV = "/uart_to_axil4/uart_axil_bridge.sv"
_REF_TIMEOUT_CYCLES = 1 << 17


def _progress_line(msg: str) -> None:
    path = os.environ.get("PERF_PROGRESS", "")
    if path:
        with open(path, "a") as fh:
            fh.write(f"{time.strftime('%H:%M:%S')} {msg}\n")


def _is_ref(cs_n: int, ras_n: int, cas_n: int, we_n: int) -> bool:
    """A DDR3 REFRESH on any DFI phase: CS# RAS# CAS# low, WE# high."""
    for p in range(DFI_RATE):
        if not (cs_n >> p & 1) and not (ras_n >> p & 1) and not (cas_n >> p & 1) \
                and (we_n >> p & 1):
            return True
    return False


def _make_ref_align(dut, offset: int):
    async def _align():
        for _ in range(_REF_TIMEOUT_CYCLES):
            await RisingEdge(dut.aclk)
            await ReadOnly()
            if _is_ref(int(dut.phy_dfi_cs_n.value), int(dut.phy_dfi_ras_n.value),
                       int(dut.phy_dfi_cas_n.value), int(dut.phy_dfi_we_n.value)):
                await ClockCycles(dut.aclk, max(1, offset))
                return
        raise AssertionError(f"refresh alignment: no REFRESH in {_REF_TIMEOUT_CYCLES} cycles")
    return _align


def _record(rec) -> dict:
    return {
        "family": rec.scenario.family, "burst_len": rec.scenario.burst_len,
        "txn": rec.scenario.txn_count, "bytes_moved": int(rec.bytes_moved),
        "ok": bool(rec.ok), "mismatched": int(rec.mismatched),
        "wr_cycles": int(rec.wr_cycles), "rd_cycles": int(rec.rd_cycles),
        "wr_bw_mb_s": round(rec.wr_bw_mb_s, 1), "rd_bw_mb_s": round(rec.rd_bw_mb_s, 1),
        "notes": list(rec.notes),
    }


@cocotb.test(timeout_time=60000, timeout_unit="ms")
async def cocotb_test_gabbro_char_perf(dut):
    cocotb.start_soon(Clock(dut.aclk, MC_NS, unit="ns").start())
    dut.i_uart_rx.value = 1
    for name in ("phy_dfi_init_complete", "phy_dfi_ctrlupd_ack",
                 "phy_dfi_phyupd_req", "phy_dfi_phyupd_type"):
        if hasattr(dut, name):
            getattr(dut, name).value = 0
    dut.aresetn.value = 0
    await Timer(100, unit="ns")
    dut.aresetn.value = 1
    await ClockCycles(dut.aclk, 10)
    _slave, _mem = _k7ddrphy_bfm(dut, dut._log)
    if hasattr(dut, "phy_dfi_init_complete"):
        async def _init_complete():
            await ClockCycles(dut.aclk, 20)
            dut.phy_dfi_init_complete.value = 1
        cocotb.start_soon(_init_complete())

    host = DirectAxilHost(dut.u_dut.u_uart, dut.aclk, host_clks_per_bit=0.25, log=dut._log)
    drv = GabbroCharDriver(bridge=host, board=None)
    ra = os.environ.get("PERF_REF_ALIGN", "16").strip().lower()
    if ra not in ("off", "none", ""):
        host.pre_write[drv.chargen.addr("GO")] = _make_ref_align(dut, int(ra, 0))

    prof = os.environ["PERF_PROFILE"]
    job = os.environ.get("PERF_JOB", prof)
    cell_reset = os.environ.get("PERF_CELL_RESET", "1") == "1"
    t0 = time.monotonic()
    quiet = lambda _m: None  # noqa: E731  the per-cell bring-up's log

    def _progress(name, i, n):
        msg = f"[{job}] cell {i}/{n} {name} (+{time.monotonic() - t0:.0f}s)"
        dut._log.info("%s", msg)
        _progress_line(msg)
        if cell_reset:
            bring_up(drv, level_json=None, log=quiet)

    def prog():
        bring_up(drv, level_json=None, log=dut._log.info)
        return run_profiles(drv, [prof],
                            txn_scale=int(os.environ.get("PERF_TXN_SCALE", "32"), 0),
                            report=False, progress=_progress)

    recs = (await bridge(prog)())[prof]
    cells = {f"{r.config}/{r.scenario.name}": _record(r) for r in recs}
    out = {"profile": prof, "job": job, "clk_mhz": CLK_HZ / 1e6,
           "ref_align": os.environ.get("PERF_REF_ALIGN", "16"),
           "host_accesses": {"wr": host.n_writes, "rd": host.n_reads}, "cells": cells}
    dump = os.environ.get("PERF_DUMP", "")
    if dump:
        with open(dump, "w") as fh:
            json.dump(out, fh, indent=2)
    _progress_line(f"[{job}] done {len(cells)} cells in {time.monotonic() - t0:.0f}s")
    for name, c in cells.items():
        dut._log.info("%-40s wr %7.1f rd %7.1f mism %d %s", name, c["wr_bw_mb_s"],
                      c["rd_bw_mb_s"], c["mismatched"], "" if c["ok"] else "NOT OK")
    assert cells or os.environ.get("CHAR_CELLS"), f"{prof}: the profile produced no cells"
    bad = {n: (c["mismatched"], c["notes"]) for n, c in cells.items()
           if c["mismatched"] or not c["ok"]}
    assert not bad, f"cells with mismatches / incomplete engines: {bad}"


# =============================================================================
# pytest side
# =============================================================================
class _ScopedVerilator(Verilator):
    """cocotb-test's Verilator flow minus its blanket --public-flat-rw: VPI
    visibility comes from char_perf_public_gabbro.vlt."""

    def build_command(self):
        cmds = super().build_command()
        cmds[0] = [a for a in cmds[0] if a != "--public-flat-rw"]
        return cmds


class _PrebuiltVerilator(Verilator):
    """Runs an existing build, so many jobs share one compiled model."""

    def build_command(self):
        return [[os.path.join(self.sim_dir, self.toplevel_module)] + self.plus_args]


def _sources(rtl_root: str):
    """The board gate's filelist from `rtl_root`, the UART bridge swapped for
    the TB host port; every *_ROOT of THIS tree re-pointed for an A/B tree so
    no source of the other design leaks in."""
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
        os.environ.update(saved)
    n_before = len(srcs)
    srcs = [s for s in srcs if not s.endswith(_UART_BRIDGE_SV)]
    assert len(srcs) == n_before - 1, "uart_axil_bridge.sv not found exactly once in the filelist"
    leaked = [s for s in srcs if not s.startswith(rtl_root + os.sep)]
    assert not leaked, f"sources outside the RTL root {rtl_root}: {leaked[:4]}"
    port, _ = get_sources_from_filelist(repo_root=here, filelist_path=_HOST_PORT_F)
    os.environ["REPO_ROOT"] = saved["REPO_ROOT"]
    return srcs + port, incs


def test_gabbro_char_perf(request):
    if os.environ.get("TEST_LEVEL", "FUNC").upper() == "GATE":
        pytest.skip("perf suite: FUNC/FULL only")
    build_only = os.environ.get("PERF_BUILD_ONLY", "0") == "1"
    prof = os.environ.get("PERF_PROFILE", "")
    if not prof and not build_only:
        pytest.skip("set PERF_PROFILE (dv/scripts/gabbro_char_perf.py runs every profile)")
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    rtl_root = os.path.abspath(os.environ.get("PERF_RTL_ROOT") or repo_root)
    sim_build = os.environ.get("PERF_SIM_BUILD") or os.path.join(tests_dir, "local_sim_build",
                                                                 "gabbro_char_perf")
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
        "PERF_DUMP": os.environ.get("PERF_DUMP", os.path.join(log_dir, f"perf_{job}.json")),
        "PERF_PROGRESS": os.environ.get("PERF_PROGRESS", ""),
        "PERF_REF_ALIGN": os.environ.get("PERF_REF_ALIGN", "16"),
        "PERF_CELL_RESET": os.environ.get("PERF_CELL_RESET", "1"),
        "COCOTB_RANDOM_SEED": "1", "RANDOM_SEED": "1", "PYTHONHASHSEED": "0",
        "CHAR_CONFIGS": os.environ.get("CHAR_CONFIGS", ""),
        "CHAR_FAMILIES": os.environ.get("CHAR_FAMILIES", ""),
        "CHAR_THREADS": os.environ.get("CHAR_THREADS", ""),
        "CHAR_CELLS": os.environ.get("CHAR_CELLS", ""),
    }
    # the board build's elaboration (gabbro_char_top at the 100 MHz point)
    params = {"CLK_HZ": str(CLK_HZ), "AXI_DATA_WIDTH": str(AXI_DATA_WIDTH),
              "CLKS_PER_BIT": "4", "GABBRO_PERF_CNT": "1"}
    for kv in filter(None, os.environ.get("PERF_PARAMS", "").split(",")):
        k, v = kv.split("=", 1)
        params[k.strip()] = v.strip()
    compile_args = [
        "+define+USE_ASYNC_RESET", FIELD_COMBO_VLT, _PUBLIC_VLT,
        "-Wno-UNUSED", "-Wno-UNDRIVEN", "-Wno-WIDTH", "-Wno-CASEINCOMPLETE",
        "-Wno-SELRANGE", "-Wno-DECLFILENAME", "-Wno-UNUSEDSIGNAL", "-Wno-VARHIDDEN",
        "-Wno-IMPLICIT", "-Wno-CASEOVERLAP", "-Wno-MODDUP", "-Wno-PINMISSING",
        "-Wno-MULTITOP",
    ]
    cls = _PrebuiltVerilator if os.environ.get("PERF_PREBUILT", "0") == "1" else _ScopedVerilator
    cls(python_search=[tests_dir], verilog_sources=srcs, includes=incs,
        toplevel=_TOP, module=module, testcase="cocotb_test_gabbro_char_perf",
        sim_build=sim_build, extra_env=extra_env, parameters=params,
        compile_args=compile_args, compile_only=build_only,
        waves=False, keep_files=True, timescale="1ns/1ps",
        make_args=["-j", str(min(16, os.cpu_count() or 1))]).run()

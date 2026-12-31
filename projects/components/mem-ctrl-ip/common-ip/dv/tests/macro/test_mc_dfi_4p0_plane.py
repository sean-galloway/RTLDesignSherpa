# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway

"""
Macro test: mc_dfi_4p0_plane, static ODT window only (the command / data paths
are covered through the andesite and diorite suites).

The window: dfi_odt_o = odt_static_i & init_done_i, taken into dfi_clk
through a 3-flop synchronizer (DFI_CDC_EN = 1) or one register (DFI_CDC_EN = 0),
on every rank. Pinned, for both builds:
  1. low through reset and while init_done_i is low, whatever odt_static_i is;
  2. high a fixed number of dfi_clk edges after init_done_i (3 crossing, 1
     same-clock);
  3. low when odt_static_i is 0 after init_done_i, and low again once
     init_done_i drops (a restart).

Production change that makes each test fail: drop the window from the plane
(the pin is undriven), ungate it from init_done_i, ignore odt_static_i, or
change the synchronizer depth.
"""

import os

import pytest
import cocotb
from cocotb.clock import Clock
from cocotb.triggers import FallingEdge

from TBClasses.shared.utilities import get_paths, sim_build_path
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.verilator_cfg import FIELD_COMBO_VLT  # noqa: E402  (not -Wno-MULTIDRIVEN)

_FILELIST = ("projects/components/mem-ctrl-ip/common-ip/dv/filelists/"
             "mc_dfi_4p0_plane_macro.f")

NUM_RANKS = 2
CDC_EN = int(os.environ.get("DFI_CDC_EN", "1"))
# dfi_clk edges from the source change to dfi_odt_o high
RISE_EDGES = 3 if CDC_EN else 1
FALL_EDGES = RISE_EDGES
ALL_ON = (1 << NUM_RANKS) - 1


async def _start(dut):
    cocotb.start_soon(Clock(dut.ctl_clk, 10, units="ns").start())
    cocotb.start_soon(Clock(dut.dfi_clk, 10, units="ns").start())
    dut.ctl_rstn.value = 0
    dut.dfi_rstn.value = 0
    dut.init_done.value = 0
    dut.odt_static.value = 1
    for _ in range(4):
        await FallingEdge(dut.dfi_clk)
        assert int(dut.dfi_odt.value) == 0, "dfi_odt high in reset"
    dut.ctl_rstn.value = 1
    dut.dfi_rstn.value = 1


async def _edges_until(dut, want, limit=12):
    """dfi_clk falling edges until dfi_odt_o == want (all ranks), after the
    caller changed a source on a falling edge. Returns the count."""
    for n in range(1, limit + 1):
        await FallingEdge(dut.dfi_clk)
        if int(dut.dfi_odt.value) == want:
            return n
    raise AssertionError(f"dfi_odt never reached {want:#x}")


@cocotb.test()
async def cocotb_test_odt_low_until_init_done(dut):
    await _start(dut)
    for _ in range(20):
        await FallingEdge(dut.dfi_clk)
        assert int(dut.dfi_odt.value) == 0, "dfi_odt high before init_done_i"


@cocotb.test()
async def cocotb_test_odt_high_after_init_done(dut):
    await _start(dut)
    await FallingEdge(dut.dfi_clk)
    dut.init_done.value = 1
    n = await _edges_until(dut, ALL_ON)
    assert n == RISE_EDGES, f"rise latency {n} dfi_clk edges, expected {RISE_EDGES}"
    for _ in range(10):
        await FallingEdge(dut.dfi_clk)
        assert int(dut.dfi_odt.value) == ALL_ON, "dfi_odt dropped while window open"


@cocotb.test()
async def cocotb_test_odt_low_when_static_is_zero(dut):
    await _start(dut)
    dut.odt_static.value = 0
    await FallingEdge(dut.dfi_clk)
    dut.init_done.value = 1
    for _ in range(12):
        await FallingEdge(dut.dfi_clk)
        assert int(dut.dfi_odt.value) == 0, "dfi_odt high with odt_static_i 0"
    # turning it on later opens the window, off closes it again
    dut.odt_static.value = 1
    assert await _edges_until(dut, ALL_ON) == RISE_EDGES
    dut.odt_static.value = 0
    assert await _edges_until(dut, 0) == FALL_EDGES


@cocotb.test()
async def cocotb_test_odt_low_again_after_restart(dut):
    await _start(dut)
    await FallingEdge(dut.dfi_clk)
    dut.init_done.value = 1
    await _edges_until(dut, ALL_ON)
    dut.init_done.value = 0
    n = await _edges_until(dut, 0)
    assert n == FALL_EDGES, f"fall latency {n} dfi_clk edges, expected {FALL_EDGES}"


TESTS = [
    "cocotb_test_odt_low_until_init_done",
    "cocotb_test_odt_high_after_init_done",
    "cocotb_test_odt_low_when_static_is_zero",
    "cocotb_test_odt_low_again_after_restart",
]


@pytest.mark.parametrize("cdc_en", [0, 1])
@pytest.mark.parametrize("testcase", TESTS)
def test_mc_dfi_4p0_plane(request, testcase, cdc_en):
    from cocotb_test.simulator import run
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    dut_name = "mc_dfi_4p0_plane_tb_top"
    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root, filelist_path=_FILELIST)
    tag = f"{testcase}_cdc{cdc_en}"
    sim_build = sim_build_path(tests_dir, tag)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    params = {"NUM_RANKS": str(NUM_RANKS), "DFI_CDC_EN": str(cdc_en)}
    extra_env = {"DUT": dut_name, "LOG_PATH": os.path.join(log_dir, f"{tag}.log"),
                 "COCOTB_LOG_LEVEL": "INFO", "DFI_CDC_EN": str(cdc_en),
                 "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{tag}.xml")}
    extra_env.update(params)
    run(python_search=[tests_dir], verilog_sources=verilog_sources, includes=includes,
        toplevel=dut_name, module=module, testcase=testcase,
        sim_build=sim_build, simulator="verilator", extra_env=extra_env, parameters=params,
        compile_args=["+define+USE_ASYNC_RESET", "--assert", "--public-flat-rw",
                      FIELD_COMBO_VLT, "-Wno-WIDTHEXPAND", "-Wno-WIDTHTRUNC"],
        waves=bool(int(os.environ.get("WAVES", "0"))),
        plus_args=(["--trace"] if int(os.environ.get("WAVES", "0")) else []),
        keep_files=True, timescale="1ns/1ps")

# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_sdpram_slave_axil_axil
# Purpose: Coverage for rtl/amba/shared/sdpram_slave_axil_axil.sv -- pure
#          AXIL4 write + AXIL4 read slave over the shared sdpram_core.
#
# This module runs on the Genesys2 board in stream_char_harness.sv with
# zero simulation coverage today (TASK-062). This test closes that gap.
#
# All driver/monitor logic lives in the shared
# TBClasses.amba.sdpram_slave_mixed_tb.SdpramSlaveMixedTB class (RDS-DV
# AXIL4 master factories -- no hand-rolled signal pokes). This file is a
# thin pytest/cocotb wrapper.
#
# Subsystem: tests
# Author: sean galloway

import os
import random

import cocotb
import pytest
from cocotb_test.simulator import run

from TBClasses.amba.sdpram_slave_mixed_tb import SdpramSlaveMixedTB
from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.utilities import get_paths, create_view_cmd, sim_build_path


@cocotb.test(timeout_time=10, timeout_unit="ms")
async def cocotb_test_sdpram_slave_axil_axil(dut):
    test_level = os.environ.get('TEST_LEVEL', 'gate').lower()

    tb = SdpramSlaveMixedTB(dut, wr_protocol="AXIL", rd_protocol="AXIL",
                             aclk=dut.aclk, aresetn=dut.aresetn)
    await tb.setup_clocks_and_reset()

    tb.log.info(f"sdpram_slave_axil_axil: TEST_LEVEL={test_level}")
    await tb.run_standard_suite(test_level=test_level)
    tb.log.info("ALL PHASES PASSED")


# ============================================================================
# pytest wrapper
# ============================================================================

def generate_sdpram_axil_axil_params():
    """REG_LEVEL -> (test_level, data_width, mem_depth) rows.

    GATE: 1 row (quick smoke).
    FUNC/FULL: 3 rows -- gate/func at DATA_WIDTH=64, full at DATA_WIDTH=32.
    AXI4-Lite allows only 32 or 64 bits (IHI 0022H B1.1.2; the axil4 width
    guard rejects 256, #102).
    mem_depth is held >=64 across all rows (see write-burst offsets in the
    other two wrapper tests -- this wrapper has no burst phase, but the
    depth is kept consistent for direct comparison across the family).

    USE_WSTRB is an axis because it selects between sdpram_core's TWO write
    implementations, and only this wrapper exposes it. USE_WSTRB=0 -- the
    full-word write that block-RAM inference wants -- had never been built
    by any test, so half the core's write path was unsimulated.
    """
    reg_level = os.environ.get('REG_LEVEL', 'FUNC').upper()
    if reg_level == 'GATE':
        return [('gate', 64, 64, 1, 0)]
    return [('gate', 64, 64, 1, 0), ('func', 64, 64, 1, 0), ('full', 32, 64, 1, 0),
            # the previously-unbuilt branch
            ('func', 64, 64, 0, 0),
            # BYTE_WE_BRAM: the byte-write block-RAM template, same behaviour
            # as USE_WSTRB=1 (memory-controllers MC-044 option A)
            ('func', 64, 64, 1, 1), ('full', 32, 64, 1, 1)]


@pytest.mark.parametrize("test_level,data_width,mem_depth,use_wstrb,byte_we_bram",
                         generate_sdpram_axil_axil_params())
def test_sdpram_slave_axil_axil(request, test_level, data_width, mem_depth, use_wstrb,
                                byte_we_bram):
    """Pytest wrapper -- exercises sdpram_slave_axil_axil (AXIL wr / AXIL rd)."""
    worker_id = os.environ.get('PYTEST_XDIST_WORKER', 'gw0')
    module, repo_root, tests_dir, log_dir, _ = get_paths({})

    dut_name = "sdpram_slave_axil_axil"
    reg_level = os.environ.get("REG_LEVEL", "FUNC").upper()
    # ws must be in the tag: the USE_WSTRB rows share dw/depth/level, so
    # without it they collide in one sim_build and the second run would
    # silently reuse the first build -- a different RTL configuration
    # reporting a pass it never simulated.
    tag = (f"{worker_id}_{dut_name}_dw{data_width}_d{mem_depth}"
           f"_ws{use_wstrb}_bwe{byte_we_bram}_{test_level}_{reg_level}")
    log_path = os.path.join(log_dir, f'test_{tag}.log')
    sim_build = sim_build_path(tests_dir, f'test_{tag}')
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)

    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        module='sdpram_slave_axil_axil')

    # No AXI_ID_WIDTH / USER_WIDTH on this wrapper -- AXIL has neither.
    parameters = {
        "ADDR_WIDTH": 32,
        "DATA_WIDTH": data_width,
        "MEM_DEPTH":  mem_depth,
        "USE_WSTRB":  use_wstrb,
        "BYTE_WE_BRAM": byte_we_bram,
    }

    extra_env = {
        "DUT_DATA_WIDTH": str(data_width),
        "DUT_MEM_DEPTH":  str(mem_depth),
        "DUT_ADDR_WIDTH": "32",
        "DUT_USE_WSTRB":  str(use_wstrb),
        "LOG_PATH":       log_path,
        "COCOTB_LOG_LEVEL": "INFO",
        "TEST_LEVEL":     test_level,
        "SEED":           os.environ.get('SEED', str(random.randint(0, 100000))),
    }

    cmd_filename = create_view_cmd(log_dir, log_path, sim_build, module, tag)

    try:
        enable_waves = bool(int(os.environ.get('WAVES', '0')))
        run(
            python_search=[tests_dir],
            verilog_sources=verilog_sources,
            includes=includes,
            toplevel=dut_name,
            module=module,
            testcase="cocotb_test_sdpram_slave_axil_axil",
            parameters=parameters,
            sim_build=sim_build,
            extra_env=extra_env,
            simulator=os.environ.get("SIM", "verilator"),
            waves=enable_waves,
            plus_args=(['--trace'] if enable_waves else []),
            keep_files=True,
            compile_args=[
                "-Wno-WIDTHEXPAND",
                "-Wno-WIDTHTRUNC",
                "-Wno-TIMESCALEMOD",
                "-Wno-DECLFILENAME",
                "-Wno-UNUSED",
                "-Wno-UNUSEDPARAM",
                "-Wno-CASEINCOMPLETE",
            ],
        )
    except Exception:
        print(f"Logs preserved at: {log_path}")
        print(f"To view the waveforms run: {cmd_filename}")
        raise


if __name__ == "__main__":
    pytest.main([__file__, "-v", "-s"])

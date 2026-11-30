# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_gyrfalcon_battery
# Purpose: riscv-tests batteries on gyrfalcon_core through peregrine's
#          battery runner (PRD §5: carried over unchanged): rv32ui and
#          rv32mi (TASK-001 stage 1).  Gate runs a smoke subset per suite;
#          func and full run every image with spike lockstep.
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-29

"""gyrfalcon riscv-tests batteries (TASK-001 stage 1: scalar OoO, cacheless)."""

import os
import sys
from pathlib import Path

import cocotb
import pytest
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import level_env, reg_level_grid
from TBClasses.shared.utilities import get_paths, sim_build_path

_DV_DIR = str(Path(__file__).resolve().parents[1])
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.gyrfalcon.gyrfalcon_tb import GyrfalconTB, load_peregrine   # noqa: E402

_battery_mod = load_peregrine("battery")
Battery = _battery_mod.Battery
LINK_BASE = _battery_mod.LINK_BASE

# Suite -> spike ISA string.  Stage 1 has no M unit (M_EXT = 0, misa.M = 0),
# so spike runs RV32I: an rv32mi test that reads misa must see the same M
# bit on both sides of the lockstep.
SUITES = {
    "rv32ui": "rv32i_zicsr_zifencei",
    "rv32mi": "rv32i_zicsr_zifencei",
}


async def _battery(dut, suite):
    repo_root = os.environ.get("REPO_ROOT", str(Path(__file__).resolve().parents[6]))
    level = os.environ.get("TEST_LEVEL", "func")
    # Per level, so parallel cells never share spike logs.
    work_dir = os.path.join(os.path.dirname(os.environ.get("LOG_PATH", ".")),
                            f"{suite}_battery_{level}")
    tb = GyrfalconTB(dut, reset_addr=LINK_BASE)
    await tb.ensure_clock()
    await Battery(tb, repo_root, suite, SUITES[suite], level, work_dir).run()


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_rv32ui(dut):
    """rv32ui-p-*: tohost == 1 on every image, spike lockstep at func."""
    await _battery(dut, "rv32ui")


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_rv32mi(dut):
    """rv32mi-p-*: machine-mode traps and CSRs, spike lockstep at func."""
    await _battery(dut, "rv32mi")


CASES = ["cocotb_test_gyrfalcon_rv32ui", "cocotb_test_gyrfalcon_rv32mi"]


@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"gyrfalcon_battery {lvl}") for lvl in reg_level_grid()])
@pytest.mark.parametrize("cocotb_testcase", CASES)
def test_gyrfalcon_battery(request, cocotb_testcase, test_level, description):
    """Pytest wrapper: one Verilator build per (suite, level) cell."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    name = f"{cocotb_testcase}_{test_level}"
    log_path = os.path.join(log_dir, f"{name}.log")
    sim_build = sim_build_path(tests_dir, name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)

    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path="projects/components/riscv-ip/gyrfalcon-rv32ima/dv/filelists/gyrfalcon_tb.f",
    )
    run(
        python_search=[tests_dir],
        verilog_sources=verilog_sources,
        includes=includes,
        toplevel="gyrfalcon_tb_top",
        module=module,
        testcase=cocotb_testcase,
        sim_build=sim_build,
        extra_env={
            "DUT": "gyrfalcon_tb_top",
            "LOG_PATH": log_path,
            "COCOTB_LOG_LEVEL": "INFO",
            "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{name}.xml"),
            **level_env(test_level),
        },
        parameters={"RESET_ADDR": str(LINK_BASE)},
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True,
        compile_args=["--trace", "--trace-structs", "--timescale", "1ns/1ps",
                      "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND"],
    )

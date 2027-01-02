# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_gyrfalcon_battery
# Purpose: riscv-tests batteries on gyrfalcon_core through peregrine's
#          battery runner (PRD §5: carried over unchanged): rv32ui and
#          rv32mi (TASK-001 stage 1) and rv32um (stage 2, on both multiply
#          builds).  Gate runs a smoke subset per suite; func and full run
#          every image with spike lockstep.  Stage 5: every cell on both
#          builds, the cacheless core and the cached gyrfalcon_top.  Stage 6
#          (gyrfalcon-A, A_EXT = 1): rv32ua, and rv32ui / rv32mi again on the
#          A flavor (misa.A = 1, spike RV32IMA).
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-29

"""gyrfalcon riscv-tests batteries (TASK-001 stages 1-2, 5, 6)."""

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

from tbclasses.gyrfalcon.builds import BUILDS                             # noqa: E402
from tbclasses.gyrfalcon.gyrfalcon_tb import load_peregrine, tb_class      # noqa: E402

_battery_mod = load_peregrine("battery")
Battery = _battery_mod.Battery
LINK_BASE = _battery_mod.LINK_BASE

# Flavor -> spike ISA string.  The core builds M (misa.M = 1) from stage 2,
# and A (misa.A = 1) in gyrfalcon-A, so spike runs the flavor's ISA for
# every suite: an rv32mi test that reads misa must see the same bits on both
# sides of the lockstep.
def spike_isa(a_ext: int) -> str:
    return "rv32ima_zicsr_zifencei" if a_ext else "rv32im_zicsr_zifencei"


async def _battery(dut, suite):
    repo_root = os.environ.get("REPO_ROOT", str(Path(__file__).resolve().parents[6]))
    level = os.environ.get("TEST_LEVEL", "func")
    dsp = os.environ.get("MUL_DSP", "1")
    rec = os.environ["RECOVERY"]
    build = os.environ["BUILD"]
    a_ext = int(os.environ["A_EXT"])
    # Per (build, recovery, MUL_DSP, flavor, level), so parallel cells never
    # share spike logs.
    work_dir = os.path.join(os.path.dirname(os.environ.get("LOG_PATH", ".")),
                            f"{suite}_battery_{build}_{rec}_dsp{dsp}_a{a_ext}_{level}")
    tb = tb_class(dut)(dut, reset_addr=LINK_BASE)
    await tb.ensure_clock()
    await Battery(tb, repo_root, suite, spike_isa(a_ext), level, work_dir).run()


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_rv32ui(dut):
    """rv32ui-p-*: tohost == 1 on every image, spike lockstep at every level."""
    await _battery(dut, "rv32ui")


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_rv32mi(dut):
    """rv32mi-p-*: machine-mode traps and CSRs, spike lockstep at every level."""
    await _battery(dut, "rv32mi")


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_rv32um(dut):
    """rv32um-p-*: the eight M operations, spike lockstep at every level."""
    await _battery(dut, "rv32um")


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_rv32ua(dut):
    """rv32ua-p-*: LR/SC and the word AMOs (gyrfalcon-A), spike lockstep at every level."""
    await _battery(dut, "rv32ua")


# (cocotb test, MUL_DSP, A_EXT).  rv32um runs on both multiply builds; the
# other suites on the default (pipelined multiplier) build.  gyrfalcon-A
# (A_EXT = 1) runs rv32ua, and rv32ui / rv32mi again: the A flavor is the
# baseline core plus the head A unit, and misa reads differently.
CASES = [("cocotb_test_gyrfalcon_rv32ui", 1, 0),
         ("cocotb_test_gyrfalcon_rv32mi", 1, 0),
         ("cocotb_test_gyrfalcon_rv32um", 0, 0),
         ("cocotb_test_gyrfalcon_rv32um", 1, 0),
         ("cocotb_test_gyrfalcon_rv32ua", 1, 1),
         ("cocotb_test_gyrfalcon_rv32ui", 1, 1),
         ("cocotb_test_gyrfalcon_rv32mi", 1, 1)]


# Recovery builds (stage 4, G8: identical batteries in both modes):
# name -> RECOVERY_MODE.
RECOVERY = {"ckpt": 1, "flush": 0}


@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"gyrfalcon_battery {lvl}") for lvl in reg_level_grid()])
@pytest.mark.parametrize("cocotb_testcase, mul_dsp, a_ext", CASES,
                         ids=[f"{c[0].rsplit('_', 1)[1]}_dsp{c[1]}_a{c[2]}" for c in CASES])
@pytest.mark.parametrize("recovery", list(RECOVERY))
@pytest.mark.parametrize("build", list(BUILDS))
def test_gyrfalcon_battery(request, cocotb_testcase, mul_dsp, a_ext, test_level, description,
                           recovery, build):
    """Pytest wrapper: one Verilator build per (build, suite, MUL_DSP, A_EXT, level) cell."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    toplevel, filelist = BUILDS[build]
    name = f"{cocotb_testcase}_{build}_dsp{mul_dsp}_a{a_ext}_{recovery}_{test_level}"
    log_path = os.path.join(log_dir, f"{name}.log")
    sim_build = sim_build_path(tests_dir, name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)

    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path=filelist,
    )
    run(
        python_search=[tests_dir],
        verilog_sources=verilog_sources,
        includes=includes,
        toplevel=toplevel,
        module=module,
        testcase=cocotb_testcase,
        sim_build=sim_build,
        extra_env={
            "DUT": toplevel,
            "BUILD": build,
            "LOG_PATH": log_path,
            "MUL_DSP": str(mul_dsp),
            "A_EXT": str(a_ext),
            "RECOVERY": recovery,
            "COCOTB_LOG_LEVEL": "INFO",
            "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{name}.xml"),
            **level_env(test_level),
        },
        parameters={"RESET_ADDR": str(LINK_BASE), "MUL_DSP": str(mul_dsp),
                    "A_EXT": str(a_ext), "RECOVERY_MODE": str(RECOVERY[recovery])},
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True,
        compile_args=["--trace", "--trace-structs", "--timescale", "1ns/1ps",
                      "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND"],
    )

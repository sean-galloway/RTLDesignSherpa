# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_gyrfalcon_arch
# Purpose: riscv-arch-test rv32i_m/M (both multiply builds),
#          rv32i_m/Zifencei, rv32i_m/A (gyrfalcon-A), rv32i_m/I and
#          rv32i_m/privilege (PRD §5) through the shared common-rv32i
#          runner: each test passes on tohost == 1 and a signature equal
#          to the reference's.
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-29

"""gyrfalcon riscv-arch-test cells: M on MUL_DSP 0 and 1, Zifencei, A, I
and privilege."""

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
_ARCH_DIR = str(Path(__file__).resolve().parents[3] / "common-rv32i" / "dv" / "arch_test")
if _ARCH_DIR not in sys.path:
    sys.path.insert(0, _ARCH_DIR)

from rv32_arch_test import LINK_BASE, run_tohost                    # noqa: E402
from tbclasses.gyrfalcon.builds import BUILDS                      # noqa: E402
from tbclasses.gyrfalcon.gyrfalcon_tb import tb_class              # noqa: E402

MEM_WORDS = 1 << 19          # 2 MiB: jal-01 is a 1.7 MiB image
MAX_CYCLES = 400_000


@cocotb.test(timeout_time=3000, timeout_unit="sec")
async def cocotb_test_gyrfalcon_arch(dut):
    """Every rv32i_m/<ext> test: tohost == 1 and the reference signature."""
    repo_root = os.environ.get("REPO_ROOT", str(Path(__file__).resolve().parents[6]))
    level = os.environ.get("TEST_LEVEL", "func")
    dsp = os.environ.get("MUL_DSP", "1")
    ext = os.environ.get("ARCH_EXT", "M")
    work_dir = Path(os.path.dirname(os.environ.get("LOG_PATH", "."))) / \
        f"arch_test_{ext}_{os.environ['BUILD']}_{os.environ['RECOVERY']}_dsp{dsp}" \
        f"_a{os.environ['A_EXT']}_{level}"
    # the cached build cleans the D$ after tohost: the signature is read
    # from the memory array
    tb = tb_class(dut, arch=True)(dut, reset_addr=LINK_BASE)
    await run_tohost(dut, tb, f"gyrfalcon_dsp{dsp}", repo_root, level, work_dir,
                     MEM_WORDS, MAX_CYCLES, ext=ext)


# (extension, MUL_DSP, A_EXT).  A runs on gyrfalcon-A (stage 6).
CELLS = [("M", 0, 0), ("M", 1, 0), ("Zifencei", 1, 0), ("A", 1, 1),
         ("I", 1, 0), ("privilege", 1, 0)]

# Recovery builds (stage 4, G8: identical batteries in both modes):
# name -> RECOVERY_MODE.
RECOVERY = {"ckpt": 1, "flush": 0}


@pytest.mark.parametrize("ext, mul_dsp, a_ext", CELLS,
                         ids=[f"{e.lower()}_dsp{d}_a{a}" for e, d, a in CELLS])
@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"gyrfalcon_arch {lvl}") for lvl in reg_level_grid()])
@pytest.mark.parametrize("recovery", list(RECOVERY))
@pytest.mark.parametrize("build", list(BUILDS))
def test_gyrfalcon_arch(request, test_level, description, ext, mul_dsp, a_ext, recovery, build):
    """Pytest wrapper: one Verilator build per (build, level, cell)."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    toplevel, filelist = BUILDS[build]
    name = (f"cocotb_test_gyrfalcon_arch_{ext.lower()}_{build}_dsp{mul_dsp}_a{a_ext}_"
            f"{recovery}_{test_level}")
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
        testcase="cocotb_test_gyrfalcon_arch",
        sim_build=sim_build,
        extra_env={
            "DUT": toplevel,
            "BUILD": build,
            "LOG_PATH": log_path,
            "MUL_DSP": str(mul_dsp),
            "A_EXT": str(a_ext),
            "RECOVERY": recovery,
            "ARCH_EXT": ext,
            "COCOTB_LOG_LEVEL": "INFO",
            "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{name}.xml"),
            **level_env(test_level),
        },
        parameters={"RESET_ADDR": str(LINK_BASE), "MEM_WORDS": str(MEM_WORDS),
                    "MUL_DSP": str(mul_dsp), "A_EXT": str(a_ext),
                    "RECOVERY_MODE": str(RECOVERY[recovery])},
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True,
        compile_args=["--timescale", "1ns/1ps",
                      "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND"],
    )

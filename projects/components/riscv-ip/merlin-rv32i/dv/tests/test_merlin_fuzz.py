# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_merlin_fuzz
# Purpose: CORE-17 constrained-random RV32I program fuzz for merlin_core:
#          seeded random instruction streams (generated + assembled by
#          fuzz_gen through the house build flow) run through the battery
#          machinery -- per stream: DUT run-to-halt with the gp-at-ecall
#          verdict, golden interpreter full-field trace diff, and spike
#          (pc, insn) lockstep + exit-code check.  gate runs the committed
#          five-seed smoke corpus, func 25 fresh streams, full 200; every
#          level gets both goldens.
#
# Documentation: projects/components/riscv-ip/README.md
# Subsystem: riscv-ip/merlin-rv32i
#
# Author: sean galloway
# Created: 2026-11-01

"""CORE-17 constrained-random fuzz: merlin_core vs interpreter + spike.

The pytest cell generates and assembles its streams before the sim: gate
level always runs the fixed corpus in
``tbclasses/merlin/fuzz_seeds_gate.json``; func/full derive their seeds
from the cell's SEED env (repo-root conftest pins one per test node, and
``level_env(..., SEED=cell_seed)`` re-exports exactly the seed the streams
were built from), so an explicit ``SEED=<n>`` reproduces a failing stream.

Inside the sim, ``FuzzBattery`` (an RV32UIBattery subclass using its
discover/image_words/image_elf seam) loops the streams through the same
assert_reset/backdoor_load/run_to_halt/verdict path as the rv32ui battery,
with the golden diff and the spike lockstep at every level (not func-only:
the whole point of CORE-17 is dual-golden lockstep on random streams).
"""

import logging
import os
import random
import shutil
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

from tbclasses.merlin import fuzz_gen                                        # noqa: E402
from tbclasses.merlin.merlin_tb import load_verilog_hex                     # noqa: E402
from tbclasses.merlin.rv32ui_battery import (                               # noqa: E402
    LINK_BASE,
    RV32UIBattery,
)

logging.basicConfig(level=logging.INFO,
                    format="%(asctime)s %(levelname)s %(message)s")
LOG = logging.getLogger("merlin_fuzz")


class FuzzBattery(RV32UIBattery):
    """RV32UIBattery fed by generated fuzz streams instead of vendor images.

    ``tests`` is the ordered stream-name list; images and ELFs come from
    the cell's stream directory (MERLIN_FUZZ_DIR, populated by the pytest
    wrapper through fuzz_gen.build_streams).
    """

    title = "merlin fuzz"

    def __init__(self, dut, level, work_dir, stream_dir, wait_seed=None):
        self.stream_dir = Path(stream_dir)
        names = sorted(p.stem for p in self.stream_dir.glob("fuzz_*.hex"))
        if not names:
            raise FileNotFoundError(f"no fuzz_*.hex streams in {self.stream_dir}")
        repo_root = os.environ.get(
            "REPO_ROOT", str(Path(__file__).resolve().parents[6]))
        super().__init__(dut, repo_root=repo_root, level=level,
                         work_dir=work_dir, tests=names, wait_seed=wait_seed)

    def discover(self):
        return list(self.tests)

    def image_words(self, name):
        words = load_verilog_hex(self.stream_dir / f"{name}.hex")
        return {(idx + (LINK_BASE >> 2)): w for idx, w in words.items()}

    def image_elf(self, name):
        elf = self.stream_dir / f"{name}.elf"
        if not elf.exists():
            raise FileNotFoundError(elf)
        return elf


async def _fuzz(dut):
    level = os.environ.get("TEST_LEVEL", "func")
    log_dir = os.path.dirname(os.environ.get("LOG_PATH", "."))
    stream_dir = os.environ["MERLIN_FUZZ_DIR"]
    work_dir = os.path.join(log_dir, "merlin_fuzz_battery",
                            Path(os.environ["LOG_PATH"]).stem)
    wait_seed = None
    if int(os.environ.get("MERLIN_MEM_WAIT", "0")):
        wait_seed = int(os.environ.get("SEED") or 0)
    battery = FuzzBattery(dut, level=level, work_dir=work_dir,
                          stream_dir=stream_dir, wait_seed=wait_seed)
    await battery.run()


@cocotb.test(timeout_time=600_000, timeout_unit="ms")
async def cocotb_test_merlin_fuzz_stream(dut):
    """Every generated stream: DUT vs golden interpreter (full-field) and
    spike (pc, insn) lockstep; gp==1 at the ecall halt verdict per stream."""
    await _fuzz(dut)


# ---------------------------------------------------------------------------
# pytest wrapper
# ---------------------------------------------------------------------------

CASES = {
    "cocotb_test_merlin_fuzz_stream": LINK_BASE,
}


def _build_streams(test_level, log_dir, cell_name):
    """Generate + assemble this cell's streams; returns the stream dir."""
    cell_seed = os.environ.get("SEED") or str(random.randint(0, 100000))
    stream_dir = Path(log_dir) / "merlin_fuzz" / cell_name
    if stream_dir.exists():
        shutil.rmtree(stream_dir)
    stream_dir.mkdir(parents=True)
    seeds = fuzz_gen.seeds_for_level(test_level, cell_seed)
    programs = fuzz_gen.build_streams(seeds, stream_dir)
    LOG.info(f"{test_level}: built {len(programs)} fuzz streams in "
             f"{stream_dir} (cell seed {cell_seed})")
    return stream_dir, cell_seed


@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"merlin_fuzz {lvl}")
                          for lvl in reg_level_grid()])
@pytest.mark.parametrize("cocotb_testcase", list(CASES))
@pytest.mark.parametrize("imem_registered", [0, 1], ids=["comb", "regread"])
@pytest.mark.parametrize("mem_wait", [0, 1], ids=["nowait", "memwait"])
def test_merlin_fuzz(request, mem_wait, imem_registered, cocotb_testcase,
                     test_level, description):
    """Pytest wrapper: generate+assemble the level's streams, then one
    Verilator build runs them all through the battery machinery."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    reset_addr = CASES[cocotb_testcase]

    test_name_plus_params = f"{cocotb_testcase}_{test_level}"
    if imem_registered:
        test_name_plus_params += "_regread"
    if mem_wait:
        test_name_plus_params += "_memwait"
    log_path = os.path.join(log_dir, f"{test_name_plus_params}.log")
    sim_build = sim_build_path(tests_dir, test_name_plus_params)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    results_path = os.path.join(log_dir, f"results_{test_name_plus_params}.xml")

    stream_dir, cell_seed = _build_streams(test_level, log_dir,
                                           test_name_plus_params)

    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path="projects/components/riscv-ip/merlin-rv32i/dv/filelists/merlin_tb.f",
    )

    extra_env = {
        "DUT": "merlin_tb_top",
        "LOG_PATH": log_path,
        "COCOTB_LOG_LEVEL": "INFO",
        "COCOTB_RESULTS_FILE": results_path,
        "MERLIN_FUZZ_DIR": str(stream_dir),
        "MERLIN_MEM_WAIT": str(mem_wait),
        **level_env(test_level, SEED=cell_seed),
    }

    compile_args = [
        "--trace", "--trace-structs", "--trace-depth", "99",
        "--timescale", "1ns/1ps",
        "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND",
    ]

    run(
        python_search=[tests_dir],
        verilog_sources=verilog_sources,
        includes=includes,
        toplevel="merlin_tb_top",
        module=module,
        testcase=cocotb_testcase,
        sim_build=sim_build,
        extra_env=extra_env,
        parameters={"RESET_ADDR": str(reset_addr),
                    "IMEM_REGISTERED": str(imem_registered)},
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True,
        compile_args=compile_args,
    )

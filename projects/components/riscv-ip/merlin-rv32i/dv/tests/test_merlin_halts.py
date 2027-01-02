# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_merlin_halts
# Purpose: every merlin_core halt cause, and reset in the middle of a
#          program.  Each halt case puts a store straight behind the faulting
#          instruction and requires that it never reaches memory.  The reset
#          sweep re-resets the core at every cycle of a load/store program and
#          requires the rerun to match the golden trace from beat 0.
#
# Documentation: projects/components/riscv-ip/merlin-rv32i/PRD.md
# Subsystem: riscv-ip/merlin-rv32i
#
# Author: sean galloway
# Created: 2027-01-01

"""merlin_core halt causes and mid-run reset."""

import os
import random
import sys
from pathlib import Path

import cocotb
import pytest
from cocotb.triggers import FallingEdge
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import level_env, reg_level_grid
from TBClasses.shared.utilities import get_paths, sim_build_path

_DV_DIR = str(Path(__file__).resolve().parents[1])
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.merlin.merlin_tb import (                         # noqa: E402
    MerlinTB,
    RandomMemWait,
    RV32IInterpreter,
    load_verilog_hex,
)

PROGRAMS_DIR = Path(__file__).resolve().parent / "programs"

SENTINEL_ADDR = 0x100
PROLOGUE = (0x10000093,      # addi x1, x0, 0x100
            0x05A00113)      # addi x2, x0, 0x5a
SENTINEL = 0x0020A023        # sw   x2, 0(x1)  -- must never execute
ECALL = 0x00000073

# name: (faulting instruction, halt cause)
FAULTS = {
    "illegal_zero": (0x00000000, 0xF),
    "illegal_ones": (0xFFFFFFFF, 0xF),
    "ebreak": (0x00100073, 0x2),
    "jal_misaligned": (0x0020006F, 0x3),       # jal  x0, .+2
    "jalr_misaligned": (0x00208067, 0x3),      # jalr x0, 2(x1)
    "branch_misaligned": (0x00000163, 0x3),    # beq  x0, x0, .+2
    "lw_misaligned": (0x0010A183, 0x4),        # lw   x3, 1(x1)
    "lh_misaligned": (0x00109183, 0x4),        # lh   x3, 1(x1)
    "sw_misaligned": (0x0020A123, 0x5),        # sw   x2, 2(x1)
    "sh_misaligned": (0x002090A3, 0x5),        # sh   x2, 1(x1)
}

RESET_PROGRAM = "ls_basic.hex"


def _wait():
    if not int(os.environ.get("MERLIN_MEM_WAIT", "0")):
        return None
    return RandomMemWait(int(os.environ.get("SEED") or 0))


@cocotb.test(timeout_time=10, timeout_unit="ms")
async def cocotb_test_merlin_halt_causes(dut):
    """Each cause: code, halt pc, trap beat, and nothing behind it runs."""
    tb = MerlinTB(dut)
    await tb.ensure_clock()
    failures = []
    # One generator across the cases: each program is only a few cycles, so a
    # generator per case could leave every one of them unstalled.
    wait = _wait()
    for name, (insn, cause) in FAULTS.items():
        image = list(PROLOGUE) + [insn, SENTINEL, ECALL]
        await tb.assert_reset()
        await tb.backdoor_load(dict(enumerate(image)))
        await tb.release_reset()
        # The sentinel store is watched like the tohost mailbox.
        await tb.run_to_halt(max_cycles=2000, post_halt_cycles=8,
                             watch_tohost=SENTINEL_ADDR, pulse_mem_wait=wait)
        try:
            tb.check_halt(expected_cause=cause,
                          expected_halt_pc=4 * len(PROLOGUE))
            tb.check_trap_beat()
            tb.check_order_sequence()
            tb.check_x0_rd_zero()
            assert len(tb.trace) == len(PROLOGUE) + 1, \
                f"{len(tb.trace)} beats retired"
            assert not tb.tohost_writes, \
                f"store behind the fault reached memory: {tb.tohost_writes}"
        except AssertionError as exc:
            failures.append(f"{name}: {exc}")
        else:
            dut._log.info(f"{name}: halt cause {cause:#x}, ok")
    assert not failures, "\n".join(failures)
    assert wait is None or wait.count > 0, "mem_wait never asserted"


@cocotb.test(timeout_time=100, timeout_unit="ms")
async def cocotb_test_merlin_reset_midrun(dut):
    """Reset after k cycles, for every k of the program, then run it again."""
    words = load_verilog_hex(PROGRAMS_DIR / RESET_PROGRAM)
    golden = RV32IInterpreter(words, reset_addr=0)
    golden.run()
    tb = MerlinTB(dut)
    await tb.ensure_clock()

    async def load_and_release():
        await tb.assert_reset()
        await tb.backdoor_load(words)
        await tb.release_reset()

    await load_and_release()
    await tb.run_to_halt(max_cycles=2000)
    length = tb.trace[-1]["cycle"] + 1
    wait = _wait()
    for k in range(1, length + 1):
        await load_and_release()
        for _ in range(k):
            await FallingEdge(dut.clk)
        await load_and_release()
        await tb.run_to_halt(max_cycles=2000, pulse_mem_wait=wait)
        tb.check_halt(expected_cause=golden.halt_cause,
                      expected_halt_pc=golden.halt_pc)
        tb.check_order_sequence()
        tb.check_trace(golden.trace)
    assert wait is None or wait.count > 0, "mem_wait never asserted"
    dut._log.info(f"reset at each of {length} cycles: rerun matches golden")


@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"merlin_halts {lvl}") for lvl in reg_level_grid()])
@pytest.mark.parametrize("cocotb_testcase", ["cocotb_test_merlin_halt_causes",
                                             "cocotb_test_merlin_reset_midrun"])
@pytest.mark.parametrize("imem_registered", [0, 1], ids=["comb", "regread"])
@pytest.mark.parametrize("mem_wait", [0, 1], ids=["nowait", "memwait"])
def test_merlin_halts(request, mem_wait, imem_registered, cocotb_testcase,
                      test_level, description):
    """Pytest wrapper: one Verilator build per cell."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})

    test_name_plus_params = f"{cocotb_testcase}_{test_level}"
    if imem_registered:
        test_name_plus_params += "_regread"
    if mem_wait:
        test_name_plus_params += "_memwait"
    cell_seed = os.environ.get("SEED") or str(random.randint(0, 100000))
    log_path = os.path.join(log_dir, f"{test_name_plus_params}.log")
    sim_build = sim_build_path(tests_dir, test_name_plus_params)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    results_path = os.path.join(log_dir, f"results_{test_name_plus_params}.xml")

    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path="projects/components/riscv-ip/merlin-rv32i/dv/filelists/merlin_tb.f",
    )

    run(
        python_search=[tests_dir],
        verilog_sources=verilog_sources,
        includes=includes,
        toplevel="merlin_tb_top",
        module=module,
        testcase=cocotb_testcase,
        sim_build=sim_build,
        extra_env={
            "DUT": "merlin_tb_top",
            "LOG_PATH": log_path,
            "COCOTB_LOG_LEVEL": "INFO",
            "COCOTB_RESULTS_FILE": results_path,
            "MERLIN_MEM_WAIT": str(mem_wait),
            **level_env(test_level, SEED=cell_seed),
        },
        parameters={"RESET_ADDR": "0",
                    "IMEM_REGISTERED": str(imem_registered)},
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True,
        compile_args=[
            "--trace", "--trace-structs", "--trace-depth", "99",
            "--timescale", "1ns/1ps",
            "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND",
        ],
    )

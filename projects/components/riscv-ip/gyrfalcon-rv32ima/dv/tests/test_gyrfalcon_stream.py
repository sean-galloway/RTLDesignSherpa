# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_gyrfalcon_stream
# Purpose: The random-stream test (PRD G18, TASK-001 stage 3): seeded
#          constrained-random RV32IM streams locked against spike at retire,
#          two retirements a cycle compared in order, on the dual-issue
#          build and the scalar A/B build (DISPATCH_W = COMMIT_W = 1).
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-30

"""gyrfalcon random streams (G18).

Each seed: generate a stream (``stream_gen``), run it to the tohost store,
apply the trace checks and the RVFI operand shadow, and lock the trace
against spike up to the tohost store.  Seeds are logged with every result;
``SEED`` moves the base.  At func and full, every other seed runs with
mem_wait asserted on a random 10% of cycles.

On the two-wide build the cell must also reach the stage-3 cases, counted
off internal signals on cycles that advance (``REQUIRED``), and it reports
IPC against the stream's retire count.  The scalar build's IPC is the A/B
figure for the book.
"""

import os
import random
import subprocess
import sys
from pathlib import Path

import cocotb
import pytest
from cocotb.triggers import FallingEdge, ReadOnly
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import level_env, reg_level_grid
from TBClasses.shared.utilities import get_paths, sim_build_path

_DV_DIR = str(Path(__file__).resolve().parents[1])
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.gyrfalcon.gyrfalcon_tb import GyrfalconTB, load_peregrine, peregrine_package  # noqa: E402
from tbclasses.gyrfalcon.stream_gen import generate                      # noqa: E402

peregrine_package()
from tbclasses.peregrine.mext_program import shadow_check                # noqa: E402

bat = load_peregrine("battery")
LINK_BASE = bat.LINK_BASE

TOOLCHAIN = os.environ.get("RISCV_TOOLCHAIN", "/mnt/data/tools/xpack-riscv-none-elf-gcc/bin")
SPIKE_ISA = "rv32im_zicsr_zifencei"
# (seeds, shapes per stream) per level.
PLAN = {"gate": (2, 150), "func": (8, 400), "full": (40, 600)}
CYCLES_PER_BLOCK = 120
MEM_WAIT_PERCENT = 10

# Stage-3 cases the two-wide cell must reach (summed over its seeds).
REQUIRED = ("dual_dispatch", "pair_bypass", "pair_waw", "dual_commit",
            "dual_store_commit", "alu_same_station", "fb_keep", "pair_mem_split")


def build_elf(source: str, work_dir: Path, name: str) -> Path:
    """Assemble and link a generated stream at LINK_BASE (-N: one segment)."""
    work_dir.mkdir(parents=True, exist_ok=True)
    asm, obj, elf = (work_dir / f"{name}{ext}" for ext in (".s", ".o", ".elf"))
    asm.write_text(source)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-as", "-march=rv32im_zicsr_zifencei",
                    "-mabi=ilp32", str(asm), "-o", str(obj)], check=True)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-ld", "--no-relax", "-N",
                    f"-Ttext=0x{LINK_BASE:x}", str(obj), "-o", str(elf)], check=True)
    return elf


class PairEvents:
    """Counts the stage-3 cases off internal signals, on cycles that advance."""

    def __init__(self, dut) -> None:
        self.dut = dut
        self.counts = {k: 0 for k in REQUIRED}
        self.enabled = False

    async def run(self) -> None:
        c = self.dut.u_gyrfalcon_core
        rn = c.u_rename
        while True:
            await FallingEdge(self.dut.clk)
            await ReadOnly()
            if not self.enabled or int(self.dut.mem_wait.value) or not int(self.dut.rst_n.value):
                continue
            fire = int(c.w_fire.value)
            both = fire == 3
            byp = (int(rn.w_byp1.value) | int(rn.w_byp2.value)) >> 1
            to0, to1 = int(c.w_to_alu0.value), int(c.w_to_alu1.value)
            dmem = int(c.d_mem.value)
            self.counts["dual_dispatch"] += both
            self.counts["pair_bypass"] += both and bool(byp & 1)
            self.counts["pair_waw"] += both and bool((int(rn.w_bypd.value) >> 1) & 1)
            self.counts["alu_same_station"] += both and (to0 == 3 or to1 == 3)
            # Slot 0 dispatched alone with slot 1 kept in the buffer.
            self.counts["fb_keep"] += fire == 1 and int(c.r_fb_v.value) == 3
            # Two memory operations in the pair: slot 0 goes alone.
            self.counts["pair_mem_split"] += fire == 1 and int(c.r_fb_v.value) == 3 and dmem == 3
            self.counts["dual_commit"] += int(c.c1_commit.value)
            self.counts["dual_store_commit"] += int(c.u_lsu.sq_commit.value) == 2


@cocotb.test(timeout_time=6000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_stream(dut):
    """Random streams: trace checks, RVFI shadow, spike lockstep, stage-3 cases."""
    level = os.environ.get("TEST_LEVEL", "gate")
    width = int(os.environ.get("WIDTH", "2"))
    base = int(os.environ.get("SEED", "1"))
    seeds, blocks = PLAN[level]
    work_dir = Path(os.path.dirname(os.environ.get("LOG_PATH", "."))) / f"stream_w{width}_{level}"

    tb = GyrfalconTB(dut, reset_addr=LINK_BASE)
    await tb.ensure_clock()
    ev = PairEvents(dut)
    cocotb.start_soon(ev.run())
    tot_retired = tot_cycles = 0

    for n in range(seeds):
        seed = base * 1000 + n
        stream = generate(seed, blocks)
        elf = build_elf(stream.text, work_dir, f"stream_{seed}")
        entry, symbols = bat.read_elf32(elf)
        stalls = level != "gate" and n % 2 == 1
        rng = random.Random(seed)
        driver = (lambda _d, _c: rng.randrange(100) < MEM_WAIT_PERCENT) if stalls else None
        tag = f"seed {seed} (width {width}, {level}{', mem_wait' if stalls else ''})"

        await tb.assert_reset()
        await tb.backdoor_load(bat.elf_image(elf))
        await tb.release_reset()
        ev.enabled = True
        try:
            value = await tb.run_to_tohost(symbols["tohost"],
                                           max_cycles=CYCLES_PER_BLOCK * blocks + 5000,
                                           mem_wait_driver=driver)
        except AssertionError:
            dut._log.error(f"{tag}: no tohost; program {elf}")
            raise
        ev.enabled = False
        assert value == 1, f"{tag}: tohost=0x{value:x}"
        tb.check_order_sequence()
        tb.check_x0_rd_zero()
        tb.check_trap_beats()
        tb.check_mem_side_effects()
        counts = shadow_check(tb.trace)

        th = symbols["tohost"] & ~0x3
        last = max(i for i, b in enumerate(tb.trace)
                   if b["mem_wmask"] and (b["mem_addr"] & ~0x3) == th)
        log_path = work_dir / f"spike_{seed}.log"
        rc = bat.run_spike(SPIKE_ISA, elf, log_path)
        assert rc == 0, f"{tag}: spike rc={rc}"
        errors = bat.lockstep(tb.trace[:last + 1], entry, bat.parse_spike_log(log_path))
        assert not errors, f"{tag}: lockstep: " + "; ".join(errors[:5])

        trace = tb.trace[:last + 1]
        cycles = trace[-1]["cycle"] - trace[0]["cycle"] + 1
        pairs = sum(1 for i in range(1, len(trace)) if trace[i]["cycle"] == trace[i - 1]["cycle"])
        tot_retired += len(trace)
        tot_cycles += cycles
        dut._log.info(f"{tag}: {len(trace)} retired ({pairs} in commit pairs) in {cycles} "
                      f"cycles, IPC {len(trace) / cycles:.3f}; {counts['operands']} operands "
                      f"checked; shapes {stream.shapes}")

    summary = (f"stream width {width} {level} seeds {base * 1000}..{base * 1000 + seeds - 1}: "
               f"{tot_retired} retired in {tot_cycles} cycles, IPC {tot_retired / tot_cycles:.3f}; "
               f"events {ev.counts}")
    dut._log.info(summary)
    (work_dir / "summary.txt").write_text(summary + "\n")
    if width == 2:
        missing = [k for k in REQUIRED if ev.counts[k] == 0]
        assert not missing, f"never reached {missing} (counts {ev.counts})"


@pytest.mark.parametrize("width", [2, 1])
@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"gyrfalcon_stream {lvl}") for lvl in reg_level_grid()])
def test_gyrfalcon_stream(request, test_level, description, width):
    """Pytest wrapper: one Verilator build per (level, width) cell."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    testcase = "cocotb_test_gyrfalcon_stream"
    name = f"{testcase}_w{width}_{test_level}"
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
        testcase=testcase,
        sim_build=sim_build,
        extra_env={
            "DUT": "gyrfalcon_tb_top",
            "LOG_PATH": log_path,
            "WIDTH": str(width),
            "COCOTB_LOG_LEVEL": "INFO",
            "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{name}.xml"),
            **level_env(test_level),
        },
        parameters={"RESET_ADDR": str(LINK_BASE), "DISPATCH_W": str(width),
                    "COMMIT_W": str(width)},
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True,
        compile_args=["--trace", "--trace-structs", "--timescale", "1ns/1ps",
                      "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND"],
    )

# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_gyrfalcon_mext
# Purpose: gyrfalcon's M-unit stress (TASK-001 stage 2): peregrine's
#          generated M hazard programs and timer-interrupt source, unchanged
#          (PRD section 5), on both multiply builds, plus the out-of-order
#          cases the stage-2 gate names, counted off internal signals:
#          younger work completing while the divider is busy, a flush
#          while it is busy, and back-to-back multiplies in the pipelined
#          multiplier.
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-29

"""gyrfalcon M-extension stress (TASK-001 stage 2).

Variants per build (MUL_DSP 0 and 1), as peregrine's:

* ``lockstep``: no interrupts; the trace is locked against spike's.
* ``irq``: the machine timer re-raises 3-40 cycles after each acknowledge,
  often faster than a divide; an interrupted M instruction re-executes, and
  the instruction after an mret cannot be interrupted (the progress rule).
* ``irq+mem_wait`` (func and full): the same with 10 % random mem_wait.

Required events (summed over the variants, on cycles that advance):

* ``div_overlap``: a completion of an instruction younger than the divider's
  op while the divider is busy -- independent work executes past it;
* ``flush_div_busy``: a flush (trap, interrupt or mispredict) while the
  divider is busy -- it is cancelled;
* ``mul_b2b`` (MUL_DSP = 1): the product register valid two cycles running,
  a multiply issued every cycle.

``cocotb_test_gyrfalcon_mext_latency``: K back-to-back divides per pass
under the timer; every interrupt's latency (raise to trap beat) is
bounded.  An interrupt is taken on the ROB head whether or not it is done,
so the bound is the pipeline plus one M instruction only after an mret.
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

from tbclasses.gyrfalcon.builds import BUILDS  # noqa: E402
from tbclasses.gyrfalcon.gyrfalcon_tb import core_held, core_of, tb_class  # noqa: E402
from tbclasses.gyrfalcon.gyrfalcon_tb import load_peregrine, peregrine_package  # noqa: E402

peregrine_package()
from tbclasses.peregrine.csr_shadow import TrapCsrShadow                 # noqa: E402
from tbclasses.peregrine.mext_program import (generate, is_m_insn,      # noqa: E402
                                              latency_program, shadow_check)

bat = load_peregrine("battery")
LINK_BASE = bat.LINK_BASE

TOOLCHAIN = os.environ.get("RISCV_TOOLCHAIN", "/mnt/data/tools/xpack-riscv-none-elf-gcc/bin")
SPIKE_ISA = "rv32im_zicsr_zifencei"
BLOCKS = {"gate": 60, "func": 400, "full": 2000}
CYCLES_PER_BLOCK = 160
IRQ_DELAY = (3, 40)
MEM_WAIT_PERCENT = 10
LAT_K = 8
LAT_ITERS = {"gate": 30, "func": 120, "full": 400}
LAT_DELAY = (3, 120)
# The latency bound (PRD 4.7): the pin to the head trap, plus one divide when
# the head is the instruction after an mret (not interruptible, the progress
# rule), plus that instruction's refetch in the flush-recovery build.  From the
# mret's retirement to the trap is 50 cycles; measured worst 49 over six
# RDS_SEED_BASE values at FULL (2027-01-01), 38 at gate.
LAT_BOUND = 50


def build_elf(source: str, work_dir: Path, name: str) -> Path:
    """Assemble and link a generated program at LINK_BASE (-N: one segment)."""
    work_dir.mkdir(parents=True, exist_ok=True)
    asm, obj, elf = (work_dir / f"{name}{ext}" for ext in (".s", ".o", ".elf"))
    asm.write_text(source)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-as", "-march=rv32im_zicsr",
                    "-mabi=ilp32", str(asm), "-o", str(obj)], check=True)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-ld", "--no-relax", "-N",
                    f"-Ttext=0x{LINK_BASE:x}", str(obj), "-o", str(elf)], check=True)
    return elf


class TimerSource:
    """Machine timer re-raised a random delay after each acknowledge
    (peregrine's source: registered, applied from the next falling edge)."""

    def __init__(self, ack_addr: int, rng: random.Random, delay: tuple = IRQ_DELAY) -> None:
        self.ack_addr = ack_addr
        self.rng = rng
        self.delay = delay
        self.mtip = 0
        self.raise_at = rng.randint(*delay)
        self.raise_cycles = []

    def __call__(self, dut, cycle, trace):
        if int(dut.dmem_req.value) and int(dut.dmem_wstrb.value) and \
                int(dut.dmem_addr.value) == self.ack_addr:
            self.mtip = 0
            self.raise_at = cycle + self.rng.randint(*self.delay)
        if not self.mtip and self.raise_at is not None and cycle >= self.raise_at:
            self.mtip = 1
            self.raise_at = None
            self.raise_cycles.append(cycle + 1)
        return (0, self.mtip, 0)


class MEvents:
    """Counts the stage-2 out-of-order cases off internal signals."""

    KEYS = ("div_overlap", "flush_div_busy", "mul_b2b")

    def __init__(self, dut) -> None:
        self.dut = dut
        self.counts = {k: 0 for k in self.KEYS}
        self.enabled = False

    async def run(self) -> None:
        c = core_of(self.dut)
        rw, n = 5, 32
        prev_m2 = 0
        while True:
            await FallingEdge(self.dut.clk)
            await ReadOnly()
            if not self.enabled or core_held(self.dut) or not int(self.dut.rst_n.value):
                prev_m2 = 0
                continue
            busy = not int(c.mdu_idle.value) and not int(c.mdu_done.value)
            m2 = int(c.r_m2_valid.value)
            if busy:
                head = int(c.rob_head_idx.value)
                age_div = (int(c.r_md_rob.value) - head) % n
                valid, idx = int(c.cmp_valid.value), int(c.cmp_idx.value)
                for p in range(3):
                    i = (idx >> (rw * p)) & (n - 1)
                    if (valid >> p) & 1 and (i - head) % n > age_div:
                        self.counts["div_overlap"] += 1
                        break
                if int(c.w_flush.value):
                    self.counts["flush_div_busy"] += 1
            if m2 and prev_m2:
                self.counts["mul_b2b"] += 1
            prev_m2 = m2


def _common_checks(tb, label):
    tb.check_order_sequence()
    tb.check_x0_rd_zero()
    tb.check_trap_beats()
    tb.check_mem_side_effects()
    counts = shadow_check(tb.trace)
    counts["csr"] = TrapCsrShadow().check(tb.trace)
    for k, b in enumerate(tb.trace):
        if b["trap"] and (b["trap_cause"] >> 31):
            assert any(nb["pc"] == b["pc"] and not (nb["trap"] and nb["trap_cause"] >> 31)
                       for nb in tb.trace[k + 1:]), \
                f"{label}: interrupted pc 0x{b['pc']:x} never re-executed"
    return counts


@cocotb.test(timeout_time=3000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_mext(dut):
    """Generated M hazard programs: register compare, RVFI shadow, lockstep, irqs."""
    level = os.environ.get("TEST_LEVEL", "gate")
    mul_dsp = os.environ.get("MUL_DSP", "1")
    seed = int(os.environ.get("SEED", "1"))
    work_dir = Path(os.path.dirname(os.environ.get("LOG_PATH", "."))) / f"mext_{os.environ['BUILD']}_{os.environ['RECOVERY']}_dsp{mul_dsp}_{level}"
    program = generate(seed, BLOCKS[level])
    elf = build_elf(program.text, work_dir, "mext")
    entry, symbols = bat.read_elf32(elf)
    image = bat.elf_image(elf)
    max_cycles = CYCLES_PER_BLOCK * BLOCKS[level] + 5000
    dut._log.info(f"mext (MUL_DSP={mul_dsp}, {level}, seed {seed}): "
                  f"{BLOCKS[level]} blocks, {program.m_count} M instructions, "
                  f"shapes {program.shapes}")

    tb = tb_class(dut)(dut, reset_addr=LINK_BASE)
    await tb.ensure_clock()
    ev = MEvents(dut)
    cocotb.start_soon(ev.run())
    rng = random.Random(seed)

    variants = [("lockstep", False, None), ("irq", True, None)]
    if level != "gate":
        variants.append(("irq+mem_wait", True,
                         lambda d, c: rng.randrange(100) < MEM_WAIT_PERCENT))

    for label, irqs, mem_wait in variants:
        words = dict(image)
        words[symbols["irq_enable"] >> 2] = 1 if irqs else 0
        source = TimerSource(symbols["irq_ack"], rng) if irqs else None
        await tb.assert_reset()
        await tb.backdoor_load(words)
        await tb.release_reset()
        ev.enabled = True
        try:
            value = await tb.run_to_tohost(symbols["tohost"], max_cycles=max_cycles,
                                           irq_driver=source, mem_wait_driver=mem_wait)
        except AssertionError:
            for b in tb.trace[-16:]:
                dut._log.error(f"{label}: cycle {b['cycle']} pc=0x{b['pc']:08x} "
                               f"insn=0x{b['insn']:08x} trap={b['trap']} "
                               f"cause=0x{b['trap_cause']:x} -> 0x{b['pc_wdata']:08x}")
            raise
        ev.enabled = False
        assert value == 1, (f"{label}: register x{value >> 1} differs from the "
                            f"generator's model")
        counts = _common_checks(tb, label)
        retired = len(tb.trace)
        cycles = tb.trace[-1]["cycle"] + 1
        irq_beats = [b for b in tb.trace if b["trap"] and (b["trap_cause"] >> 31)]
        on_m = sum(1 for b in irq_beats if is_m_insn(b["insn"]))
        dut._log.info(f"{label}: {retired} retired in {cycles} cycles "
                      f"(CPI {cycles / retired:.3f}); {counts['operands']} operands and "
                      f"{counts['m_results']} M results checked against the RVFI shadow; "
                      f"interrupts {len(irq_beats)} (on an M instruction: {on_m}); "
                      f"shadow trap CSRs {counts['csr']}; events so far {ev.counts}")
        assert counts["m_results"] >= program.m_count // 2, \
            f"{label}: only {counts['m_results']} M results checked"
        if label == "lockstep":
            # Lock up to and including the tohost store (spike exits there).
            th = symbols["tohost"] & ~0x3
            last = max(i for i, b in enumerate(tb.trace)
                       if b["mem_wmask"] and (b["mem_addr"] & ~0x3) == th)
            log_path = work_dir / "spike_mext.log"
            rc = bat.run_spike(SPIKE_ISA, elf, log_path)
            assert rc == 0, f"spike rc={rc} on the generated program"
            errors = bat.lockstep(tb.trace[:last + 1], entry, bat.parse_spike_log(log_path))
            assert not errors, "lockstep: " + "; ".join(errors)
        else:
            assert len(irq_beats) >= 8, f"{label}: only {len(irq_beats)} interrupts"
            assert on_m >= 3, f"{label}: only {on_m} interrupts taken on an M instruction"
            assert counts["csr"]["mepc_reads"] >= len(irq_beats) // 2, \
                f"{label}: the shadow model checked {counts['csr']['mepc_reads']} mepc reads"

    required = ["div_overlap", "flush_div_busy"] + (["mul_b2b"] if mul_dsp == "1" else [])
    missing = [k for k in required if ev.counts[k] == 0]
    assert not missing, f"never reached {missing} (counts {ev.counts})"


@cocotb.test(timeout_time=3000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_mext_latency(dut):
    """Back-to-back divides under the timer: interrupt latency stays bounded."""
    level = os.environ.get("TEST_LEVEL", "gate")
    mul_dsp = os.environ.get("MUL_DSP", "1")
    seed = int(os.environ.get("SEED", "1"))
    work_dir = Path(os.path.dirname(os.environ.get("LOG_PATH", "."))) / \
        f"mext_lat_{os.environ['BUILD']}_{os.environ['RECOVERY']}_dsp{mul_dsp}_{level}"
    iters = LAT_ITERS[level]
    elf = build_elf(latency_program(LAT_K, iters), work_dir, "mext_lat")
    _, symbols = bat.read_elf32(elf)
    tb = tb_class(dut)(dut, reset_addr=LINK_BASE)
    await tb.ensure_clock()
    rng = random.Random(seed)
    source = TimerSource(symbols["irq_ack"], rng, delay=LAT_DELAY)
    await tb.assert_reset()
    await tb.backdoor_load(dict(bat.elf_image(elf)))
    await tb.release_reset()
    value = await tb.run_to_tohost(symbols["tohost"],
                                   max_cycles=iters * LAT_K * 80 + 5000,
                                   irq_driver=source)
    assert value == 1, f"latency: a quotient differs (tohost {value})"
    counts = _common_checks(tb, "latency")
    irq_beats = [b for b in tb.trace if b["trap"] and (b["trap_cause"] >> 31)]
    lat = [b["cycle"] - r for b, r in zip(irq_beats, source.raise_cycles)]
    on_m = sum(1 for b in irq_beats if is_m_insn(b["insn"]))
    divs = sum(1 for b in tb.trace if not b["trap"] and is_m_insn(b["insn"]))
    dut._log.info(f"latency (MUL_DSP={mul_dsp}, {level}): {len(irq_beats)} interrupts "
                  f"({on_m} on a divide), {divs} divides retired; latency min "
                  f"{min(lat)} max {max(lat)} mean {sum(lat) / len(lat):.1f} cycles; "
                  f"shadow trap CSRs {counts['csr']}")
    assert divs == iters * LAT_K, f"latency: {divs} divides retired, {iters * LAT_K} issued"
    assert len(irq_beats) >= iters // 2, f"latency: only {len(irq_beats)} interrupts"
    assert on_m >= len(irq_beats) // 2, f"latency: only {on_m} interrupts on a divide"
    assert counts["csr"]["mepc_reads"] == len(irq_beats), \
        f"latency: {counts['csr']['mepc_reads']} mepc reads for {len(irq_beats)} interrupts"
    assert max(lat) <= LAT_BOUND, \
        f"latency: worst {max(lat)} cycles exceeds the bound {LAT_BOUND}"


# Recovery builds (stage 4, G8: identical batteries in both modes):
# name -> RECOVERY_MODE.
RECOVERY = {"ckpt": 1, "flush": 0}


def _mext_run(test_level, mul_dsp, testcase, recovery, build):
    """One Verilator build per (build, test, level, MUL_DSP) cell."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    toplevel, filelist = BUILDS[build]
    name = f"{testcase}_{build}_dsp{mul_dsp}_{recovery}_{test_level}"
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
        testcase=testcase,
        sim_build=sim_build,
        extra_env={
            "DUT": toplevel,
            "BUILD": build,
            "LOG_PATH": log_path,
            "MUL_DSP": str(mul_dsp),
            "RECOVERY": recovery,
            "COCOTB_LOG_LEVEL": "INFO",
            "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{name}.xml"),
            **level_env(test_level),
        },
        parameters={"RESET_ADDR": str(LINK_BASE), "MUL_DSP": str(mul_dsp),
                    "RECOVERY_MODE": str(RECOVERY[recovery])},
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True,
        compile_args=["--trace", "--trace-structs", "--timescale", "1ns/1ps",
                      "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND"],
    )


@pytest.mark.parametrize("mul_dsp", [0, 1])
@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"gyrfalcon_mext_latency {lvl}") for lvl in reg_level_grid()])
@pytest.mark.parametrize("recovery", list(RECOVERY))
@pytest.mark.parametrize("build", list(BUILDS))
def test_gyrfalcon_mext_latency(request, test_level, description, mul_dsp, recovery, build):
    """Pytest wrapper: the interrupt-latency test."""
    _mext_run(test_level, mul_dsp, "cocotb_test_gyrfalcon_mext_latency", recovery, build)


@pytest.mark.parametrize("mul_dsp", [0, 1])
@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"gyrfalcon_mext {lvl}") for lvl in reg_level_grid()])
@pytest.mark.parametrize("recovery", list(RECOVERY))
@pytest.mark.parametrize("build", list(BUILDS))
def test_gyrfalcon_mext(request, test_level, description, mul_dsp, recovery, build):
    """Pytest wrapper: one Verilator build per (build, level, MUL_DSP) cell."""
    _mext_run(test_level, mul_dsp, "cocotb_test_gyrfalcon_mext", recovery, build)

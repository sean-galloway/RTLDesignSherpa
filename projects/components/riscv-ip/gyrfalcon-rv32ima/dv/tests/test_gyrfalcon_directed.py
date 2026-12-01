# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_gyrfalcon_directed
# Purpose: gyrfalcon's directed suites (TASK-001, PRD §5): rename
#          (rename_basic.s) and memory (mem_basic.s), stage 1; the M unit
#          (m_basic.s, both multiply builds), stage 2; gyrfalcon-A (a_basic.s,
#          a_align.s, a_resv.s; A_EXT = 1), stage 6.  Each program checks
#          its own results (tohost == 1), is locked against spike (a_resv.s
#          excepted: spike's reservation rule is not the core's), and must
#          have reached the machine states it was written for: the TB
#          counts them off internal signals and fails a run that never got
#          there, so a test cannot pass by not exercising its case.
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-29

"""gyrfalcon directed suites (stages 1, 2 and 6).

Levels: gate runs each program once with no memory stalls; func adds a run
with mem_wait asserted on a random 10% of cycles; full adds three more
seeds at 25%.  Every run: tohost == 1, the RVFI trace checks, spike
lockstep, and the program's required events (``REQUIRED``) each seen at
least once in a cycle that advanced.  The stalled runs need the events
too: a stall must not hide the case.

The A programs also need the retired A-op kinds ``check_atomics`` counted
(``REQUIRED_A``), and the ones that trap exactly their traps (``TRAPS``):
every other program takes none.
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
from tbclasses.gyrfalcon.gyrfalcon_tb import core_held, core_of, tb_class, younger_done  # noqa: E402
from tbclasses.gyrfalcon.gyrfalcon_tb import load_peregrine                # noqa: E402

bat = load_peregrine("battery")

PROGRAMS = Path(__file__).resolve().parent / "programs"
TOOLCHAIN = os.environ.get("RISCV_TOOLCHAIN", "/mnt/data/tools/xpack-riscv-none-elf-gcc/bin")
# misa.M = 1 from stage 2; misa.A = 1 on gyrfalcon-A (A_EXT = 1).
def spike_isa() -> str:
    return "rv32ima_zicsr_zifencei" if os.environ.get("A_EXT") == "1" else "rv32im_zicsr_zifencei"

# Events each program must reach.
REQUIRED = {
    "rename_basic": ("rob_full_free_empty", "ooo_complete"),
    "mem_basic": ("forward", "replay", "addr_wait", "sq_full", "mispredict", "ooo_complete"),
    # m_collide needs the pipelined multiplier; the iterative build checks
    # the rest (the sweep's multiplies then wait behind the divide).
    "m_basic": ("div_overlap", "cancel_div_busy", "alu0_hold", "ooo_complete"),
    "m_basic_dsp1": ("m_collide", "mul_b2b"),
    # gyrfalcon-A: an A op waiting at the head for older stores to drain;
    # an A op on a wrong path removed before it executed (dropped from the
    # fetch buffer, or dispatched and killed by a flush or restore); a load
    # held behind an A op; younger work completing while an A op is in
    # flight.  On the cached build an A op's access also waits on the D$.
    "a_basic": ("a_drain_wait", "a_wrong_path", "a_ld_block", "a_overlap", "a_ld_older_gen"),
    "a_basic_sys": ("a_rsp_wait",),
    "a_align": (),
    "a_resv": (),
}

# gyrfalcon-A: the retired A-op kinds each program must show (check_atomics'
# counts, at least this many).
_AMOS = ("amoadd", "amoswap", "amoxor", "amoand", "amoor", "amomin", "amomax",
         "amominu", "amomaxu")
REQUIRED_A = {
    "a_basic": {**{k: 1 for k in _AMOS}, "lr": 1, "sc_ok": 1, "sc_fail": 1, "aqrl": 1},
    "a_align": {"amoadd": 1, "lr": 1},
    "a_resv": {"sc_ok": 2, "sc_fail": 5, "lr": 7},
}
# The traps a program must take, exactly: mcause -> count.  Every other
# program takes none.
TRAPS = {
    "a_align": {4: 1, 6: 4, 2: 4},
    "a_resv": {11: 3, 2: 1, 4: 1},
}
# Not locked against spike: spike clears a reservation only on an SC (and
# at its hart interleave), the core on any trap and mret (PRD §4.9).
NO_SPIKE = {"a_resv"}

# (mem_wait percent, seed) runs per level.
RUNS = {
    "gate": [(0, 0)],
    "func": [(0, 0), (10, 1)],
    "full": [(0, 0), (10, 1), (25, 2), (25, 3), (25, 4)],
}


def build_elf(name: str, work_dir: Path) -> Path:
    """Assemble and link programs/<name>.s at the battery's LINK_BASE."""
    work_dir.mkdir(parents=True, exist_ok=True)
    obj = work_dir / f"{name}.o"
    elf = work_dir / f"{name}.elf"
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-as", "-march=rv32ima_zicsr_zifencei",
                    "-mabi=ilp32", str(PROGRAMS / f"{name}.s"), "-o", str(obj)], check=True)
    # --no-relax: gp is the test number, not a global pointer.  -N: one
    # loadable segment starting at the text, so the ELF headers are not
    # loaded below LINK_BASE (outside spike's memory, and aliased in the TB's).
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-ld", "--no-relax", "-N",
                    f"-Ttext=0x{bat.LINK_BASE:x}", str(obj), "-o", str(elf)], check=True)
    return elf


class EventCounter:
    """Counts machine states off internal signals, on cycles that advance."""

    def __init__(self, dut) -> None:
        self.dut = dut
        self.core = core_of(dut)
        self.counts = {}
        self.enabled = False

    def reset(self) -> None:
        self.counts = {k: 0 for k in ("rob_full_free_empty", "ooo_complete", "forward",
                                      "replay", "addr_wait", "sq_full", "mispredict",
                                      "div_overlap", "cancel_div_busy", "alu0_hold",
                                      "m_collide", "mul_b2b", "a_drain_wait",
                                      "a_wrong_path", "a_rsp_wait", "a_ld_block",
                                      "a_overlap", "a_ld_older_gen")}
        self._prev_m2 = 0

    def _bump(self, key: str, hit: bool) -> None:
        if hit:
            self.counts[key] += 1

    async def run(self) -> None:
        c = self.core
        rw = int(c.RW.value) if hasattr(c, "RW") else 5
        while True:
            await FallingEdge(self.dut.clk)
            await ReadOnly()
            if not self.enabled or core_held(self.dut) or not int(self.dut.rst_n.value):
                continue
            self._bump("rob_full_free_empty",
                       int(c.u_rob.free_cnt.value) == 0 and int(c.u_rename.free_cnt.value) == 0)
            self._bump("forward", bool(int(c.u_lsu.w_ld_fwd.value)))
            self._bump("replay", bool(int(c.u_lsu.w_ld_replay.value)))
            self._bump("addr_wait", int(c.u_lsu.w_addr_wait.value) != 0)
            self._bump("sq_full", bool(int(c.u_lsu.sq_full.value)))
            self._bump("mispredict", bool(int(c.rvfi_valid.value) & 1) and
                       bool(int(c.rvfi_bp_mispredict.value) & 1))
            # A completion to an entry that is not the head while the head
            # is not done: execution out of program order.
            head = int(c.rob_head_idx.value)
            head_done = int(c.h_done.value)
            valid = int(c.cmp_valid.value)
            idx = int(c.cmp_idx.value)
            for p in range(3):
                if (valid >> p) & 1 and ((idx >> (rw * p)) & ((1 << rw) - 1)) != head \
                        and not head_done:
                    self.counts["ooo_complete"] += 1
                    break
            # The M unit (stage 2): younger work completing while the
            # divider is busy; the divider cancelled while busy (a flush, or
            # under CKPT_RESTORE the restore that kills a younger divide);
            # ALU0 yielding CDB0;
            # the multiplier and the divider's result in the same cycle;
            # back-to-back products.
            n = 1 << rw
            busy = not int(c.mdu_idle.value) and not int(c.mdu_done.value)
            m2 = int(c.r_m2_valid.value)
            if busy:
                age_div = (int(c.r_md_rob.value) - head) % n
                for p in range(3):
                    i = (idx >> (rw * p)) & (n - 1)
                    if (valid >> p) & 1 and (i - head) % n > age_div:
                        self.counts["div_overlap"] += 1
                        break
                self._bump("cancel_div_busy", bool(int(c.u_mdu.cancel.value)))
            self._bump("alu0_hold", bool(int(c.g_alu[0].w_hold.value)))
            self._bump("m_collide", bool(m2) and bool(int(c.mdu_done.value)))
            self._bump("mul_b2b", bool(m2) and bool(self._prev_m2))
            self._prev_m2 = m2
            # gyrfalcon-A (A_EXT builds only)
            if hasattr(c, "g_amo"):
                st = int(c.g_amo.r_st.value)
                self._bump("a_drain_wait", bool(int(c.h_amo.value)) and st == 0 and
                           not int(c.sq_drained.value))
                self._bump("a_rsp_wait", bool(int(c.g_amo.r_acc.value)) and
                           not int(c.g_amo.w_rsp.value))
                fb_v = int(c.r_fb_v.value)
                fb_i = int(c.r_fb_insn.value)
                drop = int(c.w_flush.value) or int(c.w_rs_v.value) or \
                    int(c.w_dec_redirect.value)
                fire = int(c.w_fire.value)
                fb_drop = any((fb_v >> k) & 1 and not (fire >> k) & 1 and drop and
                              ((fb_i >> (32 * k)) & 0x7F) == 0x2F for k in range(2))
                self._bump("a_wrong_path", fb_drop or bool(int(c.g_amo.w_a_kill.value)))
                self._bump("a_ld_block", (int(c.ls_a_blk.value) & int(c.ls_ent_valid.value)) != 0)
                self._bump("a_overlap", younger_done(c, rw))
                # a load held behind an earlier A op waiting while a later one
                # is in flight (the generation bit's case)
                self._bump("a_ld_older_gen",
                           (int(c.ls_a_old.value) & int(c.ls_ent_valid.value)) != 0)
            if os.environ.get("DBG_M") and (m2 or int(c.mdu_done.value)):
                self.dut._log.info(f"DBG t={cocotb.utils.get_sim_time('ns')} m2={m2} done={int(c.mdu_done.value)} gp={int(c.u_prf.r_mem[0].value) if False else 0}")


async def _run_program(dut, tb, ev, name, elf, work_dir, pct, seed) -> str:
    entry, symbols = bat.read_elf32(elf)
    rng = random.Random(seed)
    await tb.assert_reset()
    await tb.backdoor_load(bat.elf_image(elf))
    await tb.release_reset()
    ev.reset()
    ev.enabled = True
    driver = (lambda _d, _c: rng.randrange(100) < pct) if pct else None
    value = await tb.run_to_tohost(symbols["tohost"], max_cycles=200_000,
                                   mem_wait_driver=driver)
    ev.enabled = False
    tag = f"{name} mem_wait={pct}% seed={seed}"
    assert value == 1, f"{tag}: tohost=0x{value:x} (failing test {value >> 1})"
    tb.check_order_sequence()
    tb.check_x0_rd_zero()
    tb.check_trap_beats()
    tb.check_mem_side_effects()
    traps: dict = {}
    for b in tb.trace:
        if b["trap"]:
            traps[b["trap_cause"]] = traps.get(b["trap_cause"], 0) + 1
    assert traps == TRAPS.get(name, {}), \
        f"{tag}: traps by mcause {traps}, want {TRAPS.get(name, {})}"
    short = [f"{k} {tb.atomic_counts.get(k, 0)} < {n}"
             for k, n in REQUIRED_A.get(name, {}).items() if tb.atomic_counts.get(k, 0) < n]
    assert not short, f"{tag}: A ops retired {tb.atomic_counts}: {short}"
    if name not in NO_SPIKE:
        log_path = work_dir / f"spike_{name}.log"
        if not log_path.exists():
            rc = bat.run_spike(spike_isa(), elf, log_path)
            assert rc == 0, f"{name}: spike rc={rc}"
        # Lock up to and including the retired store to tohost: spike exits
        # on that write, while the core retires a few passes of the spin
        # after it before the TB stops.
        th = symbols["tohost"] & ~0x3
        last = max(i for i, b in enumerate(tb.trace)
                   if b["mem_wmask"] and (b["mem_addr"] & ~0x3) == th)
        errors = bat.lockstep(tb.trace[:last + 1], entry, bat.parse_spike_log(log_path))
        assert not errors, f"{tag}: lockstep: " + "; ".join(errors)
    required = REQUIRED[name] + REQUIRED.get(f"{name}_dsp{os.environ.get('MUL_DSP', '1')}", ()) + \
        REQUIRED.get(f"{name}_{os.environ['BUILD']}", ())
    missing = [k for k in required if ev.counts[k] == 0]
    assert not missing, f"{tag}: never reached {missing} (counts {ev.counts})"
    cycles = tb.trace[-1]["cycle"] + 1
    return (f"{tag}: PASS, {len(tb.trace)} retired in {cycles} cycles, "
            f"events {ev.counts}" + (f", A ops {tb.atomic_counts}" if tb.atomic_counts else ""))


async def _directed(dut, name):
    level = os.environ.get("TEST_LEVEL", "func")
    dsp = os.environ.get("MUL_DSP", "1")
    work_dir = Path(os.path.dirname(os.environ.get("LOG_PATH", "."))) / \
        f"directed_{name}_{os.environ['BUILD']}_{os.environ['RECOVERY']}_dsp{dsp}" \
        f"_a{os.environ['A_EXT']}_{level}"
    elf = build_elf(name, work_dir)
    tb = tb_class(dut)(dut, reset_addr=bat.LINK_BASE)
    await tb.ensure_clock()
    ev = EventCounter(dut)
    ev.reset()
    cocotb.start_soon(ev.run())
    for pct, seed in RUNS[level]:
        dut._log.info(await _run_program(dut, tb, ev, name, elf, work_dir, pct, seed))


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_rename(dut):
    """Rename: WAW, WAR, x0, chains, free-list exhaustion."""
    await _directed(dut, "rename_basic")


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_mem(dut):
    """Memory: forwarding, partial overlap, unknown store address, buffer full, fence, squash."""
    await _directed(dut, "mem_basic")


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_m(dut):
    """M unit: work past a busy divide, back-to-back multiplies, the CDB0 collision, cancel."""
    await _directed(dut, "m_basic")


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_a_basic(dut):
    """gyrfalcon-A: the AMOs, LR / SC, the reservation, drain wait, wrong path, aq / rl."""
    await _directed(dut, "a_basic")


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_a_align(dut):
    """gyrfalcon-A: misaligned LR (cause 4), SC and AMOs (cause 6)."""
    await _directed(dut, "a_align")


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_a_resv(dut):
    """gyrfalcon-A: an SC after a trap or an mret fails (no spike: its rule differs)."""
    await _directed(dut, "a_resv")


# (program, MUL_DSP, A_EXT): m_basic on both multiply builds; the A
# programs on gyrfalcon-A.
CASES = [("cocotb_test_gyrfalcon_rename", 1, 0), ("cocotb_test_gyrfalcon_mem", 1, 0),
         ("cocotb_test_gyrfalcon_m", 0, 0), ("cocotb_test_gyrfalcon_m", 1, 0),
         ("cocotb_test_gyrfalcon_a_basic", 1, 1), ("cocotb_test_gyrfalcon_a_align", 1, 1),
         ("cocotb_test_gyrfalcon_a_resv", 1, 1)]


# Recovery builds (stage 4, G8: identical batteries in both modes):
# name -> RECOVERY_MODE.
RECOVERY = {"ckpt": 1, "flush": 0}


@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"gyrfalcon_directed {lvl}") for lvl in reg_level_grid()])
@pytest.mark.parametrize("cocotb_testcase, mul_dsp, a_ext", CASES,
                         ids=[f"{c[0].split('gyrfalcon_', 1)[1]}_dsp{c[1]}_a{c[2]}"
                              for c in CASES])
@pytest.mark.parametrize("recovery", list(RECOVERY))
@pytest.mark.parametrize("build", list(BUILDS))
def test_gyrfalcon_directed(request, cocotb_testcase, mul_dsp, a_ext, test_level, description,
                            recovery, build):
    """Pytest wrapper: one Verilator build per (build, program, MUL_DSP, A_EXT, level) cell."""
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
        parameters={"RESET_ADDR": str(bat.LINK_BASE), "MUL_DSP": str(mul_dsp),
                    "A_EXT": str(a_ext), "RECOVERY_MODE": str(RECOVERY[recovery])},
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True,
        compile_args=["--trace", "--trace-structs", "--timescale", "1ns/1ps",
                      "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND"],
    )

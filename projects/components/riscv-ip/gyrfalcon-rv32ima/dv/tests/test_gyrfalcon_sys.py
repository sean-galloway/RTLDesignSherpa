# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_gyrfalcon_sys
# Purpose: The cached gyrfalcon (gyrfalcon_top: I$, amber D$, CLINT,
#          uncached port, AXI4 arbiter) on a behavioral AXI4 memory
#          (gyrfalcon_sys_tb_top), TASK-001 stage 5: the programs that exist
#          only on a cached build, each with and without random memory stalls.
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-30

"""gyrfalcon cached build (TASK-001 stage 5).

peregrine's cached-build programs, run unchanged from its tree (PRD §5: the
batteries and their programs carry over), plus gyrfalcon's bus-error pair:

* ``clint_basic`` -- mtime, the CLINT's timer and software interrupts,
  mip.MTIP, and fence.i over a store to .text;
* ``irq_basic`` / ``irq_lock`` -- TB-driven interrupts, raised when the
  LSU's request is waiting on the memory (the interrupt-lock case);
* ``smc_basic`` -- code written with stores (dirty in amber) is fetched
  only after fence.i's clean + invalidate;
* ``io_basic`` -- the uncached window: every size and lane, executed only
  as the ROB head;
* ``buserr_sync_g`` -- precise load and fetch access faults, spike
  lockstep from func;
* ``buserr_store`` -- a store's bus error is imprecise: interrupt 16 and
  mbuserr (the review's option a);
* ``buserr_wb`` -- amber's failed write-back, the same report;
* ``irq_uc`` -- timer interrupts raised while an uncached load is in the
  LSU: the core must take them on the next instruction, so the window is
  read exactly once per load (the uncached-read count);
* ``stall`` -- rv32ui images under random memory stalls (the cached
  battery itself runs in test_gyrfalcon_battery's ``sys`` cells);
* gyrfalcon-A (A_EXT = 1, stage 6): ``a_buserr`` -- an LR's failed read is
  a load access fault, an AMO's a store/AMO access fault, precise, spike
  lockstep from func; ``a_irq`` -- timer interrupts raised while the head A
  unit is busy and right after an LR retires, on cacheable and uncached
  words: no A op is interrupted once started (the counts are exact, the
  uncached reads one per retired read), and an SC behind an interrupt fails.

Every run also holds the D-side request contract (GyrfalconSysTB's monitor)
and the write count (every retired store in memory once, nothing squashed).

Levels: gate runs each program once without stalls; func and full add a run
under random memory stalls (seeded, RDS_SEED_BASE) and spike lockstep where
it applies.
"""

import importlib.util
import os
import random
import subprocess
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

from tbclasses.gyrfalcon.builds import BUILDS                              # noqa: E402
from tbclasses.gyrfalcon.gyrfalcon_tb import (GyrfalconSysTB, load_peregrine,  # noqa: E402
                                              peregrine_package)

peregrine_package()
from tbclasses.peregrine.csr_shadow import TrapCsrShadow                    # noqa: E402

bat = load_peregrine("battery")
LINK_BASE = bat.LINK_BASE

TOOLCHAIN = os.environ.get("RISCV_TOOLCHAIN", "/mnt/data/tools/xpack-riscv-none-elf-gcc/bin")
SPIKE_ISA = "rv32im_zicsr_zifencei"


def spike_isa() -> str:
    """The flavor's ISA: misa.A = 1 on gyrfalcon-A."""
    return "rv32ima_zicsr_zifencei" if os.environ.get("A_EXT") == "1" else SPIKE_ISA
HERE = Path(__file__).resolve().parent
PEREGRINE_TESTS = HERE.parents[2] / "peregrine-rv32im" / "dv" / "tests"
PROGRAMS = {"clint_basic": PEREGRINE_TESTS / "programs",
            "irq_basic": PEREGRINE_TESTS / "programs",
            "irq_lock": PEREGRINE_TESTS / "programs",
            "smc_basic": PEREGRINE_TESTS / "programs",
            "io_basic": PEREGRINE_TESTS / "programs",
            "buserr_wb": PEREGRINE_TESTS / "programs",
            "buserr_sync_g": HERE / "programs",
            "buserr_store": HERE / "programs",
            "irq_uc": HERE / "programs",
            "a_buserr": HERE / "programs",
            "a_irq": HERE / "programs"}
STALL_PERCENT = 15
STALL_IMAGES = {"gate": ("fence_i", "lw", "sw"),
                "func": ("fence_i", "lw", "sw", "lbu", "sh", "jal"),
                "full": ("fence_i", "lw", "sw", "lbu", "lhu", "sb", "sh", "jal",
                         "jalr", "beq", "bne", "lui", "auipc", "addi")}
IRQ_BUSERR = 0x8000_0010
# buserr_sync_g.s: the traps each source must produce (cause, window) -> n.
SYNC_TRAPS = {(5, "uc"): 7, (5, "dc"): 6, (1, "if"): 4}


def _irq_source_cls():
    """peregrine's IrqSource (test_peregrine_irq), loaded by path."""
    name = "peregrine_test_irq"
    if name not in sys.modules:
        spec = importlib.util.spec_from_file_location(
            name, PEREGRINE_TESTS / "test_peregrine_irq.py")
        mod = importlib.util.module_from_spec(spec)
        sys.modules[name] = mod
        spec.loader.exec_module(mod)
    return sys.modules[name].IrqSource


def _seed() -> int:
    return int(os.environ.get("RDS_SEED_BASE", "1"))


def _work(tag: str) -> Path:
    level = os.environ.get("TEST_LEVEL", "gate")
    rec = os.environ["RECOVERY"]
    return Path(os.path.dirname(os.environ.get("LOG_PATH", "."))) / f"sys_{tag}_{rec}_{level}"


def _build(src: Path, work: Path) -> Path:
    """Assemble and link at LINK_BASE; -N keeps one segment at LINK_BASE,
    where spike's RAM starts."""
    work.mkdir(parents=True, exist_ok=True)
    obj = work / (src.stem + ".o")
    elf = work / (src.stem + ".elf")
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-as", "-march=rv32ima_zicsr_zifencei",
                    "-mabi=ilp32", str(src), "-o", str(obj)], check=True)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-ld", "--no-relax", "-N",
                    f"-Ttext=0x{LINK_BASE:x}", str(obj), "-o", str(elf)], check=True)
    return elf


class _IrqPins:
    """irq_basic.s's TB interrupt source on the cached build (the TB pins
    are ORed into the CLINT's), aimed at waiting D requests: once the
    program's auto timer is due, the raise is held back until a cycle in
    which the LSU's request is presented and not taken, so the interrupt is
    pending while it waits.  If none waits within WAIT_AIM_LIMIT cycles the
    raise goes ahead anyway.  (peregrine's _IrqPins, on gyrfalcon_top.)"""

    WAIT_AIM_LIMIT = 400

    def __init__(self, symbols, rng):
        self._src = _irq_source_cls()(symbols["irq_ctrl"], rng)
        self._waited = 0
        self._deadline = None
        self.aimed = 0

    def __call__(self, dut, cycle, trace):
        top = dut.u_top
        waiting = int(top.w_dreq.value) and not int(top.w_dready.value)
        self._waited = self._waited + 1 if waiting else 0
        due = self._src.raise_mti_at
        if due is not None and cycle >= due:
            if self._deadline is None:
                self._deadline = cycle + self.WAIT_AIM_LIMIT
            aim = self._waited >= 1
            if aim or cycle >= self._deadline:
                self.aimed += int(aim)
                self._deadline = None
            else:
                self._src.raise_mti_at = cycle + 1
        return self._src(dut, cycle, trace)


_LAST_SOURCES: list = []


async def _program(dut, name, irq_source_cls=None, lock=False):
    level = os.environ.get("TEST_LEVEL", "gate")
    work = _work(name)
    elf = _build(PROGRAMS[name] / f"{name}.s", work)
    entry, symbols = bat.read_elf32(elf)
    tb = GyrfalconSysTB(dut, reset_addr=LINK_BASE)
    await tb.ensure_clock()
    rng = random.Random(_seed())
    variants = [("no stalls", None)]
    if level != "gate":
        variants.append((f"random memory stalls {STALL_PERCENT}% (seed {_seed()})",
                         lambda d, c: rng.randrange(100) < STALL_PERCENT))
    results = []
    _LAST_SOURCES.clear()
    for label, stall in variants:
        source = irq_source_cls(symbols, rng) if irq_source_cls else None
        _LAST_SOURCES.append(source)
        await tb.assert_reset()
        await tb.backdoor_load(bat.elf_image(elf))
        await tb.release_reset()
        value = await tb.run_to_tohost(symbols["tohost"], max_cycles=200_000,
                                       irq_driver=source, mem_wait_driver=stall)
        trace = list(tb.trace)
        dut._log.info(f"{name} {label}: tohost={value:#x} beats={len(trace)} "
                      f"traps={sum(b['trap'] for b in trace)} "
                      f"cycles={trace[-1]['cycle'] if trace else 0}")
        assert value == 1, f"{name} {label}: program failed test {value >> 1}"
        tb.check_order_sequence()
        tb.check_x0_rd_zero()
        tb.check_trap_beats()
        tb.check_mem_side_effects()
        if lock and label == "no stalls" and level != "gate":
            log_path = work / f"spike_{name}.log"
            rc = bat.run_spike(spike_isa(), elf, log_path)
            assert rc == 0, f"spike rc={rc} on {name}"
            errors = bat.lockstep(trace, entry, bat.parse_spike_log(log_path))
            assert not errors, "lockstep: " + "; ".join(errors[:5])
            dut._log.info(f"{name}: spike lockstep ok ({len(trace)} beats)")
        results.append((label, trace))
    dut._log.info(f"{name}: D-side request contract held over {tb.dport_waits} waiting cycles")
    return results


def _reexecuted(label, trace):
    for k, b in enumerate(trace):
        if b["trap"] and (b["trap_cause"] >> 31):
            assert any(nb["pc"] == b["pc"] and not nb["trap"] for nb in trace[k + 1:]), \
                f"{label}: interrupted pc 0x{b['pc']:x} never re-executed"


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_gyrfalcon_sys_clint(dut):
    """clint_basic.s: the CLINT's interrupts, and fence.i over a store to .text."""
    for label, trace in await _program(dut, "clint_basic"):
        irqs = [b for b in trace if b["trap"] and (b["trap_cause"] >> 31)]
        causes = sorted({b["trap_cause"] & 0xFF for b in irqs})
        assert causes == [3, 7], f"{label}: interrupt causes {causes}, want MSI and MTI"
        assert any((b["insn"] & 0x707F) == 0x100F for b in trace), f"{label}: no fence.i retired"


class _IrqPlain:
    """irq_basic.s's TB interrupt source unaimed (peregrine's IrqSource):
    the auto timer re-raises MTIP 11-37 cycles after the handler clears it.

    Not _IrqPins: its loop of test 4 is all D$ hits, and on gyrfalcon a
    request almost never waits on a hit, so the aimed raise is held back for
    most of WAIT_AIM_LIMIT and too few interrupts land in the loop (measured:
    3 of the 4 the program requires, seed 455122595 under memory stalls).
    Interrupts on a waiting request are irq_lock's case."""

    def __init__(self, symbols, rng):
        self._src = _irq_source_cls()(symbols["irq_ctrl"], rng)
        self.aimed = 0

    def __call__(self, dut, cycle, trace):
        return self._src(dut, cycle, trace)


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_gyrfalcon_sys_irq(dut):
    """irq_basic.s: masking, priority, precise interrupts under load."""
    for label, trace in await _program(dut, "irq_basic", _IrqPlain):
        irq_beats = [b for b in trace if b["trap"] and (b["trap_cause"] >> 31)]
        on_mem = sum(1 for b in irq_beats if b["insn"] & 0x5F == 0x03)
        dut._log.info(f"{label}: interrupts {len(irq_beats)}, on a load/store {on_mem}")
        _reexecuted(label, trace)
        assert len(irq_beats) >= 8, f"{label}: only {len(irq_beats)} interrupts taken"


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_gyrfalcon_sys_irq_lock(dut):
    """irq_lock.s: timer interrupts aimed at loads and stores whose request
    is waiting (cold misses): the request must not drop and the
    instruction must re-execute."""
    for label, trace in await _program(dut, "irq_lock", _IrqPins):
        irq_beats = [b for b in trace if b["trap"] and (b["trap_cause"] >> 31)]
        dut._log.info(f"{label}: interrupts {len(irq_beats)}")
        _reexecuted(label, trace)
    aimed = [s.aimed for s in _LAST_SOURCES]
    dut._log.info(f"interrupts raised on a waiting request, per variant: {aimed}")
    assert all(a >= 4 for a in aimed), \
        f"only {aimed} interrupts landed on a waiting request"


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_gyrfalcon_sys_smc(dut):
    """smc_basic.s: code written through the write-back D$ is fetched only
    after fence.i's clean + invalidate."""
    for label, trace in await _program(dut, "smc_basic"):
        fencei = [b for b in trace if (b["insn"] & 0x707F) == 0x100F]
        assert len(fencei) == 5, f"{label}: {len(fencei)} fence.i retired, want 5"
        assert not any(b["trap"] for b in trace), f"{label}: a trap was taken"
        rets = [b for b in trace if b["insn"] == 0x00008067]
        assert len(rets) == 4, f"{label}: the patched routine returned {len(rets)} times"


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_gyrfalcon_sys_io(dut):
    """io_basic.s: the uncached window, every size and lane."""
    for label, trace in await _program(dut, "io_basic"):
        assert not any(b["trap"] for b in trace), f"{label}: a trap was taken"
        io = [b for b in trace if (b["mem_rmask"] or b["mem_wmask"])
              and (b["mem_addr"] >> 28) == 0x1]
        assert len(io) == 18, f"{label}: {len(io)} I/O-window accesses retired, want 18"


class _UcAim:
    """irq_uc.s's interrupt source: raise MTIP while an uncached load is in
    the LSU (u_core.lsu_uc_busy: in stage A as the drained head, or waiting
    in B for the uncached port's response); drop it when the handler
    stores to irq_ack.  Re-armed a few cycles after each drop."""

    REARM = 3

    def __init__(self, symbols, rng):
        self._ack = symbols["irq_ack"] & ~0x3
        self._pin = 0
        self._quiet = 0
        self.aimed = 0

    def __call__(self, dut, cycle, trace):
        core = dut.u_top.u_core
        if int(dut.dmem_req.value) and int(dut.dmem_wstrb.value) and \
                (int(dut.dmem_addr.value) & ~0x3) == self._ack:
            self._pin = 0
            self._quiet = self.REARM
        elif self._quiet:
            self._quiet -= 1
        elif not self._pin and int(core.lsu_uc_busy.value):
            self._pin = 1
            self.aimed += 1
        return (0, self._pin, 0)


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_gyrfalcon_sys_irq_uc(dut):
    """irq_uc.s: interrupts raised while an uncached load is in flight are
    taken on the next instruction; the window is read once per load."""
    for label, trace in await _program(dut, "irq_uc", _UcAim):
        irq_beats = [b for b in trace if b["trap"] and (b["trap_cause"] >> 31)]
        on_uc = [b for b in irq_beats if b["insn"] & 0x7F == 0x03 and
                 (b["rs1_rdata"] >> 28) == 0x1]
        dut._log.info(f"{label}: interrupts {len(irq_beats)}, on an uncached load {len(on_uc)}")
        _reexecuted(label, trace)
    aimed = [s.aimed for s in _LAST_SOURCES]
    dut._log.info(f"interrupts raised on an uncached load in flight, per variant: {aimed}")
    assert all(a >= 8 for a in aimed), f"only {aimed} raises aimed at an uncached load"


def _window(beat: dict) -> str:
    if beat["trap_cause"] == 1:
        return "if"
    return "uc" if (bat.expected_tval(beat) >> 28) == 0x1 else "dc"


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_gyrfalcon_sys_buserr_sync(dut):
    """buserr_sync_g.s: precise load and fetch access faults, from every
    source; spike lockstep from func (it locks each fault's mtval)."""
    for label, trace in await _program(dut, "buserr_sync_g", lock=True):
        shadow = TrapCsrShadow().check(trace)
        assert shadow["mcause_reads"] and shadow["mepc_reads"], \
            f"{label}: the shadow model checked no handler read"
        got = {}
        for b in trace:
            if b["trap"]:
                assert b["trap_cause"] in (1, 5), \
                    f"{label}: unexpected trap cause {b['trap_cause']:#x}"
                key = (b["trap_cause"], _window(b))
                got[key] = got.get(key, 0) + 1
        assert got == SYNC_TRAPS, f"{label}: traps by source {got}, want {SYNC_TRAPS}"
        assert all(b["insn"] == 0 for b in trace if b["trap"] and b["trap_cause"] == 1), \
            f"{label}: a fetch-fault beat reports an instruction word"


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_gyrfalcon_sys_buserr_store(dut):
    """buserr_store.s: a store's bus error is interrupt 16 with mbuserr."""
    for label, trace in await _program(dut, "buserr_store"):
        irqs = [b for b in trace if b["trap"]]
        assert all(b["trap_cause"] == IRQ_BUSERR for b in irqs), \
            f"{label}: traps {[hex(b['trap_cause']) for b in irqs]}"
        assert len(irqs) == 3, f"{label}: {len(irqs)} store bus-error interrupts, want 3"
        _reexecuted(label, trace)


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_gyrfalcon_sys_buserr_wb(dut):
    """buserr_wb.s: amber's failed dirty write-back as interrupt 16 + mbuserr."""
    for label, trace in await _program(dut, "buserr_wb"):
        irqs = [b for b in trace if b["trap"]]
        assert all(b["trap_cause"] == IRQ_BUSERR for b in irqs), \
            f"{label}: traps {[hex(b['trap_cause']) for b in irqs]}"
        assert len(irqs) == 3, f"{label}: {len(irqs)} write-back error interrupts, want 3"
        _reexecuted(label, trace)


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_gyrfalcon_sys_a_buserr(dut):
    """a_buserr.s: an LR's failed read is cause 5, an AMO's cause 7, precise."""
    for label, trace in await _program(dut, "a_buserr", lock=True):
        got = {}
        for b in trace:
            if b["trap"]:
                key = (b["trap_cause"], "uc" if (bat.expected_tval(b) >> 28) == 0x1 else "dc")
                got[key] = got.get(key, 0) + 1
        want = {(5, "uc"): 2, (7, "uc"): 3, (5, "dc"): 1, (7, "dc"): 2}
        assert got == want, f"{label}: traps by (cause, source) {got}, want {want}"


class _AAim:
    """a_irq.s's interrupt source: raise MTIP while the head A unit is busy
    (u_core.am_busy: started, its accesses issued or due), or the cycle an
    LR commits, alternately; drop it when the handler stores to irq_ack.
    Re-armed a few cycles after each drop, up to MAX_AIMS raises a run: an
    interrupt after every LR fails every SC, and the LR / SC loop would
    never finish (no forward progress is promised under an interrupt storm;
    the first run without the cap livelocked in test 3)."""

    REARM = 3
    MAX_AIMS = 40

    def __init__(self, symbols, rng):
        self._ack = symbols["irq_ack"] & ~0x3
        self._pin = 0
        self._quiet = 0
        self._on_lr = False
        self.aimed_busy = 0
        self.aimed_lr = 0

    def __call__(self, dut, cycle, trace):
        core = dut.u_top.u_core
        if int(dut.dmem_req.value) and int(dut.dmem_wstrb.value) and \
                (int(dut.dmem_addr.value) & ~0x3) == self._ack:
            self._pin = 0
            self._quiet = self.REARM
        elif self._quiet:
            self._quiet -= 1
        elif not self._pin and self.aimed_busy + self.aimed_lr < self.MAX_AIMS:
            lr_now = int(core.c_amo_go.value) and (int(core.h_insn.value) >> 27) == 0b00010
            if self._on_lr and lr_now:
                self._pin = 1
                self.aimed_lr += 1
                self._on_lr = False
            elif not self._on_lr and int(core.am_busy.value):
                self._pin = 1
                self.aimed_busy += 1
                self._on_lr = True
        return (0, self._pin, 0)


def _sc_fail_after_irq(trace) -> int:
    """SCs that failed with an interrupt taken since their LR."""
    n, irq_since_lr = 0, False
    for b in trace:
        if b["trap"]:
            irq_since_lr = irq_since_lr or bool(b["trap_cause"] >> 31)
            continue
        if (b["insn"] & 0x7F) == 0x2F and (b["insn"] >> 27) == 0b00010:
            irq_since_lr = False
        elif (b["insn"] & 0x7F) == 0x2F and (b["insn"] >> 27) == 0b00011:
            n += int(irq_since_lr and not b["mem_wmask"])
    return n


@cocotb.test(timeout_time=600, timeout_unit="ms")
async def cocotb_test_gyrfalcon_sys_a_irq(dut):
    """a_irq.s: no interrupt is taken on a started A op; an SC behind one fails."""
    for label, trace in await _program(dut, "a_irq", _AAim):
        irq_beats = [b for b in trace if b["trap"] and (b["trap_cause"] >> 31)]
        on_a = sum(1 for b in irq_beats if (b["insn"] & 0x7F) == 0x2F)
        fails = _sc_fail_after_irq(trace)
        dut._log.info(f"{label}: interrupts {len(irq_beats)}, {on_a} on an A op not yet "
                      f"started, {fails} SCs failed behind an interrupt")
        _reexecuted(label, trace)
        assert fails >= 4, f"{label}: only {fails} SCs failed behind an interrupt"
    aimed = [(s.aimed_busy, s.aimed_lr) for s in _LAST_SOURCES]
    dut._log.info(f"interrupts raised (A unit busy, LR commit) per variant: {aimed}")
    assert all(b >= 8 and lr >= 4 for b, lr in aimed), f"too few aimed raises: {aimed}"


class _StallBattery(bat.Battery):
    """The house battery on an explicit image list, under random memory
    stalls; level "gate" keeps it to tohost and the trace checks (the
    lockstep ran in test_gyrfalcon_battery)."""

    def __init__(self, *args, only=(), **kwargs) -> None:
        super().__init__(*args, **kwargs)
        self.only = only

    def names(self) -> list:
        return [n for n in bat.discover(self.repo_root, self.suite) if n in self.only]


class _Stalled:
    """Wrap tb.run_to_tohost to stall the memory at random."""

    def __init__(self, tb, rng, percent):
        self._inner = tb.run_to_tohost
        self._rng = rng
        self._percent = percent

    async def __call__(self, tohost, max_cycles=100_000, irq_driver=None, mem_wait_driver=None):
        rng, pct = self._rng, self._percent
        return await self._inner(tohost, max_cycles=max_cycles * 2, irq_driver=irq_driver,
                                 mem_wait_driver=lambda d, c: rng.randrange(100) < pct)


@cocotb.test(timeout_time=4000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_sys_stall(dut):
    """rv32ui images under random memory stalls."""
    repo_root = os.environ.get("REPO_ROOT", str(HERE.parents[5]))
    level = os.environ.get("TEST_LEVEL", "gate")
    tb = GyrfalconSysTB(dut, reset_addr=LINK_BASE)
    await tb.ensure_clock()
    tb.run_to_tohost = _Stalled(tb, random.Random(_seed()), STALL_PERCENT)
    dut._log.info(f"stall soak: {STALL_PERCENT}% memory stalls, seed {_seed()}, "
                  f"images {list(STALL_IMAGES[level])}")
    await _StallBattery(tb, repo_root, "rv32ui", SPIKE_ISA, "gate", str(_work("stall")),
                        only=STALL_IMAGES[level]).run()
    dut._log.info(f"stall soak: D-side request contract held over {tb.dport_waits} waiting cycles")


CASES = ["cocotb_test_gyrfalcon_sys_clint", "cocotb_test_gyrfalcon_sys_irq",
         "cocotb_test_gyrfalcon_sys_irq_lock", "cocotb_test_gyrfalcon_sys_smc",
         "cocotb_test_gyrfalcon_sys_io", "cocotb_test_gyrfalcon_sys_buserr_sync",
         "cocotb_test_gyrfalcon_sys_buserr_store", "cocotb_test_gyrfalcon_sys_buserr_wb",
         "cocotb_test_gyrfalcon_sys_irq_uc",
         "cocotb_test_gyrfalcon_sys_stall",
         "cocotb_test_gyrfalcon_sys_a_buserr", "cocotb_test_gyrfalcon_sys_a_irq"]
# The cases built as gyrfalcon-A (A_EXT = 1); the rest are the baseline.
A_CASES = {"cocotb_test_gyrfalcon_sys_a_buserr", "cocotb_test_gyrfalcon_sys_a_irq"}

# Recovery builds (G8: the same programs in both modes): name -> RECOVERY_MODE.
RECOVERY = {"ckpt": 1, "flush": 0}


@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"gyrfalcon_sys {lvl}") for lvl in reg_level_grid()])
@pytest.mark.parametrize("cocotb_testcase", CASES,
                         ids=[c.rsplit("_sys_", 1)[1] for c in CASES])
@pytest.mark.parametrize("recovery", list(RECOVERY))
def test_gyrfalcon_sys(request, cocotb_testcase, test_level, description, recovery):
    """Pytest wrapper: one Verilator build per (case, recovery, level) cell."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    toplevel, filelist = BUILDS["sys"]
    name = f"{cocotb_testcase}_{recovery}_{test_level}"
    log_path = os.path.join(log_dir, f"{name}.log")
    sim_build = sim_build_path(tests_dir, name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                          filelist_path=filelist)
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
            "LOG_PATH": log_path,
            "RECOVERY": recovery,
            "A_EXT": str(int(cocotb_testcase in A_CASES)),
            "COCOTB_LOG_LEVEL": "INFO",
            "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{name}.xml"),
            **level_env(test_level),
        },
        # RSP_SCRAMBLE: amber's held response word is noise outside its
        # valid cycle, so a wrapper reading it late fails (peregrine's).
        parameters={"RESET_ADDR": str(LINK_BASE), "MEM_WORDS": str(1 << 18),
                    "RSP_SCRAMBLE": "1", "RECOVERY_MODE": str(RECOVERY[recovery]),
                    "A_EXT": str(int(cocotb_testcase in A_CASES))},
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True,
        compile_args=["--trace", "--trace-structs", "--timescale", "1ns/1ps",
                      "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND"],
    )

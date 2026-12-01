# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_gyrfalcon_stream
# Purpose: The random-stream test (PRD G18, TASK-001 stages 3-4): seeded
#          constrained-random RV32IM streams locked against spike at retire,
#          two retirements a cycle compared in order, on every build the
#          book compares (CELLS): the dual-issue core with the predictor
#          under CKPT_RESTORE (the default, same-cycle restore), the
#          registered-restore variant and FLUSH_RESTART, the scalar build, and the stage-3 machine (no
#          predictor, FLUSH_RESTART) as the baseline; and (stage 5) the
#          default and FLUSH_RESTART on the cached build (gyrfalcon_top),
#          whose digests must match the cacheless cells'.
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

On a two-wide build the cell must also reach the stage-3 cases, counted
off internal signals on cycles that advance (``REQUIRED``); with the
predictor it must reach the stage-4 cases too (``REQUIRED_BP``, and
``REQUIRED_CKPT`` under CKPT_RESTORE).  Every cell reports IPC against the
stream's retire count, which is the book's A/B.  Retire-trace equivalence
between the recovery modes (G8) is the lockstep itself: every cell runs
the same programs and every retirement of each is held to spike's, so two
cells that pass retire the same architectural trace.  Each cell also writes
a digest of its architectural trace per seed into its summary, so the
equivalence can be read off directly.

The gyrfalcon-A cells (stage 6) generate streams with A ops (``stream_gen``
with ``a_ext``) on an A_EXT = 1 build, lock them against spike RV32IMA, and
must reach the A cases too (``REQUIRED_A``): every A kind retired (the TB's
reservation / AMO model checks each, ``check_atomics``), an A op waiting at
the head for the store buffer to drain, and one dropped from the fetch
buffer on a wrong path.
"""

import hashlib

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

from tbclasses.gyrfalcon.builds import BUILDS                              # noqa: E402
from tbclasses.gyrfalcon.gyrfalcon_tb import (core_held, core_of, load_peregrine,  # noqa: E402
                                              peregrine_package, tb_class, younger_done)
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

# Stage-3 cases a two-wide cell must reach (summed over its seeds).
REQUIRED = ("dual_dispatch", "pair_bypass", "pair_waw", "dual_commit",
            "dual_store_commit", "alu_same_station", "fb_keep", "pair_mem_split")
# Stage 4, with the predictor: a predicted-taken word ends what fetch
# takes, a JAL the predictor followed to its target dispatches with no
# decode redirect, a decode redirect, and a mispredict that commits.
REQUIRED_BP = ("pred_taken_fetch", "jal_followed", "dec_redirect", "mispredict")
# Under CKPT_RESTORE: a restore, one with the checkpoints full (dispatch
# held on the next branch), two mispredicts resolving together, a younger
# mispredict dropped behind an older restore (the registered variant only:
# the same-cycle default has no restore pending to drop behind), an older
# one resolving after a younger one restored (nested), and a restore that
# kills a store-buffer entry.
REQUIRED_CKPT = ("restore", "ckpt_full_stall", "dual_resolve", "drop_younger",
                 "nested_older", "restore_sq_kill")
# gyrfalcon-A cells: machine cases (counted here) and retired A kinds
# (check_atomics, summed over the seeds).
REQUIRED_A_EV = ("a_drain_wait", "a_wrong_path", "a_ld_block", "a_overlap")
# gyrfalcon-A cycle statistics (reported, not required): an A op held at
# dispatch (another in flight), and an A op at the ROB head.
A_STATS = ("a_dsp_wait", "a_head", "a_ld_older_gen")
AMOS_LIST = ("amoadd.w", "amoswap.w", "amoxor.w", "amoand.w", "amoor.w", "amomin.w",
             "amomax.w", "amominu.w", "amomaxu.w")
REQUIRED_A_KINDS = ("amoadd", "amoswap", "amoxor", "amoand", "amoor", "amomin", "amomax",
                    "amominu", "amomaxu", "lr", "sc_ok", "sc_fail", "aqrl")

# Cells: name -> (width, RECOVERY_MODE, RESTORE_REG, BP_EN).
CELLS = {
    "w2": (2, 1, 0, 1),         # the stage-4 default (same-cycle restore, G22)
    "w2_reg": (2, 1, 1, 1),     # the registered-restore variant
    "w2_flush": (2, 0, 0, 1),   # FLUSH_RESTART with the predictor
    "w1": (1, 1, 0, 1),         # scalar A/B
    "w2_s3": (2, 0, 0, 0),      # the stage-3 machine: no predictor, flush
    "w2_sys": (2, 1, 0, 1),     # stage 5: the default on the cached build
    "w2_flush_sys": (2, 0, 0, 1),   # FLUSH_RESTART on the cached build
    "w2_a": (2, 1, 0, 1),       # stage 6: gyrfalcon-A, the default
    "w2_flush_a": (2, 0, 0, 1),     # gyrfalcon-A, FLUSH_RESTART
    "w2_a_sys": (2, 1, 0, 1),   # gyrfalcon-A on the cached build
}
# The gyrfalcon-A cells (A_EXT = 1, streams with A ops).
CELL_A = {"w2_a", "w2_flush_a", "w2_a_sys"}
# The DV top per cell (tbclasses.gyrfalcon.builds); every other cell is the
# cacheless core.
CELL_BUILD = {"w2_sys": "sys", "w2_flush_sys": "sys", "w2_a_sys": "sys"}
ARCH_FIELDS = ("pc", "insn", "pc_wdata", "trap", "trap_cause", "rd_addr", "rd_wdata",
               "mem_addr", "mem_rmask", "mem_wmask")


def build_elf(source: str, work_dir: Path, name: str) -> Path:
    """Assemble and link a generated stream at LINK_BASE (-N: one segment)."""
    work_dir.mkdir(parents=True, exist_ok=True)
    asm, obj, elf = (work_dir / f"{name}{ext}" for ext in (".s", ".o", ".elf"))
    asm.write_text(source)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-as", "-march=rv32ima_zicsr_zifencei",
                    "-mabi=ilp32", str(asm), "-o", str(obj)], check=True)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-ld", "--no-relax", "-N",
                    f"-Ttext=0x{LINK_BASE:x}", str(obj), "-o", str(elf)], check=True)
    return elf


class PairEvents:
    """Counts the stage-3 and stage-4 cases off internal signals, on cycles
    that advance."""

    def __init__(self, dut) -> None:
        self.dut = dut
        self.counts = {k: 0 for k in REQUIRED + REQUIRED_BP + REQUIRED_CKPT + REQUIRED_A_EV +
                       A_STATS}
        self.enabled = False
        self._last_rs = None        # ROB index of the last restore

    def _stage4(self, c, fire: int) -> None:
        n = 1 << int(c.RW.value)
        head = int(c.rob_head_idx.value)
        count = n - int(c.rob_free.value)

        def age(i: int) -> int:
            return (i - head) % n

        self.counts["pred_taken_fetch"] += int(c.w_fb_take.value) != 0 and int(c.w_last_t.value)
        jal_ok, redir = int(c.d_jal_ok.value), int(c.d_redir.value)
        self.counts["jal_followed"] += bool(fire & jal_ok & ~redir)
        self.counts["dec_redirect"] += int(c.w_dec_redirect.value)
        mp = int(c.rvfi_bp_mispredict.value) & int(c.rvfi_valid.value)
        self.counts["mispredict"] += bin(mp).count("1")
        d_ckpt = int(c.d_ckpt.value)
        self.counts["ckpt_full_stall"] += (int(c.r_fb_v.value) & 1) and (d_ckpt & 1) \
            and int(c.ck_full.value)
        self.counts["dual_resolve"] += int(c.g_alu[0].o_resolve.value) and \
            int(c.g_alu[1].o_resolve.value)
        rs = int(c.w_rs_v.value)
        if not rs:
            return
        rob = int(c.w_rs_rob.value)
        self.counts["restore"] += 1
        if int(c.w_res_v.value) and age(int(c.w_res_rob.value)) > age(rob):
            self.counts["drop_younger"] += 1
        last = self._last_rs
        if last is not None and age(last) < count and age(rob) < age(last):
            self.counts["nested_older"] += 1
        self._last_rs = rob
        self.counts["restore_sq_kill"] += int(c.u_lsu.r_sq_tail.value) != \
            int(c.u_lsu.kill_sq_tail.value)

    async def run(self) -> None:
        c = core_of(self.dut)
        rn = c.u_rename
        while True:
            await FallingEdge(self.dut.clk)
            await ReadOnly()
            if not self.enabled or core_held(self.dut) or not int(self.dut.rst_n.value):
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
            self._stage4(c, fire)
            if hasattr(c, "g_amo"):
                self._stage6(c, fire)

    def _stage6(self, c, fire: int) -> None:
        """gyrfalcon-A: an A op at the head waiting for the drain; an A op
        removed on a wrong path (dropped from the fetch buffer, or dispatched
        and killed); a load held behind an A op; younger work completing
        while an A op is in flight."""
        self.counts["a_dsp_wait"] += bool(int(c.r_fb_v.value) & 1) and \
            bool(int(c.d_a.value) & 1) and not (fire & 1)
        self.counts["a_head"] += int(c.h_amo.value)
        self.counts["a_drain_wait"] += bool(int(c.h_amo.value)) and \
            int(c.g_amo.r_st.value) == 0 and not int(c.sq_drained.value)
        fb_v, fb_i = int(c.r_fb_v.value), int(c.r_fb_insn.value)
        drop = int(c.w_flush.value) or int(c.w_rs_v.value) or int(c.w_dec_redirect.value)
        fb_drop = drop and any((fb_v >> k) & 1 and not (fire >> k) & 1 and
                               ((fb_i >> (32 * k)) & 0x7F) == 0x2F for k in range(2))
        self.counts["a_wrong_path"] += bool(fb_drop or int(c.g_amo.w_a_kill.value))
        self.counts["a_ld_block"] += (int(c.ls_a_blk.value) & int(c.ls_ent_valid.value)) != 0
        self.counts["a_overlap"] += younger_done(c, int(c.RW.value))
        self.counts["a_ld_older_gen"] += (int(c.ls_a_old.value) & int(c.ls_ent_valid.value)) != 0


@cocotb.test(timeout_time=6000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_stream(dut):
    """Random streams: trace checks, RVFI shadow, spike lockstep, stage-3 cases."""
    level = os.environ.get("TEST_LEVEL", "gate")
    cell = os.environ.get("CELL", "w2")
    width, mode, restore_reg, bp_en = CELLS[cell]
    a_ext = cell in CELL_A
    spike_isa = "rv32ima_zicsr_zifencei" if a_ext else SPIKE_ISA
    a_kinds: dict = {}
    base = int(os.environ.get("SEED", "1"))
    seeds, blocks = PLAN[level]
    work_dir = Path(os.path.dirname(os.environ.get("LOG_PATH", "."))) / f"stream_{cell}_{level}"

    tb = tb_class(dut)(dut, reset_addr=LINK_BASE)
    await tb.ensure_clock()
    ev = PairEvents(dut)
    cocotb.start_soon(ev.run())
    tot_retired = tot_cycles = 0
    digests = []

    for n in range(seeds):
        seed = base * 1000 + n
        stream = generate(seed, blocks, a_ext=a_ext)
        elf = build_elf(stream.text, work_dir, f"stream_{seed}")
        entry, symbols = bat.read_elf32(elf)
        stalls = level != "gate" and n % 2 == 1
        rng = random.Random(seed)
        driver = (lambda _d, _c: rng.randrange(100) < MEM_WAIT_PERCENT) if stalls else None
        tag = f"seed {seed} ({cell}, {level}{', mem_wait' if stalls else ''})"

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
        for k, v in tb.atomic_counts.items():
            a_kinds[k] = a_kinds.get(k, 0) + v

        th = symbols["tohost"] & ~0x3
        last = max(i for i, b in enumerate(tb.trace)
                   if b["mem_wmask"] and (b["mem_addr"] & ~0x3) == th)
        log_path = work_dir / f"spike_{seed}.log"
        rc = bat.run_spike(spike_isa, elf, log_path)
        assert rc == 0, f"{tag}: spike rc={rc}"
        errors = bat.lockstep(tb.trace[:last + 1], entry, bat.parse_spike_log(log_path))
        assert not errors, f"{tag}: lockstep: " + "; ".join(errors[:5])

        trace = tb.trace[:last + 1]
        digest = hashlib.sha256(repr([tuple(b[f] for f in ARCH_FIELDS) for b in trace])
                                .encode()).hexdigest()[:16]
        digests.append(f"{seed}:{digest}")
        cycles = trace[-1]["cycle"] - trace[0]["cycle"] + 1
        pairs = sum(1 for i in range(1, len(trace)) if trace[i]["cycle"] == trace[i - 1]["cycle"])
        tot_retired += len(trace)
        tot_cycles += cycles
        dut._log.info(f"{tag}: {len(trace)} retired ({pairs} in commit pairs) in {cycles} "
                      f"cycles, IPC {len(trace) / cycles:.3f}; {counts['operands']} operands "
                      f"checked; shapes {stream.shapes}")

    summary = (f"stream {cell} {level} seeds {base * 1000}..{base * 1000 + seeds - 1}: "
               f"{tot_retired} retired in {tot_cycles} cycles, IPC {tot_retired / tot_cycles:.3f}; "
               f"events {ev.counts}" + (f"; A ops {a_kinds}" if a_ext else ""))
    dut._log.info(summary)
    (work_dir / "summary.txt").write_text(summary + "\ndigests " + " ".join(digests) + "\n")
    required = (REQUIRED if width == 2 else ()) + (REQUIRED_BP if bp_en else ()) + \
        (REQUIRED_CKPT if mode == 1 else ())
    if not restore_reg:
        required = tuple(k for k in required if k != "drop_younger")
    if width == 1:
        # Two mispredicts resolving together are rare behind one dispatch a
        # cycle; the scalar cell is the IPC A/B and still reports the count.
        required = tuple(k for k in required if k != "dual_resolve")
        # So is an older mispredict resolving after a younger one restored:
        # 33 at func and 235 at full, but none in two short gate seeds at
        # seed base 93630 (the stage-6 FULL); func and full still require it.
        if level == "gate":
            required = tuple(k for k in required if k != "nested_older")
    # gyrfalcon-A: func and full must reach every A case and kind.  Gate
    # (two short seeds) is a smoke run: the A ops ran and an SC succeeded (a
    # full gate list missed amoswap and amomin on seed base 1345459301, and
    # a failed SC needs a bare SC, which two short seeds may not draw).
    kinds = ()
    if a_ext and level == "gate":
        # The A cells' streams carry fewer branches; the rarest stage-4
        # events (1-2 a gate run, and once none: seed base of mutant M53's
        # run) are the baseline cells' to hold at gate.
        required = tuple(k for k in required if k not in ("nested_older", "dual_resolve"))
        kinds = ("lr", "sc_ok")
        if not any(a_kinds.get(k[:-2]) for k in AMOS_LIST):
            kinds += ("an AMO",)
    elif a_ext:
        required += REQUIRED_A_EV
        kinds = REQUIRED_A_KINDS
    missing = [k for k in required if ev.counts[k] == 0]
    missing += [k for k in kinds if not a_kinds.get(k)]
    assert not missing, f"never reached {missing} (counts {ev.counts}, A ops {a_kinds})"


@pytest.mark.parametrize("cell", list(CELLS))
@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"gyrfalcon_stream {lvl}") for lvl in reg_level_grid()])
def test_gyrfalcon_stream(request, test_level, description, cell):
    """Pytest wrapper: one Verilator build per (level, cell)."""
    width, mode, restore_reg, bp_en = CELLS[cell]
    toplevel, filelist = BUILDS[CELL_BUILD.get(cell, "core")]
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    testcase = "cocotb_test_gyrfalcon_stream"
    name = f"{testcase}_{cell}_{test_level}"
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
            "LOG_PATH": log_path,
            "CELL": cell,
            "COCOTB_LOG_LEVEL": "INFO",
            "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{name}.xml"),
            **level_env(test_level),
        },
        parameters={"RESET_ADDR": str(LINK_BASE), "DISPATCH_W": str(width),
                    "COMMIT_W": str(width), "RECOVERY_MODE": str(mode),
                    "RESTORE_REG": str(restore_reg), "BP_EN": str(bp_en),
                    "A_EXT": str(int(cell in CELL_A))},
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True,
        compile_args=["--trace", "--trace-structs", "--timescale", "1ns/1ps",
                      "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND"],
    )

# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_gyrfalcon_predictor
# Purpose: The stage-4 gate (TASK-001, MAS 4.9): peregrine's predictor
#          stress streams and a generated hazard program on gyrfalcon's
#          recovery builds -- CKPT_RESTORE (same-cycle restore, the
#          default), the registered-restore variant, FLUSH_RESTART, and no
#          predictor -- with the predictor checked against its model, the
#          retire traces of the builds checked equal, and the A/B written
#          for the book.
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-11-30

"""gyrfalcon predictor streams and the recovery A/B (TASK-001 stage 4).

Per program, on each build:

* tohost == 1 (the program checks itself) and spike lockstep of the trace;
* the RVFI trace rules and the shadow-regfile operand check;
* ``check_commit_trained``: every prediction equals the model's after a
  prefix of the committed updates (training at commit, G12), and every
  mispredict flag matches its prediction and outcome;
* the stale-entry streams: the rewritten instruction is fetched once on
  the stale guess (repaired at decode) and the entry is gone or corrected
  on the pass after.

After all builds have run (the pytest wrapper):

* retire-trace equivalence (G8): every build retired the same
  architectural trace on every program (a digest of pc, insn, next PC,
  trap, rd and memory fields), cycle counts aside;
* the predictor wins where peregrine's does (``MUST_SPEED_UP``), on both
  recovery modes, and never mispredicts more than predict-not-taken;
* CKPT_RESTORE takes no more cycles than FLUSH_RESTART in total;
* the table of cycles and mispredicts per program and build is written
  for the book (``predictor_ab_<level>.txt``).
"""

import hashlib
import json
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

from tbclasses.gyrfalcon.builds import BUILDS as TOPS                    # noqa: E402
from tbclasses.gyrfalcon.gyrfalcon_tb import load_peregrine, peregrine_package, tb_class  # noqa: E402

peregrine_package()
from tbclasses.gyrfalcon.bpred_check import check_commit_trained          # noqa: E402
from tbclasses.peregrine.mext_program import generate, shadow_check       # noqa: E402
from tbclasses.peregrine.predictor_streams import check_alias, program, streams  # noqa: E402

bat = load_peregrine("battery")

TOOLCHAIN = os.environ.get("RISCV_TOOLCHAIN", "/mnt/data/tools/xpack-riscv-none-elf-gcc/bin")
SPIKE_ISA = "rv32im_zicsr_zifencei"
RANDOM_BLOCKS = {"gate": 60, "func": 300, "full": 1500}
MEM_WAIT_PERCENT = 10
MAX_CYCLES = 400_000
MUST_SPEED_UP = ("loop_trip2", "loop_trip3", "loop_trip4", "bht_alias", "jalr_targets")
MEM_WAIT_STREAMS = ("loop_trip3", "interlock", "trap_shadow")
ARCH_FIELDS = ("pc", "insn", "pc_wdata", "trap", "trap_cause", "rd_addr", "rd_wdata",
               "mem_addr", "mem_rmask", "mem_wmask")

# Builds: name -> (RECOVERY_MODE, RESTORE_REG, BP_EN).
BUILDS = {
    "ckpt": (1, 0, 1),
    "ckpt_reg": (1, 1, 1),
    "flush": (0, 0, 1),
    "bp0": (0, 0, 0),
    "ckpt_sys": (1, 0, 1),      # stage 5: the default on the cached build
}
# The DV top per build (tbclasses.gyrfalcon.builds); the rest are cacheless.
# The cached build joins the trace equivalence and the table, not the
# cycle comparisons against the cacheless bp0 (its memory is not the same).
BUILD_TOP = {"ckpt_sys": "sys"}


def build_elf(text: str, work_dir: Path, name: str) -> Path:
    work_dir.mkdir(parents=True, exist_ok=True)
    asm, obj, elf = (work_dir / f"{name}{ext}" for ext in (".s", ".o", ".elf"))
    asm.write_text(text)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-as", "-march=rv32im_zicsr_zifencei",
                    "-mabi=ilp32", str(asm), "-o", str(obj)], check=True)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-ld", "--no-relax", "-N",
                    f"-Ttext=0x{bat.LINK_BASE:x}", str(obj), "-o", str(elf)], check=True)
    return elf


async def _run_program(dut, tb, elf, name, bp_en, work_dir, mem_wait=None) -> dict:
    entry, symbols = bat.read_elf32(elf)
    words = dict(bat.elf_image(elf))
    if "irq_enable" in symbols:                 # generated programs: no interrupts
        words[symbols["irq_enable"] >> 2] = 0
    await tb.assert_reset()
    await tb.backdoor_load(words)
    await tb.release_reset()
    value = await tb.run_to_tohost(symbols["tohost"], max_cycles=MAX_CYCLES,
                                   mem_wait_driver=mem_wait)
    assert value == 1, f"{name}: tohost={value} (3 = wrong result, 5 = unexpected trap)"
    tb.check_order_sequence()
    tb.check_x0_rd_zero()
    tb.check_trap_beats()
    tb.check_mem_side_effects()
    shadow = shadow_check(tb.trace)
    th = symbols["tohost"] & ~0x3
    stores = [i for i, b in enumerate(tb.trace)
              if b["mem_wmask"] and (b["mem_addr"] & ~0x3) == th]
    assert stores, f"{name}: no retired store to tohost in the trace"
    trace = tb.trace[:stores[-1] + 1]
    verdict = check_commit_trained(trace, bp_en)
    assert not verdict.errors, f"{name}: predictor model: " + "; ".join(verdict.errors)
    log_path = work_dir / f"spike_{name}.log"
    rc = bat.run_spike(SPIKE_ISA, elf, log_path)
    assert rc == 0, f"{name}: spike rc={rc}"
    errors = bat.lockstep(trace, entry, bat.parse_spike_log(log_path))
    assert not errors, f"{name}: lockstep: " + "; ".join(errors[:5])
    digest = hashlib.sha256(repr([tuple(b[f] for f in ARCH_FIELDS) for b in trace])
                            .encode()).hexdigest()
    return {"name": name, "cycles": trace[-1]["cycle"] - trace[0]["cycle"] + 1,
            "retired": len(trace), "control": verdict.control, "taken": verdict.taken,
            "mispredicts": verdict.mispredicts, "pred_taken": verdict.pred_taken,
            "ambiguous": verdict.ambiguous, "operands": shadow["operands"], "digest": digest}


def _beats(trace: list, pc: int) -> list:
    return [b for b in trace if b["pc"] == pc]


def _check_stale_entry(trace: list, site: int) -> None:
    """Pass 2 fetches the rewritten (now M) instruction on the stale taken
    guess; decode repairs it (no mispredict flag) and its commit clears the
    entry, so pass 3 predicts nothing."""
    beats = _beats(trace, site)
    assert len(beats) == 3, f"site_br retired {len(beats)} times, expected 3"
    got = [(b["bp_pred_taken"], b["bp_mispredict"]) for b in beats[1:]]
    assert got == [(1, 0), (0, 0)], f"stale entry: (pred_taken, mispredict) {got}"


def _check_stale_target(trace: list, site: int) -> None:
    """Pass 2 fetches the rewritten JAL on the old target (repaired at
    decode); its commit installs the new target, which pass 3 predicts."""
    beats = _beats(trace, site)
    assert len(beats) == 3, f"tsite_br retired {len(beats)} times, expected 3"
    p2, p3 = beats[1], beats[2]
    assert p2["bp_pred_taken"] and p2["bp_pred_target"] != p2["pc_wdata"], \
        f"stale target: pass 2 guessed 0x{p2['bp_pred_target']:x}, went 0x{p2['pc_wdata']:x}"
    assert p3["bp_pred_taken"] and p3["bp_pred_target"] == p3["pc_wdata"], \
        f"stale target: pass 3 guessed 0x{p3['bp_pred_target']:x}, went 0x{p3['pc_wdata']:x}"


def _check_jalr_odd(trace: list, site: int) -> None:
    beats = _beats(trace, site)
    late = [b["bp_mispredict"] for b in beats[2:]]
    assert len(beats) > 2 and not any(late), \
        f"jalr_odd: {sum(late)} mispredicts after warm-up of {len(beats)} calls"


@cocotb.test(timeout_time=3000, timeout_unit="sec")
async def cocotb_test_gyrfalcon_predictor(dut):
    """Predictor streams + a generated program on one build."""
    level = os.environ.get("TEST_LEVEL", "gate")
    build = os.environ["BUILD"]
    bp_en = BUILDS[build][2] == 1
    seed = int(os.environ.get("SEED", "1"))
    work_dir = Path(os.environ["PREDICTOR_WORK"]) / build
    tb = tb_class(dut)(dut, reset_addr=bat.LINK_BASE)
    await tb.ensure_clock()
    rng = random.Random(seed)
    results = []

    for s in streams(level):
        elf = build_elf(program(s), work_dir, s.name)
        if s.alias_symbols:
            _, sym = bat.read_elf32(elf)
            check_alias(s.alias_symbols[2], sym[s.alias_symbols[0]], sym[s.alias_symbols[1]])
        results.append(await _run_program(dut, tb, elf, s.name, bp_en, work_dir))
        sym = bat.read_elf32(elf)[1]
        if s.name == "stale_entry" and bp_en:
            _check_stale_entry(tb.trace, sym["site_br"])
        if s.name == "stale_target" and bp_en:
            _check_stale_target(tb.trace, sym["tsite_br"])
        if s.name == "jalr_odd" and bp_en:
            _check_jalr_odd(tb.trace, sym["jalr_odd_site"])
        if level != "gate" and s.name in MEM_WAIT_STREAMS:
            results.append(await _run_program(
                dut, tb, elf, f"{s.name}+mem_wait", bp_en, work_dir,
                mem_wait=lambda d, c: rng.randrange(100) < MEM_WAIT_PERCENT))

    gen = generate(seed, RANDOM_BLOCKS[level])
    elf = build_elf(gen.text, work_dir, "generated")
    results.append(await _run_program(dut, tb, elf, "generated", bp_en, work_dir))
    if level != "gate":
        results.append(await _run_program(
            dut, tb, elf, "generated+mem_wait", bp_en, work_dir,
            mem_wait=lambda d, c: rng.randrange(100) < MEM_WAIT_PERCENT))

    for r in results:
        dut._log.info(f"{build:<9} {r['name']:<20} cycles {r['cycles']:>7} retired {r['retired']:>6} "
                      f"taken {r['taken']:>5} mispredicts {r['mispredicts']:>5}")
    (work_dir / "results.json").write_text(json.dumps(results, indent=1))


def _ab(work: Path, level: str) -> str:
    """Compare the builds' results; return the table."""
    res = {b: {r["name"]: r for r in json.loads((work / b / "results.json").read_text())}
           for b in BUILDS}
    names = list(res["ckpt"])
    for b in BUILDS:
        assert list(res[b]) == names, f"{b} ran different programs"
    for n in names:
        for b in BUILDS:
            assert res[b][n]["digest"] == res["ckpt"][n]["digest"], \
                f"{n}: {b} retired a different architectural trace from ckpt"
        off = res["bp0"][n]
        for b in ("ckpt", "ckpt_reg", "flush"):
            on = res[b][n]
            assert on["mispredicts"] <= off["mispredicts"], \
                f"{n}: {b} mispredicted more ({on['mispredicts']}) than none ({off['mispredicts']})"
            if n in MUST_SPEED_UP:
                assert on["cycles"] < off["cycles"], f"{n}: {b} no faster than no predictor"
    tot = {b: sum(r["cycles"] for r in res[b].values()) for b in BUILDS}
    assert tot["ckpt"] <= tot["flush"], f"CKPT_RESTORE slower in total: {tot}"
    lines = [f"gyrfalcon predictor / recovery A/B ({level}): cycles (mispredicts)",
             f"{'program':<22}" + "".join(f"{b:>18}" for b in BUILDS)]
    for n in names:
        lines.append(f"{n:<22}" + "".join(
            f"{res[b][n]['cycles']:>11} ({res[b][n]['mispredicts']:>4})" for b in BUILDS))
    lines.append(f"{'total':<22}" + "".join(f"{tot[b]:>18}" for b in BUILDS))
    table = "\n".join(lines) + "\n"
    (work / f"predictor_ab_{level}.txt").write_text(table)
    return table


@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"gyrfalcon_predictor {lvl}") for lvl in reg_level_grid()])
def test_gyrfalcon_predictor(request, test_level, description):
    """Pytest wrapper: build and run every recovery build, then the A/B."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    work = Path(log_dir) / f"predictor_{test_level}"
    work.mkdir(parents=True, exist_ok=True)
    for build, (mode, restore_reg, bp_en) in BUILDS.items():
        toplevel, filelist = TOPS[BUILD_TOP.get(build, "core")]
        verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                              filelist_path=filelist)
        testcase = "cocotb_test_gyrfalcon_predictor"
        name = f"{testcase}_{build}_{test_level}"
        sim_build = sim_build_path(tests_dir, name)
        os.makedirs(sim_build, exist_ok=True)
        os.makedirs(log_dir, exist_ok=True)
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
                "LOG_PATH": os.path.join(log_dir, f"{name}.log"),
                "BUILD": build,
                "PREDICTOR_WORK": str(work),
                "COCOTB_LOG_LEVEL": "INFO",
                "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{name}.xml"),
                **level_env(test_level),
            },
            parameters={"RESET_ADDR": str(bat.LINK_BASE), "RECOVERY_MODE": str(mode),
                        "RESTORE_REG": str(restore_reg), "BP_EN": str(bp_en)},
            waves=bool(int(os.environ.get("WAVES", "0"))),
            keep_files=True,
            compile_args=["--trace", "--trace-structs", "--timescale", "1ns/1ps",
                          "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND"],
        )
    print(_ab(work, test_level))

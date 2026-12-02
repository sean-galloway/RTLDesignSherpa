# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_gyrfalcon_vs_peregrine
# Purpose: The per-clock head-to-head for the book (TASK-005, PRD §2):
#          the same RV32IM images on gyrfalcon (out of order) and peregrine
#          (in-order, five stages), cacheless and cached, with cycles,
#          instructions and IPC per program written to
#          docs/csv/vs_peregrine.csv (one file: the program set is the
#          same at every level, so every level writes the same table).
#
# Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-12-02

"""gyrfalcon against peregrine, per clock, on the same programs.

Programs (the same set at every level; the level only names the CSV):

* peregrine's predictor stress streams (``predictor_streams.streams``) at
  the func repetition count, and the generated M-stress hazard program
  (``mext_program.generate``, seed 1, 300 blocks): the program set the two
  predictor tests run, less their random-``mem_wait`` re-runs, whose
  stall pattern is drawn per cycle and so lands on different instructions
  on the two cores (not a per-clock property of either);
* the C kernels in ``programs/kernels/`` (RV32IM, ``-O2``), each checking
  its own result;
* ``programs/m_basic.s``: the M-unit directed program whose test 1 is
  independent work passing a busy divide.

Builds (each core at its defaults): peregrine cacheless (``peregrine_tb_top``,
``MUL_DSP = 0``), peregrine cacheless with ``MUL_DSP = 1`` (its measured
contrast, PRD P8: a two-cycle multiply against gyrfalcon's pipelined one),
gyrfalcon cacheless (``gyrfalcon_tb_top``: CKPT_RESTORE, BP_EN = 1,
A_EXT = 0, MUL_DSP = 1), and the two cached tops (``peregrine_sys_tb_top``,
``gyrfalcon_sys_tb_top``).  Every image is built once, in the pytest
wrapper, and every build runs the same bytes.

Per program and build: tohost == 1 (the program's own check), spike
lockstep of the retire trace up to the tohost store, the RVFI trace rules,
the memory side-effect check and the shadow-regfile operand check.  After
all builds: every build retired the same architectural trace (pc, insn,
next PC, trap, rd and memory fields, beat by beat), so the instruction
counts compared are equal by construction.  The one allowed difference is
an rd value read from a register the program never wrote
(``UNINIT_READS``).

Cycle count, the same on both cores: the TB's cycle index counts falling
edges from the first one after reset release (cycle 0); a program's cycles
are the index of the cycle its tohost store retires on RVFI, plus one.
Instructions are the retired instructions up to and including that store.
IPC = instructions / cycles; the ratio is gyrfalcon cycles over peregrine
cycles (below 1 means gyrfalcon took fewer clocks).

No outcome is asserted: the test measures and reports.  It fails only on a
correctness check.
"""

import csv
import gzip
import hashlib
import json
import math
import os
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

from tbclasses.gyrfalcon.builds import BUILDS as GYR_TOPS                 # noqa: E402
from tbclasses.gyrfalcon.gyrfalcon_tb import load_peregrine, peregrine_package, tb_class  # noqa: E402

peregrine_package()
from tbclasses.peregrine.mext_program import generate, shadow_check       # noqa: E402
from tbclasses.peregrine.peregrine_sys_tb import PeregrineSysTB           # noqa: E402
from tbclasses.peregrine.peregrine_tb import PeregrineTB                  # noqa: E402
from tbclasses.peregrine.predictor_streams import check_alias, program, streams  # noqa: E402

bat = load_peregrine("battery")

TOOLCHAIN = os.environ.get("RISCV_TOOLCHAIN", "/mnt/data/tools/xpack-riscv-none-elf-gcc/bin")
SPIKE_ISA = "rv32im_zicsr_zifencei"
STREAM_LEVEL = "func"           # the streams' repetition count, every level
GEN_SEED, GEN_BLOCKS = 1, 300   # the generated hazard program, every level
MAX_CYCLES = 1_000_000
TESTS_DIR = Path(__file__).resolve().parent
KERNEL_DIR = TESTS_DIR / "programs" / "kernels"
KERNELS = ("vadd", "matmul", "divloop", "listchase", "bytecopy", "isort", "crc32", "bsearch")
DIRECTED = ("m_basic",)
CFLAGS = ["-march=rv32im_zicsr", "-mabi=ilp32", "-O2", "-ffreestanding", "-nostdlib",
          "-nostartfiles", "-fno-builtin", "-fno-tree-loop-distribute-patterns",
          # GCC 15 recognizes crc32.c's bit loop and replaces it with a
          # 1 KiB table lookup; the kernel exists to measure the bit loop.
          "-fno-optimize-crc"]
ARCH_FIELDS = ("pc", "insn", "pc_wdata", "trap", "trap_cause", "rd_addr", "rd_wdata",
               "mem_addr", "mem_rmask", "mem_wmask")
CSV_DIR = TESTS_DIR.parents[1] / "docs" / "csv"
# Program -> the instructions whose rd value may differ between the cores,
# because they return a register the program never wrote.  trap_shadow's
# handler saves the caller's x31 in mscratch on entry and swaps it back on
# exit (csrrw x31, mscratch, x31 = 0x340f9ff3), and the stream never writes
# x31 before its first ecall.  Register contents across a reset are not
# architecturally defined (the TB resets between programs in one
# simulation): peregrine's register file keeps the previous program's x31
# (its pass code, 1) and gyrfalcon's renamed register file comes out of
# reset at 0, so the exit swap returns 1 on one core and 0 on the other.
# Measured 2026-12-02; every other field of every beat matches.
UNINIT_READS = {"trap_shadow": (0x340F9FF3,)}

_PER_FL = "projects/components/riscv-ip/peregrine-rv32im/dv/filelists"
# build -> (core, toplevel, filelist, parameters).  Parameters are spelled
# out even where they equal the default, so the CSV's builds are explicit.
BUILDS = {
    "per_core": ("peregrine", "peregrine_tb_top", f"{_PER_FL}/peregrine_tb.f",
                 {"MUL_DSP": "0", "BP_EN": "1"}),
    "per_core_dsp": ("peregrine", "peregrine_tb_top", f"{_PER_FL}/peregrine_tb.f",
                     {"MUL_DSP": "1", "BP_EN": "1"}),
    "gyr_core": ("gyrfalcon", *GYR_TOPS["core"],
                 {"RECOVERY_MODE": "1", "RESTORE_REG": "0", "BP_EN": "1",
                  "A_EXT": "0", "MUL_DSP": "1"}),
    "per_sys": ("peregrine", "peregrine_sys_tb_top", f"{_PER_FL}/peregrine_sys_tb.f",
                {"MUL_DSP": "0", "BP_EN": "1"}),
    "gyr_sys": ("gyrfalcon", *GYR_TOPS["sys"],
                {"RECOVERY_MODE": "1", "RESTORE_REG": "0", "BP_EN": "1",
                  "A_EXT": "0", "MUL_DSP": "1"}),
}
# (gyrfalcon build, peregrine build) pairs whose cycle ratio is reported.
RATIOS = (("gyr_core", "per_core"), ("gyr_core", "per_core_dsp"), ("gyr_sys", "per_sys"))


# ---------------------------------------------------------------------------
# Images (built once, in the wrapper)
# ---------------------------------------------------------------------------

def _run(cmd: list) -> None:
    subprocess.run(cmd, check=True)


def _asm_elf(asm: Path, work: Path, name: str) -> Path:
    obj, elf = work / f"{name}.o", work / f"{name}.elf"
    _run([f"{TOOLCHAIN}/riscv-none-elf-as", "-march=rv32im_zicsr_zifencei", "-mabi=ilp32",
          str(asm), "-o", str(obj)])
    # -N: one segment at the link address (spike rejects the header page).
    _run([f"{TOOLCHAIN}/riscv-none-elf-ld", "--no-relax", "-N",
          f"-Ttext=0x{bat.LINK_BASE:x}", str(obj), "-o", str(elf)])
    return elf


def _c_elf(src: Path, work: Path) -> Path:
    elf = work / f"{src.stem}.elf"
    _run([f"{TOOLCHAIN}/riscv-none-elf-gcc", *CFLAGS, "-T", str(KERNEL_DIR / "link.ld"),
          "-Wl,-N", "-Wl,--no-relax", "-Wl,--no-warn-rwx-segments",
          str(KERNEL_DIR / "crt0.S"), str(src), "-o", str(elf)])
    return elf


def build_programs(work: Path) -> list:
    """Build every image and its spike log; return the manifest."""
    work.mkdir(parents=True, exist_ok=True)
    progs = []
    for s in streams(STREAM_LEVEL):
        asm = work / f"{s.name}.s"
        asm.write_text(program(s))
        elf = _asm_elf(asm, work, s.name)
        if s.alias_symbols:
            _, sym = bat.read_elf32(elf)
            check_alias(s.alias_symbols[2], sym[s.alias_symbols[0]], sym[s.alias_symbols[1]])
        progs.append(("stream", s.name, elf))
    gen = work / "generated.s"
    gen.write_text(generate(GEN_SEED, GEN_BLOCKS).text)
    progs.append(("stream", "generated", _asm_elf(gen, work, "generated")))
    for k in KERNELS:
        progs.append(("kernel", k, _c_elf(KERNEL_DIR / f"{k}.c", work)))
    for d in DIRECTED:
        progs.append(("directed", d, _asm_elf(TESTS_DIR / "programs" / f"{d}.s", work, d)))
    manifest = []
    for kind, name, elf in progs:
        log = work / f"spike_{name}.log"
        rc = bat.run_spike(SPIKE_ISA, elf, log)
        assert rc == 0, f"{name}: spike rc={rc} (the program fails its own check on spike)"
        manifest.append({"kind": kind, "name": name, "elf": str(elf), "spike_log": str(log)})
    (work / "manifest.json").write_text(json.dumps(manifest, indent=1))
    return manifest


# ---------------------------------------------------------------------------
# One build (cocotb)
# ---------------------------------------------------------------------------

def _make_tb(dut, core: str):
    if core == "gyrfalcon":
        return tb_class(dut)(dut, reset_addr=bat.LINK_BASE)
    if hasattr(dut, "u_top"):
        tb = PeregrineSysTB(dut, reset_addr=bat.LINK_BASE)
        tb.start_dport_monitor()
        return tb
    return PeregrineTB(dut, reset_addr=bat.LINK_BASE)


async def _run_program(dut, tb, prog: dict) -> dict:
    name, elf = prog["name"], prog["elf"]
    entry, symbols = bat.read_elf32(elf)
    words = dict(bat.elf_image(elf))
    if "irq_enable" in symbols:                 # generated program: no interrupts
        words[symbols["irq_enable"] >> 2] = 0
    await tb.assert_reset()
    await tb.backdoor_load(words)
    await tb.release_reset()
    value = await tb.run_to_tohost(symbols["tohost"], max_cycles=MAX_CYCLES)
    assert value == 1, f"{name}: tohost={value} (3 = wrong result, 5 = unexpected trap)"
    tb.check_order_sequence()
    tb.check_x0_rd_zero()
    tb.check_trap_beats()
    tb.check_mem_side_effects()
    if isinstance(tb, PeregrineSysTB):
        tb.check_dport()
    shadow_check(tb.trace)
    th = symbols["tohost"] & ~0x3
    stores = [i for i, b in enumerate(tb.trace)
              if b["mem_wmask"] and (b["mem_addr"] & ~0x3) == th]
    assert stores, f"{name}: no retired store to tohost in the trace"
    trace = tb.trace[:stores[-1] + 1]
    errors = bat.lockstep(trace, entry, bat.parse_spike_log(prog["spike_log"]))
    assert not errors, f"{name}: lockstep: " + "; ".join(errors[:5])
    arch = [[b[f] for f in ARCH_FIELDS] for b in trace]
    digest = hashlib.sha256(repr([tuple(a) for a in arch]).encode()).hexdigest()
    return arch, {"kind": prog["kind"], "name": name, "retired": len(trace),
            "cycles": trace[-1]["cycle"] + 1,
            "mispredicts": sum(b["bp_mispredict"] for b in trace),
            "m_ops": sum(1 for b in trace if (b["insn"] & 0xFE00007F) == 0x02000033),
            "digest": digest}


@cocotb.test(timeout_time=6000, timeout_unit="sec")
async def cocotb_test_gyrfalcon_vs_peregrine(dut):
    """Every program of the manifest on this build."""
    build = os.environ["BUILD"]
    work = Path(os.environ["VS_WORK"])
    manifest = json.loads((work / "manifest.json").read_text())
    tb = _make_tb(dut, BUILDS[build][0])
    await tb.ensure_clock()
    results, arch = [], {}
    for prog in manifest:
        arch[prog["name"]], r = await _run_program(dut, tb, prog)
        dut._log.info(f"{build:<13} {r['name']:<14} cycles {r['cycles']:>8} "
                      f"retired {r['retired']:>7} IPC {r['retired'] / r['cycles']:.3f} "
                      f"mispredicts {r['mispredicts']:>5}")
        results.append(r)
    (work / f"results_{build}.json").write_text(json.dumps(results, indent=1))
    # the architectural traces, for naming the first difference between builds
    with gzip.open(work / f"arch_{build}.json.gz", "wt") as f:
        json.dump(arch, f)


# ---------------------------------------------------------------------------
# The comparison (wrapper)
# ---------------------------------------------------------------------------

def _geomean(xs: list) -> float:
    return math.exp(sum(math.log(x) for x in xs) / len(xs))


def _check_uninit_only(work: Path, name: str, a: str, b: str) -> None:
    """Builds ``a`` and ``b`` retired different traces of ``name``: fail
    unless every difference is a read of a register the program never wrote
    (``UNINIT_READS``).  Control flow and addresses must still match on
    every beat; the message names the first other difference."""
    def load(build: str) -> list:
        with gzip.open(work / f"arch_{build}.json.gz", "rt") as f:
            return json.load(f)[name]

    ta, tb = load(a), load(b)
    assert len(ta) == len(tb), f"{name}: {a} retired {len(ta)}, {b} {len(tb)}"
    allowed = UNINIT_READS.get(name, ())
    for i, (x, y) in enumerate(zip(ta, tb)):
        if x == y:
            continue
        diff = {f: (hex(u), hex(v)) for f, u, v in zip(ARCH_FIELDS, x, y) if u != v}
        assert list(diff) == ["rd_wdata"] and x[1] in allowed, \
            (f"{name}: {b} retired a different architectural trace from {a}: "
             f"beat {i} pc 0x{x[0]:x} insn 0x{x[1]:08x}: {diff}")


def compare(work: Path, level: str) -> str:
    """Check the builds retired the same traces; write the CSV; return a table."""
    res = {b: {r["name"]: r for r in json.loads((work / f"results_{b}.json").read_text())}
           for b in BUILDS}
    names = list(res["per_core"])
    for b in BUILDS:
        assert list(res[b]) == names, f"{b} ran different programs"
        for n in names:
            if res[b][n]["digest"] != res["per_core"][n]["digest"]:
                _check_uninit_only(work, n, "per_core", b)
    header = ["program", "kind", "instructions", "m_ops"]
    for b in BUILDS:
        header += [f"{b}_cycles", f"{b}_ipc", f"{b}_mispredicts"]
    header += [f"ratio_{g}_over_{p}" for g, p in RATIOS]
    rows = []
    for n in names:
        r0 = res["per_core"][n]
        row = [n, r0["kind"], r0["retired"], r0["m_ops"]]
        for b in BUILDS:
            c = res[b][n]["cycles"]
            row += [c, f"{r0['retired'] / c:.4f}", res[b][n]["mispredicts"]]
        row += [f"{res[g][n]['cycles'] / res[p][n]['cycles']:.4f}" for g, p in RATIOS]
        rows.append(row)
    # summary rows: totals over all programs, then per kind; geomean of ratios
    groups = [("all", names)] + [(k, [n for n in names if res["per_core"][n]["kind"] == k])
                                 for k in ("stream", "kernel", "directed")]
    summary = []
    for label, sel in groups:
        insns = sum(res["per_core"][n]["retired"] for n in sel)
        row = [f"total_{label}", label, insns, sum(res["per_core"][n]["m_ops"] for n in sel)]
        for b in BUILDS:
            c = sum(res[b][n]["cycles"] for n in sel)
            row += [c, f"{insns / c:.4f}", sum(res[b][n]["mispredicts"] for n in sel)]
        row += [f"{sum(res[g][n]['cycles'] for n in sel) / sum(res[p][n]['cycles'] for n in sel):.4f}"
                for g, p in RATIOS]
        summary.append(row)
        gm = [f"geomean_{label}", label, "", ""] + [""] * (3 * len(BUILDS))
        gm += [f"{_geomean([res[g][n]['cycles'] / res[p][n]['cycles'] for n in sel]):.4f}"
               for g, p in RATIOS]
        summary.append(gm)
    CSV_DIR.mkdir(parents=True, exist_ok=True)
    with open(CSV_DIR / "vs_peregrine.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(header)
        w.writerows(rows + summary)
    cols = ["per_core", "per_core_dsp", "gyr_core", "per_sys", "gyr_sys"]
    lines = [f"gyrfalcon vs peregrine ({level}): cycles (IPC); ratio = gyrfalcon / peregrine",
             f"{'program':<16}{'insns':>8}" + "".join(f"{c:>19}" for c in cols)
             + "".join(f"{'core/core':>16}{'core/dsp':>16}{'sys/sys':>16}")]
    by = {r[0]: r for r in rows + summary}
    for key in names + [s[0] for s in summary]:
        r = by[key]
        if key.startswith("geomean"):
            lines.append(f"{key:<16}{'':>8}{'':>95}" + "".join(f"{x:>16}" for x in r[-3:]))
            continue
        cells = []
        for b in cols:
            i = header.index(f"{b}_cycles")
            cells.append(f"{r[i]:>10} ({r[i + 1][:5]})")
        lines.append(f"{key:<16}{r[2]:>8}" + "".join(f"{c:>19}" for c in cells)
                     + "".join(f"{x:>16}" for x in r[-3:]))
    return "\n".join(lines) + "\n"


@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"gyrfalcon_vs_peregrine {lvl}") for lvl in reg_level_grid()])
def test_gyrfalcon_vs_peregrine(request, test_level, description):
    """Pytest wrapper: build the images, run every build, compare, write the CSV."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    work = Path(log_dir) / f"vs_peregrine_{test_level}"
    build_programs(work)
    for build, (_, toplevel, filelist, params) in BUILDS.items():
        verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                              filelist_path=filelist)
        testcase = "cocotb_test_gyrfalcon_vs_peregrine"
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
                "VS_WORK": str(work),
                "COCOTB_LOG_LEVEL": "INFO",
                "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{name}.xml"),
                **level_env(test_level),
            },
            parameters={"RESET_ADDR": str(bat.LINK_BASE), **params},
            waves=bool(int(os.environ.get("WAVES", "0"))),
            keep_files=True,
            compile_args=["--trace", "--trace-structs", "--timescale", "1ns/1ps",
                          "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND"],
        )
    print(compare(work, test_level))

# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_merlin_drill_fixture
# Purpose: Generator and keeper of the core_drills merlin RTL fixture,
#          bin/apps/core_drills/test/fixtures/merlin_pipe.js.  Every pack
#          program of the browser app is run on merlin_tb_top, and its RVFI
#          retire beats (with cycle) plus five internal probes per cycle are
#          held against the committed fixture, which the app's node suite
#          holds pipe_merlin.js and interp.js to.
#
# Documentation: vault/handbook/tools/apps/core-drills.md
# Subsystem: riscv-ip/merlin-rv32i
#
# Author: sean galloway
# Created: 2026-11-28

"""merlin RTL fixture for the core_drills browser app.

Five steps (core_drills design spec sec. 9):

1. ``node bin/apps/core_drills/test/export_programs.js`` gives every pack
   program's text and the app assembler's words.
2. The same text is assembled with ``riscv-none-elf-as`` (no relaxation,
   linked at 0) and the words must be identical.
3. Each program runs on ``merlin_tb_top`` through ``MerlinTB`` (one build,
   images loaded through the TB backdoor over a zeroed window).  The regfile
   has no reset, so a program must write every register before it reads
   it; the kestrel golden interpreter enforces that.
4. Every RVFI beat is recorded with its cycle, and per cycle the five
   probes ``ex_fwd_a``, ``ex_fwd_b``, ``stall_lu``, ``stall_ldbr`` and
   ``ex_flush`` are sampled from ``u_merlin_core``.  The names are pinned: a
   rename fails here, loudly.  The trace is also golden-diffed against the
   kestrel interpreter, so the fixture cannot record a wrong value.
5. The fixture text is compared with the committed file, or rewritten when
   ``CORE_DRILLS_REGEN=1``.

Cycles are normalised so the first retire is cycle 4 (cycle 0 = the first
fetch after reset), the pipe_merlin convention.  The probe word per cycle is
``ex_fwd_a | ex_fwd_b << 2 | stall_lu << 4 | stall_ldbr << 5 | ex_flush << 6``
for cycles 0 through the halting retire.

Regenerate (after an RTL or pack change that moves the timing)::

    source env_python
    cd projects/components/riscv-ip/merlin-rv32i/dv/tests
    make clean-all
    CORE_DRILLS_REGEN=1 pytest test_merlin_drill_fixture.py -v

and commit the fixture with the change that caused it.
"""

import json
import os
import subprocess
import sys
import tempfile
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

from tbclasses.merlin.merlin_tb import MerlinTB, RV32IInterpreter

REPO = Path(__file__).resolve().parents[6]
APP_TEST = REPO / "bin" / "apps" / "core_drills" / "test"
EXPORT = APP_TEST / "export_programs.js"
FIXTURE = APP_TEST / "fixtures" / "merlin_pipe.js"
FIXTURE_REL = "bin/apps/core_drills/test/fixtures/merlin_pipe.js"
GENERATOR_REL = ("projects/components/riscv-ip/merlin-rv32i/dv/tests/"
                 "test_merlin_drill_fixture.py")
TOOLCHAIN = os.environ.get("RISCV_TOOLCHAIN", "/mnt/data/tools/xpack-riscv-none-elf-gcc/bin")

# Pinned u_merlin_core probe names and their bit positions in the probe word.
PROBES = (("ex_fwd_a", 0), ("ex_fwd_b", 2), ("stall_lu", 4),
          ("stall_ldbr", 5), ("ex_flush", 6))
BEAT_FIELDS = ("cycle", "pc", "insn", "rd_addr", "rd_wdata", "pc_wdata", "trap")
FIRST_RETIRE_CYCLE = 4
MAX_CYCLES = 3000
CLEAR_WORDS = 128          # words zeroed below every image (code + data at 0x100)
CLEAR_TAIL = 16            # zero words past the image end (wrong-path fetch)
REGEN_CMD = ("source env_python && cd projects/components/riscv-ip/merlin-rv32i/dv/tests"
             " && make clean-all && CORE_DRILLS_REGEN=1 pytest test_merlin_drill_fixture.py -v")


# ---------------------------------------------------------------------------
# Host side: export, GNU assembly, fixture text
# ---------------------------------------------------------------------------

def export_programs() -> list:
    """Every pack program from the app, with the app assembler's words."""
    out = subprocess.run(["node", str(EXPORT)], check=True, capture_output=True, text=True)
    programs = json.loads(out.stdout)["programs"]
    for p in programs:
        assert not p["errors"], f"{p['key']}: the app assembler reports {p['errors']}"
    return programs


def gnu_words(asm: str, work: Path, name: str) -> list:
    """Assemble with riscv-none-elf-as, link at 0, return the .text words."""
    src, obj, elf, binf = (work / f"{name}{ext}" for ext in (".s", ".o", ".elf", ".bin"))
    src.write_text(asm)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-as", "-march=rv32i", "-mabi=ilp32",
                    "-mno-relax", str(src), "-o", str(obj)], check=True)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-ld", "--no-relax", "-N", "-Ttext=0",
                    "-e", "0", "--no-warn-rwx-segments", str(obj), "-o", str(elf)],
                   check=True)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-objcopy", "-O", "binary", "-j", ".text",
                    str(elf), str(binf)], check=True)
    # The linker pads the output section to its alignment (a .balign 128
    # makes .text a multiple of 128 bytes); the assembler's own .text size
    # is the program.
    hdr = subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-objdump", "-h", str(obj)],
                         check=True, capture_output=True, text=True).stdout
    size = next(int(ln.split()[2], 16) for ln in hdr.splitlines()
                if len(ln.split()) > 2 and ln.split()[1] == ".text")
    data = binf.read_bytes()[:size]
    assert len(data) == size and size % 4 == 0, f"{name}: .text is {size} bytes"
    return [int.from_bytes(data[i:i + 4], "little") for i in range(0, len(data), 4)]


def check_against_gnu(programs: list, work: Path) -> None:
    for p in programs:
        want = gnu_words(p["asm"], work, p["key"].replace("/", "__"))
        got = p["words"]
        if got != want:
            for i, (g, w) in enumerate(zip(got + [None] * len(want), want + [None] * len(got))):
                if g != w:
                    raise AssertionError(
                        f"{p['key']}: app assembler differs from GNU as at word {i} "
                        f"(app={g if g is None else hex(g)}, gnu={w if w is None else hex(w)})")


def fixture_text(programs: list, results: dict) -> str:
    lines = [
        f"// GENERATED by {GENERATOR_REL} -- do not edit; regen: {REGEN_CMD}",
        "var CORED_FIXTURES = (typeof window !== 'undefined' ? window : globalThis).CORED_FIXTURES ||",
        "  ((typeof window !== 'undefined' ? window : globalThis).CORED_FIXTURES = {});",
        "CORED_FIXTURES.merlin_pipe = {",
        f"  generator: '{GENERATOR_REL}',",
        "  assembler: 'riscv-none-elf-as -march=rv32i -mabi=ilp32 -mno-relax; ld --no-relax -Ttext=0',",
        "  probeEncoding: 'ex_fwd_a | ex_fwd_b << 2 | stall_lu << 4 | stall_ldbr << 5 | ex_flush << 6',",
        f"  beatFields: [{', '.join(repr(f) for f in BEAT_FIELDS)}],",
        f"  firstRetireCycle: {FIRST_RETIRE_CYCLE},",
        "  programs: {",
    ]
    for n, p in enumerate(programs):
        r = results[p["key"]]
        lines.append(f"    '{p['key']}': {{")
        lines.append(f"      words: [{', '.join(str(w) for w in p['words'])}],")
        lines.append("      beats: [")
        for b in r["beats"]:
            lines.append(f"        [{', '.join(str(b[f]) for f in BEAT_FIELDS)}],")
        lines.append("      ],")
        lines.append(f"      probes: [{', '.join(str(v) for v in r['probes'])}]")
        lines.append("    }" + ("," if n + 1 < len(programs) else ""))
    lines += ["  }", "};", ""]
    return "\n".join(lines)


def first_difference(old: str, new: str) -> str:
    a, b = old.splitlines(), new.splitlines()
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return f"line {i + 1}:\n  committed: {x[:160]}\n  rtl:       {y[:160]}"
    return f"length differs (committed {len(a)} lines, rtl {len(b)} lines)"


# ---------------------------------------------------------------------------
# cocotb side
# ---------------------------------------------------------------------------

def _read_json(path: str):
    with open(path) as fh:
        return json.load(fh)


def _write_json(path: str, data) -> None:
    with open(path, "w") as fh:
        json.dump(data, fh)


def _probe_word(core) -> int:
    word = 0
    for name, shift in PROBES:
        word |= int(getattr(core, name).value) << shift
    return word


async def _run_one(dut, tb, words: list) -> dict:
    image = {i: 0 for i in range(max(CLEAR_WORDS, len(words) + CLEAR_TAIL))}
    image.update({i: w for i, w in enumerate(words)})
    await tb.assert_reset()
    await tb.backdoor_load(image)
    await tb.release_reset()

    core = dut.u_merlin_core
    probes, beats = [], []
    tb.trace = []
    for cycle in range(MAX_CYCLES):
        await FallingEdge(dut.clk)
        probes.append(_probe_word(core))
        if int(dut.rvfi_valid.value):
            beat = tb._sample_beat(cycle)
            tb.trace.append(beat)
            beats.append(beat)
        if int(dut.halt.value):
            tb.halt_cause = int(dut.halt_cause.value)
            tb.halt_pc = int(dut.rvfi_pc_rdata.value)
            break
    else:
        raise AssertionError(f"no halt after {MAX_CYCLES} cycles")

    golden = RV32IInterpreter({i: w for i, w in enumerate(words)}, reset_addr=0)
    golden.run()
    tb.check_halt(expected_cause=golden.halt_cause, expected_halt_pc=golden.halt_pc)
    tb.check_order_sequence()
    tb.check_trace(golden.trace)

    base = beats[0]["cycle"] - FIRST_RETIRE_CYCLE
    assert base >= 0, "first retire came less than four cycles after reset"
    out_beats = []
    for b in beats:
        nb = dict(b)
        nb["cycle"] = b["cycle"] - base
        out_beats.append(nb)
    return {"beats": out_beats, "probes": probes[base:beats[-1]["cycle"] + 1]}


@cocotb.test(timeout_time=200, timeout_unit="ms")
async def cocotb_test_merlin_drill_fixture(dut):
    """Run every exported pack program and record beats + probes."""
    programs = _read_json(os.environ["CORE_DRILLS_PROGRAMS"])
    tb = MerlinTB(dut, reset_addr=0)
    await tb.ensure_clock()
    results = {}
    for p in programs:
        results[p["key"]] = await _run_one(dut, tb, p["words"])
        dut._log.info(f"{p['key']}: {len(results[p['key']]['beats'])} beats, "
                      f"{len(results[p['key']]['probes'])} cycles")
    _write_json(os.environ["CORE_DRILLS_RESULTS"], results)


# ---------------------------------------------------------------------------
# pytest wrapper
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"merlin_drill_fixture {lvl}") for lvl in reg_level_grid()])
def test_merlin_drill_fixture(request, test_level, description):
    """Export, GNU-check, simulate, then compare (or regenerate) the fixture."""
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    test_name_plus_params = f"cocotb_test_merlin_drill_fixture_{test_level}"
    log_path = os.path.join(log_dir, f"{test_name_plus_params}.log")
    sim_build = sim_build_path(tests_dir, test_name_plus_params)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    results_xml = os.path.join(log_dir, f"results_{test_name_plus_params}.xml")

    programs = export_programs()
    work = Path(tempfile.mkdtemp(prefix="core_drills_", dir=sim_build))
    check_against_gnu(programs, work)
    programs_json = work / "programs.json"
    results_json = work / "results.json"
    programs_json.write_text(json.dumps([{"key": p["key"], "words": p["words"]}
                                         for p in programs]))

    verilog_sources, includes = get_sources_from_filelist(
        repo_root=repo_root,
        filelist_path="projects/components/riscv-ip/merlin-rv32i/dv/filelists/merlin_tb.f",
    )
    extra_env = {
        "DUT": "merlin_tb_top",
        "LOG_PATH": log_path,
        "COCOTB_LOG_LEVEL": "INFO",
        "COCOTB_RESULTS_FILE": results_xml,
        "CORE_DRILLS_PROGRAMS": str(programs_json),
        "CORE_DRILLS_RESULTS": str(results_json),
        **level_env(test_level),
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
        testcase="cocotb_test_merlin_drill_fixture",
        sim_build=sim_build,
        extra_env=extra_env,
        parameters={"RESET_ADDR": "0"},
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True,
        compile_args=compile_args,
    )

    results = json.loads(results_json.read_text())
    text = fixture_text(programs, results)
    if os.environ.get("CORE_DRILLS_REGEN") == "1":
        FIXTURE.parent.mkdir(parents=True, exist_ok=True)
        FIXTURE.write_text(text)
        return
    assert FIXTURE.exists(), f"{FIXTURE_REL} is missing; regenerate: {REGEN_CMD}"
    committed = FIXTURE.read_text()
    assert committed == text, (
        f"{FIXTURE_REL} is stale against the RTL or the packs; first difference at "
        f"{first_difference(committed, text)}\nregenerate: {REGEN_CMD}")

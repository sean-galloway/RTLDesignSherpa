# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: bpred_fixture
# Purpose: Writes the core_drills mode-3 fixture: every gate predictor stress
#          stream run on spike, reduced to predictor events, and replayed
#          through BpredModel in program order.  The browser app's bpred.js
#          must reproduce every prediction, flag, final table and count.
#
# Documentation: docs/superpowers/specs/2026-11-27-core-drills-app-design.md sec. 10
# Subsystem: riscv-ip/peregrine-rv32im
#
# Author: sean galloway
# Created: 2026-11-28

"""core_drills predictor fixture (``bpred_streams.js``).

Per ``streams('gate')`` program: build the ELF the predictor test builds,
check its aliasing pair, run spike, keep the commits from the ELF entry to
the store to ``tohost`` (inclusive; the ``1: j 1b`` spin never lands), and
resolve each control instruction's outcome from the next commit's pc.  The
stream is replayed through ``BpredModel(32, 256, unknown_counters=False)``
in program order: ``predict_one(pc)``, then ``update(...)``.

The fixture keeps every control instruction plus every non-control
instruction whose lookup predicts taken; nothing else can change the
predictor, and the generator asserts that the filtered replay ends in the
full replay's state.

Regenerate (repo root): ``source env_python && python3 <this file>``.
"""

import hashlib
import subprocess
import sys
import tempfile
from pathlib import Path

_DV_DIR = Path(__file__).resolve().parents[2]
_TESTS_DIR = _DV_DIR / "tests"
for _p in (_DV_DIR, _TESTS_DIR):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from test_peregrine_predictor import SPIKE_ISA, build_elf

from tbclasses.peregrine.battery import parse_spike_log, read_elf32, run_spike
from tbclasses.peregrine.bpred_model import (
    MASK32,
    OPC_BRANCH,
    OPC_JAL,
    OPC_JALR,
    BpredModel,
)
from tbclasses.peregrine.predictor_streams import check_alias, program, streams

LEVEL = "gate"
BTB_ENTRIES = 32
BHT_ENTRIES = 256
OPC_STORE = 0x23
_REPO_ROOT = Path(__file__).resolve().parents[7]
_SELF_DIR = Path(__file__).resolve().parent
GENERATOR = Path(__file__).resolve().relative_to(_REPO_ROOT).as_posix()
FIXTURE = _REPO_ROOT / "bin/apps/core_drills/test/fixtures/bpred_streams.js"
SOURCES = ("bpred_model.py", "predictor_streams.py")
REGEN_CMD = f"source env_python && python3 {GENERATOR}"


def source_hashes() -> dict:
    """sha256 of the model and stream sources, keyed by file name."""
    return {n: hashlib.sha256((_SELF_DIR / n).read_bytes()).hexdigest() for n in SOURCES}


def _b_imm(insn: int) -> int:
    imm = (((insn >> 31) & 1) << 12) | (((insn >> 7) & 1) << 11) | \
          (((insn >> 25) & 0x3F) << 5) | (((insn >> 8) & 0xF) << 1)
    return imm - (1 << 13) if imm & 0x1000 else imm


def _j_imm(insn: int) -> int:
    imm = (((insn >> 31) & 1) << 20) | (((insn >> 12) & 0xFF) << 12) | \
          (((insn >> 20) & 1) << 11) | (((insn >> 21) & 0x3FF) << 1)
    return imm - (1 << 21) if imm & 0x10_0000 else imm


def _kind(insn: int) -> str:
    return {OPC_BRANCH: "br", OPC_JAL: "jal", OPC_JALR: "jalr"}.get(insn & 0x7F, "other")


def commits(records: list, entry: int, finish: int, name: str) -> list:
    """(pc, insn, trapped) from the ELF entry to the tohost store, inclusive."""
    start = next((i for i, r in enumerate(records) if r[0] == "c" and r[1] == entry), None)
    assert start is not None, f"{name}: no spike commit at the ELF entry 0x{entry:x}"
    out = []
    for rec in records[start:]:
        if rec[0] == "x":
            assert out, f"{name}: spike exception before the first commit"
            out[-1] = (out[-1][0], out[-1][1], True)
            continue
        pc, insn = rec[1], rec[2]
        out.append((pc, insn, False))
        if pc >= finish and (insn & 0x7F) == OPC_STORE:
            return out
    raise AssertionError(f"{name}: spike never reached the tohost store after 0x{finish:x}")


def resolve(stream: list, check: int, name: str) -> list:
    """Per commit: (pc, kind, taken, target).  target is the next pc when taken, else 0."""
    beats = []
    for k, (pc, insn, trapped) in enumerate(stream):
        kind = _kind(insn)
        if kind == "other":
            beats.append((pc, kind, 0, 0))
            continue
        assert not trapped, f"{name}: a control instruction trapped at 0x{pc:08x}"
        assert k + 1 < len(stream), f"{name}: the stream ends on a control instruction"
        nxt = stream[k + 1][0]
        fall = (pc + 4) & MASK32
        if kind == "br":
            dest = (pc + _b_imm(insn)) & MASK32
            assert dest != fall, f"{name}: branch at 0x{pc:08x} targets its fall-through"
            assert nxt in (dest, fall), f"{name}: branch at 0x{pc:08x} went to 0x{nxt:08x}"
            taken = nxt == dest
        else:
            if kind == "jal":
                assert nxt == (pc + _j_imm(insn)) & MASK32, \
                    f"{name}: jal at 0x{pc:08x} went to 0x{nxt:08x}"
            taken = True
        beats.append((pc, kind, int(taken), nxt if taken else 0))
    # The program's own verdict: the bne in `check` falls through on a pass.
    bne = next(b for b in beats if b[0] >= check and b[1] == "br")
    assert not bne[2], f"{name}: the program's result check failed on spike"
    return beats


def replay(events: list):
    """Program-order replay; ([predTaken, predTarget, mispredict], model)."""
    model = BpredModel(BTB_ENTRIES, BHT_ENTRIES, unknown_counters=False)
    expect = []
    for pc, kind, taken, target in events:
        p_taken, p_target = model.predict_one(pc)
        p_target = p_target if p_taken else 0
        mp = (p_taken != bool(taken)) or (bool(taken) and p_target != target)
        expect.append([int(p_taken), p_target, int(mp)])
        model.update(pc, kind == "br", kind in ("jal", "jalr"), bool(taken),
                     target if taken else (pc + 4) & MASK32, p_taken)
    return expect, model


def final_state(model: BpredModel) -> dict:
    """Valid BTB entries by index (target as a byte address) and all BHT counters."""
    btb = [[i, tag, (tgt << 2) & MASK32, int(unc)]
           for i, (tag, tgt, unc) in sorted(model.btb.items())]
    bht = []
    for i in range(BHT_ENTRIES):
        vals = model._counter(i)
        assert len(vals) == 1, f"BHT[{i}] is not exact: {vals}"
        bht.append(next(iter(vals)))
    return {"btb": btb, "bht": bht}


def stream_fixture(s, work: Path) -> dict:
    elf = build_elf(program(s), work, s.name)
    entry, sym = read_elf32(elf)
    if s.alias_symbols:
        check_alias(s.alias_symbols[2], sym[s.alias_symbols[0]], sym[s.alias_symbols[1]])
    log = work / f"spike_{s.name}.log"
    rc = run_spike(SPIKE_ISA, elf, log)
    assert rc == 0, f"{s.name}: spike rc={rc}"
    beats = resolve(commits(parse_spike_log(log), entry, sym["finish"], s.name),
                    sym["check"], s.name)
    full_expect, full_model = replay(beats)
    keep = [i for i, b in enumerate(beats) if b[1] != "other" or full_expect[i][0]]
    events = [beats[i] for i in keep]
    expect, model = replay(events)
    assert expect == [full_expect[i] for i in keep], \
        f"{s.name}: the filtered replay predicted differently from the full one"
    assert (model.btb, model.bht) == (full_model.btb, full_model.bht), \
        f"{s.name}: the filtered replay ends in a different state from the full one"
    assert sum(e[2] for e in full_expect) == sum(e[2] for e in expect), \
        f"{s.name}: a dropped instruction mispredicted"
    return {"events": [list(e) for e in events], "expect": expect,
            "final": final_state(model),
            "counts": {"events": len(events), "mispredicts": sum(e[2] for e in expect),
                       "taken": sum(e[2] for e in events)}}


def _ints(xs) -> str:
    return "[" + ", ".join(str(x) for x in xs) + "]"


def _rows(rows, indent: str) -> str:
    return "[\n" + ",\n".join(indent + "  " + _ints(r) for r in rows) + "\n" + indent + "]"


def render(data: dict) -> str:
    """The fixture text: stable order, plain decimal, ASCII."""
    hashes = source_hashes()
    out = [f"// GENERATED by {GENERATOR} -- do not edit; regen: {REGEN_CMD}",
           "var CORED_FIXTURES = (typeof window !== 'undefined' ? window : globalThis).CORED_FIXTURES ||",
           "  ((typeof window !== 'undefined' ? window : globalThis).CORED_FIXTURES = {});",
           "CORED_FIXTURES.bpred_streams = {",
           f"  generator: '{GENERATOR}', level: '{LEVEL}',",
           "  sources: { " + ", ".join(f"'{n}': '{hashes[n]}'" for n in SOURCES) + " },",
           (f"  config: {{ btbEntries: {BTB_ENTRIES}, bhtEntries: {BHT_ENTRIES}, "
            f"installCtr: 1, bhtInit: {next(iter(BpredModel()._counter(0)))} }},"),
           "  streams: {"]
    blocks = []
    for name, st in data.items():
        ind = "      "
        events = "[\n" + ",\n".join(f"{ind}  [{pc}, '{k}', {t}, {tg}]"
                                    for pc, k, t, tg in st["events"]) + f"\n{ind}]"
        c = st["counts"]
        blocks.append(
            f"    '{name}': {{\n"
            f"{ind}events: {events},\n"
            f"{ind}expect: {_rows(st['expect'], ind)},\n"
            f"{ind}final: {{\n"
            f"{ind}  btb: {_rows(st['final']['btb'], ind + '  ')},\n"
            f"{ind}  bht: {_ints(st['final']['bht'])}\n"
            f"{ind}}},\n"
            f"{ind}counts: {{ events: {c['events']}, mispredicts: {c['mispredicts']}, "
            f"taken: {c['taken']} }}\n"
            f"    }}")
    out.append(",\n".join(blocks))
    out += ["  }", "};", ""]
    text = "\n".join(out)
    text.encode("ascii")
    return text


def generate(path: Path = FIXTURE) -> dict:
    """Build, run and replay every gate stream; write the fixture to ``path``."""
    # Install value and power-up counter the format assumes (BpredModel.update doc).
    probe = BpredModel(BTB_ENTRIES, BHT_ENTRIES, unknown_counters=False)
    probe.update(0, True, False, True, 0x100, False)
    assert probe.bht[0] == frozenset({1}), "BpredModel no longer installs a counter at 01"
    data = {}
    with tempfile.TemporaryDirectory(prefix="bpred_fixture_") as tmp:
        for s in streams(LEVEL):
            print(f"bpred_fixture: {s.name}", file=sys.stderr, flush=True)
            data[s.name] = stream_fixture(s, Path(tmp))
            c = data[s.name]["counts"]
            print(f"  events {c['events']} mispredicts {c['mispredicts']} taken {c['taken']}",
                  file=sys.stderr, flush=True)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(render(data).encode("ascii"))
    return data


if __name__ == "__main__":
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else FIXTURE
    try:
        generate(out)
    except (AssertionError, subprocess.CalledProcessError) as exc:
        sys.exit(f"bpred_fixture: FAILED: {exc}")
    print(f"bpred_fixture: wrote {out}", file=sys.stderr)

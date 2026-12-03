# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: test_gyrfalcon_drill_fixture
# Purpose: Generator and keeper of the core_drills ROB Viewer fixture,
#          bin/apps/core_drills/test/fixtures/gyrfalcon_rob.js (mode 4).
#          Every program of packs/gyrfalcon.js runs on gyrfalcon_tb_top
#          under both recovery modes; the machine is sampled every cycle
#          (map tables, free list, busy bits, ROB, stations, execute units,
#          CDBs, store buffer, checkpoint ring) and held against the
#          committed fixture, which is all the viewer shows.
#
# Documentation: docs/superpowers/specs/2026-12-02-core-drills-rob-viewer-design.md,
#                vault/handbook/tools/apps/core-drills.md
# Subsystem: riscv-ip/gyrfalcon-rv32ima
#
# Author: sean galloway
# Created: 2026-12-02

"""gyrfalcon RTL fixture for the core_drills ROB Viewer.

Steps (design spec sec. 5):

1. ``node bin/apps/core_drills/test/export_programs.js gyrfalcon`` gives
   every gyrfalcon pack program's text.
2. GNU as / ld (``rv32ima_zicsr_zifencei``, linked at the battery's
   LINK_BASE, the directed tests' flags); ``objdump -d`` gives each text
   word's disassembly.
3. One Verilator build per recovery mode (``RECOVERY_MODE`` 1 = ckpt,
   0 = flush) of the cacheless ``gyrfalcon_tb_top``, ``MUL_DSP = 1``,
   ``A_EXT = 1``; each program runs to its tohost store.
4. The directed tests' checks: tohost == 1, RVFI order, x0, trap beats (no
   trap is expected), store side effects, spike lockstep.  The fixture
   cannot record a wrong value.
5. Every cycle the machine is sampled at the falling edge in the ReadOnly
   phase: registers hold the state the cycle starts from, and the
   combinational signals (CDBs, flush, restore, RVFI) say what the next
   edge does.  The record ends at the cycle the tohost store retires.
6. The fixture text is compared with the committed file, or rewritten when
   ``CORE_DRILLS_REGEN=1``.

Regenerate (after an RTL or pack change that moves the timing)::

    source env_python
    cd projects/components/riscv-ip/gyrfalcon-rv32ima/dv/tests
    make clean-all
    CORE_DRILLS_REGEN=1 pytest test_gyrfalcon_drill_fixture.py -v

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
from cocotb.triggers import FallingEdge, ReadOnly
from cocotb_test.simulator import run

from TBClasses.shared.filelist_utils import get_sources_from_filelist
from TBClasses.shared.test_levels import level_env, reg_level_grid
from TBClasses.shared.utilities import get_paths, sim_build_path

_DV_DIR = str(Path(__file__).resolve().parents[1])
if _DV_DIR not in sys.path:
    sys.path.insert(0, _DV_DIR)

from tbclasses.gyrfalcon.builds import BUILDS                              # noqa: E402
from tbclasses.gyrfalcon.gyrfalcon_tb import core_of, load_peregrine, tb_class  # noqa: E402

bat = load_peregrine("battery")

REPO = Path(__file__).resolve().parents[6]
APP_TEST = REPO / "bin" / "apps" / "core_drills" / "test"
EXPORT = APP_TEST / "export_programs.js"
FIXTURE = APP_TEST / "fixtures" / "gyrfalcon_rob.js"
FIXTURE_REL = "bin/apps/core_drills/test/fixtures/gyrfalcon_rob.js"
GENERATOR_REL = ("projects/components/riscv-ip/gyrfalcon-rv32ima/dv/tests/"
                 "test_gyrfalcon_drill_fixture.py")
TOOLCHAIN = os.environ.get("RISCV_TOOLCHAIN", "/mnt/data/tools/xpack-riscv-none-elf-gcc/bin")
MARCH = "rv32ima_zicsr_zifencei"
SPIKE_ISA = "rv32ima_zicsr_zifencei"
MAX_CYCLES = 5000
REGEN_CMD = ("source env_python && cd projects/components/riscv-ip/gyrfalcon-rv32ima/dv/tests"
             " && make clean-all && CORE_DRILLS_REGEN=1 pytest test_gyrfalcon_drill_fixture.py -v")

# Recovery mode name -> RECOVERY_MODE, in fixture order.
MODES = (("ckpt", 1), ("flush", 0))

# Per-cycle row layout (the viewer reads it by these names; spec sec. 5).
CYCLE_FIELDS = ("robHead", "robTail", "flHead", "flChead", "flTail", "ckHead", "ckTail",
                "sqHead", "sqCmt", "sqTail", "flags", "nCommit", "busyLo", "busyHi",
                "exec", "cdb", "rs", "sq", "specMap", "comMap", "fl")
UOP_FIELDS = ("rob", "pc", "rd", "pd", "pdOld", "unit", "dispatch", "issue", "done",
              "end", "fate")
BEAT_FIELDS = ("cycle", "slot", "rob", "pc", "rd", "rdWdata", "mispredict")
EXEC_UNITS = ("alu0", "alu1", "mul", "div", "lsA")
STATIONS = ("alu0", "alu1", "ls")
FLAG_FLUSH, FLAG_RESTORE, FLAG_REDIRECT, FLAG_FORWARD = 1, 2, 4, 8


# ---------------------------------------------------------------------------
# Host side: export, GNU assembly, disassembly, fixture text
# ---------------------------------------------------------------------------

def export_programs() -> list:
    """The gyrfalcon pack's programs (text only: the pack is GNU-assembled)."""
    out = subprocess.run(["node", str(EXPORT), "gyrfalcon"], check=True,
                         capture_output=True, text=True)
    programs = json.loads(out.stdout)["programs"]
    assert programs, "export_programs.js gyrfalcon returned no programs"
    return programs


def build_elf(asm: str, work: Path, name: str) -> Path:
    """Assemble and link at LINK_BASE with the directed tests' flags."""
    src, obj, elf = (work / f"{name}{ext}" for ext in (".s", ".o", ".elf"))
    src.write_text(asm)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-as", f"-march={MARCH}", "-mabi=ilp32",
                    str(src), "-o", str(obj)], check=True)
    subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-ld", "--no-relax", "-N",
                    f"-Ttext=0x{bat.LINK_BASE:x}", str(obj), "-o", str(elf)], check=True)
    return elf


def listing(elf: Path) -> list:
    """[pc, word, text] for every disassembled .text word."""
    out = subprocess.run([f"{TOOLCHAIN}/riscv-none-elf-objdump", "-d", str(elf)], check=True,
                         capture_output=True, text=True).stdout
    rows = []
    for ln in out.splitlines():
        parts = ln.split("\t")
        if len(parts) < 3 or not parts[0].strip().endswith(":"):
            continue
        try:
            pc = int(parts[0].strip()[:-1], 16)
            word = int(parts[1].strip(), 16)
        except ValueError:
            continue
        text = " ".join(" ".join(parts[2:]).split("#")[0].split())
        rows.append([pc, word, text])
    assert rows, f"{elf.name}: objdump gave no instructions"
    return rows


def _js(v) -> str:
    """Compact, deterministic JS literal (ASCII, single-quoted strings)."""
    if isinstance(v, str):
        return "'" + v.replace("\\", "\\\\").replace("'", "\\'") + "'"
    if isinstance(v, bool):
        return "1" if v else "0"
    if isinstance(v, int):
        return str(v)
    if isinstance(v, (list, tuple)):
        return "[" + ",".join(_js(x) for x in v) + "]"
    if isinstance(v, dict):
        return "{" + ",".join(f"{k}:{_js(x)}" for k, x in v.items()) + "}"
    raise TypeError(f"no JS literal for {type(v)}")


def fixture_text(programs: list, listings: dict, results: dict) -> str:
    lines = [
        f"// GENERATED by {GENERATOR_REL} -- do not edit; regen: {REGEN_CMD}",
        "var CORED_FIXTURES = (typeof window !== 'undefined' ? window : globalThis).CORED_FIXTURES ||",
        "  ((typeof window !== 'undefined' ? window : globalThis).CORED_FIXTURES = {});",
        "CORED_FIXTURES.gyrfalcon_rob = {",
        f"  generator: '{GENERATOR_REL}',",
        ("  build: 'gyrfalcon_tb_top (CACHE_EN 0), MUL_DSP 1, A_EXT 1, BP_EN 1; "
         "RECOVERY_MODE 1 = ckpt, 0 = flush',"),
        (f"  assembler: 'riscv-none-elf-as -march={MARCH} -mabi=ilp32; "
         f"ld --no-relax -N -Ttext=0x{bat.LINK_BASE:x}',"),
        f"  cycleFields: {_js(list(CYCLE_FIELDS))},",
        f"  uopFields: {_js(list(UOP_FIELDS))},",
        f"  beatFields: {_js(list(BEAT_FIELDS))},",
        f"  execUnits: {_js(list(EXEC_UNITS))},",
        f"  stations: {_js(list(STATIONS))},",
        "  flags: {flush: 1, restore: 2, redirect: 4, forward: 8},",
        "  programs: {",
    ]
    for n, p in enumerate(programs):
        key = p["key"]
        lines.append(f"    '{key}': {{")
        lines.append(f"      listing: {_js(listings[key])},")
        lines.append("      modes: {")
        for m, (mode, _) in enumerate(MODES):
            r = results[mode][key]
            lines.append(f"        {mode}: {{")
            lines.append(f"          params: {_js(r['params'])},")
            lines.append(f"          init: {_js(r['init'])},")
            lines.append("          uops: [")
            lines += [f"            {_js(u)}," for u in r["uops"]]
            lines.append("          ],")
            lines.append("          beats: [")
            lines += [f"            {_js(b)}," for b in r["beats"]]
            lines.append("          ],")
            lines.append("          cycles: [")
            lines += [f"            {_js(c)}," for c in r["cycles"]]
            lines.append("          ]")
            lines.append("        }" + ("," if m + 1 < len(MODES) else ""))
        lines.append("      }")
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
# cocotb side: sampling
# ---------------------------------------------------------------------------

def _i(sig) -> int:
    return int(sig.value)


def _slices(word: int, n: int, w: int) -> list:
    return [(word >> (w * k)) & ((1 << w) - 1) for k in range(n)]


class Sampler:
    """Raw per-cycle samples of the machine (spec sec. 2 names)."""

    def __init__(self, dut) -> None:
        self.dut = dut
        c = core_of(dut)
        self.c = c
        self.rob_n = len(c.u_rob.r_done)
        self.rw = (self.rob_n - 1).bit_length()
        self.npregs = len(c.u_rename.r_busy)
        self.pw = (self.npregs - 1).bit_length()
        self.sb_n = len(c.u_lsu.r_sq_addr_v)
        self.rs = (c.g_alu[0].u_rs, c.g_alu[1].u_rs, c.u_rs_ls)
        self.rs_n = tuple(len(r.r_valid) for r in self.rs)
        self.rows = []
        self.enabled = False

    def params(self) -> dict:
        return {"robEntries": self.rob_n, "pregs": self.npregs, "sbEntries": self.sb_n,
                "rsEntries": list(self.rs_n), "ckpts": 4}

    def sample(self) -> dict:
        c, rn, rob, lsu = self.c, self.c.u_rename, self.c.u_rob, self.c.u_lsu
        s = {}
        s["robHead"], s["robTail"] = _i(rob.r_head), _i(rob.r_tail)
        s["flHead"], s["flChead"], s["flTail"] = _i(rn.r_head), _i(rn.r_chead), _i(rn.r_tail)
        s["ckHead"], s["ckTail"] = _i(c.r_ck_head), _i(c.r_ck_tail)
        s["sqHead"], s["sqCmt"], s["sqTail"] = (_i(lsu.r_sq_head), _i(lsu.r_sq_cmt),
                                                _i(lsu.r_sq_tail))
        s["flush"], s["restore"] = _i(c.w_flush), _i(c.w_rs_v)
        s["redirect"] = _i(c.w_dec_redirect)
        s["forward"] = _i(lsu.w_ld_fwd)      # a load takes store-buffer data this cycle
        busy = _i(rn.r_busy)
        s["busyLo"], s["busyHi"] = busy & 0xFFFF_FFFF, (busy >> 32) & 0xFFFF_FFFF
        s["specMap"] = [_i(rn.r_spec_map[a]) for a in range(32)]
        s["comMap"] = [_i(rn.r_com_map[a]) for a in range(32)]
        s["fl"] = [_i(rn.r_fl[k]) for k in range(len(rn.r_fl))]
        # ROB entries in [head, tail)
        n = self.rob_n
        cnt = (s["robTail"] - s["robHead"]) % (2 * n)
        ents = {}
        for k in range(cnt):
            i = (s["robHead"] + k) % n
            ents[i] = {"pc": _i(rob.r_pc[i]), "rd": _i(rob.r_rd[i]), "pd": _i(rob.r_pd[i]),
                       "pdOld": _i(rob.r_pd_old[i]), "done": _i(rob.r_done[i]),
                       "mispred": _i(rob.r_mispred[i])}
        s["rob"] = ents
        # execute units
        ex = []
        for u in range(2):
            g = c.g_alu[u]
            ex.append(_i(g.r_x_rob) if _i(g.r_x_valid) else -1)
        ex.append(_i(c.r_m2_rob) if _i(c.r_m2_valid) else -1)
        ex.append(_i(c.r_md_rob) if not _i(c.mdu_idle) else -1)     # the divider, busy
        ex.append(_i(lsu.r_a_rob) if _i(lsu.r_a_valid) else -1)
        s["exec"] = ex
        # CDBs
        v = _i(c.cdb_v)
        tags = _slices(_i(c.cdb_tag), 2, self.pw)
        data = _slices(_i(c.cdb_data), 2, 32)
        s["cdb"] = [[b, tags[b], data[b]] for b in range(2) if (v >> b) & 1]
        # stations
        rs_rows = []
        for r, ne in zip(self.rs, self.rs_n):
            val, iss = _i(r.r_valid), _i(r.r_issued)
            r1, r2 = _i(r.r_rdy1), _i(r.r_rdy2)
            robs = _slices(_i(r.r_rob), ne, self.rw)
            rs_rows.append([[robs[e], (r1 >> e) & 1, (r2 >> e) & 1, (iss >> e) & 1]
                            for e in range(ne) if (val >> e) & 1])
        s["rs"] = rs_rows
        # store buffer: occupied slots [head, tail)
        av = _i(lsu.r_sq_addr_v)
        addrs = _slices(_i(lsu.r_sq_addr), self.sb_n, 30)
        sdat = _slices(_i(lsu.r_sq_data), self.sb_n, 32)
        sw = 2 * self.sb_n
        occ = (s["sqTail"] - s["sqHead"]) % sw
        s["sq"] = [[j, (av >> j) & 1, addrs[j] << 2, sdat[j]]
                   for j in ((s["sqHead"] + k) % self.sb_n for k in range(occ))]
        s["rvfi"] = bin(_i(self.dut.rvfi_valid)).count("1")
        return s

    async def run(self) -> None:
        dut = self.dut
        while True:
            await FallingEdge(dut.clk)
            await ReadOnly()
            if self.enabled:
                self.rows.append(self.sample())


def _diff(prev: list, cur: list) -> list:
    return [[i, v] for i, (p, v) in enumerate(zip(prev, cur)) if p != v]


def reduce_run(samp: Sampler, beats: list, last: int) -> dict:
    """Turn raw samples 0..last and the RVFI beats into the fixture record."""
    rows = samp.rows[:last + 1]
    n = samp.rob_n
    # per-cycle RVFI count must agree with the beats: the two loops are aligned
    per = {}
    for b in beats:
        per[b["cycle"]] = per.get(b["cycle"], 0) + 1
    for cyc, r in enumerate(rows):
        assert r["rvfi"] == per.get(cyc, 0), \
            f"sampler and RVFI disagree at cycle {cyc}: {r['rvfi']} vs {per.get(cyc, 0)}"

    uops, live = [], {}          # live: rob idx -> uop index
    committed = {(b["cycle"], b["rob_idx"]) for b in beats}
    for cyc, r in enumerate(rows):
        present = set(r["rob"])
        for i in sorted(present, key=lambda x: (x - r["robHead"]) % n):
            e = r["rob"][i]
            if i not in live:
                live[i] = len(uops)
                # rd = x0 allocates nothing: its pd / pd_old fields are don't-care
                alloc = e["rd"] != 0
                uops.append({"rob": i, "pc": e["pc"], "rd": e["rd"],
                             "pd": e["pd"] if alloc else 0,
                             "pdOld": e["pdOld"] if alloc else 0,
                             "unit": "none", "dispatch": cyc,
                             "issue": -1, "done": -1, "end": -1, "fate": "-"})
            u = uops[live[i]]
            if e["done"] and u["done"] < 0:
                u["done"] = cyc
        for s_idx, st in enumerate(r["rs"]):
            for ent in st:
                if ent[0] in live:
                    uops[live[ent[0]]]["unit"] = STATIONS[s_idx]
        for x in r["exec"]:
            if x >= 0 and x in live and uops[live[x]]["issue"] < 0:
                uops[live[x]]["issue"] = cyc
        # what leaves at the end of this cycle: commits (RVFI) and kills
        nxt = samp.rows[cyc + 1] if cyc + 1 < len(samp.rows) else None
        for i in list(live):
            u = uops[live[i]]
            if (cyc, i) in committed:
                u["end"], u["fate"] = cyc, "c"
                del live[i]
            elif nxt is not None and (
                    i not in nxt["rob"] or
                    (nxt["rob"][i]["pc"] != u["pc"] and (r["flush"] or r["restore"]))):
                # gone next cycle, or its entry refilled behind a recovery
                u["end"], u["fate"] = cyc, "k"
                del live[i]
    for u in uops:
        if u["fate"] == "c":
            assert u["dispatch"] <= u["end"] and (u["done"] < 0 or u["done"] <= u["end"]), u
    init = {"specMap": rows[0]["specMap"], "comMap": rows[0]["comMap"], "fl": rows[0]["fl"]}
    cycles, prev = [], rows[0]
    for cyc, r in enumerate(rows):
        flags = FLAG_FLUSH * r["flush"] | FLAG_RESTORE * r["restore"] | \
            FLAG_REDIRECT * r["redirect"] | FLAG_FORWARD * r["forward"]
        row = {"robHead": r["robHead"], "robTail": r["robTail"], "flHead": r["flHead"],
               "flChead": r["flChead"], "flTail": r["flTail"], "ckHead": r["ckHead"],
               "ckTail": r["ckTail"], "sqHead": r["sqHead"], "sqCmt": r["sqCmt"],
               "sqTail": r["sqTail"], "flags": flags, "nCommit": per.get(cyc, 0),
               "busyLo": r["busyLo"], "busyHi": r["busyHi"], "exec": r["exec"],
               "cdb": r["cdb"], "rs": r["rs"], "sq": r["sq"],
               "specMap": _diff(prev["specMap"], r["specMap"]) if cyc else [],
               "comMap": _diff(prev["comMap"], r["comMap"]) if cyc else [],
               "fl": _diff(prev["fl"], r["fl"]) if cyc else []}
        cycles.append([row[f] for f in CYCLE_FIELDS])
        prev = r
    out_beats = [[b["cycle"], b["slot"], b["rob_idx"], b["pc"], b["rd_addr"], b["rd_wdata"],
                  b["bp_mispredict"]] for b in beats if b["cycle"] <= last]
    return {"params": samp.params(), "init": init,
            "uops": [[u[f] for f in UOP_FIELDS] for u in uops],
            "beats": out_beats, "cycles": cycles}


async def _run_one(dut, tb, samp, elf: Path, name: str, work: Path) -> dict:
    entry, symbols = bat.read_elf32(elf)
    await tb.assert_reset()
    await tb.backdoor_load(bat.elf_image(elf))
    await tb.release_reset()
    samp.rows = []
    samp.enabled = True
    value = await tb.run_to_tohost(symbols["tohost"], max_cycles=MAX_CYCLES)
    samp.enabled = False
    assert value == 1, f"{name}: tohost=0x{value:x} (failing test {value >> 1})"
    tb.check_order_sequence()
    tb.check_x0_rd_zero()
    tb.check_trap_beats()
    tb.check_mem_side_effects()
    assert not any(b["trap"] for b in tb.trace), f"{name}: took a trap"
    th = symbols["tohost"] & ~0x3
    last_i = max(i for i, b in enumerate(tb.trace)
                 if b["mem_wmask"] and (b["mem_addr"] & ~0x3) == th)
    log_path = work / f"spike_{name}.log"
    if not log_path.exists():
        rc = bat.run_spike(SPIKE_ISA, elf, log_path)
        assert rc == 0, f"{name}: spike rc={rc}"
    errors = bat.lockstep(tb.trace[:last_i + 1], entry, bat.parse_spike_log(log_path))
    assert not errors, f"{name}: lockstep: " + "; ".join(errors)
    # The record ends with the cycle the tohost store retires, both slots.
    last = tb.trace[last_i]["cycle"]
    beats = [b for b in tb.trace if b["cycle"] <= last]
    return reduce_run(samp, beats, last)


@cocotb.test(timeout_time=2000, timeout_unit="ms")
async def cocotb_test_gyrfalcon_drill_fixture(dut):
    """Run every pack program on this recovery build and record every cycle."""
    elfs = json.loads(Path(os.environ["CORE_DRILLS_PROGRAMS"]).read_text())
    work = Path(os.environ["CORE_DRILLS_WORK"])
    tb = tb_class(dut)(dut, reset_addr=bat.LINK_BASE)
    await tb.ensure_clock()
    samp = Sampler(dut)
    cocotb.start_soon(samp.run())
    results = {}
    for key, elf in elfs.items():
        results[key] = await _run_one(dut, tb, samp, Path(elf), key.replace("/", "__"), work)
        r = results[key]
        dut._log.info(f"{key}: {len(r['beats'])} retired, {len(r['cycles'])} cycles, "
                      f"{len(r['uops'])} uops "
                      f"({sum(1 for u in r['uops'] if u[-1] == 'k')} killed)")
    Path(os.environ["CORE_DRILLS_RESULTS"]).write_text(json.dumps(results))


# ---------------------------------------------------------------------------
# pytest wrapper
# ---------------------------------------------------------------------------

def _simulate(mode: str, recovery: int, test_level: str, elfs: dict, work: Path) -> dict:
    module, repo_root, tests_dir, log_dir, _ = get_paths({})
    toplevel, filelist = BUILDS["core"]
    name = f"cocotb_test_gyrfalcon_drill_fixture_{mode}_{test_level}"
    log_path = os.path.join(log_dir, f"{name}.log")
    sim_build = sim_build_path(tests_dir, name)
    os.makedirs(sim_build, exist_ok=True)
    os.makedirs(log_dir, exist_ok=True)
    programs_json = work / f"elfs_{mode}.json"
    results_json = work / f"results_{mode}.json"
    programs_json.write_text(json.dumps({k: str(v) for k, v in elfs.items()}))
    verilog_sources, includes = get_sources_from_filelist(repo_root=repo_root,
                                                          filelist_path=filelist)
    run(
        python_search=[tests_dir],
        verilog_sources=verilog_sources,
        includes=includes,
        toplevel=toplevel,
        module=module,
        testcase="cocotb_test_gyrfalcon_drill_fixture",
        sim_build=sim_build,
        extra_env={
            "DUT": toplevel,
            "BUILD": "core",
            "LOG_PATH": log_path,
            "MUL_DSP": "1",
            "A_EXT": "1",
            "RECOVERY": mode,
            "COCOTB_LOG_LEVEL": "INFO",
            "COCOTB_RESULTS_FILE": os.path.join(log_dir, f"results_{name}.xml"),
            "CORE_DRILLS_PROGRAMS": str(programs_json),
            "CORE_DRILLS_RESULTS": str(results_json),
            "CORE_DRILLS_WORK": str(work),
            **level_env(test_level),
        },
        parameters={"RESET_ADDR": str(bat.LINK_BASE), "MUL_DSP": "1", "A_EXT": "1",
                    "RECOVERY_MODE": str(recovery)},
        waves=bool(int(os.environ.get("WAVES", "0"))),
        keep_files=True,
        compile_args=["--trace", "--trace-structs", "--timescale", "1ns/1ps",
                      "-Wno-WIDTHTRUNC", "-Wno-WIDTHEXPAND"],
    )
    return json.loads(results_json.read_text())


@pytest.mark.parametrize("test_level, description",
                         [(lvl, f"gyrfalcon_drill_fixture {lvl}") for lvl in reg_level_grid()])
def test_gyrfalcon_drill_fixture(request, test_level, description):
    """Export, assemble, simulate both recovery builds, then compare (or regenerate)."""
    _, _, tests_dir, _, _ = get_paths({})
    programs = export_programs()
    base = Path(sim_build_path(tests_dir, f"gyrfalcon_drill_fixture_work_{test_level}"))
    base.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="core_drills_", dir=base))
    elfs, listings = {}, {}
    for p in programs:
        elf = build_elf(p["asm"], work, p["key"].replace("/", "__"))
        elfs[p["key"]] = elf
        listings[p["key"]] = listing(elf)
    results = {mode: _simulate(mode, rec, test_level, elfs, work) for mode, rec in MODES}
    text = fixture_text(programs, listings, results)
    if os.environ.get("CORE_DRILLS_REGEN") == "1":
        FIXTURE.parent.mkdir(parents=True, exist_ok=True)
        FIXTURE.write_text(text)
        return
    assert FIXTURE.exists(), f"{FIXTURE_REL} is missing; regenerate: {REGEN_CMD}"
    committed = FIXTURE.read_text()
    assert committed == text, (
        f"{FIXTURE_REL} is stale against the RTL or the pack; first difference at "
        f"{first_difference(committed, text)}\nregenerate: {REGEN_CMD}")

#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
#
# RTL Design Sherpa - Industry-Standard RTL Design and Verification
# https://github.com/sean-galloway/RTLDesignSherpa
#
# Module: gen_merlin_figures
# Purpose: Regenerate the simulation-derived figures of the merlin HAS and MAS:
#          the pipeline cycle grids (graphviz HTML-table .dot, rendered by
#          each book's assets/graphviz/regenerate_all_graphviz.sh) and the
#          waveforms (WaveDrom .json -> .png).
#
# Every cell and every wave comes from a run of the RTL: the script builds
# figures/merlin_fig_tb.sv (merlin_tb_top around merlin_core) with Verilator,
# assembles one short program per figure with riscv-none-elf-as, runs it, and
# draws the figure from the per-cycle trace. Nothing is drawn by hand, so a
# behaviour change in the RTL shows up as a changed figure on the next run.
#
# The block diagrams are hand-written .dot sources in the same directories.
#
# Usage (from anywhere, after `source env_python`):
#     python3 projects/components/riscv-ip/merlin-rv32i/docs/gen_merlin_figures.py
# then render:
#     merlin_mas/assets/graphviz/regenerate_all_graphviz.sh
#     merlin_has/assets/graphviz/regenerate_all_graphviz.sh
"""Simulation-derived figures for the merlin HAS/MAS."""

from __future__ import annotations

import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

DOCS = pathlib.Path(__file__).resolve().parent
REPO = DOCS.parents[4]
RISCV = DOCS.parents[1]
MAS = DOCS / "merlin_mas" / "assets"
HAS = DOCS / "merlin_has" / "assets"
TOOLCHAIN = pathlib.Path("/mnt/data/tools/xpack-riscv-none-elf-gcc/bin")

# Compile closure: the merlin RTL filelist, the DV wrapper, the trace TB.
FILELIST = "projects/components/riscv-ip/merlin-rv32i/dv/filelists/merlin_tb.f"
TB = DOCS / "figures" / "merlin_fig_tb.sv"


def log(msg: str) -> None:
    print(msg, flush=True)


# ----------------------------------------------------------------- programs
# One program per figure. `data` words land at byte 0x40 onward.
PROGRAMS: dict[str, dict] = {
    "forward": {
        "asm": ["addi x1, x0, 5", "addi x2, x1, 3", "add  x3, x1, x2",
                "sub  x4, x3, x1", "ecall"],
        "cycles": 16,
    },
    "load_use": {
        "asm": ["lw   x1, 64(x0)", "add  x2, x1, x1", "addi x3, x0, 1",
                "ecall"],
        "data": [7],
        "cycles": 16,
    },
    "load_branch": {
        "asm": ["lw   x1, 64(x0)", "beq  x1, x0, L1", "L1: lw x3, 64(x0)",
                "addi x4, x0, 1", "beq  x3, x0, L2", "L2: ecall"],
        "data": [7],
        "cycles": 20,
    },
    "branch": {
        "asm": ["addi x1, x0, 1", "beq  x1, x1, T", "addi x2, x0, 2",
                "addi x3, x0, 3", "T: addi x4, x0, 4", "ecall"],
        "cycles": 16,
    },
    "halt": {
        "asm": ["addi x1, x0, 1", "ecall", "addi x2, x0, 2", "addi x3, x0, 3",
                "addi x4, x0, 4"],
        "cycles": 14,
    },
    "mem_wait": {
        "asm": ["lw   x1, 64(x0)", "addi x2, x1, 1", "sw   x2, 68(x0)",
                "ecall"],
        "data": [7],
        "cycles": 18,
        "wait_at": 7,
        "wait_len": 2,
    },
    "halt_hold": {
        "asm": ["addi x1, x0, 1", "ecall", "ebreak", "addi x2, x0, 2"],
        "cycles": 14,
    },
}


def assemble(name: str, prog: dict, work: pathlib.Path) -> pathlib.Path:
    """Assemble a program into a $readmemh word image."""
    src = work / f"{name}.S"
    lines = [".text", ".option norvc", ".globl _start", "_start:"]
    lines += [f"    {a}" for a in prog["asm"]]
    if prog.get("data"):
        lines += ["    .org 64"] + [f"    .word {w}" for w in prog["data"]]
    src.write_text("\n".join(lines) + "\n")
    obj = work / f"{name}.o"
    binf = work / f"{name}.bin"
    subprocess.run([str(TOOLCHAIN / "riscv-none-elf-as"), "-march=rv32i",
                    "-mabi=ilp32", "-mno-relax", "-o", str(obj), str(src)],
                   check=True)
    subprocess.run([str(TOOLCHAIN / "riscv-none-elf-objcopy"), "-O", "binary",
                    "-j", ".text", str(obj), str(binf)], check=True)
    data = binf.read_bytes()
    data += b"\0" * ((-len(data)) % 4)
    words = [int.from_bytes(data[i:i + 4], "little") for i in range(0, len(data), 4)]
    hexf = work / f"{name}.hex"
    hexf.write_text("".join(f"{w:08x}\n" for w in words))
    return hexf


def build(work: pathlib.Path) -> pathlib.Path:
    """Verilate the trace harness over the merlin compile closure."""
    os.environ.setdefault("REPO_ROOT", str(REPO))
    sys.path.insert(0, str(REPO / "bin"))
    from TBClasses.shared.filelist_utils import get_sources_from_filelist
    srcs, incs = get_sources_from_filelist(repo_root=str(REPO),
                                           filelist_path=FILELIST)
    cmd = ["verilator", "--binary", "--timing", "-Wno-fatal", "-Wno-lint",
           "-Wno-style", "--top-module", "merlin_fig_tb", "-Mdir",
           str(work / "obj"), "-o", "merlin_fig"]
    cmd += [f"-I{i}" for i in incs] + list(srcs) + [str(TB)]
    log("building the trace harness (verilator) ...")
    subprocess.run(cmd, check=True, stdout=subprocess.DEVNULL)
    return work / "obj" / "merlin_fig"


def run(binary: pathlib.Path, hexf: pathlib.Path, prog: dict) -> list[dict]:
    args = [str(binary), f"+imem={hexf}", f"+cycles={prog['cycles']}"]
    if "wait_at" in prog:
        args += [f"+wait_at={prog['wait_at']}", f"+wait_len={prog['wait_len']}"]
    out = subprocess.run(args, check=True, capture_output=True, text=True).stdout
    trace = []
    for ln in out.splitlines():
        if not ln.startswith("CYC "):
            continue
        rec = {"cyc": int(ln.split()[1])}
        for k, v in re.findall(r"(\w+)=([0-9a-fA-Fx:]+)", ln):
            rec[k] = v
        trace.append(rec)
    return trace


# ------------------------------------------------------------- cycle grids
STAGES = [("IF", "pc"), ("ID", "ifid"), ("EX", "idex"), ("MEM", "exmem"),
          ("WB", "memwb")]
FILL = {"IF": "#E2EFDA", "ID": "#D6E4F0", "EX": "#D6E4F0", "MEM": "#D6E4F0",
        "WB": "#D6E4F0", "stall": "#FCE4D6", "kill": "#EEEEEE", "ret": "#C6EFCE"}


def occupancy(trace: list[dict]) -> list[dict[int, str]]:
    """Per cycle: pc -> stage name, for every valid occupant."""
    occ = []
    for r in trace:
        cell: dict[int, str] = {}
        if r["arst"] == "1" and r["halt"] == "0":
            cell[int(r["pc"], 16)] = "IF"
        for st, key in STAGES[1:]:
            v, pc = r[key].split(":")
            if v == "1":
                cell[int(pc, 16)] = st
        occ.append(cell)
    return occ


def grid_dot(name: str, title: str, prog: dict, trace: list[dict],
             note: str, first: int, last: int) -> str:
    occ = occupancy(trace)
    cycles = list(range(first, last + 1))
    pcs: list[int] = []
    for t in cycles:
        for pc in sorted(occ[t]):
            if pc not in pcs:
                pcs.append(pc)
    pcs.sort()
    retired = {int(r["rvfi_pc"], 16): t for t, r in enumerate(trace)
               if r["rvfi_valid"] == "1"}
    pcs = [pc for pc in pcs if pc // 4 < len(prog["asm"])]
    rows = []
    hdr = "".join(f'<TD WIDTH="46"><B>{t - first + 1}</B></TD>' for t in cycles)
    rows.append(f'<TR><TD ALIGN="LEFT"><B>instruction \\\\ cycle</B></TD>{hdr}</TR>')
    for pc in pcs:
        idx = pc // 4
        text = prog["asm"][idx] if idx < len(prog["asm"]) else "(word)"
        text = " ".join(text.split())
        cells = []
        prev = None
        for t in cycles:
            st = occ[t].get(pc)
            if st is None:
                # killed: it held a stage last cycle but not this one, and
                # did not move on
                cells.append('<TD WIDTH="46"> </TD>')
                prev = None
                continue
            label, fill = st, FILL[st]
            if prev == st:
                label, fill = f"{st}*", FILL["stall"]
            if st == "WB" and retired.get(pc) == t:
                fill = FILL["ret"]
            cells.append(f'<TD BGCOLOR="{fill}" WIDTH="46">{label}</TD>')
            prev = st
        tag = "" if pc in retired else "  (not retired)"
        rows.append(f'<TR><TD ALIGN="LEFT">0x{pc:02x}  {text}{tag}</TD>'
                    + "".join(cells) + "</TR>")
    ev_rows = []
    events = [("stall_lu", "load-use stall"), ("stall_ldbr", "load-to-branch stall"),
              ("ex_flush", "EX redirect"), ("mem_wait", "mem_wait"),
              ("halt", "halt")]
    for key, lbl in events:
        vals = [trace[t][key] for t in cycles]
        if all(v == "0" for v in vals):
            continue
        cells = "".join('<TD BGCOLOR="#D6E4F0" WIDTH="46">1</TD>' if v == "1"
                        else '<TD WIDTH="46"> </TD>' for v in vals)
        ev_rows.append(f'<TR><TD ALIGN="LEFT"><I>{lbl}</I></TD>{cells}</TR>')
    foot = (f'{_wrap(note)}<BR/>X* = held in stage X (interlock or '
            'mem_wait). Green WB = retired (rvfi_valid).<BR/>Blank = not in '
            'the pipeline or flushed. Sampled from merlin_core in simulation.')
    table = "\n".join(rows + ev_rows)
    return f"""// {name} - generated by gen_merlin_figures.py from a merlin_core
// simulation; do not edit by hand. Program: {"; ".join(prog["asm"])}
// render: no-key
digraph {name} {{
    graph [bgcolor="white", fontname="Helvetica", fontsize=11, labelloc=t, ranksep=0.15,
           label=<<B>{title}</B>>];
    node  [shape=plaintext, fontname="Helvetica", fontsize=10];
    grid [label=<<TABLE BORDER="0" CELLBORDER="1" CELLSPACING="0" CELLPADDING="4">
{table}
</TABLE>>];
    note [shape=note, style=filled, fillcolor="white", fontsize=10,
          label=<{foot}>];
    grid -> note [style=invis];
}}
"""


def _wrap(text: str, width: int = 90) -> str:
    out, line = [], ""
    for w in text.split():
        if len(line) + len(w) + 1 > width:
            out.append(line)
            line = w
        else:
            line = (line + " " + w).strip()
    out.append(line)
    return "<BR/>".join(out)


def first_cycle(trace: list[dict]) -> int:
    for i, r in enumerate(trace):
        if r["arst"] == "1":
            return i
    return 0


def last_cycle(trace: list[dict], extra: int = 1) -> int:
    for i, r in enumerate(trace):
        if r["halt"] == "1":
            return min(i + extra, len(trace) - 1)
    return len(trace) - 1


# ---------------------------------------------------------------- waveforms
def wave_from(trace: list[dict], first: int, last: int,
              sigs: list[tuple[str, str, str]]) -> dict:
    """sigs: (label, trace key, kind) with kind 'bit' or 'bus'."""
    out = [{"name": "clk", "wave": "p" + "." * (last - first)}]
    for label, key, kind in sigs:
        vals = [trace[t][key] for t in range(first, last + 1)]
        wave, data, prev = "", [], None
        for v in vals:
            if kind == "bit":
                ch = "1" if v == "1" else "0"
                wave += "." if ch == prev else ch
                prev = ch
            else:
                if v == prev:
                    wave += "."
                else:
                    wave += "="
                    data.append(_fmt(v))
                prev = v
        ent = {"name": label, "wave": wave}
        if data:
            ent["data"] = data
        out.append(ent)
    return out


def _fmt(v: str) -> str:
    try:
        n = int(v, 16)
    except ValueError:
        return v
    return f"{n:x}"


def write_wave(path: pathlib.Path, title: str, signal: list, foot: str) -> None:
    doc = {"signal": signal, "head": {"text": title},
           "foot": {"text": foot}, "config": {"hscale": 1}}
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(doc, indent=2) + "\n")
    svg = path.with_suffix(".svg")
    png = path.with_suffix(".png")
    subprocess.run(["wavedrom-cli", "-i", str(path), "-s", str(svg)], check=True,
                   stdout=subprocess.DEVNULL)
    m = re.search(r'width="(\d+)', svg.read_text())
    width = int(m.group(1)) * 2 if m else 1600
    subprocess.run(["rsvg-convert", "-w", str(width), "-b", "white", "-o",
                    str(png), str(svg)], check=True)
    subprocess.run(["convert", str(png), "-background", "white", "-alpha",
                    "remove", "-alpha", "off", "-colors", "64",
                    "-define", "png:exclude-chunk=tIME", f"PNG8:{png}"],
                   check=True)
    svg.unlink()
    log(f"  wrote {png.relative_to(DOCS)}")


# -------------------------------------------------------------------- main
def main() -> None:
    work = pathlib.Path(tempfile.mkdtemp(prefix="merlin_fig_"))
    try:
        binary = build(work)
        traces = {}
        for name, prog in PROGRAMS.items():
            log(f"running {name} ...")
            traces[name] = run(binary, assemble(name, prog, work), prog)
        if os.environ.get("MERLIN_FIG_DUMP"):
            for name, tr in traces.items():
                print("####", name)
                for r in tr:
                    print(r)
            return
        emit(traces)
    finally:
        shutil.rmtree(work, ignore_errors=True)


GRIDS = [
    # file, program, title, note, books
    ("merlin_grid_forward", "forward",
     "Back-to-back dependent ALU instructions: no bubble",
     "Each consumer takes its operand from EX/MEM (the instruction one ahead) "
     "or MEM/WB (two ahead); the select was computed in ID the cycle before.",
     ("mas",)),
    ("merlin_grid_load_use", "load_use",
     "Load-use: one bubble",
     "The add is in ID while the lw is in EX: stall_lu holds IF and ID one "
     "cycle and ID/EX takes a bubble; the add then reads x1 from MEM/WB.",
     ("mas", "has")),
    ("merlin_grid_load_branch", "load_branch",
     "Load to branch: two bubbles at distance 1, one at distance 2",
     "The branch compare never takes load data from MEM/WB, so a branch whose "
     "source is a load in EX/MEM waits (stall_ldbr) and reads it through the "
     "WB-to-ID bypass.",
     ("mas", "has")),
    ("merlin_grid_branch", "branch",
     "Taken branch: resolved in EX, two wrong-path slots flushed",
     "Predict-not-taken: the two instructions fetched behind the branch are "
     "flushed when it resolves taken in EX; the target is fetched the next "
     "cycle.",
     ("mas", "has")),
    ("merlin_grid_halt", "halt",
     "Halt: ecall retires as the trap beat and the PC freezes",
     "ecall's halt cause rides to WB; halt_now flushes IF/ID, ID/EX and "
     "EX/MEM and the PC stops. The instruction that was in MEM still reaches "
     "WB but does not retire.",
     ("mas",)),
    ("merlin_grid_mem_wait", "mem_wait",
     "mem_wait: every stage holds",
     "Two cycles of mem_wait with the lw in WB: nothing moves, nothing "
     "retires, dmem_req drops, and the load data is held by the memory.",
     ("mas",)),
]


def emit(traces: dict[str, list[dict]]) -> None:
    for fname, pname, title, note, books in GRIDS:
        tr = traces[pname]
        first = first_cycle(tr)
        last = last_cycle(tr, extra=1 if pname == "halt" else 0)
        dot = grid_dot(fname, title, PROGRAMS[pname], tr, note, first, last)
        for book in books:
            d = (MAS if book == "mas" else HAS) / "graphviz"
            d.mkdir(parents=True, exist_ok=True)
            (d / f"{fname}.dot").write_text(dot)
            log(f"  wrote {(d / (fname + '.dot')).relative_to(DOCS)}")

    # Waveform: the data port, a registered read, and mem_wait
    tr = traces["mem_wait"]
    f0 = first_cycle(tr)
    f1 = last_cycle(tr, extra=1)
    sig = wave_from(tr, f0 + 2, f1, [
        ("mem_wait", "mem_wait", "bit"), ("dmem_req", "dmem_req", "bit"),
        ("dmem_addr", "dmem_addr", "bus"), ("dmem_wstrb", "dmem_wstrb", "bus"),
        ("dmem_wdata", "dmem_wdata", "bus"), ("dmem_rdata", "dmem_rdata", "bus"),
        ("rvfi_valid", "rvfi_valid", "bit"), ("rvfi_pc_rdata", "rvfi_pc", "bus")])
    for book in (MAS, HAS):
        write_wave(book / "wavedrom" / "wvf_dmem_mem_wait.json",
                   "lw; addi; sw with 2 cycles of mem_wait",
                   sig, "dmem_rdata: one cycle after dmem_req, held while it is low")

    # Waveform: halt
    tr = traces["halt"]
    f0 = first_cycle(tr)
    f1 = last_cycle(tr, extra=3)
    sig = wave_from(tr, f0 + 2, f1, [
        ("imem_addr", "pc", "bus"), ("rvfi_valid", "rvfi_valid", "bit"),
        ("rvfi_trap", "rvfi_trap", "bit"), ("rvfi_pc_rdata", "rvfi_pc", "bus"),
        ("halt", "halt", "bit"), ("halt_cause", "halt_cause", "bus")])
    for book in (MAS, HAS):
        write_wave(book / "wavedrom" / "wvf_halt.json",
                   "addi; ecall: the trap beat and the frozen PC",
                   sig, "halt rises with the trap beat; halt_q holds it")

    # Waveform: halt_cause held while a younger cause drains into WB
    # (merlin-rv32i BUG-001)
    tr = traces["halt_hold"]
    f0 = first_cycle(tr)
    f1 = last_cycle(tr, extra=4)
    sig = wave_from(tr, f0 + 2, f1, [
        ("rvfi_valid", "rvfi_valid", "bit"), ("rvfi_trap", "rvfi_trap", "bit"),
        ("rvfi_pc_rdata", "rvfi_pc", "bus"), ("halt", "halt", "bit"),
        ("halt_cause", "halt_cause", "bus")])
    write_wave(MAS / "wavedrom" / "wvf_halt_cause_hold.json",
               "ecall; ebreak: halt_cause held after the halt",
               sig, "the ebreak drains into WB; halt_cause stays 1")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""gabbro (DDR3, Genesys 2) against granite (DDR2, Nexys A7), cell for cell,
from the char CSVs both boards write through pumice_char.write_csv.

    compare_gabbro_granite.py --gabbro-tag sku100 --gabbro-date 2026-12-04 \\
        [--granite-tag sku100head --granite-date 2026-11-29] [--config defaults] \\
        [--profiles every,windows,...] [--out compare.md]

Reads results/csv/char_gabbro_<tag>_<profile>_<date>.csv (gabbro_char_profiles.py)
and granite's ddr2-characterization/char_results/csv/
char_granite_<tag>_<profile>_<date>.csv (pumice_master.py --char --char-profile
<profile> --char-scale 4000). Prints Markdown:

- per profile, one row per scenario at one controller config (default
  `defaults`, each controller's power-on settings; `--config all` keeps every
  config both ran): each controller's write and read MB/s, each as a fraction
  of ITS port peak -- one AXI beat per clock, granite 8 B, gabbro 32 B (the 256-bit
  board build; --gabbro-beat 16 for a 128-bit bitstream's CSVs), times
  the clock in the CSV -- and gabbro / granite for write and read;
- a summary: per profile the geometric mean of the gabbro / granite ratios and
  of each side's fraction of peak, write and read kept apart, plus each side's
  integrity over every row of the profile (mismatched beats, cells not ok).

Raw MB/s favours gabbro by construction (twice the port width, 32-bit DDR3
against 16-bit DDR2); fraction of port peak is the like-for-like controller
figure. The half-burst profiles move half a DRAM burst per transfer (granite 4
of 8 B, gabbro 16 of 32 B), so their fraction of a full-beat peak tops out
near 0.5 unless the controller merges halves. A cell only one side has is
listed with the other side blank and kept out of the geomeans.
"""
from __future__ import annotations

import argparse
import csv
import math
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple

HERE = Path(__file__).resolve().parent
GABBRO_CSV = HERE / "csv"
REPO = HERE.parents[5]
GRANITE_CSV = (REPO / "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/"
               "ddr2-characterization/char_results/csv")
PROFILES = ("every", "windows", "half_threads", "half_burst", "half_burst8",
            "half_gap", "concurrent", "multigen")
BEAT_BYTES = {"granite": 8, "gabbro": 32}   # gabbro: the 256-bit board build

Key = Tuple[str, str]                         # (config, scenario)
Cell = Dict[str, float]                       # wr, rd, wr_frac, rd_frac


def load(path: Path, beat: int, config: str) -> Tuple[Dict[Key, Cell], Dict[str, int], List[Key]]:
    """(config, scenario) -> cell, the integrity counts over EVERY row, and
    the key order as written."""
    cells: Dict[Key, Cell] = {}
    order: List[Key] = []
    mism = bad = 0
    with open(path, newline="") as f:
        for r in csv.DictReader(f):
            mism += int(r["mismatched"] or 0)
            bad += r["ok"] not in ("1", "True", "true")
            if config != "all" and r["config"] != config:
                continue
            peak = beat * float(r["clk_mhz"])
            wr, rd = float(r["wr_bw_mb_s"]), float(r["rd_bw_mb_s"])
            key = (r["config"], r["scenario"])
            if key not in cells:
                order.append(key)
            # a scenario the suite lists twice (level full re-adds
            # col_major_bl8_multiid) keeps its LAST row, on both sides alike
            cells[key] = {"wr": wr, "rd": rd, "wr_frac": wr / peak if peak else math.nan,
                          "rd_frac": rd / peak if peak else math.nan,
                          "clk_mhz": float(r["clk_mhz"])}
    return cells, {"mismatched": mism, "not_ok": bad}, order


def geomean(xs: List[float]) -> float:
    xs = [x for x in xs if x > 0 and not math.isnan(x)]
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else math.nan


def _f(x: Optional[float], fmt: str) -> str:
    return "" if x is None or math.isnan(x) else format(x, fmt)


def compare_profile(prof: str, g: Dict[Key, Cell], b: Dict[Key, Cell],
                    order: List[Key]) -> Tuple[List[str], Dict[str, float]]:
    lines = [f"### {prof}", "",
             "| config | scenario | granite wr | granite rd | granite wr/peak | granite rd/peak "
             "| gabbro wr | gabbro rd | gabbro wr/peak | gabbro rd/peak | wr ratio | rd ratio |",
             "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
    keys = order + [k for k in b if k not in g]
    acc: Dict[str, List[float]] = {k: [] for k in
                                   ("wr", "rd", "g_wr_frac", "g_rd_frac", "b_wr_frac", "b_rd_frac")}
    for key in keys:
        gc, bc = g.get(key), b.get(key)
        wr_r = rd_r = None
        if gc and bc:
            wr_r = bc["wr"] / gc["wr"] if gc["wr"] else math.nan
            rd_r = bc["rd"] / gc["rd"] if gc["rd"] else math.nan
            acc["wr"].append(wr_r)
            acc["rd"].append(rd_r)
            for side, c in (("g", gc), ("b", bc)):
                acc[f"{side}_wr_frac"].append(c["wr_frac"])
                acc[f"{side}_rd_frac"].append(c["rd_frac"])
        lines.append("| " + " | ".join([
            key[0], key[1],
            _f(gc and gc["wr"], ".1f"), _f(gc and gc["rd"], ".1f"),
            _f(gc and gc["wr_frac"], ".3f"), _f(gc and gc["rd_frac"], ".3f"),
            _f(bc and bc["wr"], ".1f"), _f(bc and bc["rd"], ".1f"),
            _f(bc and bc["wr_frac"], ".3f"), _f(bc and bc["rd_frac"], ".3f"),
            _f(wr_r, ".2f"), _f(rd_r, ".2f")]) + " |")
    lines.append("")
    summ = {k: geomean(v) for k, v in acc.items()}
    summ["cells"] = len(acc["wr"])
    return lines, summ


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--gabbro-tag", required=True)
    ap.add_argument("--gabbro-date", required=True)
    ap.add_argument("--granite-tag", default="sku100head")
    ap.add_argument("--granite-date", default="2026-11-29")
    ap.add_argument("--config", default="defaults",
                    help="controller config to compare (each side's own power-on "
                         "settings by default); 'all' = every config both ran")
    ap.add_argument("--profiles", default=",".join(PROFILES))
    ap.add_argument("--gabbro-dir", default=str(GABBRO_CSV))
    ap.add_argument("--granite-dir", default=str(GRANITE_CSV))
    ap.add_argument("--out", default=None, help="write the Markdown here as well")
    ap.add_argument("--gabbro-beat", type=int, default=BEAT_BYTES["gabbro"],
                    help="gabbro's AXI beat in bytes for the peak (32 = the 256-bit "
                         "board build; 16 for CSVs from a 128-bit bitstream)")
    args = ap.parse_args(argv)

    out: List[str] = [
        f"# gabbro {args.gabbro_tag} ({args.gabbro_date}) vs granite "
        f"{args.granite_tag} ({args.granite_date}), config {args.config}", "",
        f"MB/s per direction; peak = one AXI beat per clock (granite 8 B, gabbro "
        f"{args.gabbro_beat} B) x the clock each CSV records; ratio = gabbro / granite.", ""]
    summary = ["## Summary", "",
               "| profile | cells | wr ratio (geomean) | rd ratio (geomean) "
               "| granite wr/peak | granite rd/peak | gabbro wr/peak | gabbro rd/peak "
               "| granite mism / not ok | gabbro mism / not ok |",
               "|---|---:|---:|---:|---:|---:|---:|---:|---|---|"]
    all_wr: List[float] = []
    all_rd: List[float] = []
    missing = []
    for prof in filter(None, args.profiles.split(",")):
        gp = Path(args.granite_dir) / f"char_granite_{args.granite_tag}_{prof}_{args.granite_date}.csv"
        bp = Path(args.gabbro_dir) / f"char_gabbro_{args.gabbro_tag}_{prof}_{args.gabbro_date}.csv"
        if not gp.exists() or not bp.exists():
            missing.append(f"{prof}: " + ", ".join(str(p) for p in (gp, bp) if not p.exists()))
            continue
        g, gi, order = load(gp, BEAT_BYTES["granite"], args.config)
        b, bi, _ = load(bp, args.gabbro_beat, args.config)
        lines, s = compare_profile(prof, g, b, order)
        out += lines
        all_wr += [s["wr"]] if not math.isnan(s["wr"]) else []
        all_rd += [s["rd"]] if not math.isnan(s["rd"]) else []
        summary.append(
            f"| {prof} | {s['cells']} | {_f(s['wr'], '.2f')} | {_f(s['rd'], '.2f')} "
            f"| {_f(s['g_wr_frac'], '.3f')} | {_f(s['g_rd_frac'], '.3f')} "
            f"| {_f(s['b_wr_frac'], '.3f')} | {_f(s['b_rd_frac'], '.3f')} "
            f"| {gi['mismatched']} / {gi['not_ok']} | {bi['mismatched']} / {bi['not_ok']} |")
    summary += ["", f"Across profiles (geomean of the per-profile geomeans): write "
                f"{_f(geomean(all_wr), '.2f')}, read {_f(geomean(all_rd), '.2f')}.", ""]
    if missing:
        summary += ["Missing CSVs (profile skipped):", ""] + [f"- {m}" for m in missing] + [""]
    text = "\n".join(out[:4] + summary + out[4:])
    print(text)
    if args.out:
        Path(args.out).write_text(text + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())

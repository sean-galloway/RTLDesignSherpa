#!/usr/bin/env python3
"""Percent tables of a row-lane A/B (memory-controllers MC-066): lane N against lane 0 on the same preset, cell by cell.

  lane_ab_report.py --csv <merged model csv> --out-csv <percent csv> [--md <markdown>]

Input is the merged char_model sweep CSV (config names `diorite_<bin>_<preset>_lane<N>[idle][_bgh]`). Every number is a
change in PERCENT (bandwidth up is +, read latency down is -), never MB/s. A cell is `realistic` when the Micro Architect's
realism tags (cell_realism_tags_2026-12-29.csv, the DDR2 board's cells) say so under the `defaults` preset; the model-only
patterns the tags do not name carry the tag proposed here (REALISTIC_EXTRA / UNREALISTIC_EXTRA); every cell of any other
preset (`close`, `open`, `bi`) is unrealistic by the Micro Architect's 2026-12-29 ruling. Priced, not board-calibrated.
"""
from __future__ import annotations

import argparse
import csv
import math
import os
import re
import sys
from typing import Dict, List, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import char_model as cm  # noqa: E402

# tagged by the realism CSV for the board cells; the model-only patterns, tagged here (proposed, not reviewed)
REALISTIC_EXTRA = {"mixed_bl8_t2", "mixed_bl8_t8", "mixed_bl4", "mixed_bl16", "rw70_bl8", "rw30_bl8",
                   "locality_h10_bl8", "locality_h30_bl8", "locality_h50_bl8", "locality_h70_bl8", "locality_h90_bl8"}
UNREALISTIC_EXTRA = {"col_ilv_s2_bl8", "col_ilv_s4_bl8"}      # every burst a row miss by construction
REALISTIC_BOARD = {f"{f}_bl{b}" for f in ("incremental", "row_major") for b in (4, 8, 16)} | {"mixed_bl8", "random_bl8"}
NAME = re.compile(r"diorite_(?P<bin>\w+?)_(?P<preset>defaults|close|open|bi)_(?P<lane>lane\w+?)(?P<bgh>_bgh)?$")


def parse_name(cfg: str) -> dict:
    m = NAME.match(cfg)
    return m.groupdict() if m else {}


def realistic(preset: str, scenario: str) -> bool:
    if preset != "defaults":
        return False
    return scenario in REALISTIC_BOARD or scenario in REALISTIC_EXTRA


def headline(r: dict) -> float:
    return cm._row_cells(r)[2]


def pct(new: float, old: float) -> float:
    return (new / old - 1.0) * 100.0 if old else 0.0


def geomean_pct(vals: List[float]) -> float:
    return (math.exp(sum(math.log(1.0 + v / 100.0) for v in vals) / len(vals)) - 1.0) * 100.0 if vals else 0.0


def build(rows: List[dict], lanes: List[str]) -> List[dict]:
    by: Dict[Tuple[str, str, str, str, str], dict] = {}
    for r in rows:
        n = parse_name(r["config"])
        if n:
            by[(n["bin"], n["preset"], n["lane"], n["bgh"] or "", r["scenario"])] = r
    out = []
    for (b, preset, lane, bgh, sc), r0 in sorted(by.items()):
        if lane != "lane0":
            continue
        for ln in lanes:
            r1 = by.get((b, preset, ln, bgh, sc))
            if r1 is None:
                continue
            a_sg, a_dg = int(r0["act_same_group"] or 0), int(r0["act_diff_group"] or 0)
            c_sg, c_dg = int(r0["col_same_group"] or 0), int(r0["col_diff_group"] or 0)
            out.append(dict(
                bin=b, preset=preset, order="bg_high" if bgh else "bg_low", lane=ln, scenario=sc,
                tag="realistic" if realistic(preset, sc) else "unrealistic",
                bw_pct=round(pct(headline(r1), headline(r0)), 2),
                wr_bw_pct=round(pct(float(r1["wr_bw_mb_s"]), float(r0["wr_bw_mb_s"])), 2),
                rd_bw_pct=round(pct(float(r1["rd_bw_mb_s"]), float(r0["rd_bw_mb_s"])), 2),
                rd_lat_pct=round(pct(float(r1["rd_avg_latency_cyc"]), float(r0["rd_avg_latency_cyc"])), 2),
                act_same_group_share=round(a_sg / (a_sg + a_dg), 3) if a_sg + a_dg else "",
                col_same_group_share=round(c_sg / (c_sg + c_dg), 3) if c_sg + c_dg else "",
                acts_per_beat=round((a_sg + a_dg) / max(int(r0["bytes_moved"]) // cm.FAMILIES["DDR4"].tx_bytes, 1), 3),
                lane_acts=r1["lane_act"], lane_pres=r1["lane_pre"], lane_act_same_group=r1["lane_act_same_group"]))
    return out


def md_table(rows: List[dict], cols: List[Tuple[str, str]]) -> List[str]:
    lines = ["| " + " | ".join(h for h, _ in cols) + " |", "|" + "---|" * len(cols)]
    for r in rows:
        lines.append("| " + " | ".join(f"{r[k]:+.1f}" if isinstance(r[k], float) and k.endswith("pct") else str(r[k]) for _, k in cols) + " |")
    return lines


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--csv", required=True)
    ap.add_argument("--out-csv", required=True)
    ap.add_argument("--md")
    ap.add_argument("--lanes", default="lane1,lane2,lane3,lane3idle")
    a = ap.parse_args()
    rows = list(csv.DictReader(open(a.csv, newline="")))
    res = build(rows, a.lanes.split(","))
    with open(a.out_csv, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(res[0]))
        w.writeheader()
        w.writerows(res)
    print(f"wrote {a.out_csv} ({len(res)} rows)")
    if a.md:
        with open(a.md, "w") as f:
            f.write("\n".join(summary(res)) + "\n")
        print(f"wrote {a.md}")
    return 0


def summary(res: List[dict]) -> List[str]:
    L: List[str] = []
    for key in sorted({(r["bin"], r["preset"], r["order"], r["lane"]) for r in res}):
        sel = [r for r in res if (r["bin"], r["preset"], r["order"], r["lane"]) == key]
        real = [r for r in sel if r["tag"] == "realistic"]
        g = geomean_pct([r["bw_pct"] for r in real])
        gl = geomean_pct([r["rd_lat_pct"] for r in real])
        L.append(f"{key}: realistic n={len(real)} geomean BW {g:+.2f} %, rd latency {gl:+.2f} %; all n={len(sel)} geomean BW "
                 f"{geomean_pct([r['bw_pct'] for r in sel]):+.2f} %")
    return L


if __name__ == "__main__":
    raise SystemExit(main())

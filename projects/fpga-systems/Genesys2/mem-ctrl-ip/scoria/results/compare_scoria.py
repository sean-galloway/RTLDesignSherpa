#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""scoria (DDR3 research, FR-FCFS on the CAM store) against gabbro (DDR3
product, BANK_PICK on the per-bank FIFO store) and LiteDRAM, cell for cell, on
the same Genesys 2, char engines, harness, bridge and host program.

    compare_scoria.py --scoria-date 2026-12-06 [--scoria-tag sku100] \\
        [--gabbro-tag sku100lane --gabbro-date 2026-12-04] \\
        [--litedram-tag sku100 --litedram-date 2026-12-06] [--out compare.md]

Reads results/csv/char_scoria_<tag>_<profile>_<date>.csv (scoria_char_profiles.py),
gabbro's results/csv/char_gabbro_* and LiteDRAM's results/csv/char_litedram_*
(all three written by pumice_char.write_csv). The CSV loader and geomean are
gabbro/results/compare_gabbro_granite.py's, imported unmodified.

All three ports are 256-bit: peak = 32 B x clk (3200 MB/s at 100 MHz).
Ratios are scoria / other on fraction of each side's own port peak (> 1:
scoria moves more per cycle), geomean over the cells both sides ran, write and
read kept apart. At equal clocks that is the MB/s ratio; when the clocks
differ (scoria's 80 MHz fallback against 100 MHz references) it is the
per-cycle ratio, and the raw MB/s columns per cell show the wall-clock picture. scoria vs gabbro is reported per config
(each config is programmed by name on both maps); scoria vs LiteDRAM only at
`defaults` (LiteDRAM's configs are no-ops; `defaults` is each controller's
power-on state, the like-for-like the LiteDRAM compare used).

Area / timing come from the routed reports (utilization_hier.txt,
timing_summary.txt) of the two Vivado builds and LiteDRAM's
area_breakdown_<date>.txt, passed in by path.
"""
from __future__ import annotations

import argparse
import math
import re
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[5]
AREA_ROOT = REPO / "projects/fpga-systems/Genesys2/mem-ctrl-ip"
GABBRO_RESULTS = AREA_ROOT / "gabbro/results"
LITEDRAM_RESULTS = AREA_ROOT / "litedram/results"
sys.path.insert(0, str(GABBRO_RESULTS))
from compare_gabbro_granite import PROFILES, _f, geomean, load  # noqa: E402

BEAT = 32
CONFIGS = ("defaults", "open_page", "close_page", "bank_interleave")


def ratio_gm(a: Dict, b: Dict, keys: List, d: str) -> float:
    """scoria / other on FRACTION OF EACH SIDE'S OWN PORT PEAK (32 B x its
    clock): the MB/s ratio when both ran the same clock, the clock-normalized
    (per-cycle) ratio when they did not."""
    f = d + "_frac"
    return geomean([a[k][f] / b[k][f] for k in keys if b[k][f] > 0])


def clk(c: Dict) -> str:
    return "/".join(sorted({f"{v['clk_mhz']:g}" for v in c.values()}))


def frac_gm(a: Dict, keys: List, d: str) -> float:
    return geomean([a[k][d + "_frac"] for k in keys])


def hier_row(path: Path, instance: str) -> Optional[Dict[str, int]]:
    """Total LUTs / LUTRAM / FF / RAMB36 / RAMB18 / DSP of the first row
    naming `instance` in a report_utilization -hierarchical file."""
    for line in path.read_text().splitlines():
        cols = [c.strip() for c in line.strip().strip("|").split("|")]
        if len(cols) >= 10 and cols[0] == instance:
            n = [int(float(c)) for c in cols[2:10]]
            return {"module": cols[1], "lut": n[0], "lutram": n[2], "ff": n[4],
                    "ramb36": n[5], "ramb18": n[6], "dsp": n[7]}
    return None


def wns_whs(path: Path) -> Tuple[float, float]:
    lines = path.read_text().splitlines()
    for i, line in enumerate(lines):
        if line.strip().startswith("WNS(ns)") and "WHS(ns)" in line:
            v = lines[i + 2].split()
            return float(v[0]), float(v[4])
    return math.nan, math.nan


def litedram_ctrl(path: Path) -> Optional[Dict[str, float]]:
    for line in path.read_text().splitlines():
        p = line.split()
        if p and p[0] == "ctrl":
            return {"lut": float(p[1]), "lutram": float(p[2]), "ff": float(p[3]),
                    "ramb36": float(p[4])}
    return None


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--scoria-tag", default="sku100")
    ap.add_argument("--scoria-date", required=True)
    ap.add_argument("--gabbro-tag", default="sku100lane")
    ap.add_argument("--gabbro-date", default="2026-12-04")
    ap.add_argument("--litedram-tag", default="sku100")
    ap.add_argument("--litedram-date", default="2026-12-06")
    ap.add_argument("--profiles", default=",".join(PROFILES))
    ap.add_argument("--scoria-reports", default=str(
        AREA_ROOT / "scoria/build-scoria/fpga/reports"))
    ap.add_argument("--gabbro-reports", default=str(
        AREA_ROOT / "gabbro/build-gabbro/fpga/reports"))
    ap.add_argument("--litedram-area", default=None,
                    help="default litedram/results/area_breakdown_<litedram-date>.txt")
    ap.add_argument("--out", default=None)
    args = ap.parse_args(argv)

    sdir, gdir, ldir = HERE / "csv", GABBRO_RESULTS / "csv", LITEDRAM_RESULTS / "csv"
    head = [f"# scoria {args.scoria_tag} ({args.scoria_date}) vs gabbro {args.gabbro_tag} "
            f"({args.gabbro_date}) vs LiteDRAM {args.litedram_tag} ({args.litedram_date})", "",
            "Genesys 2, DDR3 (1:4 DFI, k7ddrphy), the same char engines, harness_csr, "
            "bridge and host program (gabbro_char_profiles / pumice_char, txn-scale as "
            "run); all three on a 256-bit AXI port, peak 32 B x clk. MB/s per "
            "direction; ratio = scoria / other on fraction of each side's own port peak "
            "(per cycle; = MB/s ratio at equal clocks), geomean over the cells both ran. scoria = FR-FCFS pick core on the pooled CAM store "
            "(16 entries); gabbro = BANK_PICK on the per-bank FIFO store; both with "
            "the row lane (dual issue) on.", ""]
    summ = ["## Summary at `defaults` (each controller's power-on state)", "",
            "| profile | cells | scoria/gabbro wr | scoria/gabbro rd | scoria/LiteDRAM wr "
            "| scoria/LiteDRAM rd | scoria wr/peak | scoria rd/peak | gabbro wr/peak "
            "| gabbro rd/peak | LiteDRAM wr/peak | LiteDRAM rd/peak "
            "| mism / not ok (scoria, all configs) |",
            "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|"]
    cfgt = ["## scoria / gabbro by config (write / read geomean, cells)", "",
            "Each config is programmed by name on both maps (scoria_char_profiles.py "
            "module doc has the mapping and what has no scoria meaning).", "",
            "| profile | " + " | ".join(CONFIGS) + " |", "|---|" + "---|" * len(CONFIGS)]
    body: List[str] = []
    gm = {k: [] for k in ("sg_wr", "sg_rd", "sl_wr", "sl_rd")}
    cfg_all: Dict[str, Dict[str, List[float]]] = {c: {"wr": [], "rd": []} for c in CONFIGS}
    missing: List[str] = []
    clocks: set = set()
    tot_m = tot_bad = 0
    for prof in filter(None, args.profiles.split(",")):
        sp = sdir / f"char_scoria_{args.scoria_tag}_{prof}_{args.scoria_date}.csv"
        gp = gdir / f"char_gabbro_{args.gabbro_tag}_{prof}_{args.gabbro_date}.csv"
        lp = ldir / f"char_litedram_{args.litedram_tag}_{prof}_{args.litedram_date}.csv"
        if not (sp.exists() and gp.exists() and lp.exists()):
            missing.append(f"{prof}: " + ", ".join(str(p) for p in (sp, gp, lp) if not p.exists()))
            continue
        s, si, order = load(sp, BEAT, "all")
        g, _, _ = load(gp, BEAT, "all")
        l, _, _ = load(lp, BEAT, "all")
        clocks.add((clk(s), clk(g), clk(l)))
        tot_m += si["mismatched"]
        tot_bad += si["not_ok"]
        dk = [k for k in order if k[0] == "defaults" and k in g and k in l]
        r = {"sg_wr": ratio_gm(s, g, dk, "wr"), "sg_rd": ratio_gm(s, g, dk, "rd"),
             "sl_wr": ratio_gm(s, l, dk, "wr"), "sl_rd": ratio_gm(s, l, dk, "rd")}
        for k, v in r.items():
            if not math.isnan(v):
                gm[k].append(v)
        summ.append(f"| {prof} | {len(dk)} | {_f(r['sg_wr'], '.2f')} | {_f(r['sg_rd'], '.2f')} "
                    f"| {_f(r['sl_wr'], '.2f')} | {_f(r['sl_rd'], '.2f')} "
                    f"| {_f(frac_gm(s, dk, 'wr'), '.3f')} | {_f(frac_gm(s, dk, 'rd'), '.3f')} "
                    f"| {_f(frac_gm(g, dk, 'wr'), '.3f')} | {_f(frac_gm(g, dk, 'rd'), '.3f')} "
                    f"| {_f(frac_gm(l, dk, 'wr'), '.3f')} | {_f(frac_gm(l, dk, 'rd'), '.3f')} "
                    f"| {si['mismatched']} / {si['not_ok']} |")
        cells = []
        for c in CONFIGS:
            ks = [k for k in order if k[0] == c and k in g]
            if not ks:
                cells.append("")
                continue
            w, rd = ratio_gm(s, g, ks, "wr"), ratio_gm(s, g, ks, "rd")
            cfg_all[c]["wr"].append(w)
            cfg_all[c]["rd"].append(rd)
            cells.append(f"{_f(w, '.2f')} / {_f(rd, '.2f')} ({len(ks)})")
        cfgt.append(f"| {prof} | " + " | ".join(cells) + " |")
        body += [f"### {prof}", "",
                 "| config | scenario | scoria wr | scoria rd | gabbro wr | gabbro rd "
                 "| LiteDRAM wr | LiteDRAM rd | s/g wr (MB/s) | s/g rd (MB/s) | s/L wr (MB/s) | s/L rd (MB/s) |",
                 "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
        for k in order:
            sc, gc, lc = s[k], g.get(k), l.get(k)
            body.append("| " + " | ".join([
                k[0], k[1], _f(sc["wr"], ".1f"), _f(sc["rd"], ".1f"),
                _f(gc and gc["wr"], ".1f"), _f(gc and gc["rd"], ".1f"),
                _f(lc and lc["wr"], ".1f"), _f(lc and lc["rd"], ".1f"),
                _f(gc and gc["wr"] and sc["wr"] / gc["wr"], ".2f"),
                _f(gc and gc["rd"] and sc["rd"] / gc["rd"], ".2f"),
                _f(lc and lc["wr"] and sc["wr"] / lc["wr"], ".2f"),
                _f(lc and lc["rd"] and sc["rd"] / lc["rd"], ".2f")]) + " |")
        body.append("")
    summ += ["", "Across profiles at `defaults` (geomean of the per-profile geomeans): "
             f"scoria/gabbro write {_f(geomean(gm['sg_wr']), '.2f')}, read "
             f"{_f(geomean(gm['sg_rd']), '.2f')}; scoria/LiteDRAM write "
             f"{_f(geomean(gm['sl_wr']), '.2f')}, read {_f(geomean(gm['sl_rd']), '.2f')}. "
             f"scoria integrity over every row of every profile: {tot_m} beats "
             f"mismatched, {tot_bad} cells not ok.", ""]
    summ += ["Clocks in the CSVs (MHz, scoria / gabbro / LiteDRAM): " + "; ".join(
        " / ".join(c) for c in sorted(clocks)) + ".", ""]
    cfgt.append("| **all profiles** | " + " | ".join(
        f"{_f(geomean(cfg_all[c]['wr']), '.2f')} / {_f(geomean(cfg_all[c]['rd']), '.2f')}"
        for c in CONFIGS) + " |")
    cfgt.append("")
    if missing:
        summ += ["Missing CSVs (profile skipped):", ""] + [f"- {m}" for m in missing] + [""]

    area = ["## Routed area and timing", "",
            "| | instance | LUT | LUTRAM | FF | RAMB36 | RAMB18 | DSP | WNS (ns) | WHS (ns) |",
            "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|"]
    for name, rdir in (("scoria", Path(args.scoria_reports)), ("gabbro", Path(args.gabbro_reports))):
        h, t = rdir / "utilization_hier.txt", rdir / "timing_summary.txt"
        row = hier_row(h, "u_ctrl") if h.exists() else None
        wns, whs = wns_whs(t) if t.exists() else (math.nan, math.nan)
        if row:
            area.append(f"| {name} | u_ctrl ({row['module']}) | {row['lut']} | {row['lutram']} "
                        f"| {row['ff']} | {row['ramb36']} | {row['ramb18']} | {row['dsp']} "
                        f"| {wns:+.3f} | {whs:+.3f} |")
    la = Path(args.litedram_area or LITEDRAM_RESULTS / f"area_breakdown_{args.litedram_date}.txt")
    lc = litedram_ctrl(la) if la.exists() else None
    if lc:
        area.append(f"| LiteDRAM (estimate) | `ctrl` bucket of {la.name} | {lc['lut']:.0f} "
                    f"| {lc['lutram']:.0f} | {lc['ff']:.0f} | {lc['ramb36']:.1f} | - | - | - | - |")
    area += ["", "WNS / WHS are the whole design's (sys under the 0.200 ns setup "
             "uncertainty). The LiteDRAM figure is a bucket estimate (LUT cells, not "
             "sites), its controller only: no AXI frontend, no CSR file.", ""]
    text = "\n".join(head + summ + cfgt + area + ["## Per cell", ""] + body)
    print(text)
    if args.out:
        Path(args.out).write_text(text + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())

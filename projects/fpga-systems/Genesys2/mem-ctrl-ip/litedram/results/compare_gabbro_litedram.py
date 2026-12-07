#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""gabbro (DDR3 product controller) against the LiteDRAM DDR3 yardstick, cell
for cell, on the same Genesys 2, engines, harness and host program.

    compare_gabbro_litedram.py --litedram-date 2026-12-06 \\
        [--litedram-tag sku100] [--gabbro-tag sku100lane --gabbro-date 2026-12-04] \\
        [--config all] [--out compare.md]

Reads gabbro's results/csv/char_gabbro_<tag>_<profile>_<date>.csv and this
area's results/csv/char_litedram_<tag>_<profile>_<date>.csv (both written by
pumice_char.write_csv). The CSV loader and geomean are
gabbro/results/compare_gabbro_granite.py's, imported unmodified.

Both ports are 256-bit at 100 MHz: peak = 32 B x clk = 3200 MB/s, so raw
MB/s and fraction of peak say the same thing; both are listed. ratio =
gabbro / LiteDRAM (> 1: gabbro faster).

LiteDRAM has no runtime controller configuration: every gabbro config
(defaults / open_page / close_page / bank_interleave) runs LiteDRAM as
generated, so its rows under different config names are repeats of one
measurement; the spread between them is reported as its run-to-run noise.
"""
from __future__ import annotations

import argparse
import math
import sys
from pathlib import Path
from typing import Dict, List, Optional

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[5]
GABBRO_RESULTS = REPO / "projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results"
sys.path.insert(0, str(GABBRO_RESULTS))
from compare_gabbro_granite import PROFILES, _f, geomean, load  # noqa: E402

BEAT = 32    # both: the 256-bit port


def compare_profile(prof: str, b: Dict, l: Dict, order: List) -> tuple:
    lines = [f"### {prof}", "",
             "| config | scenario | gabbro wr | gabbro rd | gabbro wr/peak | gabbro rd/peak "
             "| LiteDRAM wr | LiteDRAM rd | LiteDRAM wr/peak | LiteDRAM rd/peak "
             "| wr ratio | rd ratio |",
             "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|"]
    acc: Dict[str, List[float]] = {k: [] for k in
                                   ("wr", "rd", "b_wr", "b_rd", "l_wr", "l_rd")}
    for key in order + [k for k in l if k not in b]:
        bc, lc = b.get(key), l.get(key)
        wr_r = rd_r = None
        if bc and lc:
            wr_r = bc["wr"] / lc["wr"] if lc["wr"] else math.nan
            rd_r = bc["rd"] / lc["rd"] if lc["rd"] else math.nan
            acc["wr"].append(wr_r)
            acc["rd"].append(rd_r)
            acc["b_wr"].append(bc["wr_frac"])
            acc["b_rd"].append(bc["rd_frac"])
            acc["l_wr"].append(lc["wr_frac"])
            acc["l_rd"].append(lc["rd_frac"])
        lines.append("| " + " | ".join([
            key[0], key[1],
            _f(bc and bc["wr"], ".1f"), _f(bc and bc["rd"], ".1f"),
            _f(bc and bc["wr_frac"], ".3f"), _f(bc and bc["rd_frac"], ".3f"),
            _f(lc and lc["wr"], ".1f"), _f(lc and lc["rd"], ".1f"),
            _f(lc and lc["wr_frac"], ".3f"), _f(lc and lc["rd_frac"], ".3f"),
            _f(wr_r, ".2f"), _f(rd_r, ".2f")]) + " |")
    lines.append("")
    s = {k: geomean(v) for k, v in acc.items()}
    s["cells"] = len(acc["wr"])
    return lines, s


def litedram_spread(l: Dict) -> float:
    """Worst max/min over the configs of one scenario, either direction: the
    run-to-run spread of LiteDRAM's repeats (its configs are all no-ops)."""
    by_sc: Dict[str, List[float]] = {}
    for (cfg, sc), c in l.items():
        by_sc.setdefault(sc + "/wr", []).append(c["wr"])
        by_sc.setdefault(sc + "/rd", []).append(c["rd"])
    worst = 1.0
    for v in by_sc.values():
        if len(v) > 1 and min(v) > 0:
            worst = max(worst, max(v) / min(v))
    return worst


def by_config(b: Dict, l: Dict) -> Dict[str, tuple]:
    """gabbro config -> (cells, wr geomean, rd geomean) of gabbro / LiteDRAM.
    LiteDRAM's like-for-like is gabbro's power-on paging (defaults /
    open_page: open page, ROW_MAJOR); close_page and bank_interleave are
    gabbro run under a different policy against the same LiteDRAM."""
    out: Dict[str, tuple] = {}
    for cfg in dict.fromkeys(k[0] for k in b):
        ks = [k for k in b if k[0] == cfg and k in l]
        out[cfg] = (len(ks), geomean([b[k]["wr"] / l[k]["wr"] for k in ks if l[k]["wr"]]),
                    geomean([b[k]["rd"] / l[k]["rd"] for k in ks if l[k]["rd"]]))
    return out


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--litedram-tag", default="sku100")
    ap.add_argument("--litedram-date", required=True)
    ap.add_argument("--gabbro-tag", default="sku100lane")
    ap.add_argument("--gabbro-date", default="2026-12-04")
    ap.add_argument("--config", default="all",
                    help="gabbro config to compare ('all' = every config both ran)")
    ap.add_argument("--profiles", default=",".join(PROFILES))
    ap.add_argument("--litedram-dir", default=str(HERE / "csv"))
    ap.add_argument("--gabbro-dir", default=str(GABBRO_RESULTS / "csv"))
    ap.add_argument("--out", default=None)
    args = ap.parse_args(argv)

    head = [f"# gabbro {args.gabbro_tag} ({args.gabbro_date}) vs LiteDRAM "
            f"{args.litedram_tag} ({args.litedram_date}), config {args.config}", "",
            "Genesys 2, DDR3-800 (100 MHz controller, 1:4), the same char engines, "
            "harness_csr, bridge and host program; both on a 256-bit AXI port, peak "
            f"{BEAT} B x 100 MHz = 3200 MB/s. MB/s per direction; ratio = gabbro / "
            "LiteDRAM. LiteDRAM runs as generated under every config name (its "
            "configs are no-ops), so its rows per config are repeats.", ""]
    summary = ["## Summary", "",
               "| profile | cells | wr ratio (geomean) | rd ratio (geomean) "
               "| gabbro wr/peak | gabbro rd/peak | LiteDRAM wr/peak | LiteDRAM rd/peak "
               "| gabbro mism / not ok | LiteDRAM mism / not ok | LiteDRAM repeat spread |",
               "|---|---:|---:|---:|---:|---:|---:|---:|---|---|---:|"]
    cfg_rows = ["## By gabbro config", "",
                "gabbro / LiteDRAM geomean per profile and gabbro config (write / read). "
                "`defaults` and `open_page` are gabbro's open-page ROW_MAJOR power-on "
                "paging, LiteDRAM's like-for-like; `close_page` and `bank_interleave` "
                "run gabbro under another policy against the same LiteDRAM.", "",
                "| profile | defaults | open_page | close_page | bank_interleave |",
                "|---|---|---|---|---|"]
    body: List[str] = []
    all_wr: List[float] = []
    all_rd: List[float] = []
    missing = []
    for prof in filter(None, args.profiles.split(",")):
        bp = Path(args.gabbro_dir) / f"char_gabbro_{args.gabbro_tag}_{prof}_{args.gabbro_date}.csv"
        lp = Path(args.litedram_dir) / f"char_litedram_{args.litedram_tag}_{prof}_{args.litedram_date}.csv"
        if not bp.exists() or not lp.exists():
            missing.append(f"{prof}: " + ", ".join(str(p) for p in (bp, lp) if not p.exists()))
            continue
        b, bi, order = load(bp, BEAT, args.config)
        l, li, _ = load(lp, BEAT, args.config)
        lines, s = compare_profile(prof, b, l, order)
        bc = by_config(b, l)
        cfg_rows.append(f"| {prof} | " + " | ".join(
            (f"{_f(bc[c][1], '.2f')} / {_f(bc[c][2], '.2f')} ({bc[c][0]})" if c in bc else "")
            for c in ("defaults", "open_page", "close_page", "bank_interleave")) + " |")
        body += lines
        if not math.isnan(s["wr"]):
            all_wr.append(s["wr"])
        if not math.isnan(s["rd"]):
            all_rd.append(s["rd"])
        summary.append(
            f"| {prof} | {s['cells']} | {_f(s['wr'], '.2f')} | {_f(s['rd'], '.2f')} "
            f"| {_f(s['b_wr'], '.3f')} | {_f(s['b_rd'], '.3f')} "
            f"| {_f(s['l_wr'], '.3f')} | {_f(s['l_rd'], '.3f')} "
            f"| {bi['mismatched']} / {bi['not_ok']} | {li['mismatched']} / {li['not_ok']} "
            f"| {litedram_spread(l):.3f} |")
    summary += ["", f"Across profiles (geomean of the per-profile geomeans): write "
                f"{_f(geomean(all_wr), '.2f')}, read {_f(geomean(all_rd), '.2f')}.", ""]
    if missing:
        summary += ["Missing CSVs (profile skipped):", ""] + [f"- {m}" for m in missing] + [""]
    text = "\n".join(head + summary + cfg_rows + [""] + body)
    print(text)
    if args.out:
        Path(args.out).write_text(text + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""LiteDRAM vs granite vs pumice at one clock, per profile, from the char CSVs in csv/.

    compare_three_way.py <litedram_tag> <litedram_date> <granite_tag> <granite_date> \
                         <pumice_tag> <pumice_date> [profiles...]

A tag of "-" drops that controller (granite and LiteDRAM at 100 MHz, where pumice has
no board point). Prints Markdown:

- per profile, one row per scenario: each controller's write and read MB/s with its
  shipped configuration (granite and pumice `defaults`; LiteDRAM has one
  configuration), then granite's and pumice's write and read as multiples of
  LiteDRAM's for the same scenario;
- a summary: per profile, the geometric mean of those multiples, write and read
  separately.

Write and read are never folded into one number: a controller that is fast one way
and slow the other shows as exactly that. `load()` is the one loader, also used by
plot_three_way.py, so the charts and the tables cannot disagree.
"""
from __future__ import annotations

import csv
import math
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).parent
CSV = ROOT / "csv"     # every char CSV lives in csv/ (Micro Architect, 2026-11-29)
PROFILES = ("every", "windows", "half_threads", "half_burst", "half_burst8", "half_gap", "concurrent", "multigen")
MCS = ("granite", "pumice")

Cell = tuple[float, float]          # (write MB/s, read MB/s)

# Re-runs that replace one profile of a controller's set: (controller, tag,
# profile) -> (tag, date). memory-controllers ISSUE-013 (2026-12-05): before
# then the host checked only reader 0 of a multi-reader cell, and the 1w+2r
# multigen cells placed reader 1 over the writer's region, so each set's
# multigen was re-run on its own bitstream with the fixed host.
RETAKES: dict[tuple[str, str, str], tuple[str, str]] = {
    ("litedram", "sweep75", "multigen"): ("sweep75r13", "2026-12-05"),
    ("litedram", "hx100", "multigen"): ("hx100r13", "2026-12-05"),
    ("granite", "sku75head", "multigen"): ("sku75headr13", "2026-12-05"),
    ("granite", "sku100head", "multigen"): ("sku100headr13", "2026-12-05"),
}


def csv_path(name: str, tag: str, prof: str, date: str) -> Path:
    """The CSV for one controller's profile, honouring RETAKES (a retake whose
    CSV is absent falls back to the original set)."""
    rtag, rdate = RETAKES.get((name, tag, prof), (tag, date))
    path = CSV / f"char_{name}_{rtag}_{prof}_{rdate}.csv"
    return path if path.exists() else CSV / f"char_{name}_{tag}_{prof}_{date}.csv"


def read(path: Path) -> list[dict[str, str]]:
    with open(path, newline="") as f:
        return list(csv.DictReader(f))


def _wr_rd(r: dict[str, str]) -> Cell:
    return float(r["wr_bw_mb_s"]), float(r["rd_bw_mb_s"])


def load(prof: str, ltag: str, ldate: str, gtag: str, gdate: str, ptag: str, pdate: str
         ) -> tuple[dict[str, dict[str, Cell]], dict[str, int]] | None:
    """scenario -> controller -> (write, read) at the shipped configuration, in
    LiteDRAM's scenario order; plus the profile's integrity counts over every cell
    of every preset (mismatched beats, cells not ok). None if LiteDRAM's CSV is
    missing. A controller whose tag is "-" or whose CSV is missing is absent."""
    lpath = csv_path("litedram", ltag, prof, ldate)
    if not lpath.exists():
        return None
    out: dict[str, dict[str, Cell]] = {}
    mism = bad = 0
    for r in read(lpath):
        out.setdefault(r["scenario"], {})["LiteDRAM"] = _wr_rd(r)
        mism += int(r["mismatched"] or 0)
        bad += r["ok"] not in ("1", "True", "true")
    for name, tag, date in (("granite", gtag, gdate), ("pumice", ptag, pdate)):
        if tag == "-":
            continue
        path = csv_path(name, tag, prof, date)
        if not path.exists():
            continue
        for r in read(path):
            mism += int(r["mismatched"] or 0)
            bad += r["ok"] not in ("1", "True", "true")
            if r["config"] == "defaults" and r["scenario"] in out:
                out[r["scenario"]][name] = _wr_rd(r)
    return out, {"mismatched": mism, "not_ok": bad}


def geomean(xs: list[float]) -> float:
    xs = [x for x in xs if x > 0 and not math.isnan(x)]
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")


def ratios(rows: dict[str, dict[str, Cell]], mc: str) -> tuple[list[float], list[float]]:
    """Per scenario, the controller's write and read as multiples of LiteDRAM's."""
    w, r = [], []
    for cells in rows.values():
        if mc in cells:
            (mw, mr), (lw, lr) = cells[mc], cells["LiteDRAM"]
            w.append(mw / lw)
            r.append(mr / lr)
    return w, r


def main(argv: list[str]) -> int:
    if len(argv) < 7:
        print(__doc__)
        return 2
    tags = argv[1:7]
    profiles = argv[7:] or list(PROFILES)
    print("How to read these tables. Each row is one scenario (one address pattern) of the"
          " profile. The first columns are write / read MB/s with each controller's shipped"
          " configuration (granite and pumice `defaults`; LiteDRAM has one configuration)."
          " The last columns are granite's and pumice's write / read divided by LiteDRAM's"
          " for the same scenario: 2.00 / 1.50 means twice LiteDRAM's write bandwidth and"
          " 1.5 times its read bandwidth; below 1.00 means slower than LiteDRAM.")
    summary = []
    for prof in profiles:
        got = load(prof, *tags)
        if got is None:
            print(f"\n> {prof}: LiteDRAM CSV missing")
            continue
        rows, integ = got
        mcs = [m for m in MCS if any(m in c for c in rows.values())]
        print(f"\n### {prof}  ({len(rows)} scenarios; mismatched beats {integ['mismatched']}; "
              f"cells not ok {integ['not_ok']})\n")
        # the separator's dash counts set pandoc's relative column widths (a
        # line past 72 characters switches them on)
        head = "| scenario | LiteDRAM W / R |"
        rule = "|" + "-" * 22 + "|" + "-" * 12 + "|"
        for m in mcs:
            head += f" {m} W / R |"
            rule += "-" * 12 + "|"
        for m in mcs:
            head += f" {m} vs LiteDRAM, W / R |"
            rule += "-" * 14 + "|"
        print(head)
        print(rule)
        for scen, cells in rows.items():
            lw, lr = cells["LiteDRAM"]
            line = f"| {scen} | {lw:.0f} / {lr:.0f} |"
            for m in mcs:
                line += (f" {cells[m][0]:.0f} / {cells[m][1]:.0f} |" if m in cells else " - |")
            for m in mcs:
                if m in cells:
                    line += f" {cells[m][0] / lw:.2f} / {cells[m][1] / lr:.2f} |"
                else:
                    line += " - |"
            print(line)
        gm = {m: tuple(geomean(x) for x in ratios(rows, m)) for m in mcs}
        print("\nGeometric mean over the profile's scenarios, vs LiteDRAM: "
              + "; ".join(f"{m} write {w:.2f}x, read {r:.2f}x" for m, (w, r) in gm.items()))
        summary.append((prof, len(rows), gm))
    if summary:
        names = [m for m in MCS if any(m in gm for _, _, gm in summary)]
        print("\n### Summary: geometric mean of the per-scenario multiples of LiteDRAM\n")
        print("| profile | scenarios | " + " | ".join(f"{m} write | {m} read" for m in names) + " |")
        print("|---|---|" + "---|---|" * len(names))
        for prof, k, gm in summary:
            print(f"| {prof} | {k} | "
                  + " | ".join(f"{gm[m][0]:.2f}x | {gm[m][1]:.2f}x" if m in gm else "- | -" for m in names)
                  + " |")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

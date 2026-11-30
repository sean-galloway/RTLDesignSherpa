#!/usr/bin/env python3
"""LiteDRAM vs granite vs pumice at one clock, per profile, from the char CSVs beside this file.

    compare_three_way.py <litedram_tag> <litedram_date> <granite_tag> <granite_date> \
                         <pumice_tag> <pumice_date> [profiles...]

A tag of "-" drops that controller (granite and LiteDRAM at 100 MHz, where pumice has
no board point). For every scenario: LiteDRAM's one config, each MC's `defaults` preset
(the configuration it ships with) and its best preset, scored as max(write, read) MB/s --
the figure compare_100mhz.py and the sweep write-up use. Per profile the geometric mean
of the defaults / LiteDRAM ratio. Prints Markdown.
"""
from __future__ import annotations

import csv
import math
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).parent
CSV = ROOT / "csv"     # every char CSV lives in csv/ (owner, 2026-11-29)
PROFILES = ("every", "windows", "half_threads", "half_burst", "half_burst8", "half_gap", "concurrent", "multigen")
# short column / preset names, so a two-controller table fits a portrait page
SHORT = {"granite": "G", "pumice": "P"}
PRESET = {"defaults": "def", "open_page": "open", "close_page": "close", "bank_interleave": "bi"}


def read(path: Path) -> list[dict[str, str]]:
    with open(path, newline="") as f:
        return list(csv.DictReader(f))


def score(r: dict[str, str]) -> float:
    return max(float(r["wr_bw_mb_s"]), float(r["rd_bw_mb_s"]))


def mc_rows(name: str, tag: str, date: str, prof: str) -> dict[str, dict[str, dict[str, str]]] | None:
    """scenario -> config -> row, or None when the controller is dropped or the CSV is missing."""
    if tag == "-":
        return None
    path = CSV / f"char_{name}_{tag}_{prof}_{date}.csv"
    if not path.exists():
        print(f"\n> {prof}: missing {path.name}")
        return None
    out: dict[str, dict[str, dict[str, str]]] = defaultdict(dict)
    for r in read(path):
        out[r["scenario"]][r["config"]] = r
    return out


def mismatched(rows: dict[str, dict[str, dict[str, str]]] | None) -> int:
    if rows is None:
        return 0
    return sum(int(r["mismatched"] or 0) for cfgs in rows.values() for r in cfgs.values())


def not_ok(rows: dict[str, dict[str, dict[str, str]]] | None) -> int:
    if rows is None:
        return 0
    return sum(r["ok"] not in ("1", "True", "true") for cfgs in rows.values() for r in cfgs.values())


def cell(cfgs: dict[str, dict[str, str]]) -> tuple[float, float, str]:
    """(defaults score, best score, best preset name)."""
    d = score(cfgs["defaults"]) if "defaults" in cfgs else float("nan")
    best = max(cfgs, key=lambda c: score(cfgs[c]))
    return d, score(cfgs[best]), best


def geomean(xs: list[float]) -> float:
    xs = [x for x in xs if x > 0 and not math.isnan(x)]
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")


def main(argv: list[str]) -> int:
    if len(argv) < 7:
        print(__doc__)
        return 2
    ltag, ldate, gtag, gdate, ptag, pdate = argv[1:7]
    profiles = argv[7:] or list(PROFILES)
    print("G = granite, P = pumice, L = LiteDRAM. def = the controller's shipped"
          " defaults; best = its best preset (def, open = open_page,"
          " close = close_page, bi = bank_interleave); G / L, P / L = defaults"
          " over LiteDRAM. Cells are max(write, read) MB/s.")
    summary = []
    for prof in profiles:
        lpath = CSV / f"char_litedram_{ltag}_{prof}_{ldate}.csv"
        if not lpath.exists():
            print(f"\n> {prof}: missing {lpath.name}")
            continue
        lite = {r["scenario"]: r for r in read(lpath)}
        mcs = [(n, rows) for n, rows in (("granite", mc_rows("granite", gtag, gdate, prof)),
                                         ("pumice", mc_rows("pumice", ptag, pdate, prof))) if rows is not None]
        if not mcs:
            continue
        mism = sum(int(r["mismatched"] or 0) for r in lite.values()) + sum(mismatched(r) for _, r in mcs)
        bad = sum(r["ok"] not in ("1", "True", "true") for r in lite.values()) + sum(not_ok(r) for _, r in mcs)
        print(f"\n### {prof}  ({len(lite)} scenarios; mismatched beats {mism}; cells not ok {bad})\n")
        # the separator's dash counts set pandoc's relative column widths (a
        # line past 72 characters switches them on): the scenario name gets
        # the room, the numbers stay narrow
        head = "| scenario | LiteDRAM |"
        two = len(mcs) == 2     # eight columns: give the ratios their room
        rule = "|" + "-" * (20 if two else 34) + "|" + "-" * (11 if two else 10) + "|"
        for n, _ in mcs:
            g = SHORT[n]
            head += f" {g} def | {g} best | {g} / L |"
            rule += "-" * (7 if two else 8) + "|" + "-" * (13 if two else 11) + "|" + "-" * (9 if two else 8) + "|"
        print(head)
        print(rule)
        ratios: dict[str, list[float]] = defaultdict(list)
        for scen, lr in lite.items():
            ls = score(lr)
            line = f"| {scen} | {ls:.0f} |"
            for n, rows in mcs:
                if scen not in rows:
                    line += " - | - | - |"
                    continue
                d, b, bn = cell(rows[scen])
                ratios[n].append(d / ls)
                line += f" {d:.0f} | {b:.0f} {PRESET.get(bn, bn)} | {d / ls:.2f}x |"
            print(line)
        gm = {n: geomean(ratios[n]) for n, _ in mcs}
        print("\ngeometric mean, defaults / LiteDRAM: " + ", ".join(f"{n} {g:.2f}x" for n, g in gm.items()))
        summary.append((prof, len(lite), gm))
    if summary:
        names = sorted({n for _, _, gm in summary for n in gm}, key=lambda n: ("granite", "pumice").index(n))
        print("\n### Summary: geometric mean of defaults / LiteDRAM per profile\n")
        print("| profile | scenarios | " + " | ".join(names) + " |")
        print("|---|---|" + "---|" * len(names))
        for prof, k, gm in summary:
            print(f"| {prof} | {k} | " + " | ".join(f"{gm[n]:.2f}x" if n in gm else "-" for n in names) + " |")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))

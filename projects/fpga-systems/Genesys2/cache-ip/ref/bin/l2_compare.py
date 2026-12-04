#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""basalt against no L2 on the reference rig (basalt TASK-001 step 6).

Reads the board sweeps of REF_CACHE_SEL 4 (onyx, no L2) and SEL 6 (onyx +
basalt) taken at each memory latency (MEM_LAT) and prints, as Markdown:

- criterion 4: errors and UNEXPECTED in every row of both builds, and the
  response CRCs of SEL 6 against SEL 4 on the single-core sweep and the
  disjoint64k_we64 rows (the rows whose read data does not depend on
  timing; the row also runs straight after init as kind "dfirst", where
  nothing timing-dependent has written either injector's region);
- criterion 5: cycles per transaction cell by cell (SEL 6 / SEL 4), basalt's
  read hit rate, memory reads and writes with and without basalt, the cycles
  basalt adds per L1 miss at depth 1, and per cell the memory latency at
  which basalt breaks even.

The sweeps are found by name: perf_sweep_<tag>_<kind>_lat<N>_*.json under
ref/results, tag onyx or onyxl2, kind single / dual / hot; --bin narrows to
one build's set (e.g. --bin b1 matches perf_sweep_onyx_b1_single_lat32_*).
--sel6-vs TAG adds basalt against basalt: SEL 6 cycles per transaction in
--bin over the same cell in TAG, per sweep, latency and depth (the price of
an RTL change to basalt, e.g. --bin l2c --sel6-vs l2b).
--base-bin takes the no-L2 side from another build when only basalt's
selection was rebuilt (e.g. --bin l2c --base-bin l2b); the heading names both.
A missing sweep prints as "pending", never as a number.
Usage: l2_compare.py --bin TAG [--base-bin TAG] [--sel6-vs TAG] [--out FILE]
"""
from __future__ import annotations

import argparse
import glob
import json
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS = os.path.normpath(os.path.join(HERE, "..", "results"))
KINDS = ("single", "dual", "hot")
# dfirst: the disjoint row run straight after init (criterion 4 only)
CRC_KINDS = ("single", "dfirst")
CRC_ROWS = ("disjoint64k_we64",)


def load(tag: str, bin_tag: str) -> dict:
    """{(kind, lat): records} for one selection, newest file per key."""
    out = {}
    pat = os.path.join(RESULTS, f"perf_sweep_{tag}_{bin_tag}_*_lat*_*.json")
    rx = re.compile(rf"perf_sweep_{re.escape(tag)}_{re.escape(bin_tag)}_(\w+?)_lat(\d+)_(\d{{8}}T\d{{6}}Z)\.json$")
    for path in sorted(glob.glob(pat)):
        m = rx.search(os.path.basename(path))
        if not m or m.group(1) not in KINDS + CRC_KINDS:
            continue
        with open(path) as fh:
            out[(m.group(1), int(m.group(2)))] = json.load(fh)["results"]
    return out


def cell_key(r: dict) -> tuple:
    return (r["config"], r["outstanding"])


def cpt(r: dict) -> float:
    """Cycles per transaction: the slower injector's run over its count."""
    cyc = r["ci0"]["run_cycles"] if r["ci1_idle"] else max(r["ci0"]["run_cycles"], r["ci1"]["run_cycles"])
    return cyc / r["count"] if r["count"] else 0.0


def row_errors(r: dict) -> list:
    bad = []
    if not r["done"]:
        bad.append("timeout")
    if r["ci0"].get("err_flag") or r["ci1"].get("err_flag"):
        bad.append("err")
    if r["unexpected"]:
        bad.append(f"unexpected={r['unexpected']}")
    l2 = r.get("mem", {}).get("l2")
    if l2 and l2.get("vict_err"):
        bad.append(f"vict_err={l2['vict_err']}")
    return bad


def crc_of(r: dict) -> tuple:
    return (r["ci0"].get("rsp_crc"), r["ci1"].get("rsp_crc"))


def criterion4(base: dict, l2: dict, say) -> None:
    say("### Criterion 4: errors and CRCs\n")
    say("| Sweep | MEM_LAT | SEL 4 rows | SEL 4 bad | SEL 6 rows | SEL 6 bad | CRC rows compared | CRC mismatches |")
    say("|---|---|---|---|---|---|---|---|")
    for key in sorted(set(base) | set(l2)):
        kind, lat = key
        b, s = base.get(key), l2.get(key)
        nb = len(b) if b else "pending"
        ns = len(s) if s else "pending"
        bb = sum(1 for r in b if row_errors(r)) if b else "-"
        bs = sum(1 for r in s if row_errors(r)) if s else "-"
        cmp_n, mism = "-", "-"
        if b and s:
            bm = {cell_key(r): r for r in b}
            rows = [r for r in s if kind in CRC_KINDS or r["config"] in CRC_ROWS]
            cmp_n = 0
            mism_l = []
            for r in rows:
                o = bm.get(cell_key(r))
                if o is None:
                    continue
                cmp_n += 1
                if crc_of(r) != crc_of(o):
                    mism_l.append(f"{r['config']}/d{r['outstanding']}")
            mism = ", ".join(mism_l) if mism_l else "0"
        say(f"| {kind} | {lat} | {nb} | {bb} | {ns} | {bs} | {cmp_n} | {mism} |")
    say("")


def criterion5(base: dict, l2: dict, say) -> None:
    lats = sorted({lat for (_, lat) in base} & {lat for (_, lat) in l2})
    for kind in KINDS:
        cells = []
        for lat in lats:
            for r in l2.get((kind, lat)) or []:
                if cell_key(r) not in cells:
                    cells.append(cell_key(r))
        if not cells:
            continue
        say(f"### Criterion 5, {kind}: cycles per transaction, SEL 6 / SEL 4\n")
        say("| Config | Depth | " + " | ".join(f"lat {lat}" for lat in lats) + " | Break-even lat |")
        say("|---|---|" + "---|" * len(lats) + "---|")
        for ck in cells:
            ratios = []
            for lat in lats:
                b = {cell_key(r): r for r in base.get((kind, lat)) or []}.get(ck)
                s = {cell_key(r): r for r in l2.get((kind, lat)) or []}.get(ck)
                ratios.append(cpt(s) / cpt(b) if b and s and cpt(b) else None)
            be = break_even(lats, ratios)
            cols = " | ".join(f"{x:.3f}" if x is not None else "pending" for x in ratios)
            say(f"| {ck[0]} | {ck[1]} | {cols} | {be} |")
        say("")
        say(f"### Criterion 5, {kind}: basalt hit rate and memory traffic, depth 1\n")
        say("| Config | MEM_LAT | L2 read hit % | mem rd SEL 4 | mem rd SEL 6 | mem wr SEL 4 | mem wr SEL 6 |"
            " cycles added per onyx txn |")
        say("|---|---|---|---|---|---|---|---|")
        for lat in lats:
            b = {cell_key(r): r for r in base.get((kind, lat)) or []}
            for r in l2.get((kind, lat)) or []:
                if r["outstanding"] != 1:
                    continue
                o = b.get(cell_key(r))
                l2c = r["mem"].get("l2", {})
                acc = l2c.get("rd_hit", 0) + l2c.get("rd_miss", 0)
                hit = f"{100.0 * l2c['rd_hit'] / acc:.1f}" if acc else "-"
                added = "-"
                if o:
                    # onyx's exact transaction count: every request that left
                    # an L1 (the MonBus bins are lossy with every class open)
                    l1_miss = o["onyx"]["txn"]
                    if l1_miss:
                        d = (r["ci0"]["lat_sum"] + r["ci1"]["lat_sum"]) - (o["ci0"]["lat_sum"] + o["ci1"]["lat_sum"])
                        added = f"{d / l1_miss:+.1f}"
                say(f"| {r['config']} | {lat} | {hit} | {o['mem']['rd'] if o else 'pending'} | {r['mem']['rd']} | "
                    f"{o['mem']['wr'] if o else 'pending'} | {r['mem']['wr']} | {added} |")
        say("")


def sel6_vs(old: dict, new: dict, old_tag: str, new_tag: str, say) -> None:
    """SEL 6 in new_tag over SEL 6 in old_tag, per (sweep, latency, depth):
    min / median / max over the cells, and the median over the cells that
    moved (a resident cell, which never reaches basalt, stays at 1.000)."""
    say(f"### basalt {new_tag} / basalt {old_tag}: SEL 6 cycles per transaction\n")
    say("| Sweep | MEM_LAT | Depth | Cells | Min | Median | Max | Median, cells that moved |")
    say("|---|---|---|---|---|---|---|---|")
    for key in sorted(old):
        if key not in new:
            say(f"| {key[0]} | {key[1]} | | pending | | | | |")
            continue
        ro = {cell_key(r): r for r in old[key]}
        by_depth: dict = {}
        for r in new[key]:
            k = cell_key(r)
            if k in ro:
                by_depth.setdefault(k[-1], []).append(cpt(r) / cpt(ro[k]))
        for d in sorted(by_depth):
            xs = sorted(by_depth[d])
            moved = [x for x in xs if abs(x - 1.0) > 0.0005]
            mm = f"{moved[len(moved) // 2]:.3f} ({len(moved)})" if moved else "-"
            say(f"| {key[0]} | {key[1]} | {d} | {len(xs)} | {xs[0]:.3f} | "
                f"{xs[len(xs) // 2]:.3f} | {xs[-1]:.3f} | {mm} |")
    say("")


def break_even(lats: list, ratios: list) -> str:
    """The lowest swept latency where SEL 6 is no slower, interpolated from
    the point before it; '<= first' / '> last' at the ends."""
    pts = [(lat, x) for lat, x in zip(lats, ratios) if x is not None]
    if not pts:
        return "pending"
    if pts[0][1] <= 1.0:
        return f"<= {pts[0][0]}"
    for (l0, r0), (l1, r1) in zip(pts, pts[1:]):
        if r1 <= 1.0:
            return f"{l0 + (r0 - 1.0) * (l1 - l0) / (r0 - r1):.0f}"
    return f"> {pts[-1][0]}"


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.strip().splitlines()[0])
    ap.add_argument("--bin", required=True, help="the build tag in the sweep file names")
    ap.add_argument("--base-bin", default=None,
                    help="the build tag for the no-L2 (onyx) side; default --bin")
    ap.add_argument("--sel6-vs", default=None,
                    help="also compare SEL 6 in --bin against SEL 6 in this build")
    ap.add_argument("--out", default=None)
    args = ap.parse_args(argv)
    base_bin = args.base_bin or args.bin
    lines = []
    say = lines.append
    base, l2 = load("onyx", base_bin), load("onyxl2", args.bin)
    if base_bin == args.bin:
        say(f"## basalt on the reference rig, build {args.bin}\n")
    else:
        say(f"## basalt on the reference rig, basalt build {args.bin}, no-L2 build {base_bin}\n")
    criterion4(base, l2, say)
    criterion5(base, l2, say)
    if args.sel6_vs:
        sel6_vs(load("onyxl2", args.sel6_vs), l2, args.sel6_vs, args.bin, say)
    text = "\n".join(lines) + "\n"
    if args.out:
        with open(args.out, "w") as fh:
            fh.write(text)
    else:
        print(text, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

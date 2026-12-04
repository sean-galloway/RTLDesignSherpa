#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Run basalt rig (b): the client walk, granite's bring-up, the A/B rows.

The shape every `run_<test>.py` takes ([[sequences]]): pick the board, resolve
the port, open the transport, then hand the runner a list of sequence names.
The runner discovers granite's own sequences (init, write_read, memtest, ...)
and this area's (basalt_regs, basalt_ab), so `make smoke` from build-granite
runs granite's bring-up set through this file unchanged:

    ./run_basalt_ab.py                                   # basalt_regs init write_read basalt_ab
    ./run_basalt_ab.py --sequences basalt_regs init write_read memtest
    ./run_basalt_ab.py --regions 16k,64k --depths 1,16
    ./run_basalt_ab.py --mon-classes rd_hit,rd_miss,evict   # basalt observer classes
    ./run_basalt_ab.py --list

basalt_ab's rows are written to build-granite/results/basalt_ab_<tag>_<time>.json
whether or not a row fails, and the exit code is the run's.
"""

from __future__ import annotations

import argparse
import datetime as _dt
import json
import os
import sys

import basalt_env  # noqa: F401  (import side effect: sys.path setup)

from boards import get_board
from sequence import SequenceContext, SequenceError, SequenceRunner
from ddr2_char import DDR2CharDriver, harness_probe
from seq_basalt_ab import (DEFAULT_REGIONS, DEFAULT_DEPTHS, DEFAULT_ID_MODES, DEFAULT_SEED,
                           DEFAULT_MON_CLASSES)
from basalt_mon import CLASSES as MON_CLASSES, SELECTIONS as MON_SELECTIONS, parse_classes

DEFAULT_ORDER = ["basalt_regs", "init", "write_read", "basalt_ab"]
RESULTS_DIR = os.path.normpath(os.path.join(basalt_env.area_bin(), "..",
                                            "build-granite", "results"))


def build_runner() -> SequenceRunner:
    """granite's sequences and this area's, no transport yet (so --list works
    without a board)."""
    return (SequenceRunner(SequenceContext())
            .discover(basalt_env.granite_seq_dir())
            .discover(basalt_env.area_bin()))


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.strip().splitlines()[0])
    ap.add_argument("--board", default="nexys_a7_100t")
    ap.add_argument("--controller", default="granite", choices=("granite",),
                    help="accepted for make smoke's RUN_ARGS; this board is granite")
    ap.add_argument("--port", default="auto")
    ap.add_argument("--baud", type=int, default=115200)
    ap.add_argument("--sequences", nargs="+", default=DEFAULT_ORDER)
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--keep-going", action="store_true")
    ap.add_argument("--burst-len", type=int, default=8)
    ap.add_argument("--txn", type=int, default=64)
    ap.add_argument("--no-leveling", action="store_true")
    ap.add_argument("--level-cache", default=None,
                    help="granite's read-path level cache (JSON); none = a full sweep")
    ap.add_argument("--mem-mb", type=int, default=128,
                    help="device size for the memtest sequence")
    ap.add_argument("--regions", default=",".join(r for r, _ in DEFAULT_REGIONS),
                    help="basalt_ab regions, from " + ",".join(r for r, _ in DEFAULT_REGIONS))
    ap.add_argument("--depths", default=",".join(str(d) for d in DEFAULT_DEPTHS),
                    help="basalt_ab read depths (the engine's max outstanding)")
    ap.add_argument("--id-modes", default=",".join(DEFAULT_ID_MODES),
                    help="basalt_ab AXI ID modes: counter (each burst its own ID), fixed (one ID)")
    ap.add_argument("--mon-classes", default=DEFAULT_MON_CLASSES,
                    help="basalt observer perf classes open for basalt_ab: "
                         + ", ".join(MON_SELECTIONS) + " (reset = the reset masks), "
                         "or a comma list of " + ",".join(MON_CLASSES))
    ap.add_argument("--tag", default="")
    args = ap.parse_args(argv)

    runner = build_runner()
    if args.list:
        print(runner.catalog())
        return 0
    try:
        runner.resolve(args.sequences)
    except SequenceError as exc:
        print(f"error: {exc}", file=sys.stderr)
        print(runner.catalog(), file=sys.stderr)
        return 2
    known = dict(DEFAULT_REGIONS)
    want = [r for r in args.regions.split(",") if r]
    unknown = [r for r in want if r not in known]
    if unknown:
        print(f"error: unknown region(s) {unknown}; have {list(known)}", file=sys.stderr)
        return 2

    try:
        parse_classes(args.mon_classes)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    board = get_board(args.board)
    port = board.find_uart_port(probe=harness_probe(), want=args.port,
                                label="granite DDR2 char harness (basalt rig (b))")
    drv = DDR2CharDriver(port=port, baudrate=args.baud, controller="granite")

    rows: list = []
    runner.ctx.bus = drv
    runner.ctx.board = board
    runner.ctx.params = {
        "base_addr": 0, "burst_len": args.burst_len, "txn_count": args.txn,
        "leveling": not args.no_leveling, "level_cache": args.level_cache,
        "mem_bytes": args.mem_mb << 20,
        "regions": [(r, known[r]) for r in want],
        "depths": [int(d) for d in args.depths.split(",") if d],
        "id_modes": [m for m in args.id_modes.split(",") if m],
        "mon_classes": args.mon_classes,
        "seed": DEFAULT_SEED, "sink": rows,
    }
    started = _dt.datetime.now()
    try:
        report = runner.run(args.sequences, stop_on_fail=not args.keep_going)
    finally:
        drv.bridge.close()
    print(report.summary())
    if "basalt_ab" in args.sequences:
        os.makedirs(RESULTS_DIR, exist_ok=True)
        stamp = started.strftime("%Y%m%d_%H%M%S")
        path = os.path.join(RESULTS_DIR, f"basalt_ab{('_' + args.tag) if args.tag else ''}_{stamp}.json")
        with open(path, "w") as fh:
            json.dump({"board": args.board, "started": started.isoformat(timespec="seconds"),
                       "sequences": args.sequences, "ok": report.ok,
                       "mon_classes": args.mon_classes,
                       "init": runner.ctx.results.get("init") and str(runner.ctx.results.get("init")),
                       "rows": rows}, fh, indent=1, default=str)
        print(f"[result] {path}")
    return 0 if report.ok else 1


if __name__ == "__main__":
    sys.exit(main())

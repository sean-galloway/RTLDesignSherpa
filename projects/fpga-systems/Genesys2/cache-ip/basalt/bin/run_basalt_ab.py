#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Run basalt on the Genesys2: the client walk, gabbro's bring-up, the A/B rows.

The shape every `run_<test>.py` takes ([[sequences]]): pick the board, resolve
the port, open the transport, then hand the runner a list of sequence names.
The runner discovers rig (b)'s controller-neutral sequences (basalt_regs,
basalt_ab; NexysA7/cache-ip/basalt/bin, by reference) and this area's gabbro
sequences (init, write_read):

    ./run_basalt_ab.py                                   # basalt_regs init write_read basalt_ab
    ./run_basalt_ab.py --level-json <gabbro>/results/k7_leveling.json
    ./run_basalt_ab.py --sequences basalt_regs init write_read
    ./run_basalt_ab.py --regions 16k,64k --depths 1,16
    ./run_basalt_ab.py --mon-classes rd_hit,rd_miss,evict   # basalt observer classes
    ./run_basalt_ab.py --mc-cfgs base,hash        # each row per gabbro setting (gabbro_cfgs.py)
    ./run_basalt_ab.py --mc-cfg base              # init leaves gabbro's reset map (default: hash)
    ./run_basalt_ab.py --list

The k7ddrphy must be levelled after every programming: --level-json applies a
saved host_level.py result for this bitstream's clock; without it `init` runs
the leveling itself and saves build-gabbro/results/k7_leveling.json.

basalt_ab's rows are written to build-gabbro/results/basalt_ab_<tag>_<time>.json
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
from gabbro_char import GabbroCharDriver
from basalt_mon import CLASSES as MON_CLASSES, SELECTIONS as MON_SELECTIONS, parse_classes
import gabbro_cfgs

DEFAULT_ORDER = ["basalt_regs", "init", "write_read", "basalt_ab"]


def _rigb_seq(name: str):
    """One of rig (b)'s sequence modules, loaded from its file (rig (b)'s bin
    is never put on sys.path: its basalt_env.py would shadow this area's)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        f"rigb_{name}", os.path.join(basalt_env.rigb_bin(), f"{name}.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_AB = _rigb_seq("seq_basalt_ab")
DEFAULT_REGIONS, DEFAULT_DEPTHS = _AB.DEFAULT_REGIONS, _AB.DEFAULT_DEPTHS
DEFAULT_ID_MODES, DEFAULT_SEED = _AB.DEFAULT_ID_MODES, _AB.DEFAULT_SEED
DEFAULT_MON_CLASSES = _AB.DEFAULT_MON_CLASSES
# regions accepted by --regions but not run by default: the larger-cache
# builds' fit and over-capacity sizes (basalt TASK-002; 2m is 32768 lines,
# inside the chargen's 16-bit txn_count)
EXTRA_REGIONS = [("512k", 8192), ("2m", 32768)]


def build_runner() -> SequenceRunner:
    """rig (b)'s client sequences and this area's gabbro ones, no transport
    yet (so --list works without a board)."""
    return (SequenceRunner(SequenceContext())
            .discover(basalt_env.rigb_bin())
            .discover(basalt_env.area_bin()))


def gabbro_probe():
    """Is this link the gabbro DDR3 char harness? BUILD_ID by name, then the
    controller window's identity (gabbro_csr ID)."""
    def probe(link) -> bool:
        drv = GabbroCharDriver(bridge=link.bridge(), board=None)
        if drv.build_id() != drv.BUILD_ID_MAGIC:
            return False
        try:
            drv.ctrl.check_identity()
        except RuntimeError:
            return False
        return True
    return probe


def _read_geom(drv) -> dict:
    """basalt's build geometry from the client's GEOM (0x40) and GEOM2
    (0x44) registers. A bitstream from before GEOM existed reads 0 there:
    reported as None; one from before GEOM2 reports wr_slots 0 (it had 2)."""
    raw = drv.bridge.read(basalt_env.CLIENT_BASE + 0x040)
    if not raw:
        return None
    raw2 = drv.bridge.read(basalt_env.CLIENT_BASE + 0x044) or 0
    return {"cache_kb": (raw >> 20) & 0xFFF, "ways": (raw >> 12) & 0xFF,
            "mshr_count": (raw >> 6) & 0x3F, "victim_depth": raw & 0x3F,
            "wr_slots": raw2 & 0xF, "spec_en": (raw2 >> 4) & 1}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.strip().splitlines()[0])
    ap.add_argument("--board", default="genesys2")
    ap.add_argument("--port", default="auto")
    ap.add_argument("--baud", type=int, default=115200)
    ap.add_argument("--sequences", nargs="+", default=DEFAULT_ORDER)
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--keep-going", action="store_true")
    ap.add_argument("--burst-len", type=int, default=8)
    ap.add_argument("--txn", type=int, default=64)
    ap.add_argument("--level-json", default=None,
                    help="a host_level.py result to apply to the k7ddrphy (this clock)")
    ap.add_argument("--no-leveling", action="store_true",
                    help="neither apply nor run leveling (reads are then meaningless)")
    ap.add_argument("--regions", default=",".join(r for r, _ in DEFAULT_REGIONS),
                    help="basalt_ab regions, from "
                    + ",".join(r for r, _ in DEFAULT_REGIONS + EXTRA_REGIONS))
    ap.add_argument("--depths", default=",".join(str(d) for d in DEFAULT_DEPTHS),
                    help="basalt_ab read depths (the engine's max outstanding)")
    ap.add_argument("--id-modes", default=",".join(DEFAULT_ID_MODES),
                    help="basalt_ab AXI ID modes: counter (each burst its own ID), fixed (one ID)")
    ap.add_argument("--mon-classes", default=DEFAULT_MON_CLASSES,
                    help="basalt observer perf classes open for basalt_ab: "
                         + ", ".join(MON_SELECTIONS) + " (reset = the reset masks), "
                         "or a comma list of " + ",".join(MON_CLASSES))
    ap.add_argument("--spec-modes", default="",
                    help="basalt TASK-006: comma list of CTRL.spec_mode values (0 off, 1 "
                         "predicted, 2 always); each row runs once per mode, named _sp<mode>. "
                         "Needs a BASALT_SPEC_EN build. Empty (default): the mode is left alone")
    ap.add_argument("--mc-cfgs", default="",
                    help="comma list of gabbro settings (gabbro_cfgs.py: "
                         + ",".join(gabbro_cfgs.CFGS) + "); each row runs once per setting")
    ap.add_argument("--mc-cfg", default=gabbro_cfgs.RIG_DEFAULT,
                    help="the gabbro setting init writes and an --mc-cfgs sweep restores "
                         f"(default {gabbro_cfgs.RIG_DEFAULT}: the bank hash, basalt TASK-007)")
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
    known = dict(DEFAULT_REGIONS + EXTRA_REGIONS)
    want = [r for r in args.regions.split(",") if r]
    unknown = [r for r in want if r not in known]
    if unknown:
        print(f"error: unknown region(s) {unknown}; have {list(known)}", file=sys.stderr)
        return 2
    try:
        parse_classes(args.mon_classes)
        mc_cfgs = gabbro_cfgs.parse(args.mc_cfgs) or None
        mc_cfg_reset = gabbro_cfgs.one(args.mc_cfg)
    except ValueError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2

    board = get_board(args.board)
    port = board.find_uart_port(probe=gabbro_probe(), want=args.port,
                                label="gabbro DDR3 char harness (basalt Genesys2 rig)")
    drv = GabbroCharDriver(port=port, baudrate=args.baud, board=args.board)

    rows: list = []
    runner.ctx.bus = drv
    runner.ctx.board = board
    runner.ctx.params = {
        "base_addr": 0, "burst_len": args.burst_len, "txn_count": args.txn,
        "level_json": args.level_json, "leveling": not args.no_leveling,
        "regions": [(r, known[r]) for r in want],
        "depths": [int(d) for d in args.depths.split(",") if d],
        "id_modes": [m for m in args.id_modes.split(",") if m],
        "mon_classes": args.mon_classes,
        "seed": DEFAULT_SEED, "sink": rows,
        "spec_modes": [int(m) for m in args.spec_modes.split(",") if m] or None,
        "mc_cfg": args.mc_cfg, "mc_cfgs": mc_cfgs, "mc_cfg_reset": mc_cfg_reset,
    }
    started = _dt.datetime.now()
    geom = None
    try:
        report = runner.run(args.sequences, stop_on_fail=not args.keep_going)
        geom = _read_geom(drv)
    finally:
        drv.close()
    if geom:
        print(f"[geom] basalt built at {geom}")
    print(report.summary())
    if "basalt_ab" in args.sequences:
        res_dir = basalt_env.results_dir()
        os.makedirs(res_dir, exist_ok=True)
        stamp = started.strftime("%Y%m%d_%H%M%S")
        path = os.path.join(res_dir, f"basalt_ab{('_' + args.tag) if args.tag else ''}_{stamp}.json")
        with open(path, "w") as fh:
            json.dump({"board": args.board, "started": started.isoformat(timespec="seconds"),
                       "sequences": args.sequences, "ok": report.ok,
                       "mon_classes": args.mon_classes, "geom": geom,
                       "spec_modes": args.spec_modes, "mc_cfg": args.mc_cfg,
                       "mc_cfgs": args.mc_cfgs,
                       "init": runner.ctx.results.get("init") and str(runner.ctx.results.get("init")),
                       "rows": rows}, fh, indent=1, default=str)
        print(f"[result] {path}")
    return 0 if report.ok else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Prove a refactor of the overlay's controller models changes nothing (memory-controllers MC-053).

  model_equiv.py capture --vendor <built ramulator2 tree> --out ref.json   # before the change
  model_equiv.py capture --vendor <the changed, built tree> --out new.json
  model_equiv.py compare ref.json new.json                                 # exit 1 on any difference

A capture runs every GraniteSKU configuration on every scenario, the board configurations again at the
board's run length, and RANDOM_SETS random knob sets (fixed seed). Each cell keeps the CSV row, every
frontend and controller counter, and a hash of the controller's debug stream: each slot's state, requests,
picks, holds and fires. Method: vault/handbook/dv/dram-cycle-model.md. Run under `source env_python`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import random
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from typing import Dict, List, Tuple

HERE = os.path.dirname(os.path.abspath(__file__))
SEED, RANDOM_SETS, SHORT_TXN = 20261221, 1200, 96
B = ("true", "false")
KNOBS: Dict[str, Tuple] = {
    "bank_cap_mixed": (0, 2, 4, 6, 8), "cap_per_beat": B, "admit_lag": (0, 1, 2, 6), "behind_lag": (0, 1),
    "pool_gate_lag": (0, 1, 2, 3), "cap_gate_lag": (0, 1, 2), "req_bank_timing": B, "pick_la": (0, 1, 2, 3),
    "rank_ok_lag": (0, 1), "ap_act_la": B, "ap_stale": B, "hit_lag": (1, 2, 3), "wr_fill_lag": (0, 1, 2),
    "close_lag": (0, 1, 2), "ap_fire_stale": B, "ap_seq": B, "t_rp_ap_rd": (-1, 1, 2, 3),
    "t_rp_ap_wr": (-1, 1, 2, 3), "ap_close_lag": (0, 1, 2), "ap_row_lag": (0, 2), "ap_close_rec": B,
    "rfc_block": B, "ref_drain_pb": B, "dir_batch_max": (0, 8, 64, 255), "dir_hold_idle": (0, 8, 16),
    "dir_mode": (0, 1), "wr_starve": (0, 64, 512), "wr_burst": (16, 128), "dir_owns_rows": B,
    "lane": (0, 1, 2, 3), "lane_idle": (0, 1, 2), "lane_avoid_main": (0, 1, 2), "close_on_drain": B,
    "alternate": B, "page_close": B, "ap_sibling_hold": B, "page_mode": (0, 1, 2, 3, 4), "tr_init": (0, 2, 20),
    "drain_arm_max_cols": (2, 8), "pred_cmd_reg": B, "peek_depth": (1, 2, 4), "read_buffer_size": (4, 16, 32),
    "write_buffer_size": (4, 16, 32), "slot_ticks": (1, 2),
}


def load_model(vendor: str):
    """char_model on `vendor`'s build: import its ramulator first, or char_model takes the installed one."""
    sys.path.insert(0, os.path.join(vendor, "python"))
    import ramulator
    if not os.path.realpath(ramulator.__file__).startswith(os.path.realpath(vendor) + os.sep):
        raise SystemExit(f"loaded {ramulator.__file__}, not {vendor}")
    sys.path.insert(0, HERE)
    import char_model
    return char_model


def cells(m) -> List[tuple]:
    """(config, scenario, knob overrides, transaction cap or 0, hash the debug stream)"""
    rnd = random.Random(SEED)
    # the granite configs a refactor must not change; the _pool128 twins (MC-053 step 2) and the _p<N> twins
    # (step 3) are rhyolite's and aplite's A/B partners, a different pool, and the random knob sets already vary
    # read_buffer_size / write_buffer_size
    sku = [n for n, c in m.CONFIGS.items()
           if c.controller == "GraniteSKU" and c.dram == "DDR2" and not n.endswith("_pool128") and not re.search(r"_p\d+$", n)]
    scen = [s.name for s in m.SUITES["everything"]]
    out = [(c, s, "", SHORT_TXN, 1) for c in sku for s in scen]
    out += [(c, s, "", 0, 0) for c in sku if c.startswith("granite_") for s in scen]
    for _ in range(RANDOM_SETS):
        ks = rnd.sample(sorted(KNOBS), rnd.randint(3, 14))
        out.append((rnd.choice(sku), rnd.choice(scen), ",".join(f"{k}={rnd.choice(KNOBS[k])}" for k in ks),
                    SHORT_TXN, 1))
    return out


def run_cell(vendor: str, cell: str) -> int:
    """Worker: the debug stream on stdout, the row and every counter as one JSON line on stderr."""
    cfg, scen, params, txn, dbg = json.loads(cell)
    if params:
        os.environ["GRANITE_SKU_PARAMS"] = params
    if dbg:
        os.environ["GRANITE_SKU_DEBUG"] = "0:100000000"
    m = load_model(vendor)
    passes = []
    orig = m.run_pass

    def keep(*a, **k):
        passes.append(orig(*a, **k))
        return passes[-1]

    m.run_pass = keep
    sc = next(s for s in m.SUITES["everything"] if s.name == scen)
    sc = replace(sc, txn_count=min(txn, sc.txn_count)) if txn else sc
    with tempfile.TemporaryDirectory() as tmp:
        row = m.run_scenario(m.CONFIGS[cfg], sc, tmp)
    row.pop("elapsed_s")
    sys.stdout.flush()
    print(json.dumps([row, passes], sort_keys=True, default=str), file=sys.stderr)
    return 0


def capture(vendor: str, out: str, jobs: int, every: int = 1) -> int:
    vendor = os.path.abspath(vendor)
    env = dict(os.environ, LD_LIBRARY_PATH=vendor)      # a copied tree's RUNPATH still names the original
    todo = cells(load_model(vendor))[::every]   # every Nth cell: a deterministic subsample, the same on both sides of a compare

    def one(cell):
        key = json.dumps(cell)
        p = subprocess.run([sys.executable, os.path.abspath(__file__), "cell", vendor, key], env=env,
                           capture_output=True)
        err = p.stderr.decode().strip().splitlines()
        return key, [p.returncode, err[-1] if err else "", hashlib.sha256(p.stdout).hexdigest(), len(p.stdout)]

    with ThreadPoolExecutor(jobs) as ex:
        res = dict(ex.map(one, todo))
    with open(out, "w") as f:
        json.dump(res, f)
    bad = [k for k, v in res.items() if v[0]]
    print(f"{len(res)} cells, {len(bad)} failed, {sum(v[3] for v in res.values())} debug bytes -> {out}")
    for k in bad[:5]:
        print("  FAILED", k, res[k][1][:200])
    return 1 if bad else 0


def compare(ref: str, new: str) -> int:
    a, b = (json.load(open(p)) for p in (ref, new))
    if a.keys() != b.keys():
        print(f"different cell sets: {len(a)} and {len(b)}")
        return 1
    diff = [k for k in a if a[k] != b[k]]
    print(f"{len(a)} cells, {len(diff)} differ")
    for k in diff[:10]:
        print("  ", k)
    return 1 if diff else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("capture")
    c.add_argument("--vendor", required=True)
    c.add_argument("--out", required=True)
    c.add_argument("--every", type=int, default=1, help="capture every Nth cell (default all)")
    c.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) * 5 // 8))
    d = sub.add_parser("compare")
    d.add_argument("ref")
    d.add_argument("new")
    w = sub.add_parser("cell")
    w.add_argument("vendor")
    w.add_argument("cell")
    a = ap.parse_args()
    if a.cmd == "capture":
        return capture(a.vendor, a.out, a.jobs, a.every)
    return compare(a.ref, a.new) if a.cmd == "compare" else run_cell(a.vendor, a.cell)


if __name__ == "__main__":
    sys.exit(main())

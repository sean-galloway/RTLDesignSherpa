#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway
"""First-silicon sequential bandwidth for gabbro on the Genesys 2.

    python3 gabbro_bw.py --port /dev/ttyUSBn [--level-json ...] [--burst-len 64 16]

All generators (GEN_CONFIG, 4 on this build) start on ONE GO, each streaming a
contiguous region of its own quarter of the device: a sequential write pass,
then a sequential read pass of the same pattern (every beat checked, so this
is also a 256 MiB data test at burst 64).

HOW THE NUMBER IS MADE, AND ITS BIAS. This harness wires no characterization
timer (gabbro_char_harness ties i_timer_* to 0), so the window is the shared
axi_bus_meter's whole open window on the merged W / R channel: clear +
unfreeze, GO, poll DONE, freeze. That window includes the UART GO write and
the last poll (~1-2 ms each with the FT232R in low-latency mode), so
MB/s = productive beats x beat bytes / window is a LOWER bound; runs are sized
to ~0.25 s+ so the overhead stays near 1%. `util` is productive / window.

Port ceiling: a 128-bit AXI port at 80 MHz is 1280 MB/s; the DRAM (32-bit at
640 MT/s) is 2560 MB/s, so the port, not the DRAM, bounds a single direction.
"""
from __future__ import annotations

import argparse
import csv
import json
import os
import sys
import time
from typing import Dict, List

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gabbro_char import GabbroCharDriver  # noqa: E402
from gabbro_device import k7ddrphy_alignment  # noqa: E402
from gabbro_leveling import apply_result, load_result  # noqa: E402
from host_level import RESULTS, low_latency  # noqa: E402
from ddr3_char import AXI_BURST_INCR  # noqa: E402

DEVICE_BYTES = 1 << 30
TXN_MAX = 0xFFFF            # BLEN_TXN.txn_count is 16 bits


def meters(drv: GabbroCharDriver, which: str) -> Dict[str, int]:
    p = "OBS_RD_" if which == "rd" else "OBS_WR_"
    return {k: drv.regs.read(p + k.upper())
            for k in ("prod", "bp", "starv", "idle")}


def run_phase(drv: GabbroCharDriver, which: str, mask: int,
              polls: int = 200000) -> Dict[str, object]:
    drv.regs.write("CTRL", freeze_trace=1)
    drv.clear_stats()
    drv.regs.write("CTRL", freeze_trace=0)
    t0 = time.time()
    if which == "wr":
        drv.go(wr_mask=mask)
    else:
        drv.go(rd_mask=mask)
    idx = 0 if which == "wr" else 1
    done = False
    for _ in range(polls):
        if (drv.gen_done()[idx] & mask) == mask:
            done = True
            break
    drv.regs.write("CTRL", freeze_trace=1)
    wall = time.time() - t0
    m = meters(drv, which)
    return {"done": done, "wall_s": round(wall, 4), **m}


def measure(drv: GabbroCharDriver, burst_len: int, txns: int, seed: int
            ) -> List[Dict[str, object]]:
    n = drv.num_gen
    bb = drv.axi_beat_bytes()
    region = DEVICE_BYTES // n
    for g in range(n):
        cfg = dict(start_addr=g * region, burst_len=burst_len, txn_count=txns,
                   stride_0=burst_len * bb, lfsr_seed=seed + g,
                   axi_size=bb.bit_length() - 1, axi_burst=AXI_BURST_INCR,
                   gen=g)
        drv.program_wr_engine(**cfg)
        drv.program_rd_engine(**cfg)
    mask = (1 << n) - 1
    rows = []
    hz = drv.clk_hz()
    for which in ("wr", "rd"):
        r = run_phase(drv, which, mask)
        window = r["prod"] + r["bp"] + r["starv"] + r["idle"]
        nbytes = r["prod"] * bb
        r.update(direction=which, burst_len=burst_len, txns_per_gen=txns,
                 generators=n, bytes=nbytes, expected_bytes=n * txns * burst_len * bb,
                 window_cycles=window,
                 mb_s=round(nbytes / (window / hz) / 1e6, 1) if window else 0.0,
                 util=round(r["prod"] / window, 4) if window else 0.0)
        if which == "rd":
            r["beats_mismatched"] = sum(
                drv.chargen.read(f"RD_GEN{g}_BEATS_MISM") for g in range(n))
            r["errors"] = drv.gen_errors()
        else:
            r["beats_mismatched"] = 0          # writes are checked by the read pass
            r["errors"] = drv.gen_errors()
        rows.append(r)
        print(f"[bw] {which} burst {burst_len} x {txns} txns x {n} gens: "
              f"{r['mb_s']} MB/s (util {r['util']:.3f}, {r['bytes']} B in "
              f"{window} cycles, wall {r['wall_s']} s)"
              + (f", beats mismatched {r['beats_mismatched']}, errors {r['errors']}"
                 if which == "rd" else f", errors {r['errors']}"), flush=True)
    return rows


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--port", required=True)
    ap.add_argument("--baud", type=int, default=115200)
    ap.add_argument("--level-json", default=os.path.join(RESULTS, "k7_leveling.json"))
    ap.add_argument("--burst-len", type=int, nargs="+", default=[64, 16])
    ap.add_argument("--txns", type=int, default=TXN_MAX)
    ap.add_argument("--out", default=os.path.join(RESULTS, "csv", "gabbro_bw_first_silicon.csv"))
    args = ap.parse_args()
    rows: List[Dict[str, object]] = []
    with GabbroCharDriver(port=args.port, baudrate=args.baud) as drv:
        low_latency(drv)
        if args.level_json:
            print(f"[level] applied {apply_result(drv, load_result(args.level_json))}")
        drv.check_build_id()
        drv.soft_reset()
        drv.ctrl.check_identity()
        drv.wait_init()
        drv.program_alignment(k7ddrphy_alignment(drv.clk_hz()))
        drv.sync_gen_config()
        for bl in args.burst_len:
            rows += measure(drv, bl, args.txns, seed=0x0BADC0DE)
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    with open(args.out, "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
        w.writeheader()
        for r in rows:
            w.writerow({k: (json.dumps(v) if isinstance(v, (tuple, list)) else v)
                        for k, v in r.items()})
    print(f"-> {args.out}")
    ok = all(r["done"] and r["bytes"] == r["expected_bytes"] for r in rows) and all(
        r.get("beats_mismatched", 0) == 0 and r["errors"] == (0, 0) for r in rows)
    print("DATA CLEAN" if ok else "DATA/COMPLETION FAILURE")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

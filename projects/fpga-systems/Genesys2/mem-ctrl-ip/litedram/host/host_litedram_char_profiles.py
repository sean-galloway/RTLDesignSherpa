#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""gabbro's char profiles on the LiteDRAM DDR3 yardstick (Genesys 2).

    python3 host_litedram_char_profiles.py --port /dev/ttyUSBn --profile granite \\
        --txn-scale 4000 [--tag sku100] [--csv PATH]
    python3 host_litedram_char_profiles.py --port /dev/ttyUSBn --smoke [--rows 8]

THE SAME PROGRAM AS GABBRO'S: gabbro_char_profiles.run_profiles (imported
unmodified, which runs pumice_char.run_profile / run_matrix unmodified)
against LiteDramCharDriver (litedram_char.py). Only bring-up differs: no PHY
leveling, init timings or alignment -- LiteDRAM's BIOS owns them.

Output: one CSV per profile with granite's / gabbro's columns, default
results/csv/char_litedram_<tag>_<profile>_<date>.csv, the naming
results/compare_gabbro_litedram.py reads.

--smoke runs litedram_char.smoke() (write, read back, compare) at address 0
and, with --rows N, at N start addresses spread over the whole 1 GiB.
"""
from __future__ import annotations

import argparse
import datetime
import json
import os
import sys
from typing import List, Optional, Sequence

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from litedram_char import (  # noqa: E402  (sets gabbro's host path)
    LiteDramCharDriver, bring_up, result_dict, smoke)
from gabbro_char_profiles import (  # noqa: E402  (gabbro's, unmodified)
    GRANITE_PROFILES, _all_clean, pc, run_profiles)
from host_level import low_latency  # noqa: E402  (gabbro's UART latency knob)

AREA = os.path.dirname(_HERE)
RESULTS = os.path.join(AREA, "results")
DEVICE_BYTES = 1 << 30       # 2 x MT41J256M16 on a 32-bit bus


def _smoke(drv: LiteDramCharDriver, rows: int, rows_txns: int, burst_len: int) -> bool:
    results = [("smoke", smoke(drv, txns=16, burst_len=burst_len))]
    beat = drv.axi_beat_bytes()
    for i in range(rows):
        span = rows_txns * burst_len * beat
        base = ((2 * i + 1) * DEVICE_BYTES // (2 * rows)) & ~0xFFF
        base = min(base, DEVICE_BYTES - span)
        results.append(("rows", smoke(drv, txns=rows_txns, burst_len=burst_len,
                                      start_addr=base, seed=0x5EED0000 + i)))
    print(json.dumps([{"run": k, **result_dict(r)} for k, r in results],
                     default=str, indent=2))
    ok = all(r.passed for _, r in results)
    print(f"{'PASS' if ok else 'FAIL'}: " + ", ".join(
        f"{k}@{r.start_addr:#x} {r.beats - r.beats_mismatched}/{r.beats} beats ok "
        f"errors {r.errors}" for k, r in results))
    return ok


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--port", required=True)
    ap.add_argument("--baud", type=int, default=115200)
    ap.add_argument("--smoke", action="store_true", help="the data smoke only")
    ap.add_argument("--rows", type=int, default=0)
    ap.add_argument("--rows-txns", type=int, default=512)
    ap.add_argument("--burst-len", type=int, default=4)
    ap.add_argument("--profile", action="append", default=None,
                    help=f"pumice_char RUN_PROFILES name(s); 'granite' = "
                         f"{','.join(GRANITE_PROFILES)}. Default every")
    ap.add_argument("--txn-scale", type=int, default=4000,
                    help="workload multiplier (gabbro's 2026-12-04 board run: 4000)")
    ap.add_argument("--csv", default=None,
                    help="CSV path with {profile}; default "
                         "results/csv/char_litedram_<tag>_{profile}_<date>.csv")
    ap.add_argument("--tag", default=None, help="CSV tag (default sku<MHz>)")
    ap.add_argument("--base", type=lambda x: int(x, 0), default=0)
    args = ap.parse_args(argv)

    profiles: List[str] = []
    for p in args.profile or ["every"]:
        for name in filter(None, (x.strip() for x in p.split(","))):
            profiles.extend(GRANITE_PROFILES if name == "granite" else [name])
    unknown = [p for p in profiles if p not in pc.RUN_PROFILES]
    if unknown:
        ap.error(f"unknown profile(s) {unknown}")

    def _progress(name: str, i: int, n: int) -> None:
        print(f"[char {i}/{n}] {name}", file=sys.stderr, flush=True)

    with LiteDramCharDriver(port=args.port, baudrate=args.baud) as drv:
        low_latency(drv)
        bring_up(drv)
        if args.smoke:
            return 0 if _smoke(drv, args.rows, args.rows_txns, args.burst_len) else 1
        tag = args.tag or f"sku{round(drv.clk_hz() / 1e6)}"
        template = args.csv or os.path.join(
            RESULTS, "csv",
            f"char_litedram_{tag}_{{profile}}_{datetime.date.today().isoformat()}.csv")
        results = run_profiles(drv, profiles, txn_scale=args.txn_scale,
                               csv_template=template, base_addr=args.base,
                               progress=_progress)
    ok = _all_clean(results)
    print("ALL CELLS CLEAN" if ok else "INTEGRITY / COMPLETION FAILURE")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

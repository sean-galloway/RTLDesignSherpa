#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway
"""Level the gabbro bitstream's k7ddrphy on the Genesys 2 and persist the result.

    python3 host_level.py --port /dev/ttyUSBn [--cdly 25 [16 ...]]

Each --cdly (CK/command ODELAY, taps) is tried in order until one levels clean.
The default 25 is LiteDRAM's BIOS result carried to 80 MHz: at 100 MHz it set
cdly 15 and found DQS ~5 taps after CK with no extra DQS delay, which puts the
board's DQS-vs-CK skew at about -0.32 ns; with the PHY's DQS launched a
quarter tCK before CK, 80 MHz aligns them at cdly ~25 (one tCK early, which
the write bitslip absorbs as LiteDRAM's b06 did).

Writes results/k7_leveling.json (host_smoke.py --level-json applies it) and the
probe-by-probe scan to results/csv/. Takes the shared board lock (through the
driver) before opening the port. Method: gabbro_leveling.py's module doc.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
from dataclasses import asdict

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gabbro_char import GabbroCharDriver  # noqa: E402
from gabbro_leveling import K7Leveling  # noqa: E402

AREA = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RESULTS = os.path.join(AREA, "results")
DEFAULT_JSON = os.path.join(RESULTS, "k7_leveling.json")


def low_latency(drv: GabbroCharDriver) -> None:
    """FT232R latency timer 16 ms -> ~1 ms; a probe is ~6 transactions."""
    ser = getattr(drv.bridge, "ser", None)
    try:
        ser.set_low_latency_mode(True)
        print("[uart] low-latency mode on")
    except Exception as e:                       # not fatal, only slower
        print(f"[uart] low-latency mode unavailable ({e}); 16 ms per transaction")


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--port", required=True)
    ap.add_argument("--baud", type=int, default=115200)
    ap.add_argument("--cdly", type=int, nargs="+", default=[25])
    ap.add_argument("--wr-bitslips", type=int, nargs="+", default=[0, 2, 4, 6])
    ap.add_argument("--coarse-step", type=int, default=2)
    ap.add_argument("--no-write-refine", action="store_true")
    ap.add_argument("--out", default=DEFAULT_JSON)
    args = ap.parse_args()

    res = None
    with GabbroCharDriver(port=args.port, baudrate=args.baud) as drv:
        low_latency(drv)
        for cdly in args.cdly:
            print(f"===== cdly {cdly} =====", flush=True)
            lv = K7Leveling(drv, cdly=cdly, wr_bitslips=args.wr_bitslips,
                            coarse_step=args.coarse_step,
                            csv_dir=os.path.join(RESULTS, "csv"),
                            log=lambda m: print(m, flush=True))
            try:
                res = lv.run(refine_write=not args.no_write_refine)
            except RuntimeError as e:
                print(f"[level] cdly {cdly}: {e}")
                continue
            if res.ok:
                break
    if res is None:
        print("no leveling attempt completed")
        return 1
    res.save(args.out)
    print(json.dumps(asdict(res), indent=2, default=str))
    print(f"{'PASS' if res.ok else 'FAIL'} -> {args.out}")
    return 0 if res.ok else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway
"""Level the gabbro bitstream's k7ddrphy on the Genesys 2 and persist the result.

    python3 host_level.py --port /dev/ttyUSBn [--cdly 25 [16 ...]]

Each --cdly (CK/command ODELAY, taps) is tried in order until one levels clean.
Without --cdly the list follows the bitstream's BUILD_CLK_HZ: the known point
for that clock first (KNOWN_CDLY), then a coarse sweep of the rest. 100 MHz:
15, LiteDRAM's BIOS result on this board (DQS ~5 taps after CK with no extra
DQS delay, a DQS-vs-CK skew of about -0.32 ns). 80 MHz: 25, the same skew
carried to 80 MHz with the PHY's DQS launched a quarter tCK before CK (one tCK
early, which the write bitslip absorbs as LiteDRAM's b06 did); measured clean
on 2026-12-03.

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


#: sys clock (Hz) -> the cdly known to level there (see the module doc).
KNOWN_CDLY = {80_000_000: 25, 100_000_000: 15}
SWEEP_CDLY = tuple(range(0, 32, 4))


def default_cdlys(clk_hz: int) -> list:
    """The known point for this clock (if any), then the coarse sweep."""
    first = [KNOWN_CDLY[clk_hz]] if clk_hz in KNOWN_CDLY else []
    return first + [c for c in SWEEP_CDLY if c not in first]


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--port", required=True)
    ap.add_argument("--baud", type=int, default=115200)
    ap.add_argument("--cdly", type=int, nargs="+", default=None,
                    help="cdly taps to try in order (default: by BUILD_CLK_HZ)")
    ap.add_argument("--wr-bitslips", type=int, nargs="+", default=[0, 2, 4, 6])
    ap.add_argument("--coarse-step", type=int, default=2)
    ap.add_argument("--no-write-refine", action="store_true")
    ap.add_argument("--out", default=DEFAULT_JSON)
    ap.add_argument("--errbits-accumulate", action="store_true",
                    help="bitstream predates the memory-controllers ISSUE-011 "
                         "fix (RD_GEN0_ERR_BITS not cleared by a start): "
                         "score each read by the delta across it")
    args = ap.parse_args()

    res = None
    with GabbroCharDriver(port=args.port, baudrate=args.baud) as drv:
        low_latency(drv)
        cdlys = args.cdly or default_cdlys(drv.clk_hz())
        print(f"[level] {drv.clk_hz() / 1e6:.2f} MHz build, cdly order {cdlys}")
        for cdly in cdlys:
            print(f"===== cdly {cdly} =====", flush=True)
            lv = K7Leveling(drv, cdly=cdly, wr_bitslips=args.wr_bitslips,
                            coarse_step=args.coarse_step,
                            csv_dir=os.path.join(RESULTS, "csv"),
                            log=lambda m: print(m, flush=True),
                            errbits_accumulate=args.errbits_accumulate)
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

#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway
"""gabbro Genesys 2 bring-up smoke, on the board, over the UART.

The same gabbro_char.smoke() the cocotb board gate runs
(dv/tests/test_gabbro_char_uart.py); only the transport differs. Takes the
shared board lock (scoria/host/board_lock.py) before opening the port.

    python3 host_smoke.py --port /dev/ttyUSBn [--txns 16] [--burst-len 4]
                          [--level-json results/k7_leveling.json] [--rows 8]

Reads are meaningless until the k7ddrphy is levelled (IDELAY taps, read
bitslip, write bitslip / DQ delay). host_level.py does that and saves the
result; --level-json programs a saved result into the PHY first (the PHY's
knobs survive the harness soft reset smoke() issues, but not a reprogram).
--rows N then repeats the smoke at N start addresses spread over the whole
1 GiB, each run long enough to cross DRAM rows and banks.
"""
from __future__ import annotations

import argparse
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gabbro_char import GabbroCharDriver, result_dict, smoke  # noqa: E402
from gabbro_leveling import apply_result, load_result  # noqa: E402

#: 2 x MT41J256M16 on a 32-bit bus.
DEVICE_BYTES = 1 << 30


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--port", required=True)
    ap.add_argument("--baud", type=int, default=115200)
    ap.add_argument("--txns", type=int, default=16)
    ap.add_argument("--burst-len", type=int, default=4)
    ap.add_argument("--level-json", default=None,
                    help="apply a host_level.py result to the PHY first")
    ap.add_argument("--rows", type=int, default=0,
                    help="also run at N start addresses across the device")
    ap.add_argument("--rows-txns", type=int, default=512)
    args = ap.parse_args()
    results = []
    with GabbroCharDriver(port=args.port, baudrate=args.baud) as drv:
        if args.level_json:
            st = apply_result(drv, load_result(args.level_json))
            print(f"[level] applied {args.level_json}: {st}")
        r = smoke(drv, txns=args.txns, burst_len=args.burst_len)
        results.append(("smoke", 0, r))
        for i in range(args.rows):
            # odd multiples of DEVICE/2N: spread out, never row-aligned twins
            base = ((2 * i + 1) * DEVICE_BYTES // (2 * args.rows)) & ~0xFFF
            span = args.rows_txns * args.burst_len * 16
            base = min(base, DEVICE_BYTES - span)
            rr = smoke(drv, txns=args.rows_txns, burst_len=args.burst_len,
                       start_addr=base, seed=0x5EED0000 + i)
            results.append(("rows", base, rr))
    out = [{"run": k, "start_addr": hex(b), **result_dict(r)}
           for k, b, r in results]
    print(json.dumps(out, default=str, indent=2))
    ok = all(r.passed for _, _, r in results)
    print(f"{'PASS' if ok else 'FAIL'}: " + ", ".join(
        f"{k}@{b:#x} {r.beats - r.beats_mismatched}/{r.beats} beats ok "
        f"errors {r.errors}" for k, b, r in results))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

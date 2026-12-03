#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway
"""gabbro Genesys 2 bring-up smoke, on the board, over the UART.

The same gabbro_char.smoke() the cocotb board gate runs
(dv/tests/test_gabbro_char_uart.py); only the transport differs. Takes the
shared board lock (scoria/host/board_lock.py) before opening the port.

    python3 host_smoke.py --port /dev/ttyUSBn [--txns 16] [--burst-len 4]

Reads are meaningless until the k7ddrphy is levelled (IDELAY taps, read
bitslip, write leveling), which the sim cannot gate -- see gabbro_device.py.
"""
from __future__ import annotations

import argparse
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gabbro_char import GabbroCharDriver, result_dict, smoke  # noqa: E402


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--port", required=True)
    ap.add_argument("--baud", type=int, default=115200)
    ap.add_argument("--txns", type=int, default=16)
    ap.add_argument("--burst-len", type=int, default=4)
    args = ap.parse_args()
    with GabbroCharDriver(port=args.port, baudrate=args.baud) as drv:
        r = smoke(drv, txns=args.txns, burst_len=args.burst_len)
    print(json.dumps(result_dict(r), default=str, indent=2))
    return 0 if r.passed else 1


if __name__ == "__main__":
    sys.exit(main())

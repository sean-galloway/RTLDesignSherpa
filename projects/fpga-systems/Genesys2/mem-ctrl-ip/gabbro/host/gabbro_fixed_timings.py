#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""The FIXED_TIMINGS constant set of a gabbro board build, as one literal.

The DDR3 counterpart of granite_fixed_timings.py (memory-controllers MC-051):
what gabbro_char.jedec_timings_for() programs at the build's clock, packed for
gabbro_char_macro's FIXED_T. The host reads the registers back and refuses a
bitstream that disagrees with it. tREFI stays a register.

  gabbro_fixed_timings.py --clk-hz 100000000
"""
import argparse
from typing import Dict

from ddr3_timings import ddr3_timings_mc_cycles, k7ddrphy_alignment, k7ddrphy_rtw_floor

# Most significant byte first: granite_fixed_timings.FIELDS' order.
FIELDS = ("tRCD", "tRP", "tRP_AP_RD", "tRP_AP_WR", "tRAS", "tRC", "tWR",
          "tRTP", "tFAW", "tRRD", "tWTR", "tRTW", "tCCD", "tRFC")
BOARD_MR0_WR_CK = 6      # gabbro_csr MR0's reset, A11:A9 (the host reads it live)
BOARD_ROW_PHASE = 0


def pack(timings: Dict[str, int]) -> str:
    """The SystemVerilog literal for a derived timing dict."""
    for f in FIELDS:
        if not 0 < int(timings[f]) < 256:
            raise ValueError(f"{f} = {timings[f]} does not fit its 8-bit FIXED_T slot")
    return f"{8 * len(FIELDS)}'h" + "".join(f"{int(timings[f]):02x}" for f in FIELDS)


def board_timings(clk_hz: float) -> Dict[str, int]:
    """What the board host derives at ``clk_hz`` (DFI 1:4, BL8)."""
    a = k7ddrphy_alignment(clk_hz)
    return ddr3_timings_mc_cycles(
        clk_hz, cl=a.cl, cwl=a.cwl, rd_phase=a.rd_phase, wr_phase=a.wr_phase,
        row_phase=BOARD_ROW_PHASE, wr_ap_ck=BOARD_MR0_WR_CK,
        rtw_floor=k7ddrphy_rtw_floor(a), phase_exact=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--clk-hz", type=float, required=True)
    print(pack(board_timings(ap.parse_args().clk_hz)))

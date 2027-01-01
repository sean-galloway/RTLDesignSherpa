#!/usr/bin/env python3
"""The FIXED_TIMINGS constant set of a granite board build, as one literal.

A FIXED_TIMINGS build (memory-controllers MC-051) compares against constants,
so they must be what the host would have programmed. This prints exactly that:
ddr2_timings.ddr2_timings_mc_cycles() for the build's clock, on the DFI
phases and read-path alignment ControllerConfig programs. create_project.tcl
calls it, so the build and the host share one derivation; the host then reads
the registers back and refuses a bitstream that disagrees with it.

tREFI is not in the set: it stays a register in every build.

  granite_fixed_timings.py --clk-hz 75000000   -> 112'h0202...
"""
import argparse
from typing import Dict, Optional

from ddr2_timings import ddr2_timings_mc_cycles, read_path_offset

# Most significant byte first. granite_char_macro unpacks FIXED_T in this order.
FIELDS = ("tRCD", "tRP", "tRP_AP_RD", "tRP_AP_WR", "tRAS", "tRC", "tWR",
          "tRTP", "tFAW", "tRRD", "tWTR", "tRTW", "tCCD", "tRFC")
BOARD_T_RDDATA_EN = 1     # ControllerConfig's defaults
BOARD_T_PHY_WRLAT = 1
BOARD_CMD_DELAY = 1


def pack(timings: Dict[str, int]) -> str:
    """The SystemVerilog literal for a derived timing dict."""
    for f in FIELDS:
        if not 0 < int(timings[f]) < 256:
            raise ValueError(f"{f} = {timings[f]} does not fit its 8-bit FIXED_T slot")
    return f"{8 * len(FIELDS)}'h" + "".join(f"{int(timings[f]):02x}" for f in FIELDS)


def board_timings(clk_hz: float, rddata_delay: Optional[int] = None) -> Dict[str, int]:
    """What the board host derives at ``clk_hz`` (DFI 1:2, BL4, CL3).

    Row commands are on DFI phase 1 with or without the row lane built: the DFI
    plane puts every one on DFI_PHASE.row_phase, which the host programs to 1.
    ``rddata_delay``: None = the board's for this clock."""
    return ddr2_timings_mc_cycles(
        clk_hz, t_rddata_en=BOARD_T_RDDATA_EN,
        rddata_delay=(BOARD_T_RDDATA_EN + read_path_offset(clk_hz / 1e6)
                      if rddata_delay is None else rddata_delay),
        t_phy_wrlat=BOARD_T_PHY_WRLAT, cmd_delay=BOARD_CMD_DELAY,
        rd_phase=0, wr_phase=0, row_phase=1, phase_exact=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--clk-hz", type=float, required=True)
    print(pack(board_timings(ap.parse_args().clk_hz)))

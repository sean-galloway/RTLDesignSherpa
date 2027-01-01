# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""The DDR3 board alignment and timing derivation: standard library only.

Both the host (gabbro_device) and the FPGA build (gabbro_fixed_timings.py, run
by create_project.tcl under whatever python3 Vivado finds) take the numbers
from here, so a FIXED_TIMINGS bitstream and the host that checks it cannot use
two derivations.
"""
from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Dict, Optional

# litedram.common.get_default_cl_cwl, DDR3 rows: (data rate MT/s, CL, CWL).
_LITEDRAM_DDR3_CL_CWL = ((800e6, 6, 5), (1066e6, 7, 6), (1333e6, 10, 7),
                         (1600e6, 11, 8), (1866e6, 13, 9))


@dataclass(frozen=True)
class PhyAlignment:
    """The DFI alignment one PHY build wants, and where each value lands."""
    cl: int
    cwl: int
    rd_phase: int        # gabbro DFI_PHASE.rd_phase
    wr_phase: int        # gabbro DFI_PHASE.wr_phase
    t_rddata_en: int     # gabbro PHY_TIMING.t_rddata_en
    t_phy_wrlat: int     # gabbro PHY_TIMING.t_phy_wrlat
    cmd_delay: int       # harness DFI_TUNING.cmd_delay
    rddata_delay: int    # harness DFI_TUNING.rddata_delay
    phy_read_latency: int    # PHY rddata_en -> rddata_valid (fixed in the PHY)
    phy_write_latency: int   # PHY wrdata_en -> wrdata (LiteDRAM write_latency)
    # gabbro_csr PHY_TIMING.t_phy_wrdata (DFI 3.1 tphy_wrdata) = the PHY's
    # write_latency, and PHY_TIMING.odt_static. Written only on a map that has
    # the fields: the 2026-12-03 first-silicon build has neither and carries
    # the one-cycle data lag and the static ODT in its harness instead.
    t_phy_wrdata: int = 1
    odt_static: int = 1


def k7ddrphy_alignment(sys_clk_hz: float, nphases: int = 4,
                       cmd_delay: int = 0) -> PhyAlignment:
    """Derive the k7ddrphy DDR3 alignment for a sys clock (see module doc)."""
    tck = 1.0 / (nphases * sys_clk_hz)
    for f, cl, cwl in _LITEDRAM_DDR3_CL_CWL:
        if tck >= 2.0 / f:
            break
    else:
        raise ValueError(f"tCK {tck*1e9:.3f} ns is faster than LiteDRAM's DDR3 table")
    cl_sys = math.ceil(cl / nphases)
    cwl_sys = math.ceil(cwl / nphases)
    return PhyAlignment(
        cl=cl, cwl=cwl,
        rd_phase=cl_sys * nphases - cl,
        wr_phase=cwl_sys * nphases - cwl,
        t_rddata_en=0,          # rddata_en rides dfi_cmd_delay WITH the command
        t_phy_wrlat=cmd_delay,                    # the write path does not
        cmd_delay=cmd_delay,
        rddata_delay=0,
        phy_read_latency=cl_sys + 6,
        phy_write_latency=cwl_sys - 1,
        t_phy_wrdata=cwl_sys - 1,
        odt_static=1,
    )


# =============================================================================
# DDR3 JEDEC timings in controller (MC) cycles, derived from the bitstream clock
# =============================================================================
# 2 x MT41J256M16 (4 Gb x16, 2 KB page) on the Genesys 2, -125 speed grade
# (DDR3-1600K, 11-11-11): ns unless noted. These are the values gabbro's RDL
# resets, gabbro_core's T_* defaults and the sim gate's DFI model already use:
# the -125 part's own minima, which hold at any slower clock (its DDR3-800 CL6
# row included). LiteDRAM's DDR3-800 bin (tRCD / tRP 15, tRAS 37.5, tRC 52.5)
# is the slower part's; at 100 MHz it costs tRC one MC cycle (6 vs 5,
# phase-exact) and changes nothing else -- swap the table to A/B it.
#   tRFC: 4 Gb -> 260 ns.  tREFI: 7.8 us (0..85 C).
#   tRRD / tFAW: the 2 KB-page DDR3-800 rows, max(4 nCK, 10 ns) / 50 ns: the
#     slower of the speed bins the part is run in and built for (the -125 row
#     is 7.5 / 40). The local litex-venv modules.py and scoria_dram_configs
#     carry a 6 nCK tRRD floor "for x16"; JESD79-3F's table says 4 nCK, which
#     is used here. At 100 MHz phase-exact that is 1 MC (6 nCK would be 2).
#   tWTR / tRTP: max(4 nCK, 7.5 ns).  tCCD: 4 nCK.  tWR: 15 ns.
#   tZQCS 64 nCK, tMOD max(12 nCK, 15 ns), tMRD 4 nCK, tDLLK 512 nCK,
#   tZQinit 512 nCK, tXPR max(5 nCK, tRFC + 10 ns), RESET#/CKE 500 us each.
MT41J256M16_NS = dict(tRCD=13.75, tRP=13.75, tRAS=35.0, tRC=48.75, tWR=15.0,
                      tWTR=7.5, tRTP=7.5, tRRD=10.0, tFAW=50.0, tRFC=260.0,
                      tREFI=7800.0, tMOD=15.0, tINIT=500_000.0)


DDR3_CK_MIN = dict(tRRD=4, tWTR=4, tRTP=4, tCCD=4, tMOD=12, tMRD=4, tXPR=5,
                   tZQCS=64, tDLLK=512, tZQinit=512)


def k7ddrphy_rtw_floor(a: PhyAlignment) -> int:
    """READ -> WRITE floor the PHY needs, in MC cycles: LiteDRAM's own rule for
    this PHY (multiplexer.py: RTW = read_latency - 1 sys cycles; 7 at CL 6 /
    nphases 4). The JEDEC turnaround alone is 2 MC phase-exact at 100 MHz; the
    LiteDRAM figure is what the board-proven reference controller enforces on
    the same k7ddrphy. Not board-measured on gabbro: lowering it is a board
    experiment (repeat each point, as granite's rtw_guard), JEDEC_OVERRIDE=
    tRTW=<n> pins it for one."""
    return max(1, a.phy_read_latency - 1)


def ddr3_timings_mc_cycles(mc_clk_hz: float, *, cl: int, cwl: int, bl: int = 8,
                           ck_per_mc: int = 4, rd_phase: Optional[int] = None,
                           wr_phase: Optional[int] = None, row_phase: int = 0,
                           wr_ap_ck: Optional[int] = None, rtw_floor: int = 1,
                           part: Dict[str, float] = MT41J256M16_NS,
                           phase_exact: bool = True) -> Dict[str, int]:
    """DDR3 TIMINGS_* values (MC cycles of command spacing) for a controller at
    ``mc_clk_hz`` driving the DRAM at ``ck_per_mc`` CK per MC cycle -- the
    DDR3 counterpart of pumice_device.ddr2_timings_mc_cycles, with the same two
    conversions:

    phase_exact (granite's host default since memory-controllers MC-020): RD on
    rd_phase, WR on wr_phase, every row command (ACT / PRE / REF) on row_phase
    (DFI_PHASE.row_phase, which carries the row lane too; reset 0), so a hop
    from phase a to phase b of a later cycle owes ceil((n_ck - (b - a)) / ck_per_mc) MC cycles.
    Otherwise (or a phase unknown) every ns minimum carries the (1 - 1/rate)
    MC-cycle phase margin -- the rule gabbro's RDL resets were derived with,
    which this reproduces exactly at 80 and at 100 MHz (test_gabbro_char_host).

    DDR3 command-to-command terms (WL = CWL, AL 0, BL8):
      tWTR: WR -> RD  = CWL + BL/2 + tWTR
      tWR : WR -> PRE = CWL + BL/2 + tWR
      tRTP: RD -> PRE = max(tRTP, 4 nCK)
      tRTW: RD -> WR  = CL + tCCD + 2 - CWL, floored at ``rtw_floor`` (the PHY)
      tRP_AP_RD / _WR: the auto-precharge self-close's reload (granite's
        TIMINGS_RP_AP), with the WRA's internal close at CWL + BL/2 + WR, WR
        being MR0's write recovery (``wr_ap_ck``, default the tWR CK count).
    tREFI is a maximum: floored, never margined."""
    period = 1e9 / float(mc_clk_hz)
    tck = period / ck_per_mc
    half_bl = bl // 2

    def ck_exact(name: str) -> int:
        return max(math.ceil(part[name] / tck - 1e-9), DDR3_CK_MIN.get(name, 1))

    def ck(c: float) -> int:
        return max(1, math.ceil(c / ck_per_mc))

    twr_x, twtr_x, rtp_x = ck_exact("tWR"), ck_exact("tWTR"), ck_exact("tRTP")
    wr_ap = max(twr_x, int(wr_ap_ck or 0))
    rd_to_pre_ck = rtp_x
    tccd = DDR3_CK_MIN["tCCD"]
    trefi = int(part["tREFI"] / period)
    if phase_exact and rd_phase is not None and wr_phase is not None:
        rp_, wp_, xp_ = int(rd_phase), int(wr_phase), int(row_phase)

        def hop(n_ck: int, a: int, b: int) -> int:
            return max(1, math.ceil((n_ck - (b - a)) / ck_per_mc))

        rp_x, ras_x = ck_exact("tRP"), ck_exact("tRAS")
        t_ras = hop(ras_x, xp_, xp_)
        t_wr = hop(cwl + half_bl + twr_x, wp_, xp_)
        t_rtp = max(1, math.ceil((rd_to_pre_ck + rp_ - xp_) / ck_per_mc))
        ras_bound = max(1, math.ceil((ras_x + rp_x) / ck_per_mc) - t_ras)
        rp_ap_rd = max(1, math.ceil((rp_ + rd_to_pre_ck + rp_x - xp_) / ck_per_mc) - t_rtp,
                       ras_bound)
        rp_ap_wr = max(1, math.ceil((wp_ + cwl + half_bl + wr_ap + rp_x - xp_) / ck_per_mc)
                       - hop(cwl + half_bl + wr_ap, wp_, xp_), ras_bound)
        return dict(
            tRCD=hop(ck_exact("tRCD"), xp_, min(rp_, wp_)), tRP=hop(rp_x, xp_, xp_),
            tRAS=t_ras, tRC=hop(ck_exact("tRC"), xp_, xp_), tWR=t_wr,
            tRP_AP_RD=rp_ap_rd, tRP_AP_WR=rp_ap_wr, tRTP=t_rtp,
            tRRD=hop(ck_exact("tRRD"), xp_, xp_), tFAW=hop(ck_exact("tFAW"), xp_, xp_),
            tRFC=hop(ck_exact("tRFC"), xp_, xp_), tREFI=trefi, tCCD=ck(tccd),
            tWTR=hop(cwl + half_bl + twtr_x, wp_, rp_),
            tRTW=max(hop(cl + tccd + 2 - cwl, rp_, wp_), int(rtw_floor)))
    margin = period * (1.0 - 1.0 / ck_per_mc)

    def ns(x: float) -> int:
        return max(1, math.ceil((x + margin) / period - 1e-9))

    def ns_ck(x: float) -> int:
        return math.ceil((x + margin) / tck - 1e-9)

    p = (ck_per_mc - 1) if rd_phase is None else int(rd_phase)
    trp = ns(part["tRP"])
    return dict(
        tRCD=ns(part["tRCD"]), tRP=trp, tRAS=ns(part["tRAS"]), tRC=ns(part["tRC"]),
        tWR=ck(cwl + half_bl + ns_ck(part["tWR"])),
        tRP_AP_RD=trp, tRP_AP_WR=trp,
        tRTP=max(1, math.ceil((rd_to_pre_ck + max(0, p - int(row_phase))) / ck_per_mc)),
        tRRD=max(ns(part["tRRD"]), ck(DDR3_CK_MIN["tRRD"])), tFAW=ns(part["tFAW"]),
        tRFC=ns(part["tRFC"]), tREFI=trefi, tCCD=ck(tccd),
        tWTR=ck(cwl + half_bl + max(ns_ck(part["tWTR"]), DDR3_CK_MIN["tWTR"])),
        tRTW=max(ck(cl + tccd + 2 - cwl), int(rtw_floor)))

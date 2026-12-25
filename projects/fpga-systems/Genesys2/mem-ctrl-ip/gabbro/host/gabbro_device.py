# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway
"""The gabbro DDR3 product controller, addressed by name, and its Genesys 2
board point.

`Gabbro` is scoria's `Scoria` device on gabbro's regmap: every DDR3 register
scoria's host drives (INIT_TIMING2, ZQ_*, WRLVL_*, MR0..MR3, CTRL /
STATUS) kept its NAME in gabbro_csr.rdl, so the by-name setters and the
shadowed-write discipline are inherited, not copied. What gabbro adds is the
board point: `k7ddrphy_alignment()` derives the four PHY-alignment fields the
RDL leaves as placeholders, and `program_board_point()` writes them.

THE PHY-ALIGNMENT DERIVATION (LiteDRAM k7ddrphy, DDR3, nphases 4, 80 MHz)
-----------------------------------------------------------------------------
Every input is read off LiteDRAM, not chosen:

  tCK      = 1 / (nphases * sys_clk) = 1 / (4 * 80 MHz) = 3.125 ns (640 MT/s)
  CL, CWL  = litedram.common.get_default_cl_cwl("DDR3", tCK): the first row
             with tCK >= 2 / f is f = 800 MT/s -> CL 6, CWL 5. gabbro's MR0
             (0x0220, CL 6) and MR2 (0x0200, CWL 5) resets encode the same two,
             and the controller's mode-register decode reads them back
             (TIMINGS_CL_CWL_WR.CL / CWL), which check_mode_decode() compares.
  cl_sys_latency  = ceil(CL / nphases)  = ceil(6/4) = 2
  cwl_sys_latency = ceil(CWL / nphases) = ceil(5/4) = 2
  rdphase  = cl_sys_latency * nphases - CL  = 8 - 6 = 2
  wrphase  = cwl_sys_latency * nphases - CWL = 8 - 5 = 3
           (s7ddrphy.py; K7 has ODELAY, so the A7-only rdphase+1 shift does
           not apply. The generated k7ddrphy.v resets its rdphase / wrphase
           CSRs to exactly 2 / 3.) A READ on phase 2 of cycle N puts its first
           DQ beat at CK 4N + 2 + 6 = 4(N+2): the BL8 burst fills all four
           phases of one sys cycle. Likewise a WRITE on phase 3 with CWL 5.
           -> DFI_PHASE.rd_phase = 2, DFI_PHASE.wr_phase = 3.
  read_latency  = cl_sys_latency + 6 = 8
           The PHY's dfi_rddata_valid is OR(all phases' rddata_en) through an
           8-tap delay line (k7ddrphy.v: rddata_en_tappeddelayline0..7) and is
           NOT gated by anything else; LiteDRAM's controller asserts rddata_en
           in the READ command's own DFI cycle (multiplexer _Steerer registers
           cmd and rddata_en together), so data and valid meet 8 cycles after
           the command.
           -> PHY_TIMING.t_rddata_en = 0 (gabbro's RD cmd -> rddata_en), and
              harness DFI_TUNING.rddata_delay = 0. gabbro's mc_dfi_rd_aligner
              captures on rddata_valid, so read data is placed by the PHY.
  write_latency = cwl_sys_latency - 1 = 1
           LiteDRAM asserts wrdata_en with the WRITE command and presents
           wrdata one cycle later (crossbar wdata_ready = cmd accept delayed
           write_latency + 1, the DFI command itself one register later). The
           PHY's DQ/DQS output enable is wrdata_en delayed (wrtap = 1) + 1
           taps, the data path one bitslip register: data must trail the
           enable by exactly write_latency.
           gabbro's mc_dfi_wr_serializer drives wrdata_en and wrdata in the
           SAME cycle, t_phy_wrlat after the command (no tphy_wrdata knob), so
           the harness carries a fixed one-cycle register on wrdata / mask
           (gabbro_char_harness WRDATA_LAG = 1) and gabbro runs:
           -> PHY_TIMING.t_phy_wrlat = 0 (wrdata_en in the command cycle, the
              data one cycle later at the PHY), DFI_TUNING.cmd_delay = 0.
              A non-zero cmd_delay delays the command but not the write path,
              so it must be matched by t_phy_wrlat = cmd_delay.

What this does NOT settle: the PHY's IDELAY taps, read bitslip and write
leveling. LiteDRAM's BIOS calibrates those at every boot (sdram_leveling);
on the board the host has to do the same through harness_csr's PHY CSR
window (k7ddrphy_csr_map.txt) before reads mean anything. The sim has no PHY,
so it gates everything EXCEPT that.
"""
from __future__ import annotations

import math
import os
import sys
from dataclasses import dataclass, asdict
from typing import Dict, Optional

_HERE = os.path.dirname(os.path.abspath(__file__))
_REPO = os.environ.get("REPO_ROOT") or os.popen(
    "git rev-parse --show-toplevel").read().strip()
_SCORIA_HOST = os.path.join(
    _REPO, "projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/host")
# granite's host (pumice_device.Pumice: the by-name char setters for the
# registers gabbro_csr carries from granite_csr at the same names).
_DDR2_HOST = os.path.join(
    _REPO, "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host")
for _p in (os.path.join(_REPO, "bin"), _SCORIA_HOST, _DDR2_HOST):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from scoria_device import Scoria   # noqa: E402
from pumice_device import Pumice   # noqa: E402

#: gabbro controller CSR, generated from regs/gabbro_csr.rdl. By NAME only.
GABBRO_REGMAP = os.path.join(
    _REPO, "projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3",
    "regs/generated/gabbro_csr_regmap.py")

#: ID.module_id of a gabbro build (granite answers 0xD2).
GABBRO_MODULE_ID = 0xD3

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


def ddr3_aux_timings(mc_clk_hz: float, *, ck_per_mc: int = 4,
                     part: Dict[str, float] = MT41J256M16_NS) -> Dict[str, int]:
    """The DDR3-only waits gabbro_csr carries, in MC cycles, by field name:
    INIT_TIMING0 t_init_wait (500 us) / t_dll_wait (tDLLK), INIT_TIMING1
    t_mrd_wait (max(tMRD, tMOD)), INIT_TIMING2 t_xpr_wait / t_zqinit_wait,
    ZQ_CFG t_zqcs. ns terms carry the same phase margin as the RDL resets
    (reproduced exactly at 80 and 100 MHz); nCK terms are ceil(n / rate)."""
    period = 1e9 / float(mc_clk_hz)
    tck = period / ck_per_mc
    margin = period * (1.0 - 1.0 / ck_per_mc)

    def ns(x: float) -> int:
        return max(1, math.ceil((x + margin) / period - 1e-9))

    def nck(name: str) -> int:
        return max(1, math.ceil(DDR3_CK_MIN[name] / ck_per_mc))

    tmod_ns = max(DDR3_CK_MIN["tMOD"] * tck, part["tMOD"])
    txpr_ns = max(DDR3_CK_MIN["tXPR"] * tck, part["tRFC"] + 10.0)
    return dict(t_init_wait=math.ceil(part["tINIT"] / period - 1e-9),
                t_dll_wait=nck("tDLLK"), t_mrd_wait=max(nck("tMRD"), ns(tmod_ns)),
                t_xpr_wait=ns(txpr_ns), t_zqinit_wait=nck("tZQinit"),
                t_zqcs=nck("tZQCS"))


class Gabbro(Scoria, Pumice):
    """A gabbro controller, addressed by name, on gabbro's map: Scoria's DDR3
    setters (ZQ, write leveling, INIT_TIMING2, MRs) and granite's char setters
    (Pumice: SCHED_POLICY, page policy, ADDR_MAP, TIMINGS_*, REF_CTRL limits,
    the direction register), which gabbro_csr carries at granite's names. The
    two classes share ONE write-through shadow (identical _wr / _shadow), so a
    register both touch -- DFI_PHASE, PHY_TIMING -- is never spliced from a
    stale copy.

    Not inherited usefully: Scoria.stall_reasons() (gabbro exports no STALL_*
    counters; it raises on the first missing name, by design). The row lane's
    DFI_PHASE.row_phase goes through GabbroCharDriver.set_row_phase, not
    Pumice.set_dfi_phase (which would rewrite the k7ddrphy's rd / wr phases).
    """

    # Scoria's init_done / init_restart pass "REG.field" to the register map,
    # which resolves register names only (KeyError on hardware and in sim);
    # scoria's host never ran against a harness. Corrected here, by name.
    def init_done(self) -> bool:
        return bool(self.regs.field("STATUS", "init_done"))

    def init_restart(self) -> None:
        self.regs.write("CTRL", init_force_restart=1)

    def identity(self) -> Dict[str, int]:
        v = self.regs.read("ID")
        f = self.regs.field
        return {"module_id": f("ID", "module_id", v),
                "version": f("ID", "version", v),
                "memtype": f("ID", "memtype", v),
                "n_phases": f("ID", "n_phases", v)}

    def check_identity(self) -> Dict[str, int]:
        ident = self.identity()
        if ident["module_id"] != GABBRO_MODULE_ID:
            raise RuntimeError(
                f"controller ID.module_id 0x{ident['module_id']:02X} != 0x"
                f"{GABBRO_MODULE_ID:02X} (gabbro). The harness answers DDR3 for "
                f"scoria too; this is not a gabbro bitstream.")
        return ident

    #: PHY_TIMING fields a newer gabbro map carries (the data offset and the
    #: static ODT moved from the harness into the controller); written and
    #: read back only where the map has them.
    PHY_KNOBS = ("t_phy_wrdata", "odt_static")

    def phy_knobs(self) -> tuple:
        return tuple(k for k in self.PHY_KNOBS if self._has_field("PHY_TIMING", k))

    def set_phy_alignment(self, a: PhyAlignment) -> None:
        """Write the controller half of a PhyAlignment (shadowed, by name)."""
        self._wr("DFI_PHASE", rd_phase=a.rd_phase, wr_phase=a.wr_phase)
        self._wr("PHY_TIMING", t_phy_wrlat=a.t_phy_wrlat,
                 t_rddata_en=a.t_rddata_en,
                 **{k: getattr(a, k) for k in self.phy_knobs()})

    def phy_alignment_readback(self) -> Dict[str, int]:
        rb = {"rd_phase": self.regs.field("DFI_PHASE", "rd_phase"),
              "wr_phase": self.regs.field("DFI_PHASE", "wr_phase"),
              "t_phy_wrlat": self.regs.field("PHY_TIMING", "t_phy_wrlat"),
              "t_rddata_en": self.regs.field("PHY_TIMING", "t_rddata_en")}
        for k in self.phy_knobs():
            rb[k] = self.regs.field("PHY_TIMING", k)
        return rb

    def mr0_write_recovery_ck(self) -> int:
        """MR0 A11:A9 (WR, the auto-precharge write recovery) in CK, from the
        MR0 value the init sequence writes (JESD79-3F Table: 001=5 .. 111=14,
        000=16)."""
        code = (self.regs.field("MR0", "VAL") >> 9) & 0x7
        return {0: 16, 1: 5, 2: 6, 3: 7, 4: 8, 5: 10, 6: 12, 7: 14}[code]

    def set_init_timings(self, t: Dict[str, int]) -> Dict[str, int]:
        """The init-time waits and tZQCS of a ddr3_aux_timings() dict, by name
        (shadowed). Returns {field: (old, new)} for every field that changed:
        an init wait takes effect only on the NEXT init run."""
        regs = {"t_init_wait": "INIT_TIMING0", "t_dll_wait": "INIT_TIMING0",
                "t_mrd_wait": "INIT_TIMING1", "t_xpr_wait": "INIT_TIMING2",
                "t_zqinit_wait": "INIT_TIMING2", "t_zqcs": "ZQ_CFG"}
        changed: Dict[str, int] = {}
        by_reg: Dict[str, Dict[str, int]] = {}
        for k, v in t.items():
            reg = regs[k]
            old = self.regs.field(reg, k)
            if old != v:
                changed[k] = (old, v)
            by_reg.setdefault(reg, {})[k] = v
        for reg, fields in by_reg.items():
            self._wr(reg, **fields)
        return changed

    def mode_decode(self) -> Dict[str, int]:
        """The controller's decode of the MRs its init sequence wrote."""
        v = self.regs.read("TIMINGS_CL_CWL_WR")
        f = self.regs.field
        return {"cl": f("TIMINGS_CL_CWL_WR", "CL", v),
                "cwl": f("TIMINGS_CL_CWL_WR", "CWL", v),
                "bl": f("TIMINGS_CL_CWL_WR", "bl_dec", v)}

    def check_mode_decode(self, a: PhyAlignment, bl: int = 8) -> Dict[str, int]:
        """The DRAM must be running the CL / CWL the PHY was generated for."""
        d = self.mode_decode()
        if (d["cl"], d["cwl"], d["bl"]) != (a.cl, a.cwl, bl):
            raise RuntimeError(
                f"MR decode CL {d['cl']} CWL {d['cwl']} BL {d['bl']} != the "
                f"PHY's CL {a.cl} CWL {a.cwl} BL {bl}: MR0 / MR2 and the "
                f"generated k7ddrphy disagree, so every DQ window is misplaced.")
        return d

    @staticmethod
    def describe(a: PhyAlignment) -> str:
        return ", ".join(f"{k}={v}" for k, v in asdict(a).items())

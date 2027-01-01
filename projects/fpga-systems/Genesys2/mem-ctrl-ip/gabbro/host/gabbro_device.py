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
from ddr3_timings import (  # noqa: E402,F401  (re-exported)
    DDR3_CK_MIN, MT41J256M16_NS, PhyAlignment, ddr3_timings_mc_cycles,
    k7ddrphy_alignment, k7ddrphy_rtw_floor)

#: gabbro controller CSR, generated from regs/gabbro_csr.rdl. By NAME only.
GABBRO_REGMAP = os.path.join(
    _REPO, "projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3",
    "regs/generated/gabbro_csr_regmap.py")

#: ID.module_id of a gabbro build (granite answers 0xD2).
GABBRO_MODULE_ID = 0xD3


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

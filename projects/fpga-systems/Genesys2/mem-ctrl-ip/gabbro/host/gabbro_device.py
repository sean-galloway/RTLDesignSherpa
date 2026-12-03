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
from typing import Dict

_HERE = os.path.dirname(os.path.abspath(__file__))
_REPO = os.environ.get("REPO_ROOT") or os.popen(
    "git rev-parse --show-toplevel").read().strip()
_SCORIA_HOST = os.path.join(
    _REPO, "projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/host")
for _p in (os.path.join(_REPO, "bin"), _SCORIA_HOST):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from scoria_device import Scoria   # noqa: E402

#: gabbro controller CSR, generated from regs/gabbro_csr.rdl. By NAME only.
GABBRO_REGMAP = os.path.join(
    _REPO, "projects/components/mem-ctrl-ip/product-ip/gabbro-ddr3-lpddr3",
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
    phy_write_latency: int   # PHY wrdata_en -> wrdata (= harness WRDATA_LAG)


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
    )


class Gabbro(Scoria):
    """A gabbro controller, addressed by name (Scoria's setters, gabbro's map).

    Not inherited usefully: Scoria.stall_reasons() (gabbro exports no STALL_*
    counters) -- it raises on the first missing name, by design.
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

    def set_phy_alignment(self, a: PhyAlignment) -> None:
        """Write the controller half of a PhyAlignment (shadowed, by name)."""
        self._wr("DFI_PHASE", rd_phase=a.rd_phase, wr_phase=a.wr_phase)
        self._wr("PHY_TIMING", t_phy_wrlat=a.t_phy_wrlat,
                 t_rddata_en=a.t_rddata_en)

    def phy_alignment_readback(self) -> Dict[str, int]:
        return {"rd_phase": self.regs.field("DFI_PHASE", "rd_phase"),
                "wr_phase": self.regs.field("DFI_PHASE", "wr_phase"),
                "t_phy_wrlat": self.regs.field("PHY_TIMING", "t_phy_wrlat"),
                "t_rddata_en": self.regs.field("PHY_TIMING", "t_rddata_en")}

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

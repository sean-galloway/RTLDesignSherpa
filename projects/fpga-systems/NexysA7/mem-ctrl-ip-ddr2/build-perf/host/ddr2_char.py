#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Host-side driver for the DDR2/LPDDR2 characterization harness.

Wraps `UARTAxiBridge` (from projects/components/utility-ip/converters/bin) with a
DDR2-specific register map (mirroring harness_csr.sv). The register
layout is authoritative in the SV; this file must be kept in sync.

Usage:

    from ddr2_char import DDR2CharDriver, MEMTYPE_DDR2

    d = DDR2CharDriver(port="/dev/ttyUSB1")
    assert d.build_id() == 0x44445232, "wrong bitstream loaded"

    d.set_controller_cfg(memtype=MEMTYPE_DDR2, t_phy_wrlat=4, t_rddata_en=6)
    d.set_controller_cap(cap_lookahead_max=4, cap_synth_mask=0xF)

    d.program_wr_engine(
        start_addr=0x0000_0000,
        burst_len=8,
        txn_count=1024,
        lfsr_seed=0xDEADBEEF,
    )
    d.program_rd_engine(
        start_addr=0x0000_0000,
        burst_len=8,
        txn_count=1024,
        lfsr_seed=0xDEADBEEF,  # must match writer for CRC to line up
    )

    d.clear_stats()
    d.start_wr()
    d.start_rd()
    d.wait_done(timeout_s=30.0)

    exp, act, match, valid = d.crc()
    assert match and valid, f"CRC mismatch: exp=0x{exp:08X} act=0x{act:08X}"

    tm = d.timer()
    m  = d.perf_meters()
    print(f"took {tm['cycles']} cycles; "
          f"WR util={m['wr']['prod']/(sum(m['wr'].values()) or 1):.1%}")
"""

from __future__ import annotations

import os
import sys
import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

# Pull in the repo's shared UART client. Path setup is delegated to
# `pumice_env`, which locates every layer by searching for a marker file --
# so this module imports whether or not `env_python` has been sourced, and it
# does not name the bridge's directory. It used to demand REPO_ROOT and insert
# `projects/components/utility-ip/converters/bin` by hand; the bridge has since moved into
# the shared FPGA layer, and a hardcoded path would now point at nothing.
sys.path.insert(0, os.path.abspath(
    os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "bin")))
import pumice_env  # noqa: F401,E402  (import side effect: sys.path setup)

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
_REPO_ROOT = pumice_env.repo_root()

from uart_axi_bridge import UARTAxiBridge  # noqa: E402
from TBClasses.harness.device import Device  # noqa: E402  (harness as its own named device)
from pumice_device import Pumice  # noqa: E402  (controller as its own named device)

# PeakRDL-generated regmap for this project's harness_csr (by-name access).
HARNESS_REGMAP = os.path.join(
    _REPO_ROOT, "projects/fpga-systems/rtl/mem_char_framework/dv/tbclasses/harness_csr_regmap.py")

# PeakRDL-generated regmap for the pumice controller CSR (APB slave, base 0x0
# in the bridge map). Used for by-name access to pumice's own runtime knobs
# (e.g. DFI_PHASE rd_phase/wr_phase). 12-bit APB address space, 32-bit data.
PUMICE_REGMAP = os.path.join(
    _REPO_ROOT, "projects/components/mem-ctrl-ip/research-ip/"
    "pumice-ddr2-lpddr2/dv/tbclasses/pumice_regmap.py")
# The granite product CSR (granite_csr.rdl, regenerated under regs/generated/).
# Since pumice TASK-056 it is a strict SUBSET of pumice's map at the same
# addresses (35 registers: the telemetry counters and pumice's research /
# LPDDR2 knobs are gone), so a granite build must be driven through ITS map:
# a by-name access to a register granite does not have raises in the regmap
# instead of poking an unmapped address. Select with DDR2CharDriver(controller="granite").
GRANITE_REGMAP = os.path.join(
    _REPO_ROOT, "projects/components/mem-ctrl-ip/perf-efficient-ip/"
    "granite-ddr2-lpddr2/regs/generated/granite_csr_regmap.py")
CONTROLLER_REGMAPS = {"pumice": PUMICE_REGMAP, "granite": GRANITE_REGMAP}

# PeakRDL-generated regmap for the traffic generators (chargen_regs, APB slave
# at 0x000A0000). Sixteen generators -- eight writers and eight readers, one per
# DRAM bank -- each with its own config block. This used to live in harness_csr
# as a single WR_*/RD_* window; that window configured ONE writer and ONE
# reader and is retired.
CHARGEN_REGMAP = os.path.join(
    _REPO_ROOT, "projects/fpga-systems/rtl/mem_char_framework/dv/tbclasses/chargen_regs_regmap.py")


# =============================================================================
# Bridge address map (bridge_ddr2_char_axil.toml). 1 master x 6 slaves.
# =============================================================================
DDR2_APB_BASE     = 0x00000000  # pumice controller CSR (APB)
HARNESS_CSR_BASE  = 0x00010000  # harness control / timer / perf / identity
DEBUG_SRAM_BASE   = 0x00040000  # MonBus/DFI trace ring (256 KB @ AXIL64)
DFI_MON_RAM_BASE  = 0x00080000  # DFI cmd-only observability (4 KB)
OBS_APB_BASE      = 0x00090000  # reserved for the external AXI observer
CHARGEN_APB_BASE  = 0x000A0000  # traffic-generator config (chargen_regs)


# =============================================================================
# harness_csr / engine / perf registers are accessed BY NAME via the PeakRDL
# regmap (self.regs.write("CTRL", ...), self.regs.field("STATUS", "init_done")),
# so no register-offset constants live here — offsets come from
# harness_csr_regmap.py. See HARNESS_REGMAP above.
# =============================================================================
# a7ddrphy CSR knob word-INDICES (rtl-vivado/a7ddrphy/a7ddrphy_csr_map.txt).
# These are the indirect-passthrough knob VALUES written via phy_poke/phy_peek
# to the PHY_CSR_* registers (which are themselves addressed by name). The
# a7ddrphy is LiteDRAM's flat CSR — no RDL/regmap — so these stay as indices.
PHY_RST              = 0
PHY_DLY_SEL          = 1    # byte-lane select (x16 -> 2 lanes)
PHY_HALF_SYS8X_TAPS  = 2
PHY_WLEVEL_EN        = 3
PHY_WLEVEL_STROBE    = 4    # strobe
PHY_RDLY_DQ_RST      = 5    # strobe
PHY_RDLY_DQ_INC      = 6    # strobe
PHY_RDLY_DQ_BITSLIP_RST = 7  # strobe
PHY_RDLY_DQ_BITSLIP  = 8    # strobe
PHY_WDLY_DQ_BITSLIP_RST = 9  # strobe
PHY_WDLY_DQ_BITSLIP  = 10   # strobe
PHY_RDPHASE          = 11
PHY_WRPHASE          = 12


# =============================================================================
# Enumerations (mirroring pumice_pkg)
# =============================================================================
MEMTYPE_DDR2   = 0
MEMTYPE_LPDDR2 = 1

# AXI id-picker modes (per engine cfg_id_mode)
ID_MODE_FIXED   = 0
ID_MODE_COUNTER = 1
ID_MODE_LFSR    = 2

# AXI size (bytes = 2^size); 3 = 8 bytes = 64b bus
AXI_SIZE_1  = 0
AXI_SIZE_2  = 1
AXI_SIZE_4  = 2
AXI_SIZE_8  = 3
AXI_SIZE_16 = 4

# AXI burst types
AXI_BURST_FIXED = 0
AXI_BURST_INCR  = 1
AXI_BURST_WRAP  = 2

# Hist selector bits
HIST_BUS_RD    = 0
HIST_BUS_WR    = 1
HIST_METRIC_0  = 0  # AR->firstR (RD) or AW->B (WR)
HIST_METRIC_1  = 1  # AR->RLAST (RD only; WR ignores)
# OBS_HIST_SEL.stat: what OBS_HIST_COUNT returns. 1..4 are the exact
# statistics (axi_perf_latency_hist EXACT_STATS); a build without them reads 0.
HIST_STAT_COUNT   = 0
HIST_STAT_SUM_LO  = 1
HIST_STAT_SUM_HI  = 2
HIST_STAT_MIN     = 3
HIST_STAT_MAX     = 4

# ---- Controller runtime perf knobs (pumice CSR override fields; 0 = build
#      default). These select paging / scheduling / refresh behaviour live.
# Address-map scheme (ADDR_MAP_TUNING.scheme_or). Only ROW_MAJOR +
# BANK_INTERLEAVE are synthesized in the char build (XOR_HASH is not; read
# ADDR_MAP_TUNING.synth_mask_obs to confirm).
SCHEME_DEFAULT         = 0
SCHEME_ROW_MAJOR       = 1
SCHEME_BANK_INTERLEAVE = 2
SCHEME_XOR_HASH        = 3
# Page policy (REFRESH_TUNING.page_policy_or).
PAGE_POLICY_DEFAULT = 0
PAGE_POLICY_OPEN    = 1
PAGE_POLICY_CLOSE   = 2
# 3 was PAGE_POLICY_HYBRID -- retired (maps to build default in RTL); the
# adaptive policies are PAGE_POLICY_CFG.policy_mode via set_page_mode().
# Refresh mode + JEDEC credits (REF_CTRL; set_refresh).
REFPB_DEFAULT = 0
REFPB_RR      = 1
REFPB_OLDEST  = 2
REFPB_DARP    = 3


# =============================================================================
# Data structures returned by driver methods
# =============================================================================
@dataclass
class Status:
    wr_done:        bool
    rd_done:        bool
    wr_error:       bool
    rd_error:       bool
    any_error:      bool
    dbg_clear_busy: bool
    init_done:      bool
    init_fail:      bool


@dataclass
class TimerState:
    done:        bool
    running:     bool
    passed:      bool
    cycles:      int
    r_first:     int
    r_last:      int
    w_first:     int
    w_last:      int


@dataclass(frozen=True)
class LatStats:
    """Exact latency statistics for one histogram metric, in cycles.

    The log2 bins place a sample in an octave and no finer, so a mean built
    from them moves in octave steps; these come from the per-sample latency
    the histogram already computes.
    """
    total:  int
    sum:    int
    min:    int
    max:    int

    @property
    def mean(self) -> float:
        return (self.sum / self.total) if self.total else 0.0


def lat_fields(prefix: str, st: Optional[LatStats]) -> Dict[str, object]:
    """Flat result-dict entries for one LatStats: <prefix>_lat_exact (mean),
    _lat_min, _lat_max; None each when the build has no exact statistics."""
    if st is None:
        return {f"{prefix}_lat_exact": None, f"{prefix}_lat_min": None,
                f"{prefix}_lat_max": None}
    return {f"{prefix}_lat_exact": round(st.mean, 2), f"{prefix}_lat_min": st.min,
            f"{prefix}_lat_max": st.max}


@dataclass(frozen=True)
class ReadIntegrity:
    """Read-side integrity of one run, over EVERY reader it launched.

    memory-controllers ISSUE-013: the char hosts used to read
    RD_GEN0_BEATS_MISM only, so in a multi-generator cell readers 1..N-1 were
    never checked -- 4,186 committed board rows had their integrity judged on
    reader 0 alone. Build one with DDR2CharDriver.read_integrity(); `ok` is
    the verdict a cell should AND into its own.
    """
    mask: int                               # readers checked (bit per generator)
    per_gen: Tuple[Tuple[int, int], ...]    # (gen, beats mismatched)
    data_error_mask: int
    rresp_error_mask: int
    stray_error_mask: int

    @property
    def mismatched(self) -> int:
        return sum(m for _, m in self.per_gen)

    @property
    def error_mask(self) -> int:
        return self.data_error_mask | self.rresp_error_mask | self.stray_error_mask

    @property
    def ok(self) -> bool:
        return self.mismatched == 0 and self.error_mask == 0

    def notes(self) -> List[str]:
        """Human-readable failure notes (empty when ok)."""
        out = []
        bad = [f"gen{g}:{m}" for g, m in self.per_gen if m]
        if bad:
            out.append(f"{self.mismatched} beats mismatched ({', '.join(bad)})")
        if self.rresp_error_mask:
            out.append(f"rresp error on readers mask 0x{self.rresp_error_mask:X}")
        if self.stray_error_mask:
            out.append(f"stray R beats on readers mask 0x{self.stray_error_mask:X}")
        if self.data_error_mask and not bad:
            out.append(f"data_error on readers mask 0x{self.data_error_mask:X} "
                       f"with no mismatched beat counted")
        return out


@dataclass
class MeterCounts:
    prod:   int
    bp:     int
    starv:  int
    idle:   int

    def utilisation(self) -> float:
        total = self.prod + self.bp + self.starv + self.idle
        return (self.prod / total) if total else 0.0


# =============================================================================
# Driver
# =============================================================================
# ---- Read-path data-vs-valid offset, per clock plan ---------------------------
# rddata_delay - t_rddata_en: the sys cycles between the a7ddrphy presenting a
# read's DATA and asserting its rddata_valid. MEASURED per clock plan, not
# derived. The DRAM's read round trip (CL, flight time, ISERDES capture) is a
# fixed number of ns, so which sys cycle the data lands in depends on the sys
# period:
#     1 at 50 / 66.67 / 75 MHz   (bring-up 2026-07-21 at 6/7; the joint sweep
#                                 behind pumice ISSUE-012 / ISSUE-015 at 1/2)
#     0 at 100 MHz, DDR2-400     (granite TASK-003 joint probe 2026-10-29: the
#                                 one clean cell was wrlat 1 / rden 1 / delay 1)
# Until 2026-11-09 the 100 MHz value lived in three TEST_* environment
# variables that every 100 MHz run had to export; the default was the 75 MHz
# pair, and a run without the exports swept 8 bitslips x 32 taps and found no
# eye, 512 of 512 beats wrong (granite ISSUE-002: a day of a design blamed for
# its host). The table is read through DDR2CharDriver.clk_mhz() (BUILD_CLK_HZ,
# the bitstream's own constant); an unknown clock (an older bitstream, a
# driver with no build registers) gets the legacy 1. A7Leveling verifies the
# pair and, finding no eye at it, sweeps the other offsets and names the one
# it finds, so a plan this table has not seen still levels -- slowly, and
# loudly enough that the table gets extended.
READ_PATH_OFFSET_FAST_MHZ = 90.0   # at and above: 0; below: 1


def read_path_offset(clk_mhz: Optional[float]) -> int:
    """sys cycles of rddata_delay above t_rddata_en for the sys clock `clk_mhz`
    (None = unknown -> the legacy 1). See the table above."""
    if clk_mhz is None:
        return 1
    return 0 if float(clk_mhz) >= READ_PATH_OFFSET_FAST_MHZ else 1


class DDR2CharDriver:
    """UART-bridge host driver for the ddr2-char harness (pumice/granite).

    Class attribute ``phy_leveling`` declares whether this driver's PHY needs
    (and accepts) the pumice a7ddrphy read-leveling sequence. True for the
    RDS controllers; subclasses for self-training stacks (LiteDRAM, whose
    BIOS levels per boot) must set it False so run_matrix / start_rd skip
    poking PHY CSRs that either don't exist or are owned by that stack's own
    firmware.
    """
    phy_leveling: bool = True
    """Host-side driver for the DDR2 characterization harness.

    All 32-bit accesses go through the UART bridge to the harness_csr
    slave (base 0x0001_0000 in the bridge address map). Multi-field
    registers are bit-packed here so callers work with named kwargs.
    """

    BUILD_ID_MAGIC = 0x44445232  # ASCII "DDR2"

    def __init__(self, port: str = "/dev/ttyUSB1", baudrate: int = 115200,
                 timeout: float = 1.0, bridge=None, controller: str = "pumice"):
        """Open the harness driver.

        `controller` names the memory controller behind the harness and
        selects its CSR regmap (CONTROLLER_REGMAPS: "pumice" or "granite").
        The driver attribute stays `self.pumice` -- the device class and
        every method on it are by-name and controller-agnostic -- but the
        names that resolve, and the reset values the shadow assumes, are
        the selected controller's. Telemetry readers (pumice_char.py's
        _try_* wrappers) tolerate a register that the map does not have.

        By default a real UART bridge is opened on `port`. Inject `bridge`
        (any object with read(addr)->int|None / write(addr,val)->bool) to
        drive the identical register traffic elsewhere — e.g. a cocotb UART
        channel in simulation, or a mock for board-less tests. All register
        access goes by name through `self.regs` (a harness Device), sourced
        from the PeakRDL-generated harness regmap — no hardcoded offsets.
        """
        self.bridge = bridge if bridge is not None else UARTAxiBridge(
            port=port, baudrate=baudrate, timeout=timeout)
        # char-harness CSR block as its own named Device (the hand-authored
        # regmap). By-name access via self.regs.<op> / self.regs.<REG>.<field>.
        self.regs = Device(self.bridge, "harness", regs_base=HARNESS_CSR_BASE,
                           regmap_file=HARNESS_REGMAP)
        # Legal-AxLEN quantum (AXI beats per DRAM burst): program_wr/rd_engine
        # rejects a burst_len that is not a nonzero multiple of this, so one AXI
        # burst always maps to an integer number of DRAM bursts (else the HW
        # SLVERRs / partial-transfers and the read-back mismatches). Mirrors the
        # RTL BURST_LEN_MULTIPLE param. Board (BL8 x16 host-64) = 2; 1 disables.
        self.burst_len_multiple = 1
        # pumice controller CSR (APB slave) as its own named Device. Owns the
        # controller runtime knobs (DFI phase, paging, refresh, scheduler) by
        # name; the driver methods below delegate to it. 12-bit APB addr, 32b data.
        if controller not in CONTROLLER_REGMAPS:
            raise ValueError(f"controller must be one of {sorted(CONTROLLER_REGMAPS)}, got {controller!r}")
        self.controller = controller
        self.pumice = Pumice(self.bridge, controller, regs_base=DDR2_APB_BASE,
                             regmap_file=CONTROLLER_REGMAPS[controller])
        # Traffic generators as their own named Device. Sixteen of them -- see
        # CHARGEN_REGMAP. Register names carry the index (WR_GEN3_START_ADDR),
        # so the driver builds the name from a generator argument and nothing
        # here computes an offset.
        self.chargen = Device(self.bridge, "chargen",
                              regs_base=CHARGEN_APB_BASE,
                              regmap_file=CHARGEN_REGMAP)
        #: How many generators this bitstream was built with, per direction.
        #: Conservative default; call :meth:`sync_gen_config` to replace it
        #: with what the hardware reports. The comment here used to assert
        #: "ONE" as a fact and nothing ever checked -- the board has carried
        #: TWO per direction since the array was restored, so every caller
        #: that trusted this number silently drove half the generators it
        #: could have (2026-09-10).
        self.num_gen = 1

    # ----- Low-level helpers (by name via the register map) ----------------
    def _rd64(self, lo_name: str, hi_name: str) -> int:
        return (self.regs.read(hi_name) << 32) | self.regs.read(lo_name)

    # ----- Identity + reset ------------------------------------------------
    def build_id(self) -> int:
        return self.regs.read("BUILD_ID")

    def build_info(self) -> Dict[str, int]:
        """What this bitstream actually IS, read from the board.

        BUILD_ID says only that the harness is a DDR2 one. Everything a host
        needs in order to drive it correctly -- DFI rate, gear ratio, JEDEC
        burst length, geometry, data widths -- used to be supplied out of band:
        by environment variable in sim, by assumption on silicon. When the
        assumption was wrong the read path returned garbage, which looks like a
        timing bug rather than a configuration mismatch.

        These are elaboration-time constants driven from the harness's own
        parameters, so they cannot drift from the hardware. Reading them turns
        "is this the bitstream I think it is" into a comparison.
        """
        return {
            "build_id":          self.regs.read("BUILD_ID"),
            "version":           self.regs.read("BUILD_VERSION"),
            "dfi_rate":          self.regs.field("BUILD_CONFIG", "dfi_rate"),
            "gear_ratio":        self.regs.field("BUILD_CONFIG", "gear_ratio"),
            "dram_bl":           self.regs.field("BUILD_CONFIG", "dram_bl"),
            "row_width":         self.regs.field("BUILD_CONFIG", "row_width"),
            "bank_width":        self.regs.field("BUILD_CONFIG", "bank_width"),
            "axi_data_width":    self.regs.field("BUILD_DATA_CFG", "axi_data_width"),
            "dram_beat_width":   self.regs.field("BUILD_DATA_CFG", "dram_beat_width"),
            "dram_device_width": self.regs.field("BUILD_DATA_CFG", "dram_device_width"),
            "clk_hz":            self.regs.read("BUILD_CLK_HZ"),
        }

    def dram_burst_bytes(self) -> int:
        """Bytes in one DRAM burst of this bitstream: BUILD_CONFIG.dram_bl x
        the device width (8 on the BL4 x16 board; 16 on the memory-controllers
        MC-044 BL8 build). A harness without the build registers is taken as
        the board's 8."""
        try:
            b = self.build_info()
            bl, dev = int(b["dram_bl"]), int(b["dram_device_width"])
            if bl in self._MR0_BL_FIELD and dev in (8, 16):
                return bl * dev // 8
        except Exception:                                  # noqa: BLE001
            pass
        return 8

    _clk_mhz_cache: Optional[float] = None
    _clk_mhz_read: bool = False

    def clk_mhz(self) -> Optional[float]:
        """The sys clock this bitstream was built for, in MHz, from BUILD_CLK_HZ
        (the harness's own FPGA_CLK_HZ, the constant its UART divisor is built
        from, so it cannot drift from the hardware). None when the register is
        absent or zero. Read once per connection: it is a property of the
        bitstream, and every soft_reset-and-reprogram path asks for it."""
        if not self._clk_mhz_read:
            try:
                hz = int(self.regs.read("BUILD_CLK_HZ"))
            except Exception:                                  # noqa: BLE001
                hz = 0
            self._clk_mhz_cache = (hz / 1e6) if hz else None
            self._clk_mhz_read = True
        return self._clk_mhz_cache

    def read_path_expected_offset(self) -> int:
        """rddata_delay - t_rddata_en for THIS bitstream: the value a leveling
        sweep found on this connection when there is one (A7Leveling records
        its result on the driver), else the clock plan's table entry
        (read_path_offset)."""
        off = getattr(getattr(self, "_phy_leveled_result", None), "offset", None)
        return int(off) if off is not None else read_path_offset(self.clk_mhz())

    def describe_build(self) -> str:
        """One-line summary of what is on the board, for logs and failures."""
        b = self.build_info()
        tag = "".join(chr((b["build_id"] >> s) & 0xFF) for s in (24, 16, 8, 0))
        return (f"{tag} v{b['version']} "
                f"dfi_rate={b['dfi_rate']} gear={b['gear_ratio']} "
                f"bl={b['dram_bl']} row={b['row_width']} bank={b['bank_width']} "
                f"axi={b['axi_data_width']}b beat={b['dram_beat_width']}b "
                f"dev={b['dram_device_width']}b "
                f"clk={b['clk_hz']/1e6:.2f}MHz")

    def scratch(self, val: Optional[int] = None) -> int:
        """Ping test — write then read back if `val` supplied."""
        if val is not None:
            self.regs.write_word("SCRATCH", val)
        return self.regs.read("SCRATCH")

    def clear_stats(self) -> None:
        """Pulse CTRL.clear_stats. Zeros the debug_sram write pointer,
        the sticky error latches, all bus-meter buckets, and the
        latency-histogram bins."""
        self.regs.write("CTRL", clear_stats=1)

    # ----- Build geometry --------------------------------------------------
    # The bitstream is built for ONE DFI rate / burst geometry; the CSRs only
    # tell the controller which one it is running. CTRL.soft_reset wipes the
    # pumice CSRs back to their RTL resets -- which are the 1:4 / BL8 values,
    # NOT this build's -- so every soft_reset silently reverts the geometry
    # unless it is re-programmed. Nine host scripts each re-programmed it (or
    # forgot to) at their own call sites; wide_rd_sweep.py forgot, ran the whole
    # sweep at 1:4/BL8 on a 1:2/BL4 build, and reported the resulting
    # never-completed reads as beats_mismatched=0 -- a clean sweep that measured
    # nothing. So restoring geometry is the driver's job, not the caller's.
    BOARD_GEAR_RATIO = int(os.environ.get("TEST_GEAR_RATIO", "1"))   # log2(1:2)
    BOARD_DRAM_BL    = int(os.environ.get("TEST_DRAM_BL", "4"))      # JEDEC BL4
    BOARD_MR0        = int(os.environ.get("TEST_MR0", "0x0432"), 0)  # BL4/CL3/tWR3
    # One JEDEC DRAM burst in COLUMN-ADDRESS units. The column address is
    # DEVICE-WORD granular (addr_mapper BYTE_OFFSET_WIDTH = clog2(DEVICE/8),
    # the x16 column-stride fix), so a burst spans exactly BL column units --
    # BL is already counted in JEDEC device beats. The old formula here
    # (BL*DEVICE/BEAT, "pumice-beat column units") halved this on the x16
    # board: burst_cols=2 -> bank_lsb=1 put the bank field INSIDE the burst's
    # column span, striping every BL4 burst across banks -- bank_interleave
    # 32000/32000 beats mismatched on silicon (2026-08-25) while the
    # device==beat sim passed, because there the two formulas coincide.
    # Sim repro: test_ddr2_char_char_families_x16.
    BOARD_BURST_COLS = BOARD_DRAM_BL

    # DDR2 MR0[2:0] burst length: 010 = BL4, 011 = BL8 (JESD79-2F).
    _MR0_BL_FIELD = {4: 0b010, 8: 0b011}

    def program_geometry(self, rd_phase: int = 0, wr_phase: int = 0,
                         restart_init: bool = True) -> None:
        """Program the DFI/burst geometry this bitstream was built for.

        The geometry is READ FROM THE HARDWARE (`build_info()`), not taken from
        the BOARD_* environment constants. Those constants are a default for a
        board that cannot report, and getting them wrong is not a small error:
        `CTRL.soft_reset` reverts every pumice CSR to RTL resets that describe a
        1:4/BL8 geometry, so on a 1:2/BL4 bitstream the controller silently
        reverts on every reset until something re-programs it. A host script
        that got this wrong once ran an entire sweep at the wrong geometry and
        reported `beats_mismatched=0` -- a clean sweep that measured nothing
        (pumice ISSUE-016).

        `BUILD_CONFIG.{gear_ratio,dram_bl}` are elaboration-time constants
        driven from the harness's own parameters, so they cannot drift from the
        hardware. Reading them turns "is the geometry right" from an assumption
        into a fact. The BOARD_* constants remain as the fallback for a harness
        too old to carry the build registers.

        restart_init pulses CTRL.init_force_restart so the MRS chain re-runs
        with the MR0 just written -- without it the DRAM keeps the burst length
        from the reset-value init that soft_reset already kicked off.
        """
        gear, bl, mr0 = self.BOARD_GEAR_RATIO, self.BOARD_DRAM_BL, self.BOARD_MR0
        try:
            b = self.build_info()
            hw_gear, hw_bl = int(b["gear_ratio"]), int(b["dram_bl"])
            if hw_bl in self._MR0_BL_FIELD:
                gear, bl = hw_gear, hw_bl
                # Keep the part-specific CL/tWR bits of MR0 and take BL from the
                # hardware, so MR0 and DFI_PHASE.bl cannot disagree.
                mr0 = (self.BOARD_MR0 & ~0x7) | self._MR0_BL_FIELD[hw_bl]
                if (hw_gear, hw_bl) != (self.BOARD_GEAR_RATIO, self.BOARD_DRAM_BL):
                    print(f"[geometry] board reports gear_ratio={hw_gear} "
                          f"dram_bl={hw_bl}; BOARD_* said "
                          f"{self.BOARD_GEAR_RATIO}/{self.BOARD_DRAM_BL} -- "
                          f"using the hardware's values")
            else:
                print(f"[geometry] BUILD_CONFIG.dram_bl={hw_bl} is not a DDR2 "
                      f"burst length; falling back to BOARD_* constants")
        except Exception as exc:                  # harness without build regs
            print(f"[geometry] build registers unreadable ({exc!r}); "
                  f"falling back to BOARD_* constants")

        self.set_dfi_phase(rd_phase=rd_phase, wr_phase=wr_phase,
                           gear_ratio=gear, bl=bl)
        self.set_mr0(mr0)
        if restart_init:
            self.init_restart()

    def soft_reset(self, restore_geometry: bool = True,
                   rd_phase: int = None, wr_phase: int = None) -> None:
        """Pulse CTRL.soft_reset, then restore the build geometry.

        Pass restore_geometry=False only to observe the raw reset state.
        """
        # DFI_RD_PHASE / DFI_WR_PHASE (env): the DFI phase the controller
        # issues read / write commands on. The a7ddrphy netlists expect them
        # on their own rdphase - 1 / wrphase - 1 (nphases=2: read on 0; the
        # 1:4 netlists: rdphase 3 at 75 MHz, 2 at 100), so a 1:4 board sets
        # these (granite TASK-003 item 6). Explicit arguments still win.
        if rd_phase is None:
            rd_phase = int(os.environ.get("DFI_RD_PHASE", "0"), 0)
        if wr_phase is None:
            wr_phase = int(os.environ.get("DFI_WR_PHASE", "0"), 0)

        self.regs.write("CTRL", soft_reset=1)
        # The reset just reverted every pumice CSR to its RTL default — drop
        # the write-through shadow so subsequent shadowed writes re-seed from
        # the RDL resets instead of pre-reset values.
        self.pumice.invalidate_shadow()
        if restore_geometry:
            time.sleep(0.005)
            self.program_geometry(rd_phase=rd_phase, wr_phase=wr_phase)

    def freeze_trace(self, on: bool = True) -> None:
        """Latch or unlatch CTRL.freeze_trace.

        NB: freeze_trace also freezes the perf meters/histograms (they
        share the perf_freeze wire from harness_csr). Turn it OFF before
        starting a new run. The other CTRL bits are self-clearing pulses,
        so writing only this field (the rest 0) leaves them inert.
        """
        self.regs.write("CTRL", freeze_trace=1 if on else 0)

    # ----- Controller runtime cfg -----------------------------------------
    def set_controller_cfg(self,
                           memtype:     int = MEMTYPE_DDR2,
                           t_phy_wrlat: int = 0,
                           t_rddata_en: int = 0,
                           rd_in_order: bool = False,
                           rddata_delay: Optional[int] = None) -> None:
        """Program the controller's PHY timing + read ordering by name on the
        pumice controller CSR (bridge ddr2_apb window). The rearchitected
        controller no longer takes these as harness signals — config is
        CSR-driven, so this must land BEFORE init is released.

        `rddata_delay`, when given, is programmed in the same step (DFI_TUNING,
        after the PHY timing) so the pair moves as a unit and the diagonal
        check below sees the pair that traffic will run on. Written in two
        calls, the check saw the intermediate (new t_rddata_en, old
        rddata_delay) and warned once per char profile about a state no read
        ever ran on (every 75 and 100 MHz char log before 2026-11-09)."""
        self.pumice.set_phy_timing(memtype=memtype, t_phy_wrlat=t_phy_wrlat,
                                   t_rddata_en=t_rddata_en)
        self._t_rddata_en = t_rddata_en
        if rddata_delay is not None:
            self.set_dfi_rddata_delay(rddata_delay)   # checks the final pair
        else:
            self._warn_off_diagonal()
        # rd_in_order is the HARNESS CTRLR_CFG bit (the check engine's R
        # ordering); the controller's ordering is set_sched_policy().

    def set_jedec_timings(self, mc_clk_hz: float, **align) -> dict:
        """Program the controller's JEDEC DDR2 timing CSRs (MC cycles) derived
        from the board part and the MC clock -- see jedec_timings_for() for the
        derivation and its arguments. Returns the applied dict for the log."""
        return self.pumice.set_jedec_timings(self.jedec_timings_for(mc_clk_hz, **align))

    def jedec_timings_for(self, mc_clk_hz: float, **align) -> dict:
        """The TIMINGS_* values (MC cycles) set_jedec_timings() programs,
        derived but NOT written, from the board part and the MC clock -- see
        pumice_device.ddr2_timings_mc_cycles(). A caller that re-programs one
        fixed set after every soft_reset (A7Leveling._reinit, 256 times per
        sweep) derives once here and writes the dict through
        ``drv.pumice.set_jedec_timings``.

        `align` forwards the READ-PATH alignment (t_rddata_en, rddata_delay,
        t_phy_wrlat). tRTW is derived from it -- a read owns DQ until
        t_rddata_en + rddata_delay + BL/DFI_RATE -- so a caller that programs
        one alignment while this derives tRTW from the DEFAULT of another gets
        a turnaround for a read window the controller is not using. That is not
        hypothetical: it is the pumice BUG-014 (was PUMICE-037) failure mode, one layer up."""
        from pumice_device import ddr2_timings_mc_cycles
        # CK per MC cycle is the build's DFI rate (BUILD_CONFIG, the 1:2 and
        # 1:4 bitstreams differ) and CL is MR0's CL field (TEST_MR0), so a
        # 1:4 / BL8 / CL5 board is derived as such rather than as 1:2 / CL3
        # (granite TASK-003 item 6). Explicit kwargs still win.
        if "ck_per_mc" not in align:
            try:
                rate = int(self.build_info()["dfi_rate"])
                if rate in (1, 2, 4, 8):
                    align["ck_per_mc"] = rate
            except Exception as exc:              # harness without build regs
                print(f"[timings] build registers unreadable ({exc!r}); "
                      f"ck_per_mc stays at the 1:2 default")
        # The burst length is the build's too (BUILD_CONFIG.dram_bl). Every
        # BL/2 term -- tWR, tWTR, tRTP and with it the auto-precharge close --
        # follows it; without this a BL8 build was derived as BL4 and its read
        # self-close fired a cycle early (memory-controllers MC-044: 271 tRP
        # violations in the DRAM model at DRAM_BL 8). At BL4 the derivation is
        # unchanged: 4 is the function's own default.
        if "dram_bl" not in align:
            try:
                bl = int(self.build_info()["dram_bl"])
                if bl in self._MR0_BL_FIELD:
                    align["dram_bl"] = bl
            except Exception as exc:              # harness without build regs
                print(f"[timings] build registers unreadable ({exc!r}); "
                      f"dram_bl stays at the BL4 default")
        if "cl" not in align:
            align["cl"] = (int(self.BOARD_MR0) >> 4) & 0x7
        # tRTP is counted from the RD's DFI phase, so derive it from the phase
        # the controller is actually programmed with (every caller sets the DFI
        # phase first). Unreadable -> None, which assumes the worst phase.
        # ... and, for the phase-exact derivation (MC-020), the WR and row phases too
        if "rd_phase" not in align or "wr_phase" not in align or "row_phase" not in align:
            try:
                ph = self.get_dfi_phase()
                align.setdefault("rd_phase", int(ph[0]))
                align.setdefault("wr_phase", int(ph[1]))
                if ph[2] is not None:
                    align.setdefault("row_phase", int(ph[2]))
            except Exception as exc:
                print(f"[timings] DFI_PHASE unreadable ({exc!r}); tRTP assumes the worst rd_phase")
        # The phase-exact derivation (memory-controllers MC-020) is the DEFAULT since
        # 2026-11-22, the Micro Architect's decision after the 81-cell board run, the memtest and
        # an endurance soak at the counters: the phases read back above are fixed, and
        # the one-CK margin was owed only while they were unknown (a phase the device
        # cannot report still keeps the margin, inside ddr2_timings_mc_cycles). Every
        # board record before that date was made under the margin; JEDEC_PHASE_EXACT=0
        # restores it for an A/B against them.
        if "phase_exact" not in align:
            align["phase_exact"] = os.environ.get("JEDEC_PHASE_EXACT", "1") != "0"
            if not align["phase_exact"]:
                print("[timings] JEDEC_PHASE_EXACT=0: the one-CK phase margin", file=sys.stderr, flush=True)
        timings = dict(ddr2_timings_mc_cycles(mc_clk_hz, **align))
        # JEDEC_OVERRIDE="tCCD=2,tWTR=5": pin individual derived fields (MC
        # cycles) for a board experiment, e.g. to force a write cadence.
        for kv in filter(None, os.environ.get("JEDEC_OVERRIDE", "").split(",")):
            k, v = kv.split("=", 1)
            if k.strip() not in timings:
                raise ValueError(f"JEDEC_OVERRIDE: unknown timing {k.strip()!r}; have {sorted(timings)}")
            timings[k.strip()] = int(v, 0)
            print(f"[timings] JEDEC_OVERRIDE {k.strip()} = {int(v, 0)}")
        return timings

    def set_sched_wr_wm(self, high_wm: int, low_wm: int) -> None:
        """Write-batching watermarks -- see Pumice.set_sched_wr_wm."""
        self.pumice.set_sched_wr_wm(high_wm, low_wm)

    def set_controller_cap(self, cap_lookahead_max: int,
                           cap_synth_mask: int) -> None:
        self.regs.write("CTRLR_CAP",
                        cap_lookahead_max=cap_lookahead_max & 0xF,
                        cap_synth_mask=cap_synth_mask & 0xF)

    def set_mr(self, index: int, value: int) -> None:
        """Program a DDR2 mode-register value (MR0..MR3) for the init MRS chain.
        Applied on the next init run — call init_restart() after to re-run init."""
        self.pumice.set_mr(index, value)

    def set_mr0(self, value: int) -> None:
        self.pumice.set_mr0(value)

    def init_restart(self) -> None:
        """Re-run the JEDEC MRS init WITHOUT a controller reset (CTRL.init_force_
        restart), applying freshly-written MRx.VAL while CSRs are preserved. Use
        to sweep MR0 against an arbitrary board A-lane mapping: set_mr0(v);
        init_restart(); then check reads."""
        self.pumice.init_restart()


    def set_dfi_cmd_delay(self, cmd_delay: int) -> None:
        """Real-time DFI command->write-data alignment (a7ddrphy
        write_latency=0). Sweep live over UART, no rebuild. Set while idle."""
        # rmw: DFI_TUNING also holds rddata_delay — preserve it.
        self.regs.write("DFI_TUNING", rmw=True, cmd_delay=cmd_delay & 0xF)

    def get_dfi_cmd_delay(self) -> int:
        return self.regs.field("DFI_TUNING", "cmd_delay")

    def set_dfi_rddata_delay(self, rddata_delay: int) -> None:
        """Real-time DFI read-data->rddata_valid alignment. The a7ddrphy presents
        read data ~read_latency sys-cycles before its rddata_valid; this delays
        dfi_rddata to meet the late valid so pumice captures the right beats.
        Set to the PHY read_latency (~8 for DDR2/CL3/nphases=2); 0=passthrough.
        Sweep live over UART, no rebuild. Set while idle."""
        # rmw: DFI_TUNING also holds cmd_delay — preserve it.
        self.regs.write("DFI_TUNING", rmw=True, rddata_delay=rddata_delay & 0xF)
        self._rddata_delay = rddata_delay & 0xF
        self._warn_off_diagonal()

    # Read-path diagonal. A joint (t_rddata_en x rddata_delay) board sweep found
    # every clean pair on `rddata_delay = t_rddata_en + 1` at 75 MHz: the
    # a7ddrphy's data-vs-valid offset is fixed PER CLOCK PLAN (1 there, 0 at
    # 100 MHz -- read_path_offset above), so ANY t_rddata_en works provided
    # the delay tracks it. Two host paths deliberately sit on different points of
    # that line -- `init` at 6/7, `char` at 1/2 -- and a 2026-09-28 A/B measured
    # the leveled eye at BOTH: 10 taps wide, bitslip 0, tap 4, identical. The
    # coarse pair and the fine eye are orthogonal, so the choice of point does
    # not cost margin (pumice ISSUE-015).
    #
    # What DOES cost is leaving the line. Changing one knob without the other
    # puts the capture window off the data, and the failure mode is the bad one:
    # on 2026-09-21 a stale pair read healthy BANDWIDTH while every cell failed
    # its integrity check. So the invariant is checked wherever both are known,
    # rather than trusting two files to be edited together.
    _rddata_delay = None
    _t_rddata_en = None

    def _warn_off_diagonal(self) -> None:
        en, dly = self._t_rddata_en, self._rddata_delay
        if en is None or dly is None:
            return
        want = en + self.read_path_expected_offset()
        if dly != want:
            mhz = self.clk_mhz()
            print(f"[read-path] WARNING: t_rddata_en={en} with rddata_delay={dly} "
                  f"is OFF the measured clean diagonal for this clock plan "
                  f"(rddata_delay should be {want}: offset {want - en} at "
                  f"{f'{mhz:.2f}' if mhz else 'an unknown'} MHz). Every clean pair "
                  f"found by the joint board sweeps is on that line. An "
                  f"off-diagonal pair can read plausible bandwidth while "
                  f"corrupting data -- check integrity, not just throughput "
                  f"(pumice ISSUE-015, granite ISSUE-002).", flush=True)

    def get_dfi_rddata_delay(self) -> int:
        return self.regs.field("DFI_TUNING", "rddata_delay")

    # ----- Controller runtime knobs -- delegate to the Pumice device -------
    # These all live on the pumice controller CSR; the `Pumice` device
    # (pumice_device.py) owns the single by-name implementation. The driver
    # keeps these thin wrappers so existing callers (pumice_master / pumice_char)
    # are unchanged; `self.pumice.<op>` is equivalent.
    def set_dfi_phase(self, rd_phase: int, wr_phase: int = 0,
                      gear_ratio=None, bl=None, row_phase=None) -> None:
        # bl = JEDEC burst length (device beats), the single source of truth for
        # the sub-DFI-word framing (task #146). None => preserve the CSR reset.
        # row_phase: the non-column command phase (TASK-047 dual issue).
        self.pumice.set_dfi_phase(rd_phase, wr_phase, gear_ratio=gear_ratio,
                                  bl=bl, row_phase=row_phase)

    def get_dfi_phase(self) -> tuple:
        return self.pumice.get_dfi_phase()

    def burst_cols(self) -> int:
        """One DRAM burst in column-address units = the bitstream's JEDEC BL
        (BUILD_CONFIG.dram_bl; see BOARD_BURST_COLS). The BOARD_* constant
        follows TEST_DRAM_BL, which only the sim sets, so on the board a BL8
        build was given bank_lsb for BL4 and bank_interleave striped every
        burst across two banks (memory-controllers MC-044 P6: 65,532 of
        65,532 beats mismatched). Falls back to BOARD_BURST_COLS."""
        try:
            bl = int(self.build_info()["dram_bl"])
            if bl in self._MR0_BL_FIELD:
                return bl
        except Exception:                                  # noqa: BLE001
            pass
        return max(1, self.BOARD_BURST_COLS)

    def set_addr_map_scheme(self, scheme: int) -> None:
        self.pumice.set_addr_map_scheme(scheme, burst_cols=self.burst_cols())

    def get_synth_scheme_mask(self) -> int:
        return self.pumice.get_synth_scheme_mask()

    def set_page_policy(self, policy: int) -> None:
        self.pumice.set_page_policy(policy)

    def set_page_mode(self, mode: int, tr_init: Optional[int] = None) -> None:
        self.pumice.set_page_mode(mode, tr_init=tr_init)

    def set_page_timeout_cfg(self, **kw: int) -> None:
        self.pumice.set_page_timeout_cfg(**kw)

    # set_page_adapt_cfg / set_page_access_cfg pass-throughs REMOVED
    # 2026-09-27 with paging modes 4 and 5 and the PAGE_ADAPT_CFG register.



    def set_sched_policy(self, **kw) -> None:
        """SCHED_POLICY: order_mode / age_thresh / row_sel / col_sel /
        access_pref / prio_sub / qos_en -- see Pumice.set_sched_policy."""
        self.pumice.set_sched_policy(**kw)

    def set_dir_mode(self, **kw) -> None:
        """SCHED_POLICY.dir_mode + SCHED_DIR_RP (granite, MC-024) -- see
        Pumice.set_dir_mode."""
        self.pumice.set_dir_mode(**kw)

    def set_sched_dir_starve(self, starve: int) -> None:
        """SCHED_DIR_STARVE.starve -- see Pumice.set_sched_dir_starve."""
        self.pumice.set_sched_dir_starve(starve)

    def set_sched_wr_batch_max(self, batch_max: int) -> None:
        """SCHED_WR_WM.wr_batch_max -- see Pumice.set_sched_wr_batch_max."""
        self.pumice.set_sched_wr_batch_max(batch_max)

    def set_refresh(self, **kw) -> None:
        """REF_CTRL: mode / postpone / pullin -- see Pumice.set_refresh."""
        self.pumice.set_refresh(**kw)

    def set_refresh_interval(self, t_refi: int) -> None:
        self.pumice.set_refresh_interval(t_refi)

    # ----- a7ddrphy calibration CSR (leveling knobs) ----------------------
    def phy_poke(self, knob: int, val: int = 1) -> None:
        """Write `val` to the a7ddrphy CSR word `knob` via the indirect
        passthrough (set ADDR + WDATA, then pulse CTRL). For strobe knobs
        (rdly_dq_inc etc.) the value is a 1-cycle pulse; pass val=1."""
        self.regs.write_word("PHY_CSR_ADDR",  knob & 0x3FF)
        self.regs.write_word("PHY_CSR_WDATA", val & 0xFFFFFFFF)
        self.regs.write("PHY_CSR_CTRL", pulse=1)

    def phy_peek(self, knob: int) -> int:
        """Read the a7ddrphy dat_r for CSR word `knob` (set ADDR, read RDATA)."""
        self.regs.write_word("PHY_CSR_ADDR", knob & 0x3FF)
        return self.regs.read("PHY_CSR_RDATA")

    # ----- Engine programming ---------------------------------------------
    def _program_engine(self, pfx: str, *, start_addr, stride_0, stride_1,
                        wrap_mask_0, wrap_mask_1, burst_len, txn_count, gap,
                        axi_id, id_mode, axi_size, axi_burst, data_mode,
                        lfsr_seed, hash_seed0, hash_seed1, hash_seed2,
                        max_outstanding: int = 0,
                        idx1_shift: int = 0, addr_lfsr: bool = False,
                        idx1_bit: bool = False, gap_sweep: bool = False,
                        gen: int = 0) -> None:
        """Stage one generator's config by name (pfx = WR|RD, gen = 0..7).

        `idx1_bit` / `gap_sweep` (pumice TASK-060): with idx1_bit, dimension 1
        is the SINGLE bit idx1_shift of the transaction index and dimension 0
        the index with that bit removed, so stride_1 toggles every 2^k
        transactions while stride_0 keeps walking (stride_0 = a DRAM burst,
        stride_1 = half a burst, k = 3: the low halves of eight bursts, then
        their high halves, then the next eight). gap_sweep makes the idle gap
        after burst n `gap + (n mod 8)`, saturating, so the inter-burst delay
        walks 0..7 above the base and repeats.

        `idx1_shift` / `addr_lfsr` (TASK-049) shape the address index before
        the two-dimensional generator: idx1_shift = k feeds the index's low k
        bits to dimension 0 (stride_0 / wrap_mask_0) and the rest to
        dimension 1 (stride_1 / wrap_mask_1); 0 is the legacy one-dimensional
        walk. addr_lfsr replaces the transaction counter with a 16-bit LFSR
        seeded from lfsr_seed, so the walk is pseudo-random inside the wrap
        region; a reader with the same seed reads what the writer wrote, and
        repeated addresses validate only with data_mode (address hash).

        Staging only -- this does NOT start anything. Launch is :meth:`go`,
        which starts every selected generator on one cycle. The two are
        separate because staging takes many bus transactions and launching
        must not: a per-generator start would leave generator 0 running for
        however long it took to program generator 7.

        `max_outstanding` caps this generator's bursts in flight. 0 means "as
        built" (GEN_MAX_OUTSTANDING, 32 on the current bitstream) and is the
        reset value, so a script that never passes it behaves as before. This
        is the sweep axis for bandwidth against outstanding transactions: one
        bitstream walks the whole curve. Values above the built ceiling
        saturate at it in RTL rather than wrapping, so a too-large request
        shows up as a flat tail on the curve rather than as a bogus low point.
        """
        if not 0 <= gen < self.num_gen:
            raise IndexError(
                f"generator {gen} out of range 0..{self.num_gen - 1}. The "
                f"array is sized to the device's bank count; read gen_config() "
                f"to see what this bitstream was actually built with.")
        q = getattr(self, "burst_len_multiple", 1)
        if q > 1 and (burst_len == 0 or burst_len % q != 0):
            raise ValueError(
                f"{pfx} burst_len={burst_len} must be a nonzero multiple of the "
                f"DRAM-burst quantum ({q} AXI beats/DRAM burst): one AXI burst "
                f"must map to an integer number of DRAM bursts, else the HW "
                f"SLVERRs / partial-transfers. Use a multiple of {q}, or set "
                f"driver.burst_len_multiple=1 to disable this guard.")
        r = self.chargen
        n = f"{pfx}_GEN{gen}"
        r.write_word(f"{n}_START_ADDR",  start_addr)
        r.write_word(f"{n}_STRIDE_0",    stride_0 & 0xFFFFFF)
        r.write_word(f"{n}_STRIDE_1",    stride_1 & 0xFFFFFF)
        r.write_word(f"{n}_WRAP_MASK_0", wrap_mask_0)
        r.write_word(f"{n}_WRAP_MASK_1", wrap_mask_1)
        r.write(f"{n}_BLEN_TXN", burst_len=burst_len, txn_count=txn_count, gap=gap)
        r.write(f"{n}_AXI_ATTR", axi_id=axi_id, id_mode=id_mode,
                axi_size=axi_size, axi_burst=axi_burst,
                data_mode=1 if data_mode else 0,
                max_outstanding=max_outstanding & 0x3F,
                idx1_shift=idx1_shift & 0xF, addr_lfsr=1 if addr_lfsr else 0,
                idx1_bit=1 if idx1_bit else 0, gap_sweep=1 if gap_sweep else 0)
        r.write_word(f"{n}_LFSR_SEED",  lfsr_seed)
        r.write_word(f"{n}_HASH_SEED0", hash_seed0)
        r.write_word(f"{n}_HASH_SEED1", hash_seed1)
        r.write_word(f"{n}_HASH_SEED2", hash_seed2)

    def program_wr_engine(self, *,
                          start_addr:    int,
                          burst_len:     int = 8,
                          txn_count:     int = 1024,
                          stride_0:      int = 0,
                          stride_1:      int = 0,
                          wrap_mask_0:   int = 0,
                          wrap_mask_1:   int = 0,
                          gap:           int = 0,
                          axi_id:        int = 0,
                          id_mode:       int = ID_MODE_FIXED,
                          axi_size:      int = AXI_SIZE_8,
                          axi_burst:     int = AXI_BURST_INCR,
                          data_mode:     bool = False,
                          lfsr_seed:     int = 0xDEADBEEF,
                          hash_seed0:    int = 0,
                          hash_seed1:    int = 0,
                          hash_seed2:    int = 0,
                          max_outstanding: int = 0,
                          idx1_shift:    int = 0,
                          addr_lfsr:     bool = False,
                          idx1_bit:      bool = False,
                          gap_sweep:     bool = False,
                          gen:           int = 0) -> None:
        self._program_engine(
            "WR", gen=gen,
            start_addr=start_addr, stride_0=stride_0, stride_1=stride_1,
            wrap_mask_0=wrap_mask_0, wrap_mask_1=wrap_mask_1,
            burst_len=burst_len, txn_count=txn_count, gap=gap,
            axi_id=axi_id, id_mode=id_mode, axi_size=axi_size,
            axi_burst=axi_burst, data_mode=data_mode, lfsr_seed=lfsr_seed,
            hash_seed0=hash_seed0, hash_seed1=hash_seed1, hash_seed2=hash_seed2,
            max_outstanding=max_outstanding,
            idx1_shift=idx1_shift, addr_lfsr=addr_lfsr,
            idx1_bit=idx1_bit, gap_sweep=gap_sweep)

    def program_rd_engine(self, *,
                          start_addr:    int,
                          burst_len:     int = 8,
                          txn_count:     int = 1024,
                          stride_0:      int = 0,
                          stride_1:      int = 0,
                          wrap_mask_0:   int = 0,
                          wrap_mask_1:   int = 0,
                          gap:           int = 0,
                          axi_id:        int = 0,
                          id_mode:       int = ID_MODE_FIXED,
                          axi_size:      int = AXI_SIZE_8,
                          axi_burst:     int = AXI_BURST_INCR,
                          data_mode:     bool = False,
                          lfsr_seed:     int = 0xDEADBEEF,
                          hash_seed0:    int = 0,
                          hash_seed1:    int = 0,
                          hash_seed2:    int = 0,
                          max_outstanding: int = 0,
                          idx1_shift:    int = 0,
                          addr_lfsr:     bool = False,
                          idx1_bit:      bool = False,
                          gap_sweep:     bool = False,
                          gen:           int = 0) -> None:
        self._program_engine(
            "RD", gen=gen,
            start_addr=start_addr, stride_0=stride_0, stride_1=stride_1,
            wrap_mask_0=wrap_mask_0, wrap_mask_1=wrap_mask_1,
            burst_len=burst_len, txn_count=txn_count, gap=gap,
            axi_id=axi_id, id_mode=id_mode, axi_size=axi_size,
            axi_burst=axi_burst, data_mode=data_mode, lfsr_seed=lfsr_seed,
            hash_seed0=hash_seed0, hash_seed1=hash_seed1, hash_seed2=hash_seed2,
            max_outstanding=max_outstanding,
            idx1_shift=idx1_shift, addr_lfsr=addr_lfsr,
            idx1_bit=idx1_bit, gap_sweep=gap_sweep)

    # ----- Run control -----------------------------------------------------
    # Launch is one write to GO in chargen_regs, not the harness CTRL bits
    # (which are retired). Every generator selected in that write starts on the
    # same cycle. The single-generator methods keep their old names and shape so
    # existing bring-up scripts read unchanged; they simply select generator 0.

    def go(self, wr_mask: int = 0, rd_mask: int = 0) -> None:
        """Start the selected generators -- one write, one start edge.

        Masks are bit-per-generator: 0x01 is generator 0, 0xFF is all eight.
        Staging every generator first and then launching them together is the
        whole reason GO exists as one register; a per-generator start puts the
        first generator minutes ahead of the last over a UART, which is how a
        measurement window ends up describing mostly idle time.
        """
        limit = 1 << self.num_gen
        if not 0 <= wr_mask < limit:
            raise ValueError(f"wr_mask 0x{wr_mask:X} exceeds {self.num_gen} generators")
        if not 0 <= rd_mask < limit:
            raise ValueError(f"rd_mask 0x{rd_mask:X} exceeds {self.num_gen} generators")
        fields = {}
        for i in range(self.num_gen):
            if wr_mask >> i & 1:
                fields[f"wr_go{i}"] = 1
            if rd_mask >> i & 1:
                fields[f"rd_go{i}"] = 1
        if not fields:
            return
        # One register write: the bits are separate FIELDS only because
        # singlepulse must be one bit wide, not because they are separate
        # events.
        self.chargen.write("GO", **fields)
        if rd_mask:
            # The readers this run's integrity is judged over (ISSUE-013).
            # Every char cell launches its readers in ONE GO and then reads
            # the counters, so the last read launch is exactly the cell's
            # reader set -- no per-cell reset for a caller to forget.
            self.last_rd_mask = rd_mask

    def set_ref_align(self, offset: Optional[int]) -> None:
        """Refresh alignment (memory-controllers MC-025, chargen REF_ALIGN).

        offset = N: every launch reloads the controller's tREFI countdown N
        mc_clk cycles later, so refresh lands at the same cycle relative to
        the first transaction on every run (granite only; other controllers
        leave the pulse unconnected). None: alignment off.
        """
        if offset is None:
            self.chargen.write("REF_ALIGN", en=0, offset=0)
            return
        if not 0 <= offset <= 0xFFFF:
            raise ValueError(f"REF_ALIGN offset {offset} outside 0..65535")
        self.chargen.write("REF_ALIGN", en=1, offset=offset)

    def set_pair_gate(self, depth: Optional[int], copy: int = 8) -> None:
        """Write-back pair gate (memory-controllers MC-054, chargen PAIR_GATE).

        depth = N: RD generator 1 (refills) and WR generator 0 (victims) are
        coupled as a victim buffer of N slots whose copy engine takes `copy`
        cycles a victim (char_pair_gate). None: the generators run free. Write
        it only while the generators are idle. The write is read back: a
        bitstream built before PAIR_GATE existed would otherwise run the cell
        uncoupled and say nothing.
        """
        if depth is None:
            self.chargen.write("PAIR_GATE", en=0)
            return
        if not 1 <= depth <= 15 or not 0 <= copy <= 0xFF:
            raise ValueError(f"PAIR_GATE depth {depth} (1..15) / copy {copy} (0..255) out of range")
        self.chargen.write("PAIR_GATE", en=1, depth=depth, copy=copy)
        got = self.chargen.read("PAIR_GATE")
        want = 1 | (depth << 4) | (copy << 8)
        if (int(got) & 0xFFFF) != want:
            raise RuntimeError(f"PAIR_GATE read back {int(got):#x}, wrote {want:#x}: "
                               f"this bitstream predates the pair gate")

    def start_wr(self, mask: int = 0x01) -> None:
        self.go(wr_mask=mask)

    def start_rd(self, mask: int = 0x01) -> None:
        # Reads before a7ddrphy read leveling are garbage on hardware: the PHY
        # power-on tap/bitslip state is out-of-eye and leveling is volatile
        # (lost on every reprogram / power cycle). Leveling's own test reads
        # suppress this via _leveling_active; a finished leveling records
        # _phy_leveled_result on the driver. Warn once per connection.
        if (callable(getattr(self, "phy_poke", None))
                and getattr(self, "phy_leveling", True)
                and getattr(self, "_phy_leveled_result", None) is None
                and not getattr(self, "_leveling_active", False)
                and not getattr(self, "_rd_unleveled_warned", False)):
            self._rd_unleveled_warned = True
            print("WARNING: start_rd before a7ddrphy read leveling -- read "
                  "data will be invalid on hardware (run pumice_master.py "
                  "--level-only, or ensure_leveled(), first)", file=sys.stderr)
        self.go(rd_mask=mask)

    def start_both(self, wr_mask: int = 0x01, rd_mask: int = 0x01) -> None:
        self.go(wr_mask=wr_mask, rd_mask=rd_mask)

    def sync_gen_config(self) -> Dict[str, int]:
        """Read the built generator count off the board and adopt it.

        Returns the gen_config dict. Callers that program more than one
        generator MUST call this first: `num_gen` is only a default, and
        programming a generator the bitstream does not have raises rather
        than silently measuring something else.
        """
        cfg = self.gen_config()
        self.num_gen = min(cfg["num_wr_gen"], cfg["num_rd_gen"])
        return cfg

    def gen_config(self) -> Dict[str, int]:
        """Generator array shape as BUILT, read from the board.

        Worth reading rather than assuming: the count the host programs and the
        count that was synthesized are different numbers, and when they
        disagree the run measures something other than what it reports.
        """
        v = self.chargen.read("GEN_CONFIG")
        f = self.chargen.field
        return {
            "num_wr_gen": f("GEN_CONFIG", "num_wr_gen", v),
            "num_rd_gen": f("GEN_CONFIG", "num_rd_gen", v),
            "num_banks":  f("GEN_CONFIG", "num_banks",  v),
        }

    def gen_done(self) -> Tuple[int, int]:
        """(wr_done_mask, rd_done_mask) -- one read instead of sixteen."""
        v = self.chargen.read("DONE")
        f = self.chargen.field
        return f("DONE", "wr_done", v), f("DONE", "rd_done", v)

    def gen_errors(self) -> Tuple[int, int]:
        """(writer bresp-error mask, reader any-error mask)."""
        v = self.chargen.read("ERRORS")
        f = self.chargen.field
        return f("ERRORS", "wr_bresp_error", v), f("ERRORS", "rd_any_error", v)

    def status(self) -> Status:
        f = self.regs.field
        s = self.regs.read("STATUS")
        return Status(
            wr_done        = bool(f("STATUS", "wr_done", s)),
            rd_done        = bool(f("STATUS", "rd_done", s)),
            wr_error       = bool(f("STATUS", "wr_error", s)),
            rd_error       = bool(f("STATUS", "rd_error", s)),
            any_error      = bool(f("STATUS", "any_error", s)),
            dbg_clear_busy = bool(f("STATUS", "dbg_clear_busy", s)),
            init_done      = bool(f("STATUS", "init_done", s)),
            init_fail      = bool(f("STATUS", "init_fail", s)),
        )

    def wait_done(self, timeout_s: float = 30.0,
                  poll_interval_s: float = 0.05) -> Status:
        """Poll STATUS until both engines report done or timeout expires."""
        deadline = time.monotonic() + timeout_s
        while time.monotonic() < deadline:
            s = self.status()
            if s.any_error:
                raise RuntimeError(
                    f"engine reported error mid-run: wr={s.wr_error} "
                    f"rd={s.rd_error}"
                )
            if s.wr_done and s.rd_done:
                return s
            time.sleep(poll_interval_s)
        raise TimeoutError(
            f"engines did not complete within {timeout_s} s: "
            f"wr_done={s.wr_done} rd_done={s.rd_done}"
        )

    # ----- Result readback -------------------------------------------------
    def crc(self, gen: int = 0) -> Tuple[int, int, bool, bool]:
        """Return (expected, actual, match, both_valid) for one matched pair.

        Reads the pair's own CRC registers in chargen_regs. harness_csr's old
        CRC_EXPECTED / CRC_ACTUAL are retired and read 0 -- with eight pairs a
        single pair of registers described nothing.
        """
        exp = self.chargen.read(f"WR_GEN{gen}_EXPECTED_CRC")
        act = self.chargen.read(f"RD_GEN{gen}_ACTUAL_CRC")
        wr_st = self.chargen.read(f"WR_GEN{gen}_STATUS")
        rd_st = self.chargen.read(f"RD_GEN{gen}_STATUS")
        valid = bool(self.chargen.field(f"WR_GEN{gen}_STATUS", "crc_valid", wr_st)
                     and self.chargen.field(f"RD_GEN{gen}_STATUS", "crc_valid", rd_st))
        return exp, act, (exp == act and valid), valid

    def crc_all(self) -> Dict[int, Tuple[int, int, bool, bool]]:
        """Every pair's CRC, keyed by generator index.

        The single-pair `crc()` cannot answer "did the run pass" once more than
        one pair is launched, and a caller that checks only pair 0 will report
        a clean run while seven others corrupted.
        """
        return {g: self.crc(g) for g in range(self.num_gen)}

    def run_crc_match(self) -> bool:
        """Whole-run integrity, as the hardware itself computes it.

        This is harness_csr's CRC_MATCH bit, which the macro drives from a
        comparison of every LAUNCHED pair -- so it covers the pairs that
        actually ran and no others, and it does not depend on the host
        knowing which those were.
        """
        m = self.regs.read("CRC_MATCH")
        return bool(self.regs.field("CRC_MATCH", "match", m))

    #: Readers launched by the most recent GO that launched any (see go()).
    #: A class default so drivers that borrow these methods without running
    #: this __init__ (gabbro) start from "none launched".
    last_rd_mask: int = 0

    def launched_readers(self, mask: Optional[int] = None) -> List[int]:
        """Generator indices to judge a read over: `mask` if given, else the
        last read launch. Nothing launched through go() (a bring-up script
        poking GO itself) falls back to reader 0, the old behaviour."""
        m = self.last_rd_mask if mask is None else mask
        if not m:
            m = 0x1
        return [g for g in range(m.bit_length()) if m >> g & 1]

    def beats_mismatched(self, gen: Optional[int] = None) -> int:
        """Mismatching R beats: reader `gen`, or -- the default -- the SUM over
        every reader the last read launch started (memory-controllers
        ISSUE-013; this used to default to reader 0 alone)."""
        if gen is not None:
            return self.chargen.read(f"RD_GEN{gen}_BEATS_MISM")
        return sum(self.chargen.read(f"RD_GEN{g}_BEATS_MISM")
                   for g in self.launched_readers())

    def read_integrity(self, mask: Optional[int] = None) -> ReadIntegrity:
        """Per-reader mismatch counts and error flags over every launched
        reader (or `mask`). Two reads per reader: BEATS_MISM and STATUS."""
        per_gen, data_m, rresp_m, stray_m = [], 0, 0, 0
        for g in self.launched_readers(mask):
            per_gen.append((g, self.chargen.read(f"RD_GEN{g}_BEATS_MISM")))
            name = f"RD_GEN{g}_STATUS"
            st = self.chargen.read(name)
            f = self.chargen.field
            data_m |= (1 << g) if f(name, "data_error", st) else 0
            rresp_m |= (1 << g) if f(name, "rresp_error", st) else 0
            stray_m |= (1 << g) if f(name, "stray_beat_error", st) else 0
        m = sum(1 << g for g, _ in per_gen)
        return ReadIntegrity(mask=m, per_gen=tuple(per_gen), data_error_mask=data_m,
                             rresp_error_mask=rresp_m, stray_error_mask=stray_m)

    def stray_beats(self, gen: int = 0) -> int:
        """Extra R beats (no outstanding AR) counted by reader `gen`."""
        return self.chargen.read(f"RD_GEN{gen}_STRAY_BEATS")

    # ----- Timer -----------------------------------------------------------
    def timer_clear(self) -> None:
        self.regs.write("TIMER_CTRL", clear=1)

    def set_timer_expected_beats(self, n: int) -> None:
        self.regs.write_word("TIMER_EXP_BEATS", n & 0xFFFFFFFF)

    def timer(self) -> TimerState:
        st = self.regs.read("TIMER_STATUS")
        return TimerState(
            done    = bool(self.regs.field("TIMER_STATUS", "done", st)),
            running = bool(self.regs.field("TIMER_STATUS", "running", st)),
            passed  = bool(self.regs.field("TIMER_STATUS", "pass", st)),
            cycles  = self._rd64("TIMER_CYCLES_LO", "TIMER_CYCLES_HI"),
            r_first = self._rd64("TIMER_R_FIRST_LO", "TIMER_R_FIRST_HI"),
            r_last  = self._rd64("TIMER_R_LAST_LO",  "TIMER_R_LAST_HI"),
            w_first = self._rd64("TIMER_W_FIRST_LO", "TIMER_W_FIRST_HI"),
            w_last  = self._rd64("TIMER_W_LAST_LO",  "TIMER_W_LAST_HI"),
        )

    # ----- Response-delay knobs (currently unwired on the RTL side; see
    #        harness_csr comment at 0x3C — kept here so a follow-up that
    #        instantiates axi_response_delay has the API in place). ----
    def set_resp_delay(self, rd_cycles: int, wr_cycles: int) -> None:
        self.regs.write("RESP_DELAY",
                        rd_delay=rd_cycles & 0xFFFF,
                        wr_delay=wr_cycles & 0xFFFF)

    # ----- Perf: bus meters -----------------------------------------------
    def perf_meters(self) -> Dict[str, MeterCounts]:
        r = self.regs.read
        rd = MeterCounts(prod=r("OBS_RD_PROD"), bp=r("OBS_RD_BP"),
                         starv=r("OBS_RD_STARV"), idle=r("OBS_RD_IDLE"))
        wr = MeterCounts(prod=r("OBS_WR_PROD"), bp=r("OBS_WR_BP"),
                         starv=r("OBS_WR_STARV"), idle=r("OBS_WR_IDLE"))
        return {"rd": rd, "wr": wr}

    # ----- Perf: latency histograms ---------------------------------------
    def _write_hist_sel(self, bus: int, metric: int, bin_idx: int,
                        stat: int = HIST_STAT_COUNT) -> None:
        self.regs.write("OBS_HIST_SEL",
                        bus=bus & 1, metric=metric & 1, bin=bin_idx & 0xF,
                        stat=stat & 0x7)

    def perf_hist_stats(self, bus: int, metric: int = HIST_METRIC_0
                        ) -> Optional[LatStats]:
        """Exact latency sum/min/max for one metric, or None when the loaded
        build does not keep them (its stat reads are 0 although the metric
        holds samples). An empty window returns total 0 and zeros."""
        def stat(sel: int) -> int:
            self._write_hist_sel(bus, metric, 0, sel)
            return self.regs.read("OBS_HIST_COUNT")
        lo, hi = stat(HIST_STAT_SUM_LO), stat(HIST_STAT_SUM_HI)
        lmin, lmax = stat(HIST_STAT_MIN), stat(HIST_STAT_MAX)
        total = self.regs.read("OBS_HIST_TOTAL")
        self._write_hist_sel(bus, metric, 0)
        if total == 0:
            return LatStats(total=0, sum=0, min=0, max=0)
        if lmax == 0:
            return None
        return LatStats(total=total, sum=(hi << 32) | lo, min=lmin, max=lmax)

    def perf_hist_bin(self, bus: int, metric: int, bin_idx: int
                      ) -> Tuple[int, int]:
        """Return (count, total) for the requested bin.

        `bus`     = HIST_BUS_RD or HIST_BUS_WR
        `metric`  = HIST_METRIC_0 (AR->firstR / AW->B) or HIST_METRIC_1
                    (AR->RLAST; WR side ignores)
        `bin_idx` = 0..15 (log2 latency bin b covers [2^b, 2^(b+1)) cycles)
        """
        self._write_hist_sel(bus, metric, bin_idx)
        return self.regs.read("OBS_HIST_COUNT"), self.regs.read("OBS_HIST_TOTAL")

    def perf_hist_dump(self, bus: int, metric: int = HIST_METRIC_0
                       ) -> Tuple[List[int], int]:
        """Sweep all 16 bins for one metric. Returns (counts[16], total).

        The total is read from the last bin's `perf_hist_bin` -- it is the
        same value across every bin readout, so we take one at the end.
        """
        counts = []
        total  = 0
        for b in range(16):
            c, t = self.perf_hist_bin(bus, metric, b)
            counts.append(c)
            total = t
        return counts, total

    # ----- debug_sram trace ring pointer ----------------------------------
    def dbg_wr_ptr(self) -> int:
        """Words written to debug_sram since last clear."""
        return self.regs.read("DBG_WR_PTR")

    def dbg_overflow(self) -> bool:
        return bool(self.regs.field("DBG_OVERFLOW", "overflow"))


def _fpga_bin() -> str:
    """The shared board/UART layer, for callers who run these host tools
    without sourcing env_python.

    Delegates to `pumice_env.fpga_bin()` rather than repeating the search. This
    file used to carry its own copy keyed on the literal path `fpga/bin`; when
    the layer moved, the copy broke independently of the original, which is the
    whole argument against a second implementation.
    """
    here = os.path.dirname(os.path.abspath(__file__))
    seq_bin = os.path.abspath(os.path.join(here, "..", "..", "bin"))
    if seq_bin not in sys.path:
        sys.path.insert(0, seq_bin)
    import pumice_env  # noqa: E402  (also sets up sys.path as a side effect)

    return pumice_env.fpga_bin()


def harness_probe():
    """Predicate that answers "is this link the pumice DDR2 char harness?".

    Reads BUILD_ID by name (never a hardcoded offset) and compares it to the
    'DDR2' magic. Exposed so board-aware callers can combine it with a
    USB-serial filter -- `Board.find_uart_port(probe=harness_probe())` -- which
    the bare port scan below cannot do.
    """
    def probe(link) -> bool:
        return DDR2CharDriver(bridge=link.bridge()).build_id() == \
            DDR2CharDriver.BUILD_ID_MAGIC
    return probe


def autodetect_port(baud: int = 115200, want: str = None) -> str:
    """Find the ttyUSB the pumice DDR2 char harness is on.

    The USB-UART re-enumerates across reboots/replugs, so never hardcode the
    port. Thin wrapper over the shared `uart_link.find_port` probe loop (which
    replaced four hand-rolled copies of this scan); the pumice-specific part is
    only `harness_probe()`. Kept as a module-level function because the host
    entrypoints (run_smoke, pumice_master, sweeps) all import it by this name.

    Prefer `Board.find_uart_port(probe=harness_probe())` in new code: it also
    narrows to one board's ports by USB serial, which matters when the Nexys A7
    and the Genesys 2 are both attached.
    """
    if _fpga_bin() not in sys.path:
        sys.path.insert(0, _fpga_bin())
    from uart_link import find_port  # noqa: E402

    return find_port(probe=harness_probe(), want=want, baudrate=baud,
                     label="pumice DDR2 char harness")


# =============================================================================
# Quick CLI for one-shot smoke reads (dump_status.py style)
# =============================================================================
def _cli() -> None:
    import argparse
    p = argparse.ArgumentParser(description=__doc__.strip().splitlines()[0])
    p.add_argument("--port", default="auto")
    p.add_argument("--baud", type=int, default=115200)
    args = p.parse_args()

    args.port = autodetect_port(args.baud, want=args.port)
    d = DDR2CharDriver(port=args.port, baudrate=args.baud)
    bid = d.build_id()
    print(f"BUILD_ID    = 0x{bid:08X} ({'ok' if bid == d.BUILD_ID_MAGIC else 'MISMATCH'})")
    s = d.status()
    print(f"STATUS      = {s}")
    tm = d.timer()
    print(f"TIMER       = done={tm.done} running={tm.running} pass={tm.passed}")
    print(f"TIMER_CYCLES= {tm.cycles}")
    exp, act, match, valid = d.crc()
    print(f"CRC         = exp=0x{exp:08X} act=0x{act:08X} match={match} valid={valid}")
    print(f"BEATS_MISM  = {d.beats_mismatched()}")
    m = d.perf_meters()
    print(f"WR meter    = prod={m['wr'].prod} bp={m['wr'].bp} "
          f"starv={m['wr'].starv} idle={m['wr'].idle} "
          f"util={m['wr'].utilisation():.1%}")
    print(f"RD meter    = prod={m['rd'].prod} bp={m['rd'].bp} "
          f"starv={m['rd'].starv} idle={m['rd'].idle} "
          f"util={m['rd'].utilisation():.1%}")


if __name__ == "__main__":
    _cli()

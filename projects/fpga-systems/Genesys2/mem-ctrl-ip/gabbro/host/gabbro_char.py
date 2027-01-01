# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2024-2026 sean galloway
"""Host driver + bring-up program for the gabbro DDR3 harness on the Genesys 2.

ONE program, two transports: `smoke()` is what `host_smoke.py` runs over the
board's UART and what dv/tests/test_gabbro_char_uart.py runs over the cocotb
UART channel (UARTAxiBridge(channel=...)). Every register is reached BY NAME
through a generated regmap: harness_csr and chargen_regs (shared framework) and
gabbro_csr (the controller).

The driver is scoria's DDR3CharDriver (board lock, UART bridge, DDR3
delegations) with the controller swapped for gabbro's. The harness_csr /
chargen_regs half that pumice_char's char profiles drive -- engine programs,
the characterization timer, bus meters, latency histograms, status -- is
BORROWED BY REFERENCE from ddr2_char.DDR2CharDriver, imported unmodified: those
methods touch only the two shared mem_char_framework blocks, whose register
names are identical on both harnesses, so granite and gabbro run the same code
for every measurement. ddr3_char's by-name readers that pass "REG.field" as a
register name (sync_gen_config, status, soft_reset) are overridden here;
scoria's file is not touched.

THE CHAR PROFILES (gabbro_char_profiles.py) run pumice_char's run_profile /
ControllerConfig unmodified. Where pumice_char speaks DDR2 the driver
translates, and says so in the log once per run:
  * set_controller_cfg / set_dfi_phase / set_dfi_cmd_delay (the a7ddrphy
    tuple) -> the k7ddrphy alignment derived from BUILD_CLK_HZ, including
    gabbro's PHY_TIMING.t_phy_wrdata = 1 and odt_static = 1;
  * set_jedec_timings(<DDR2 alignment kwargs>) -> the DDR3 TIMINGS_* derived
    from BUILD_CLK_HZ (gabbro_device.ddr3_timings_mc_cycles);
  * an engine program with 8-byte beats (the window families' builders are
    written for the 64-bit DDR2 port) -> the same bytes in full beats of the
    port the bitstream was built with (BUILD_DATA_CFG.axi_data_width: 32 B on
    the 256-bit board build, 16 B on a 128-bit one).
  * the row lane (gabbro TASK-001): pumice_char's ControllerConfig only turns
    it on by default for "granite" / "pumice", so for gabbro the driver
    supplies the SKU itself -- dual_issue None (no TEST_DUAL_ISSUE) programs
    SCHED_POLICY.dual_issue = 1, TEST_DUAL_ISSUE=0/1 wins. The row phase is
    gabbro's, not pumice_char's DDR2 default of 1: GABBRO_ROW_PHASE (0, every
    row command on phase 0 as the single-issue build places them, off the
    k7ddrphy's rd 2 / wr 3) unless TEST_ROW_PHASE names one. The JEDEC
    derivation is phase-exact on the row phase actually programmed.
DDR2-only knobs (the TEST_* a7ddrphy environment, a refresh mode) raise, never
silently skip.
"""
from __future__ import annotations

import os
import sys
from dataclasses import asdict, dataclass, field
from typing import Callable, Dict, Optional, Tuple

_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path:
    sys.path.insert(0, _HERE)

from gabbro_device import (  # noqa: E402  (sets up the scoria host path)
    GABBRO_REGMAP, Gabbro, PhyAlignment, ddr3_aux_timings,
    ddr3_timings_mc_cycles, k7ddrphy_alignment, k7ddrphy_rtw_floor)
from ddr3_char import (  # noqa: E402  (scoria/host, shared DDR3 harness driver)
    AXI_BURST_INCR, DDR3CharDriver, SCORIA_APB_BASE)
import ddr2_char as dc  # noqa: E402  (granite's host, imported unmodified)
from ddr2_char import DDR2CharDriver  # noqa: E402
from gabbro_perf import PerfTracker  # noqa: E402

#: ControllerConfig environment knobs that tune the DDR2 board's a7ddrphy
#: alignment or a granite / pumice-only field. gabbro derives its alignment
#: from the k7ddrphy and has no fast_rd_release field, so a run that sets one
#: of these is asking for something gabbro cannot do. (TEST_DUAL_ISSUE and
#: TEST_ROW_PHASE are gabbro's too since the row lane, gabbro TASK-001.)
_DDR2_ONLY_ENV = ("TEST_T_PHY_WRLAT", "TEST_T_RDDATA_EN", "TEST_RDDATA_DELAY",
                  "TEST_CMD_DELAY")

#: The row lane's SKU defaults on the Genesys2 (gabbro TASK-001): ON, with every
#: row command on DFI phase 0 -- the phase the single-issue build already used
#: (so the JEDEC derivation and the board-proven command placement are
#: unchanged), clear of the k7ddrphy's rd_phase 2 / wr_phase 3.
GABBRO_DUAL_ISSUE = True
GABBRO_ROW_PHASE = 0

#: Polls, not seconds: in simulation the clock only advances while a UART
#: transaction is in flight, so a wall-clock deadline measures the host's
#: load, not the design (granite ISSUE-003). On the board each poll is ~1 ms.
INIT_POLLS = 4000
ENGINE_POLLS = 4000


#: 8-byte (AxSIZE 3) programs: the beat the window families' builders
#: (perf_mixed_family) hard-code for the 64-bit DDR2 port.
_AXI_SIZE_DDR2_BEAT = dc.AXI_SIZE_8


class GabbroCharDriver(DDR3CharDriver):
    """DDR3CharDriver driving a gabbro controller (`self.ctrl`), with the
    shared-block surface pumice_char's char profiles use (see module doc)."""

    #: k7ddrphy leveling is host_level.py's (results/k7_leveling.json), applied
    #: before a run; pumice_char's a7ddrphy leveling must never touch this PHY.
    phy_leveling = False
    #: pumice_char reads this to pick the controller's SKU defaults. Its row-lane
    #: default only knows granite / pumice; gabbro's (on) is applied here, in
    #: set_dfi_phase / set_sched_policy (GABBRO_DUAL_ISSUE / GABBRO_ROW_PHASE).
    controller = "gabbro"
    #: pumice_char.measure_half_burst reads burst_len_multiple as 8-byte
    #: beats per DRAM burst: BL8 x 32-bit = 32 B = 4, so a half-burst transfer
    #: is 16 B -- a single narrow (AxSIZE 4) beat on the 256-bit board port,
    #: which the board build packs with mc_axi4_narrow_pack (NARROW_EN = 1);
    #: one full beat on a 128-bit build. gabbro's own engine guard does not
    #: use it (one beat is legal). Set in __init__, after DDR3CharDriver's,
    #: which writes 1.
    DDR2_BEATS_PER_DRAM_BURST = 4

    # ----- the shared-block surface, borrowed from DDR2CharDriver ----------
    # Each touches only harness_csr / chargen_regs (identical names on both
    # harnesses) through self.regs / self.chargen; borrowing the function
    # objects runs granite's exact code, no copy and no edit of ddr2_char.
    _rd64 = DDR2CharDriver._rd64
    build_info = DDR2CharDriver.build_info
    _clk_mhz_cache = None
    _clk_mhz_read = False
    clk_mhz = DDR2CharDriver.clk_mhz
    describe_build = DDR2CharDriver.describe_build
    freeze_trace = DDR2CharDriver.freeze_trace
    perf_meters = DDR2CharDriver.perf_meters
    _write_hist_sel = DDR2CharDriver._write_hist_sel
    perf_hist_stats = DDR2CharDriver.perf_hist_stats
    perf_hist_bin = DDR2CharDriver.perf_hist_bin
    perf_hist_dump = DDR2CharDriver.perf_hist_dump
    crc = DDR2CharDriver.crc
    beats_mismatched = DDR2CharDriver.beats_mismatched
    stray_beats = DDR2CharDriver.stray_beats
    # memory-controllers ISSUE-013: judge a read over EVERY launched reader.
    # go() is DDR2's (identical GO write to DDR3CharDriver's) because it also
    # records the launched-reader mask the integrity helpers read.
    go = DDR2CharDriver.go
    last_rd_mask = DDR2CharDriver.last_rd_mask
    launched_readers = DDR2CharDriver.launched_readers
    read_integrity = DDR2CharDriver.read_integrity
    gen_config = DDR2CharDriver.gen_config
    status = DDR2CharDriver.status          # harness STATUS (wait_engine reads it)
    set_ref_align = DDR2CharDriver.set_ref_align
    scratch = DDR2CharDriver.scratch

    # ----- the controller's PERF_* counters around every timed phase -------
    # pumice_char clears the harness timer right before it starts a phase's
    # engines and reads it back right after they finish; those two calls open
    # and close a PERF window (gabbro_perf), so every phase of every cell has
    # its counters beside its MB/s. A bitstream without the counters
    # (PERF_INFO.built 0) makes both no-ops.
    def timer_clear(self) -> None:
        DDR2CharDriver.timer_clear(self)
        self.perf.open()

    def timer(self):
        t = DDR2CharDriver.timer(self)
        self.perf.close()
        return t

    def start_wr(self, *a, **kw):
        self.perf.phase = "wr"
        return DDR2CharDriver.start_wr(self, *a, **kw)

    def start_both(self, *a, **kw):
        self.perf.phase = "both"
        return DDR2CharDriver.start_both(self, *a, **kw)

    def __init__(self, port: str = "/dev/ttyUSB0", baudrate: int = 115200,
                 timeout: float = 1.0, bridge=None,
                 board: Optional[str] = "genesys2",
                 env: Optional[Dict[str, str]] = None):
        """`env`: the TEST_* / JEDEC_* knobs this driver reads (default the
        process environment); a test hands its cell's knobs in explicitly."""
        super().__init__(port=port, baudrate=baudrate, timeout=timeout,
                         bridge=bridge, board=board)
        self.ctrl = Gabbro(self.bridge, "gabbro", regs_base=SCORIA_APB_BASE,
                           regmap_file=GABBRO_REGMAP)
        # ONE controller device under every name the shared host code uses:
        # ddr3_char's delegations (init_done, set_zq, wrlvl_*) target
        # self.scoria, pumice_char's config / telemetry target self.pumice.
        self.scoria = self.ctrl
        self.pumice = self.ctrl
        self.burst_len_multiple = self.DDR2_BEATS_PER_DRAM_BURST
        #: The PHY alignment the char flow programs; None = derive it from
        #: BUILD_CLK_HZ on first use (k7ddrphy_alignment).
        self.alignment: Optional[PhyAlignment] = None
        #: DFI_PHASE.row_phase as last programmed by set_dfi_phase (the reset 0
        #: until then): the JEDEC derivation is phase-exact on it.
        self.row_phase: int = GABBRO_ROW_PHASE
        self._said: set = set()
        self.env: Dict[str, str] = os.environ if env is None else env
        #: PERF_* windows, one per timed phase (gabbro_perf.PerfTracker)
        self.perf = PerfTracker(self.ctrl)

    def _say_once(self, key: str, msg: str) -> None:
        if key not in self._said:
            self._said.add(key)
            print(f"[gabbro] {msg}", file=sys.stderr, flush=True)

    # ----- build facts, read from the bitstream ----------------------------
    def clk_hz(self) -> int:
        return self.regs.read("BUILD_CLK_HZ")

    def axi_beat_bytes(self) -> int:
        """The host AXI beat of this bitstream (BUILD_DATA_CFG.axi_data_width
        / 8), read once per connection: an elaboration-time constant."""
        if getattr(self, "_beat_bytes_cache", None) is None:
            self._beat_bytes_cache = self.regs.field("BUILD_DATA_CFG", "axi_data_width") // 8
        return self._beat_bytes_cache

    def build(self) -> Dict[str, int]:
        """build_info(), read once per connection: elaboration-time constants
        of the bitstream (a soft reset cannot change them)."""
        if getattr(self, "_build_cache", None) is None:
            self._build_cache = self.build_info()
        return self._build_cache

    def dram_burst_bytes(self) -> int:
        """Bytes in one DRAM burst of this bitstream: BUILD_CONFIG.dram_bl x
        the device width, read off the build registers the way the DDR2
        driver (DDR2CharDriver.dram_burst_bytes) derives it. pumice_char's
        half-burst walk calls this on every driver since memory-controllers
        MC-044 P3; gabbro had no such method, so its half-burst profiles
        failed (test_gabbro_char_profiles[char_paths], AttributeError).
        No fallback: a bitstream whose build registers do not decode is an
        error, not a guess."""
        b = self.build()
        bl, dev = int(b["dram_bl"]), int(b["dram_device_width"])
        if bl not in (4, 8) or dev not in (8, 16, 32):
            raise ValueError(f"gabbro build registers give dram_bl={bl}, "
                             f"dram_device_width={dev}: not a DDR3 burst")
        return bl * dev // 8

    def geometry_fields(self) -> Dict[str, int]:
        """This bitstream's DRAM / port shape: rows / banks / data widths / BL
        from harness BUILD_*, the column width from gabbro's own ADDR_MAP.bank_lsb
        reset (= COL_WIDTH, the ROW_MAJOR map)."""
        b = self.build()
        dev_bytes = b["dram_device_width"] // 8
        return dict(col_width=self.ctrl.field_default("ADDR_MAP", "bank_lsb"),
                    bank_width=b["bank_width"], row_width=b["row_width"],
                    byte_offset=dev_bytes.bit_length() - 1,
                    axi_beat_bytes=b["axi_data_width"] // 8,
                    dram_burst_bytes=b["dram_bl"] * dev_bytes)

    # ----- ddr3_char readers that are wrong, corrected here ----------------
    def soft_reset(self) -> None:
        """harness CTRL.soft_reset (controller + engines + bridge; the UART and
        harness_csr survive), then drop the controller's write shadow, which
        the reset reverted. ddr3_char's version writes "CTRL.soft_reset" as a
        register name and fails before the bus is touched."""
        self.regs.write("CTRL", soft_reset=1)
        self.ctrl.invalidate_shadow()
        self.row_phase = self.ctrl.field_default("DFI_PHASE", "row_phase")

    def sync_gen_config(self) -> Dict[str, int]:
        """The generator array as BUILT (ddr3_char's version reads
        "GEN_CONFIG.num_wr_gen" as a register name, which the map rejects)."""
        cfg = self.gen_config()
        self.num_gen = min(cfg["num_wr_gen"], cfg["num_rd_gen"]) or 1
        cfg["num_gen"] = self.num_gen
        return cfg

    # ----- engines: DDR2CharDriver's field set, gabbro's port --------------
    def _program_engine(self, pfx: str, *, start_addr, burst_len, txn_count,
                        stride_0=0, stride_1=0, wrap_mask_0=0, wrap_mask_1=0,
                        gap=0, axi_id=0, id_mode=dc.ID_MODE_FIXED,
                        axi_size=None, axi_burst=AXI_BURST_INCR,
                        data_mode=False, lfsr_seed=0xDEADBEEF, hash_seed0=0,
                        hash_seed1=0, hash_seed2=0, max_outstanding=0,
                        idx1_shift=0, addr_lfsr=False, idx1_bit=False,
                        gap_sweep=False, gen=0) -> None:
        """Stage one generator by name, every AXI_ATTR field DDR2CharDriver
        programs (the window / half-burst walks need idx1_* / addr_lfsr /
        gap_sweep; ddr3_char's engine has none of them).

        axi_size None = the full beat of this bitstream's port.

        An 8-byte-beat program (AxSIZE 3 -- what perf_mixed_family builds for
        the 64-bit DDR2 port) is issued as the SAME BYTES in full beats of
        the port (B = axi_beat_bytes(): 32 on the 256-bit board build):
        burst_len divides by B / 8, every address and stride stays. A burst
        of k * B / 8 eight-byte beats from a B-aligned address is exactly k
        full beats; anything that is not (ragged length, misaligned) is
        refused rather than run as a narrow multi-beat burst."""
        if not 0 <= gen < self.num_gen:
            raise IndexError(f"generator {gen} out of range 0..{self.num_gen - 1}; "
                             f"call sync_gen_config() first")
        beat = self.axi_beat_bytes()
        full_size = beat.bit_length() - 1
        if axi_size is None:
            axi_size = full_size
        if axi_size == _AXI_SIZE_DDR2_BEAT and full_size > _AXI_SIZE_DDR2_BEAT:
            k = beat // 8
            aligned = all(v % beat == 0 for v in (start_addr, stride_0, stride_1))
            if burst_len % k or not aligned:
                raise ValueError(
                    f"{pfx} gen {gen}: an 8-byte-beat program (burst_len {burst_len}, "
                    f"start 0x{start_addr:X}, strides {stride_0}/{stride_1}) does not "
                    f"map onto gabbro's {beat}-byte beats")
            self._say_once("coalesce", f"8-byte-beat engine programs (the DDR2 window "
                           f"builders) are issued as the same bytes in {beat}-byte beats")
            burst_len, axi_size = burst_len // k, full_size
        if axi_size > full_size:
            raise ValueError(f"{pfx} gen {gen}: AxSIZE {axi_size} ({1 << axi_size} B) is "
                             f"wider than this bitstream's {beat}-byte port")
        r, n = self.chargen, f"{pfx}_GEN{gen}"
        r.write_word(f"{n}_START_ADDR", start_addr)
        r.write_word(f"{n}_STRIDE_0", stride_0 & 0xFFFFFF)
        r.write_word(f"{n}_STRIDE_1", stride_1 & 0xFFFFFF)
        r.write_word(f"{n}_WRAP_MASK_0", wrap_mask_0)
        r.write_word(f"{n}_WRAP_MASK_1", wrap_mask_1)
        r.write(f"{n}_BLEN_TXN", burst_len=burst_len, txn_count=txn_count, gap=gap)
        r.write(f"{n}_AXI_ATTR", axi_id=axi_id, id_mode=id_mode,
                axi_size=axi_size, axi_burst=axi_burst,
                data_mode=1 if data_mode else 0,
                max_outstanding=max_outstanding & 0x3F,
                idx1_shift=idx1_shift & 0xF, addr_lfsr=1 if addr_lfsr else 0,
                idx1_bit=1 if idx1_bit else 0, gap_sweep=1 if gap_sweep else 0)
        r.write_word(f"{n}_LFSR_SEED", lfsr_seed)
        r.write_word(f"{n}_HASH_SEED0", hash_seed0)
        r.write_word(f"{n}_HASH_SEED1", hash_seed1)
        r.write_word(f"{n}_HASH_SEED2", hash_seed2)

    def program_wr_engine(self, **kw) -> None:
        self._program_engine("WR", **kw)

    def program_rd_engine(self, **kw) -> None:
        self._program_engine("RD", **kw)

    def start_rd(self, mask: int = 0x01) -> None:
        self.perf.phase = "rd"
        self.go(rd_mask=mask)

    # ----- alignment --------------------------------------------------------
    def board_alignment(self) -> PhyAlignment:
        if self.alignment is None:
            self.alignment = k7ddrphy_alignment(self.clk_hz())
        return self.alignment

    def set_dfi_tuning(self, cmd_delay: int, rddata_delay: int) -> None:
        self.regs.write("DFI_TUNING", cmd_delay=cmd_delay,
                        rddata_delay=rddata_delay)

    def program_alignment(self, a: PhyAlignment) -> Dict[str, int]:
        self.set_dfi_tuning(a.cmd_delay, a.rddata_delay)
        self.ctrl.set_phy_alignment(a)
        rb = self.ctrl.phy_alignment_readback()
        rb["cmd_delay"] = self.regs.field("DFI_TUNING", "cmd_delay")
        rb["rddata_delay"] = self.regs.field("DFI_TUNING", "rddata_delay")
        want = {k: getattr(a, k) for k in rb}
        if rb != want:
            raise RuntimeError(f"alignment readback {rb} != programmed {want}")
        return rb

    def read_path_expected_offset(self) -> int:
        """rddata_delay - t_rddata_en: 0. The k7ddrphy places read data itself
        (valid is rddata_en through its own delay line)."""
        return 0

    # ----- pumice_char's a7ddrphy calls, translated -------------------------
    def _refuse_ddr2_env(self) -> None:
        bad = [k for k in _DDR2_ONLY_ENV if k in self.env]
        if self.env.get("TEST_FAST_RD", "1") == "0":
            bad.append("TEST_FAST_RD=0")
        if bad:
            raise ValueError(f"{bad} tune the DDR2 a7ddrphy / granite-only fields; "
                             f"gabbro derives its k7ddrphy alignment from BUILD_CLK_HZ "
                             f"and has no fast_rd_release field. Unset them.")

    def set_controller_cfg(self, memtype: int = 0, t_phy_wrlat: int = 0,
                           t_rddata_en: int = 0, rd_in_order: bool = False,
                           rddata_delay: Optional[int] = None) -> None:
        """pumice_char sends the DDR2 board's a7ddrphy tuple (memtype DDR2,
        t_phy_wrlat / t_rddata_en / rddata_delay). gabbro is DDR3-only
        (PHY_TIMING.memtype is read-only 0 = DDR3) and its alignment is the
        k7ddrphy's, derived from BUILD_CLK_HZ: that is what gets programmed,
        every config, with PHY_TIMING.t_phy_wrdata / odt_static."""
        self._refuse_ddr2_env()
        a = self.board_alignment()
        self._say_once("align", f"DDR2 PHY tuple (memtype {memtype}, wrlat "
                       f"{t_phy_wrlat}, rden {t_rddata_en}, rddata_delay {rddata_delay}) "
                       f"replaced by the k7ddrphy alignment at {self.clk_hz() / 1e6:.2f} "
                       f"MHz: {Gabbro.describe(a)}")
        self.program_alignment(a)

    def gabbro_row_phase(self) -> int:
        """The row phase this run programs: TEST_ROW_PHASE if set, else the
        SKU's GABBRO_ROW_PHASE. pumice_char's own default (1) is the DDR2
        a7ddrphy board's, where the columns sit on phase 0; it is not used."""
        if "TEST_ROW_PHASE" in self.env:
            return int(self.env["TEST_ROW_PHASE"], 0)
        return GABBRO_ROW_PHASE

    def set_row_phase(self, row_phase: int) -> None:
        """DFI_PHASE.row_phase (shadowed, by name): every non-column command
        and the row lane. Refused on a column phase of the alignment: the RTL
        gate would keep the lane off, and the derivation would be wrong."""
        a = self.board_alignment()
        n = int(self.build()["dfi_rate"])
        if not 0 <= row_phase < n:
            raise ValueError(f"row_phase {row_phase} outside the {n} DFI phases")
        if row_phase in (a.rd_phase, a.wr_phase):
            raise ValueError(f"row_phase {row_phase} is a column phase (k7ddrphy "
                             f"rd_phase {a.rd_phase}, wr_phase {a.wr_phase}): the "
                             f"row lane needs a phase of its own")
        self.ctrl._wr("DFI_PHASE", row_phase=row_phase)
        self.row_phase = row_phase

    def fixed_row_phase(self) -> None:
        """None: gabbro's FIXED_TIMINGS set counts from row_phase 0, the reset value."""
        return None

    def set_dfi_phase(self, rd_phase: int, wr_phase: int = 0, gear_ratio=None,
                      bl=None, row_phase=None) -> None:
        """rd / wr are the alignment's (set_controller_cfg wrote them). The row
        phase is gabbro's (gabbro_row_phase), programmed every config whatever
        pumice_char passes: its value is the DDR2 board's."""
        rp = self.gabbro_row_phase()
        if row_phase is not None and row_phase != rp:
            self._say_once("row_phase", f"row phase {row_phase} (pumice_char's DDR2 "
                           f"default) replaced by gabbro's {rp}; TEST_ROW_PHASE "
                           f"overrides it")
        self.set_row_phase(rp)

    def set_dfi_cmd_delay(self, cmd_delay: int) -> None:
        """The harness cmd_delay is the alignment's (0 on the k7ddrphy; a
        non-zero one would need t_phy_wrlat to match): already programmed."""

    def jedec_timings_for(self, mc_clk_hz: float) -> Dict[str, int]:
        """gabbro's TIMINGS_* (MC cycles) for `mc_clk_hz`: the DDR3 derivation,
        phase-exact on the alignment's DFI phases as granite's host is
        (JEDEC_PHASE_EXACT=0 keeps the margin), CK per MC cycle from
        BUILD_CONFIG.dfi_rate, MR0's write recovery for the WRA close, tRTW
        floored at the k7ddrphy's read window. JEDEC_OVERRIDE="tRTW=3,..." pins
        fields, as on granite."""
        a = self.board_alignment()
        t = dict(ddr3_timings_mc_cycles(
            mc_clk_hz, cl=a.cl, cwl=a.cwl, bl=int(self.build()["dram_bl"]),
            ck_per_mc=int(self.build()["dfi_rate"]),
            rd_phase=a.rd_phase, wr_phase=a.wr_phase, row_phase=self.row_phase,
            wr_ap_ck=self.ctrl.mr0_write_recovery_ck(),
            rtw_floor=k7ddrphy_rtw_floor(a),
            phase_exact=self.env.get("JEDEC_PHASE_EXACT", "1") != "0"))
        for kv in filter(None, self.env.get("JEDEC_OVERRIDE", "").split(",")):
            k, v = kv.split("=", 1)
            if k.strip() not in t:
                raise ValueError(f"JEDEC_OVERRIDE: unknown timing {k.strip()!r}; have {sorted(t)}")
            t[k.strip()] = int(v, 0)
        return t

    def set_jedec_timings(self, mc_clk_hz: float, **ddr2_align) -> Dict[str, int]:
        """pumice_char passes the DDR2 read-path alignment for its tRTW; gabbro
        derives every timing, tRTW included, from the clock and the k7ddrphy
        alignment instead, and says so."""
        t = self.jedec_timings_for(mc_clk_hz)
        self._say_once("jedec", f"DDR3 JEDEC timings derived for {mc_clk_hz / 1e6:.2f} "
                       f"MHz (MT41J256M16), the DDR2 alignment kwargs {ddr2_align} not "
                       f"used: {t}")
        return self.ctrl.set_jedec_timings(t)

    def program_init_timings(self, mc_clk_hz: Optional[float] = None,
                             restart: bool = True) -> Dict[str, object]:
        """Program the DDR3 init waits and tZQCS derived for the bitstream's
        clock (ddr3_aux_timings). An init wait only acts on the next init, so
        if any changed from what the controller holds and `restart`, re-run
        init (CTRL.init_force_restart, quiesced in RTL) and wait for it.
        Returns the changed fields."""
        hz = mc_clk_hz or self.clk_hz()
        changed = self.ctrl.set_init_timings(ddr3_aux_timings(
            hz, ck_per_mc=int(self.build()["dfi_rate"])))
        if restart and any(k != "t_zqcs" for k in changed):
            self.ctrl.init_restart()
            self.wait_init()
        return changed

    # ----- controller knobs pumice_char's ControllerConfig drives ----------
    def set_addr_map_scheme(self, scheme: int) -> None:
        """ROW_MAJOR: bank above the column (bank_lsb = COL_WIDTH);
        BANK_INTERLEAVE: bank at the lowest legal LSB, one BL8 burst of
        column units (log2 8 = 3)."""
        self.ctrl.set_addr_map_scheme(
            scheme, col_width=self.ctrl.field_default("ADDR_MAP", "bank_lsb"),
            burst_cols=int(self.build()["dram_bl"]))

    def set_page_policy(self, policy: int) -> None:
        self.ctrl.set_page_policy(policy)

    def set_page_mode(self, mode: int, tr_init: Optional[int] = None) -> None:
        self.ctrl.set_page_mode(mode, tr_init=tr_init)

    def set_page_timeout_cfg(self, **kw: int) -> None:
        self.ctrl.set_page_timeout_cfg(**kw)

    def set_sched_wr_wm(self, high_wm: int, low_wm: int) -> None:
        self.ctrl.set_sched_wr_wm(high_wm, low_wm)      # inert on BANK_PICK, as granite

    def set_sched_policy(self, **kw) -> None:
        """SCHED_POLICY by name. dual_issue None (pumice_char's "not asked" --
        its SKU table has no gabbro) = gabbro's SKU, the row lane ON; an
        explicit True / False (TEST_DUAL_ISSUE) wins. Inert on a bitstream
        built with DUAL_ISSUE = 0."""
        lane = kw.pop("dual_issue", None)
        if lane is None:
            lane = GABBRO_DUAL_ISSUE
        if lane and self.row_phase in (self.board_alignment().rd_phase,
                                       self.board_alignment().wr_phase):
            raise ValueError(f"row lane on with DFI_PHASE.row_phase {self.row_phase} "
                             f"on a column phase; set_dfi_phase first")
        self._say_once("lane", f"row lane {'ON' if lane else 'OFF'} (SCHED_POLICY."
                       f"dual_issue), row commands on DFI phase {self.row_phase}")
        self.ctrl.set_sched_policy(dual_issue=bool(lane), **kw)

    def set_dir_mode(self, **kw) -> None:
        self.ctrl.set_dir_mode(**kw)

    def set_refresh_interval(self, t_refi: int) -> None:
        self.ctrl.set_refresh_interval(t_refi)

    def set_refresh(self, mode: Optional[int] = None, postpone: Optional[int] = None,
                    pullin: Optional[int] = None) -> None:
        """REF_CTRL postpone / pull-in limits (mc_xddr3_refresh_ctrl; they act
        without elastic_en, which only retunes the streaks). gabbro has no
        refresh MODE (REFpb is LPDDR3): anything but 0 raises."""
        if mode not in (None, 0):
            raise ValueError(f"refresh mode {mode}: gabbro's REF_CTRL has no mode "
                             f"field (REFab only; REFpb is LPDDR3)")
        self.ctrl.set_refresh(postpone=postpone, pullin=pullin)

    # ----- bounded polls ----------------------------------------------------
    def wait_init(self, polls: int = INIT_POLLS) -> int:
        for n in range(1, polls + 1):
            if self.ctrl.init_done():
                return n
        raise TimeoutError(f"controller STATUS.init_done not set after {polls} polls")

    def wait_gen(self, which: str, mask: int = 0x1,
                 polls: int = ENGINE_POLLS) -> int:
        idx = 0 if which == "wr" else 1
        for n in range(1, polls + 1):
            if (self.gen_done()[idx] & mask) == mask:
                return n
        raise TimeoutError(f"{which} generators 0x{mask:X} not done after {polls} polls")


@dataclass
class SmokeResult:
    build_id: int = 0
    scratch_ok: bool = False
    ident: Dict[str, int] = field(default_factory=dict)
    init_polls: int = 0
    alignment: Dict[str, int] = field(default_factory=dict)
    mode_decode: Dict[str, int] = field(default_factory=dict)
    gen_config: Dict[str, int] = field(default_factory=dict)
    beat_bytes: int = 0
    txns: int = 0
    beats: int = 0
    wr_polls: int = 0
    rd_polls: int = 0
    errors: Tuple[int, int] = (0, 0)
    crc: Tuple[int, int, bool, bool] = (0, 0, False, False)
    beats_mismatched: int = -1

    @property
    def passed(self) -> bool:
        return (self.scratch_ok and self.crc[2] and self.crc[3]
                and self.beats_mismatched == 0 and self.errors == (0, 0)
                and self.beats > 0)


def smoke(drv: GabbroCharDriver, *, txns: int = 16, burst_len: int = 4,
          seed: int = 0xABCD1234, start_addr: int = 0x0,
          alignment: Optional[PhyAlignment] = None,
          log: Callable[[str], None] = print) -> SmokeResult:
    """Bring-up gate: identity, init, board-point alignment, write then read
    back `txns` bursts of `burst_len` beats and compare (CRC + per-beat).

    The board point is DERIVED from the bitstream's own BUILD_CLK_HZ, never
    taken from the environment of whoever runs this. `alignment` replaces it
    explicitly -- for a bring-up sweep, or a gate's mutation check.
    """
    r = SmokeResult(txns=txns)
    drv.check_build_id()
    r.build_id = drv.build_id()
    r.scratch_ok = drv.scratch(0x00C0FFEE) == 0x00C0FFEE
    drv.soft_reset()                         # deterministic start; re-runs init
    r.ident = drv.ctrl.check_identity()
    r.init_polls = drv.wait_init()
    log(f"[init] done after {r.init_polls} polls (reset-value init: the CSR "
        f"resets are the Genesys2 board point)")

    a = alignment if alignment is not None else k7ddrphy_alignment(drv.clk_hz())
    r.alignment = drv.program_alignment(a)
    r.mode_decode = drv.ctrl.check_mode_decode(a)
    log(f"[align] {Gabbro.describe(a)}; MR decode {r.mode_decode}")

    r.gen_config = drv.sync_gen_config()
    r.beat_bytes = drv.axi_beat_bytes()
    axi_size = r.beat_bytes.bit_length() - 1
    stride = burst_len * r.beat_bytes
    common = dict(start_addr=start_addr, burst_len=burst_len, txn_count=txns,
                  stride_0=stride, lfsr_seed=seed, axi_size=axi_size,
                  axi_burst=AXI_BURST_INCR, gen=0)
    drv.program_wr_engine(**common)
    drv.go(wr_mask=0x1)
    r.wr_polls = drv.wait_gen("wr")
    drv.program_rd_engine(**common)
    drv.go(rd_mask=0x1)
    r.rd_polls = drv.wait_gen("rd")

    r.errors = drv.gen_errors()
    r.crc = drv.crc(0)
    r.beats_mismatched = drv.beats_mismatched(0)
    r.beats = txns * burst_len
    log(f"[data] {txns} x {burst_len} beats of {r.beat_bytes} B: crc exp "
        f"0x{r.crc[0]:08X} act 0x{r.crc[1]:08X} match {r.crc[2]} valid "
        f"{r.crc[3]}, beats mismatched {r.beats_mismatched}, errors "
        f"{r.errors} -> {'PASS' if r.passed else 'FAIL'}")
    return r


def result_dict(r: SmokeResult) -> Dict[str, object]:
    d = asdict(r)
    d["passed"] = r.passed
    return d

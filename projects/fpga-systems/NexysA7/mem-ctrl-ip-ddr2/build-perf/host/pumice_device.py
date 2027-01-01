# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""Named device composition for the pumice DDR2 char flow.

The mirror of STREAM's stream_device.py: each register map imports on its own as
a `Device` over one injected bridge -- NO hand-merging:

  * `Pumice`  -> the PeakRDL-generated pumice controller regmap (pumice_regmap.py,
                 APB slave @ base 0x0). Carries pumice's runtime knobs by name
                 (DFI phase, page policy, scheduler tuning) plus by-name access to
                 every other controller register.
  * harness   -> the char-harness CSR regmap (harness_csr_regmap.py) @ 0x0001_0000.

Separate `Device` objects are sufficient (see DDR2CharDriver's self.pumice /
self.regs); `build_ddr2_bus()` is offered only when a single top container to
iterate is convenient. The SAME objects drive the FPGA and cocotb sim -- only the
injected bridge differs.

    from pumice_device import build_ddr2_bus
    bus = build_ddr2_bus(bridge)
    bus["pumice"].set_dfi_phase(rd_phase=0)
    bus["pumice"].set_page_policy(1)                 # OPEN
    if bus["harness"].STATUS.init_done: ...
"""

from __future__ import annotations

import logging
import os
from typing import Dict, Optional

from TBClasses.harness.device import Device, DeviceBus


# Register-window base addresses in the char-harness bridge map.
DDR2_APB_BASE    = 0x0000_0000   # pumice controller CSR (APB slave)

from ddr2_timings import (DDR2_BL, DDR2_CK_MIN, DDR2_MT47H64M16_NS,  # noqa: E402,F401  (re-exported)
                          ddr2_timings_mc_cycles)
HARNESS_CSR_BASE = 0x0001_0000   # char-harness control block


def _repo_root() -> str:
    env = os.environ.get("REPO_ROOT")
    if env:
        return env
    d = os.path.dirname(os.path.abspath(__file__))
    for _ in range(12):
        if os.path.isdir(os.path.join(d, "bin", "TBClasses")):
            return d
        d = os.path.dirname(d)
    raise FileNotFoundError("REPO_ROOT not found; source env_python")


def _pumice_regmap() -> str:
    return os.path.join(_repo_root(), "projects/components/mem-ctrl-ip/research-ip/"
                        "pumice-ddr2-lpddr2/dv/tbclasses/pumice_regmap.py")


def _harness_regmap() -> str:
    return os.path.join(_repo_root(), "projects/fpga-systems/rtl/mem_char_framework/dv/tbclasses/harness_csr_regmap.py")


class Pumice(Device):
    """One pumice DDR2/LPDDR2 controller instance, addressed by name.

    Extends the generic `Device` with a few common runtime knobs; every other
    controller register is reachable by name via the inherited `dev.<REG>.<field>`
    sugar and write/read/field helpers.
    """

    # ----- shadowed writes ---------------------------------------------------
    # On the board the bridge's pumice APB window returns a PRIOR transaction's
    # data on reads (request/response misalignment; the harness window is fine),
    # so a read-modify-write splices stale garbage into every field it meant to
    # preserve — and the corruption depends on the preceding UART traffic, which
    # made whole leveling sweeps silently run at reset timing. NO pumice write
    # may ever rmw. Every setter goes through a host-side write-through shadow:
    # seeded from the RDL reset default, fields spliced in, the FULL word
    # written. invalidate_shadow() must be called after any event that reverts
    # the CSRs to their resets (CTRL.soft_reset does; DDR2CharDriver.soft_reset
    # calls it).
    def invalidate_shadow(self) -> None:
        self._shadow: Dict[str, int] = {}

    def _reg_default(self, reg: str) -> int:
        d = self.regs.registers[reg]["default"]
        return int(d, 16) if isinstance(d, str) else int(d)

    def field_default(self, reg: str, field: str) -> int:
        """A field's RDL reset value, from the generated regmap."""
        d = self.regs.registers[reg][field]["default"]
        return int(d, 16) if isinstance(d, str) else int(d)

    def _wr(self, reg: str, **fields: int) -> int:
        if not hasattr(self, "_shadow"):
            self._shadow = {}
        word = self._shadow.get(reg)
        if word is None:
            word = self._reg_default(reg)
        for name, val in fields.items():
            lo, width = self.regs._field_lo_width(reg, name)
            mask = ((1 << width) - 1) << lo
            word = (word & ~mask) | ((int(val) << lo) & mask)
        self._shadow[reg] = word
        self.regs.write_word(reg, word)
        return word

    # ----- DFI phase --------------------------------------------------------
    def set_dfi_phase(self, rd_phase: int, wr_phase: int = 0,
                      gear_ratio: Optional[int] = None,
                      bl: Optional[int] = None,
                      row_phase: Optional[int] = None) -> None:
        """Place the READ/WRITE DFI commands on given sub-phases (a7ddrphy
        rdphase/wrphase contract). DFI_PHASE @ APB 0x060; set while idle.

        DFI_PHASE also carries gear_ratio[8:7] (= log2(active DFI rate): 0=1:1,
        1=1:2, 2=1:4) and bl[12:9] (= JEDEC burst length in device beats, the
        single source of truth for the sub-DFI-word framing, task #146). This is
        a FULL-WORD write (rd_phase/wr_phase are the only other named fields), so
        writing it naively would clobber gear_ratio/bl to 0 and pumice would mask
        off all but DFI phase 0 / collapse the burst framing -> the geared
        read/write path breaks (reads never complete). Both are therefore
        PRESERVED by default: pass gear_ratio/bl=None (default) to read-modify-
        write and keep whatever the RTL reset / a prior write established, or pass
        explicit values. The board build's RTL reset is gear_ratio=2 (=1:4,
        matching the fixed nphases=4 a7ddrphy) and bl=8 (DDR2 BL8 — a BL8 x16
        read fills one full 128b DFI word in one 8-slot PHY event; BL4 filled
        only half -> stale -> the on-silicon read-fail root cause), so the None
        defaults leave the board (and the rate-4 sim) correct as intended."""
        # Shadowed full-word write: omitted gear_ratio/bl keep their shadowed
        # (or RDL-reset) values — no on-device rmw, whose readback lies.
        fields = dict(rd_phase=rd_phase & 0x7, wr_phase=wr_phase & 0x7)
        if gear_ratio is not None:
            fields["gear_ratio"] = gear_ratio & 0x3
        if bl is not None:
            fields["bl"] = bl & 0xF
        # row_phase (TASK-047): the phase of every non-column command; the
        # dual-issue row lane needs it off rd_phase / wr_phase. None keeps it.
        if row_phase is not None:
            fields["row_phase"] = row_phase & 0x7
        self._wr("DFI_PHASE", **fields)

    def get_dfi_phase(self) -> tuple:
        """(rd_phase, wr_phase, row_phase); row_phase None on a map without the field."""
        try:
            row = self.regs.field("DFI_PHASE", "row_phase")
        except Exception:
            row = None
        return (self.regs.field("DFI_PHASE", "rd_phase"),
                self.regs.field("DFI_PHASE", "wr_phase"), row)

    # ----- PHY timing / memtype --------------------------------------------
    def set_phy_timing(self, *, memtype: Optional[int] = None,
                       t_phy_wrlat: Optional[int] = None,
                       t_rddata_en: Optional[int] = None,
                       refresh_burst: Optional[int] = None) -> None:
        """PHY_TIMING @ APB 0x064: memtype (0=DDR2,1=LPDDR2), t_phy_wrlat
        (WR cmd -> dfi_wrdata_en; 0 for a7ddrphy pre-pull), t_rddata_en
        (RD cmd -> dfi_rddata_en window), refresh_burst (1..8). Only supplied
        fields change (rmw). Program BEFORE releasing init."""
        kw: Dict[str, int] = {}
        if memtype is not None:
            kw["memtype"] = memtype & 1
        if t_phy_wrlat is not None:
            kw["t_phy_wrlat"] = t_phy_wrlat & 0xFF
        if t_rddata_en is not None:
            kw["t_rddata_en"] = t_rddata_en & 0xFF
        if refresh_burst is not None:
            kw["refresh_burst"] = refresh_burst & 0xF
        if kw:
            self._wr("PHY_TIMING", **kw)


    # ----- mode registers (init MRS chain) ---------------------------------
    _MR_REG = {0: "MR0", 1: "MR1", 2: "MR2", 3: "MR3"}

    def set_mr(self, index: int, value: int) -> None:
        """Write a DDR2 mode-register value (MR0..MR3.VAL[15:0]) used by the init
        MRS chain. Takes effect on the NEXT init run (power-on or init_restart()).
        Runtime-writable so software can retune the mode register OR sweep the
        value to defeat an arbitrary board A-lane mapping on MRS commands (the
        MRS address bits are the MR value, so scrambled A-pins scramble it)."""
        if index not in self._MR_REG:
            raise ValueError(f"MR index {index} out of range 0..3")
        self._wr(self._MR_REG[index], VAL=value & 0xFFFF)

    def set_mr0(self, value: int) -> None: self.set_mr(0, value)
    def set_mr1(self, value: int) -> None: self.set_mr(1, value)
    def set_mr2(self, value: int) -> None: self.set_mr(2, value)
    def set_mr3(self, value: int) -> None: self.set_mr(3, value)

    def init_restart(self) -> None:
        """Pulse CTRL.init_force_restart: re-run the JEDEC MRS init WITHOUT a
        controller reset, applying freshly-written MRx.VAL while the CSRs are
        preserved (a soft_reset would wipe the CSRs before init could read them).
        Rising-edge triggered in init_sequencer -> write 1 then 0 to re-arm.

        Only when the controller is IDLE: no transaction in flight and every
        row closed (memory-controllers BUG-018). After the last response, wait
        two refresh intervals; a refresh closes every row."""
        self._wr("CTRL", init_force_restart=1)
        self._wr("CTRL", init_force_restart=0)

    # ----- address map / paging --------------------------------------------
    def set_addr_map(self, *, bank_lsb: Optional[int] = None,
                     hash_en: Optional[int] = None,
                     hash_seed: Optional[int] = None) -> None:
        """ADDR_MAP @ APB 0x04C single-knob mapping: bank_lsb slides the bank
        field within the AXI address (col_lo|bank|col_hi|row|rank), hash_en
        folds an XOR hash over the row, hash_seed picks the fold. Only supplied
        fields change (rmw)."""
        kw: Dict[str, int] = {}
        if bank_lsb is not None:
            kw["bank_lsb"] = bank_lsb & 0x1F
        if hash_en is not None:
            kw["hash_en"] = 1 if hash_en else 0
        if hash_seed is not None:
            kw["hash_seed"] = hash_seed & 0xFF
        if kw:
            self._wr("ADDR_MAP", **kw)

    # Legacy scheme API (compat): the retired scheme selector is now a single
    # bank_lsb knob. Map the old enum onto bank_lsb so scheme-sweep programs
    # keep working. col_width defaults to the board geometry (10).
    _SCHEME_ROW_MAJOR = 1
    _SCHEME_BANK_INTERLEAVE = 2
    _SCHEME_XOR_HASH = 3

    def set_addr_map_scheme(self, scheme: int, col_width: int = 10,
                            burst_cols: int = 2) -> None:
        """Compat: legacy scheme -> ADDR_MAP.bank_lsb / hash_en.
        ROW_MAJOR = bank above the full column (bank_lsb=col_width);
        BANK_INTERLEAVE = bank at the LOWEST LEGAL boundary
        bank_lsb = log2(burst_cols), where burst_cols = one JEDEC DRAM burst
        in COLUMN-ADDRESS units. The column address is DEVICE-WORD granular
        (addr_mapper BYTE_OFFSET_WIDTH = clog2(DEVICE/8)), so burst_cols = BL
        (JEDEC device beats), NOT BL*DEVICE/BEAT -- that older "pumice-beat
        units" reading halved it on x16 and striped every burst (2026-08-25
        board finding; sim repro test_ddr2_char_char_families_x16). The
        design note on ADDR_MAP is explicit: max interleave preserves burst
        locality via col_lo — bank_lsb=0 with burst_cols>1 STRIPES one DRAM
        burst across banks, violating the one-burst-one-bank contract (writes
        stripe, the read command fetches one bank's columns -> deterministic
        per-burst corruption; the bank_interleave 0/14 board + 42-beat sim
        signature, issue #42);
        XOR_HASH = enable the row XOR fold. DEFAULT (0/None) leaves it as built."""
        if scheme == self._SCHEME_ROW_MAJOR:
            self.set_addr_map(bank_lsb=col_width, hash_en=0)
        elif scheme == self._SCHEME_BANK_INTERLEAVE:
            lsb = max(0, (burst_cols - 1).bit_length())   # log2 (burst_cols pow2)
            self.set_addr_map(bank_lsb=lsb, hash_en=0)
        elif scheme == self._SCHEME_XOR_HASH:
            self.set_addr_map(hash_en=1)
        # scheme 0 / DEFAULT: no write (keep build-time bank_lsb).

    def get_synth_scheme_mask(self) -> int:
        """Compat: every scheme is now runtime-expressible via bank_lsb + hash,
        so all three legacy schemes are 'synthesized' (b0=ROW_MAJOR,
        b1=BANK_INTERLEAVE, b2=XOR_HASH)."""
        return 0x7

    # ----- refresh ----------------------------------------------------------
    def set_page_policy(self, policy: int) -> None:
        """REFRESH_TUNING.page_policy_or (0=build default(OPEN), 1=OPEN, 2=CLOSE;
        3 is reserved -- was HYBRID, retired, maps to build default)."""
        self._wr("REFRESH_TUNING", page_policy_or=policy & 0x3)

    def set_page_mode(self, mode: int, tr_init: Optional[int] = None) -> None:
        """PAGE_POLICY_CFG.policy_mode (0=legacy, 1=static_open, 2=static_close,
        3=fixed_open, 4=drain_timeout (close-on-drain AP + idle timeout, 2026-10-30); 5 RETIRED 2026-09-27, 6/7 RETIRED 2026-09-26 --
        a write of 4..7 falls through to the build default)
        and, optionally, PAGE_TIMEOUT_CFG.tr_init for the timeout policies.
        (Modes 4..7 are retired and fall through to the build default.) Formerly
        program those BEFORE selecting the mode so the
        predictor starts from a known table."""
        self._wr("PAGE_POLICY_CFG", policy_mode=mode & 0x7)
        if tr_init is not None:
            self.regs.write("PAGE_TIMEOUT_CFG", tr_init=tr_init & 0xFF)

    def set_page_timeout_cfg(self, *, tr_init: int) -> None:
        """PAGE_TIMEOUT_CFG -- the fixed_open idle timeout, in MC cycles.

        tr_init is the ONLY live field. tr_min / tr_max / tr_step were the
        adapt_time TR clamps and step; they became reserved on 2026-09-27 when
        paging mode 4 was retired, because that mode measured as
        fixed_open(tr_min) -- its mistake counter is dominated by the
        held-too-long case, so TR decayed monotonically to the floor and stayed.
        Their BIT POSITIONS are held reserved so tr_init does not move.

        `tr_init == 0 DISABLES the timeout entirely`, so enabling mode 3 means
        writing this register too -- it is not a build-default sentinel.
        """
        self.regs.write("PAGE_TIMEOUT_CFG", tr_init=tr_init & 0xFF)

    # set_page_adapt_cfg() REMOVED 2026-09-27: PAGE_ADAPT_CFG was deleted from
    # the RDL with paging mode 4 (adapt_time), which measured as
    # fixed_open(tr_min). 0x078 is left a hole in the map -- every register
    # carries an explicit absolute offset, so nothing shifted, and an old host
    # reading 0x078 now gets nothing instead of another register's meaning.

    # set_page_access_cfg() REMOVED 2026-09-27 with paging mode 5
    # (adapt_access) and pumice_row_pred_table.sv. Its fields
    # (PAGE_POLICY_CFG.ctr_open_max / ctr_init) are now reserved; their bit
    # positions are held so policy_mode does not move.

    def set_refresh(self, *, mode: Optional[int] = None,
                    postpone: Optional[int] = None,
                    pullin: Optional[int] = None) -> None:
        """REF_CTRL (Axis 3): mode 0=build default (REFab), 1=REFab, 2=REFpb
        round-robin (LPDDR2, needs the perbank_supported strap); postpone /
        pullin = JEDEC refresh credits (0..8, 0 = strict). Only supplied
        fields change. (REFRESH_TUNING's refpb_policy_or / refresh_defer_active
        / zqcs_freq_hz were retired 2026-09-09: nothing consumed them.)"""
        kw: Dict[str, int] = {}
        if mode is not None:
            kw["mode"] = mode & 0x3
        if postpone is not None:
            kw["postpone_limit"] = postpone & 0xF
        if pullin is not None:
            kw["pullin_limit"] = pullin & 0xF
        if kw:
            self._wr("REF_CTRL", **kw)

    def set_refresh_interval(self, t_refi: int) -> None:
        """tREFI in MC cycles (TIMINGS_RFC_REFI.tREFI); rmw preserves tRFC."""
        self._wr("TIMINGS_RFC_REFI", tREFI=t_refi & 0xFFFF)

    # ----- JEDEC timings ----------------------------------------------------
    def set_jedec_timings(self, timings: Dict[str, int]) -> Dict[str, int]:
        """Program the TIMINGS_* CSRs (MC cycles) from a dict as produced by
        ddr2_timings_mc_cycles(). Only the keys present are written; each
        register is a shadowed full-word write, so CL/CWL/tRFCpb and any key
        left out keep their current value. Program while the controller is
        idle (before traffic); a later set_refresh_interval() still overrides
        tREFI on its own. Returns the dict that was applied."""
        groups = {
            "TIMINGS_RC_RCD_RP_RAS":  ("tRC", "tRCD", "tRP", "tRAS"),
            "TIMINGS_RFC_REFI":       ("tRFC", "tREFI"),
            "TIMINGS_RRD_FAW_WTR_CCD": ("tRRD", "tFAW", "tWTR", "tCCD"),
            "TIMINGS_CL_CWL_WR":      ("tWR",),
            "TIMINGS_RTP_RTW":        ("tRTP", "tRTW"),
            # granite only (memory-controllers MC-020 decision 2): the tRP the
            # auto-precharge self-close reloads, per column path. A regmap
            # without the register (pumice) skips the group: its self-close
            # reloads tRP, and the derived values are not in the applied dict.
            "TIMINGS_RP_AP":          ("tRP_AP_RD", "tRP_AP_WR"),
        }
        applied: Dict[str, int] = {}
        for reg, keys in groups.items():
            if reg not in self.regs.registers:
                continue
            kw = {k: int(timings[k]) for k in keys if k in timings}
            if kw:
                self._wr(reg, **kw)
                applied.update(kw)
        self._check_timings_took(groups, applied)
        return applied

    def timings_fixed(self) -> bool:
        """True on a FIXED_TIMINGS build (memory-controllers MC-051): the TIMINGS
        registers drop writes. Probed once per connection, with the controller
        idle; the probed field is put back."""
        if getattr(self, "_timings_fixed", None) is None:
            reg, fld = "TIMINGS_RC_RCD_RP_RAS", "tRC"
            was = int(self.regs.field(reg, fld))
            self._wr(reg, **{fld: was ^ 1})
            self._timings_fixed = int(self.regs.field(reg, fld)) == was
            self._wr(reg, **{fld: was})
        return self._timings_fixed

    def _check_timings_took(self, groups: Dict[str, tuple], applied: Dict[str, int]) -> None:
        """Read the TIMINGS_* registers back and raise if the controller does
        not hold what was written. A FIXED_TIMINGS build (granite, memory-
        controllers MC-051) ignores the write and reads back its constants, so
        a bitstream built for another clock, part or alignment stops here
        instead of running on wrong DRAM timings. Once per distinct set: a
        leveling sweep re-programs the same one hundreds of times."""
        if getattr(self, "_timings_checked", None) == applied:
            return
        bad = {k: (applied[k], got) for reg, keys in groups.items()
               for k in keys if k in applied and k != "tREFI"
               and (got := int(self.regs.field(reg, k))) != applied[k]}
        if bad:
            raise ValueError("the controller did not take these timings (wanted, holds): "
                             f"{bad}. A FIXED_TIMINGS bitstream holds the set it was built "
                             "with: use one built for this clock and alignment, or build "
                             "with GRANITE_FIXED_TIMINGS=0.")
        self._timings_checked = dict(applied)

    def set_sched_wr_wm(self, high_wm: int, low_wm: int) -> None:
        """Write-batching watermarks (SCHED_WR_WM) -- TASK-007.

        Once the write CAM's schedulable occupancy crosses `high_wm`, WRITES
        outrank reads in every demand class until it falls to `low_wm`, so a
        run of writes drains back to back and the tWTR/tRTW bus turnaround is
        paid ONCE for the batch instead of on every ping-pong. high_wm=0
        disables it, which is the build default -- so pumice ships with this
        off and pays the full turnaround on every direction switch.

        That is the whole difference from LiteDRAM, which stays in READ until
        reads are exhausted or anti-starvation fires and then pays its
        turnaround once per batch (multiplexer.py). The mechanism was already
        in pumice_cmd_arbiter.sv; it had no host accessor, so nothing had ever
        programmed it.
        """
        self._wr("SCHED_WR_WM", wr_high_wm=high_wm & 0xFF,
                 wr_low_wm=low_wm & 0xFF)

    def set_sched_wr_batch_max(self, batch_max: int) -> None:
        """SCHED_WR_WM.wr_batch_max: the write-hold cap of the BANK_PICK
        direction register in columns (0 = no cap). Pumice reads the CSR
        (reset 16); granite's cap is a build constant and its map has the
        field unread, so this is a pumice knob (memory-controllers ISSUE-025)."""
        self._wr("SCHED_WR_WM", wr_batch_max=batch_max & 0xFF)

    def set_sched_dir_starve(self, starve: int) -> None:
        """SCHED_DIR_STARVE.starve: DIR_ADAPT's starvation bound in cycles, the
        longest the waiting direction holds live work with no column (reset
        512; both maps). An A/B knob (memory-controllers ISSUE-025)."""
        self._wr("SCHED_DIR_STARVE", starve=starve & 0xFFF)

    def set_agg(self, *, enable: Optional[int] = None, age: Optional[int] = None,
                bypass_thresh: Optional[int] = None, idle: Optional[int] = None) -> None:
        """The MC-044 aggregation CAM's controls (AGG; read only by a build
        with AGG_DEPTH > 0). enable: gather sub-burst transactions; age:
        cycles an entry may wait for members from its allocation (0 = never
        wait); bypass_thresh: an entry waits only while more than this many
        records of its direction are queued; idle: an entry leaves once its
        direction's host channel has been idle this many cycles (0 = off).
        Resets: 1 / 16 / 0 / 2. Fields left None keep their current
        (shadowed) value."""
        f = {}
        if enable is not None:
            f["enable"] = int(enable) & 0x1
        if age is not None:
            f["age"] = int(age) & 0x3F
        if bypass_thresh is not None:
            f["bypass_thresh"] = int(bypass_thresh) & 0x1F
        if idle is not None:
            f["idle"] = int(idle) & 0xF
        if f:
            self._wr("AGG", **f)

    # ----- command scheduler ------------------------------------------------
    # (set_scheduler / get_lookahead_max were retired 2026-09-09 with the
    # SCHED_TUNING fields they wrote: the CAM+arbiter scheduler never read
    # lookahead_active / force_inorder / age_max_runtime / txn_queue_high_water.)
    def set_sched_policy(self, *, order_mode: Optional[int] = None,
                         age_thresh: Optional[int] = None,
                         prio_sub: Optional[int] = None,
                         row_sel: Optional[int] = None,
                         col_sel: Optional[int] = None,
                         access_pref: Optional[int] = None,
                         qos_en: Optional[bool] = None,
                         dual_issue: Optional[bool] = None,
                         fast_rd_release: Optional[bool] = None,
                         fast_rearm_span: Optional[bool] = None) -> None:
        """SCHED_POLICY (Axis 1). order_mode: 0=build default (FR-FCFS),
        1=in_order, 3=age_threshold; age_thresh in MC cycles/16 (0 = off).
        On a BASE bitstream in_order is per-channel FIFO (each CAM issues its
        oldest entry; the arbiter's read/write preference picks the side);
        global read-vs-write age order needs the PUMICE_ENHANCED build.
        FR-FCFS (0) reorders across the whole CAM; there is no window to size."""
        kw: Dict[str, int] = {}
        if order_mode is not None:
            kw["order_mode"] = order_mode & 0x3
        if age_thresh is not None:
            kw["age_thresh"] = age_thresh & 0xFF
        if prio_sub is not None:
            kw["prio_sub"] = prio_sub & 0x3
        if row_sel is not None:
            kw["row_sel"] = row_sel & 0x3
        if col_sel is not None:
            kw["col_sel"] = col_sel & 0x3
        if access_pref is not None:
            kw["access_pref"] = access_pref & 0x3
        if qos_en is not None:
            kw["qos_en"] = 1 if qos_en else 0
        # TASK-047: a row command rides the column's DFI word (DUAL_ISSUE
        # builds; needs DFI_PHASE.row_phase off both column phases).
        if dual_issue is not None:
            kw["dual_issue"] = 1 if dual_issue else 0
        # Fast read release (FAST_RD_RELEASE builds): commands skip the
        # CMD_DELAY lead after an idle line. Resets ON since 2026-11-07
        # (pumice BUG-033 fixed). pumice's CSR has the field; granite ties the
        # enable high in RTL and has no field, so the write is skipped there
        # rather than raising KeyError on a shared host (the char harness runs
        # one ControllerConfig against both maps).
        if fast_rd_release is not None and self._has_field("SCHED_POLICY", "fast_rd_release"):
            kw["fast_rd_release"] = 1 if fast_rd_release else 0
        # Its re-arm (memory-controllers BUG-009): 1 = the span rule, 0 = the
        # idle-run rule (the reset). Skipped on a map without the field.
        if fast_rearm_span is not None and self._has_field("SCHED_POLICY", "fast_rearm_span"):
            kw["fast_rearm_span"] = 1 if fast_rearm_span else 0
        if kw:
            self._wr("SCHED_POLICY", **kw)

    def set_dir_mode(self, *, read_priority: Optional[bool],
                     wr_starve: Optional[int] = None,
                     wr_burst: Optional[int] = None) -> None:
        """The direction register's mode (SCHED_POLICY.dir_mode and
        SCHED_DIR_RP; memory-controllers MC-024, in every controller's map
        since MC-063). read_priority None = the controller's RDL reset (the
        symmetric register on granite / gabbro, read priority on pumice /
        scoria); False = the symmetric register; True = read priority, tuned
        by wr_starve (MC cycles a write head may wait, 0 = never) and wr_burst
        (write hold cap in columns, 0 = none); None leaves a knob as it is.
        A map without the field has only the symmetric register: None and
        False are no-ops there, True raises rather than measuring the wrong
        mode under the right name. On a controller with the knob latch
        (pumice, scoria) the write is taken at the next quiescent point (512
        idle controller cycles)."""
        if not self._has_field("SCHED_POLICY", "dir_mode"):
            if read_priority:
                raise ValueError("read_priority needs SCHED_POLICY.dir_mode (MC-024); "
                                 "this controller's map has no such field")
            return
        if read_priority is None:
            read_priority = bool(self.field_default("SCHED_POLICY", "dir_mode"))
        kw: Dict[str, int] = {}
        if wr_starve is not None:
            kw["wr_starve"] = wr_starve & 0xFFF
        if wr_burst is not None:
            kw["wr_burst"] = wr_burst & 0xFF
        if kw:
            self._wr("SCHED_DIR_RP", **kw)
        self._wr("SCHED_POLICY", dir_mode=1 if read_priority else 0)

    def _has_field(self, reg: str, name: str) -> bool:
        """True if this controller's register map has reg.name."""
        try:
            self.regs._field_lo_width(reg, name)
            return True
        except (KeyError, AttributeError, ValueError):
            return False

    # ----- status -----------------------------------------------------------
    def init_done(self) -> bool:
        return bool(self.regs.field("STATUS", "init_done"))


def build_ddr2_bus(bridge, *, pumice_base: int = DDR2_APB_BASE,
                   harness_base: int = HARNESS_CSR_BASE,
                   log: Optional[logging.Logger] = None) -> DeviceBus:
    """Compose the pumice char flow's two register spaces onto one DeviceBus.

    Each regmap imports on its own as a named Device (no hand-merge):
      bus["pumice"]  -> pumice controller regmap (typed `Pumice`)
      bus["harness"] -> char-harness regmap (the hand-authored CSR map)
    """
    bus = DeviceBus(bridge, log=log)
    bus.add("pumice", base=pumice_base, regmap_file=_pumice_regmap(), cls=Pumice)
    bus.add("harness", base=harness_base, regmap_file=_harness_regmap())
    return bus

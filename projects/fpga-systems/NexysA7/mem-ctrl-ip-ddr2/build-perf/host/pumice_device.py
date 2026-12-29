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
from math import ceil


# Register-window base addresses in the char-harness bridge map.
DDR2_APB_BASE    = 0x0000_0000   # pumice controller CSR (APB slave)

# ----- JEDEC DDR2 timings for the board device --------------------------------
# Micron MT47H64M16HR-25 (Nexys A7), ns unless noted -- the SAME numbers the
# RDS-DV DFI model reads from jedec/ddr2-*.csv. The controller's TIMINGS_* CSRs
# are in MC (aclk) cycles and their RDL reset values are NOT derived from these
# (tRCD/tRP reset to 15 cycles = 200 ns at 75 MHz, tCCD to 4 cycles = 8 CK
# against a JEDEC 2 CK); until 2026-09-08 no host path ever wrote them, so every
# board measurement ran on those defaults. Derive them here from the part and
# the MC clock instead.
# tRRD and tFAW are by PAGE SIZE in JESD79-2F (Tables 42 / 43): 7.5 ns / 37.5 ns
# for 1 KB-page products, 10 ns / 45 ns for 2 KB-page products, at every speed
# bin. This x16 with 1K columns is a 2 KB page (1024 x 16 bits), so tRRD is 10 ns
# (Micron MT47H64M16 datasheet agrees); tFAW 45 was already the 2 KB value.
# tRRD was 7.5 until 2026-11-16 (memory-controllers BUG-003): the same cycle count
# at both board clocks (2 CK floor), one MC cycle short at the DDR2-800 span config.
DDR2_MT47H64M16_NS = dict(tRCD=15.0, tRP=15.0, tRAS=45.0, tRC=60.0, tWR=15.0,
                          tWTR=7.5, tRTP=7.5, tRRD=10.0, tFAW=45.0, tRFC=127.5,
                          tREFI=7800.0)
DDR2_CK_MIN        = dict(tCCD=2, tRTP=2, tRRD=2, tWTR=2)   # JESD79-2 minimum CK
DDR2_BL            = 4                                        # board burst length


def ddr2_timings_mc_cycles(mc_clk_hz: float, *, ck_per_mc: int = 2, cl: int = 3,
                           part: Dict[str, float] = DDR2_MT47H64M16_NS,
                           t_rddata_en: int = 6, dram_bl: int = None,
                           dfi_rate: int = 2, rddata_delay: int = 7,
                           t_phy_wrlat: int = 1,
                           cmd_delay: int = 1,
                           phy_rd_dq_busy: int = 14,
                           rtw_guard: int = 7,
                           rd_phase: Optional[int] = None,
                           row_phase: int = 0,
                           wr_phase: Optional[int] = None,
                           phase_exact: bool = False) -> Dict[str, int]:
    """JEDEC DDR2 timings in MC cycles for a controller at ``mc_clk_hz`` driving
    the DRAM at ``ck_per_mc`` CK per MC cycle (DFI_RATE=2 -> 2). Every ns value
    rounds UP; every CK minimum rounds up too and the larger of the two wins.
    Turnarounds are command-to-command distances, which is what the RTL's global
    counters measure (reload on the column FIRE, ok at zero):
      tWTR: WR cmd -> RD cmd = WL + BL/2 + tWTR        (WL = CL-1 for DDR2)
      tWR : WR cmd -> PRE    = WL + BL/2 + tWR         (bank_timer port contract)
      tRTP: RD cmd -> PRE    = AL + BL/2 + max(tRTP, 2) - 2 in CK, counted
            from the RD's DFI phase (rd_phase) to phase 0, where PRE goes
      tRTW: RD cmd -> WR cmd = max(CL + BL/2 + 2 - WL, t_rddata_en + BL/DFI_RATE)
            -- the JEDEC term alone ignores the PHY read pipeline (see below)
    A HIGHER mc_clk_hz yields more cycles, so a 100 MHz derivation is always safe
    on a slower board clock -- the ns-bound rows just get conservative.

    phase_exact (memory-controllers MC-020, 2026-11-21): the DFI phases are
    FIXED -- RD on rd_phase, WR on wr_phase, every row command (ACT / PRE / REF)
    on row_phase -- so a hop from a command on phase a to one on phase b of a
    later MC cycle m cycles on is ck_per_mc * m + (b - a) CK, and the count it
    needs is ceil((n_ck - (b - a)) / ck_per_mc), not the worst-phase margin
    below. With rd_phase, wr_phase and row_phase all known this replaces the
    margin on every ns-derived minimum (tRTP had it already); any phase unknown
    keeps the margin. At 100 MHz, phases 0 / 0 / 1: tRC 7 -> 6, tWR 4 -> 3,
    tWTR 4 -> 3, tRRD 2 -> 1, tRFC 14 -> 13, the rest unchanged. The SKU model
    priced it: col_major writes +5 .. +10 percent, nothing moves down; the board
    gave +10 / +7 / +5 on those cells and +35 .. +50 on the close-page presets.
    The host's default since 2026-11-22 (ddr2_char.jedec_timings_for sets it;
    JEDEC_PHASE_EXACT=0 keeps the margin, the model's `sku_margin`). This
    function's own default stays False: it is the pure derivation, and a caller
    that does not say which phases it programmed gets the set that is legal
    on any.

    tRP_AP_RD / tRP_AP_WR (memory-controllers MC-020 decision 2, 2026-11-22):
    the tRP the bank timer's auto-precharge self-close reloads, per column
    path (granite TIMINGS_RP_AP; a controller without the register keeps the
    shared tRP). The RTL sequences two MC counters -- tRAS from the ACT or the
    column's recovery (tRTP / tWR), whichever ends later, then this one --
    where the DRAM starts its internal precharge at the CK the recovery (or
    tRAS) ends and takes the next ACT nRP CK after that. Under the margin
    both fields are tRP; phase-exact they are the distance from the MC cycle
    the self-close fires in to an ACT on row_phase, per path because the
    write's close is WL + BL/2 + tWR after the WR and the read's BL/2 + tRTP
    - 2 after the RD: at 100 MHz on phases 0 / 0 / 1, RD 1 and WR 2, where
    the shared tRP (2) made the one-bank chain ACT -> RDA -> ACT 7 MC against
    the CK-exact 6 (tRC). The tRAS-bound close is covered by each field."""
    period_ns = 1e9 / float(mc_clk_hz)
    # PHASE MARGIN. A JEDEC delay is a CK-granular constraint, but these
    # counters are MC-cycle granular and a command may sit on ANY of the
    # ck_per_mc phases inside its MC cycle. Converting without allowing for
    # that placement can round a constraint DOWN by up to (ck_per_mc-1) CK.
    # LiteDRAM carries the same term explicitly (modules.py: margin =
    # clk_period * (1 - 1/nphases)) and it is why its tRFC is 11 where this
    # function returned 10 for the identical part and clock.
    # NOT applied to tREFI: that is a maximum interval, not a minimum delay,
    # so padding it would refresh LESS often. LiteDRAM likewise passes
    # margin=False there.
    margin_ns = period_ns * (1.0 - 1.0 / ck_per_mc)

    def ns(x: float) -> int:
        return max(1, ceil((x + margin_ns) / period_ns))

    def ck(c: float) -> int:
        return max(1, ceil(c / ck_per_mc))

    def ns_or_ck(name: str) -> int:
        return max(ns(part[name]), ck(DDR2_CK_MIN[name]))

    wl = cl - 1
    bl = DDR2_BL if dram_bl is None else int(dram_bl)
    half_bl = bl // 2
    # ns -> CK with the SAME phase margin as ns() above. Applying it to the MC
    # conversions but not to these left tWTR at 3 where LiteDRAM derives 4 from
    # the identical part and clock -- the margin belongs on every ns-derived
    # MINIMUM delay, at whatever granularity it is converted.
    def ns_ck(x: float) -> int:
        return ceil((x + margin_ns) * ck_per_mc / period_ns)

    twtr_ck = max(ns_ck(part["tWTR"]), DDR2_CK_MIN["tWTR"])
    twr_ck  = ns_ck(part["tWR"])
    # READ CAPTURE WINDOW -- the floor on RD -> WR.
    #
    # The JEDEC tRTW below (CL + BL/2 + 2 - WL) is a DRAM-internal turnaround;
    # it says nothing about how long the PHY keeps returning data. On this
    # board the aligner opens dfi_rddata_en at t_rddata_en and holds it for
    # ceil(BL/DFI_RATE) cycles, so read data is still on DQ until
    #     t_rddata_en + ceil(BL/DFI_RATE)
    # MC cycles after the RD command (6 + 2 = 8 here). A WRITE issued before
    # that drives DQ into returning read data: the beats are correctly FRAMED
    # and their CONTENTS are wrong, with zero stray beats -- the measured
    # pumice BUG-014 (was PUMICE-037) signature. LiteDRAM ties the same edge to the PHY rather than
    # to JEDEC (multiplexer.py: delayed_enter("RTW","WRITE", read_latency-1))
    # and lands on 8 for this build; taking the max of the two reproduces that
    # from pumice's OWN parameters instead of copying the constant.
    # READ DQ OCCUPANCY -- a property of the PART and PHY, not of pumice.
    #
    # The DRAM drives DQ at CL after the READ command. t_rddata_en and
    # rddata_delay only decide when pumice SAMPLES that data; they cannot
    # change when the device DRIVES it. So the window a write must not land in
    # is fixed by the silicon.
    #
    # phy_rd_dq_busy is MEASURED, not derived: an ILA decode of the failing
    # config (reports/ila_pumice037_wrdata_into_read.csv) put every one of 49
    # write-into-read overlaps EXACTLY 13 cycles after the most recent RD
    # command -- 49 of 49, one value -- with per-RD rddata_valid extent
    # clustering at 13 (48 reads) and 14 (5). None violated the tRTW of 8 in
    # force at the time: the timing was obeyed and the WINDOW was wrong.
    #
    # An earlier version of this computed the window as
    #     t_rddata_en + rddata_delay + BL/DFI_RATE
    # which gives 6+7+2 = 15 on the board tuple and LOOKED right because
    # 6+7 = 13 coincidentally equals the measured occupancy. It is wrong, and
    # provably so: re-aligning the read path to rden=1/rddata_delay=2 (a clean
    # alignment -- every working pair sits on rddata_delay = t_rddata_en + 1)
    # made that formula derive tRTW=8, and gaps 13/15 then failed exactly as
    # they had before the fix, while tRTW=18 stayed clean at BOTH alignments.
    # Occupancy does not move with the capture alignment. Do not reintroduce
    # that term: it silently under-derives tRTW for any shortened read path.
    #
    # A write drives DQ t_phy_wrlat after its command, so:
    #     tRTW >= phy_rd_dq_busy + 1 - t_phy_wrlat        (= 14 on this board)
    # That holds at the harness's reset cmd_delay of 1, where phy_rd_dq_busy
    # and rtw_guard were measured. The harness delays the COMMAND bus by
    # cmd_delay and passes write data through, so at the PHY a write's data
    # leaves t_phy_wrlat - cmd_delay after it: the term is
    # t_phy_wrlat - (cmd_delay - 1). wrlat 0 / cmd_delay 0 is electrically the
    # same as 1 / 1 and derives the same tRTW (granite TASK-003, 2026-10-31;
    # without the term it derived 21 against 20).
    # rtw_guard is EMPIRICAL, covering the arbiter's registered turnaround ok.
    # It is 7 since 2026-11-18, which is the SAME enforced spacing as the 6 it
    # was measured at: mc_global_timers then enforced a programmed N as N+1
    # cycles (pumice TASK-034), so the clean tRTW=20 below was 21 cycles on
    # the DQ bus. memory-controllers BUG-004 made the timers enforce N as N
    # (tRRD, tCCD, tWTR and tRTW each lost the extra cycle); the guard went up
    # by one so the PHY turnaround the board was measured clean at does not
    # move. Lowering it is a board experiment (repeat each point, see below).
    # Measured at guard 6 under N+1: it is 6, NOT 4. 4 (tRTW=18) clears gaps 13 and 15 but leaves an
    # INTERMITTENT 2-6 beat residue at gap 14 -- 5 of 6 reps, and 8 of 10 in a
    # separate run. That residue is why an earlier 0-of-192 matrix result was
    # not closure: bank_gap_sweep runs ONE rep per point, and a point that is
    # clean ~20% of the time passes a single-sample sweep one time in five.
    # Measured at gap 14, incremental, n_gen=1, 6 reps per value:
    #     tRTW=18 -> 5/6 failing [6,4,0,2,4,2]
    #     tRTW=20 -> 0/6      22 -> 0/6      24 -> 0/6      28 -> 0/6
    # Anything that claims to close this must REPEAT each point; a single pass
    # over the matrix cannot distinguish 0% from 20%.
    # READ -> PRECHARGE (tRTP field = RD cmd -> earliest PRE, the bank timer's
    # port contract). JESD79-2: AL + BL/2 + max(tRTP, 2) - 2 CK, i.e. 2 CK for
    # BL4 at any clock this board runs. The command formatter puts a RD on
    # rd_phase and a PRE (and ACT) on phase 0, so the CK distance between them
    # is ck_per_mc * n - rd_phase, which is exact: no phase margin is owed. The
    # old ns_or_ck("tRTP") added the margin anyway (7.5 ns + 6.67 -> 2 MC at
    # 75 MHz, where 2 CK is 1 MC), and since an auto-precharge read closes on
    # this same counter, every read row paid one cycle more than the device
    # needs: RD(AP) -> ACT 4 MC against JEDEC's 5 CK (3 MC). Measured on the
    # granite proxy, col_major reads 8 data cycles per 13 (granite TASK-003,
    # 2026-10-31). rd_phase None (unknown) assumes the worst phase.
    tck_ns = period_ns / ck_per_mc
    rtp_ck = max(ceil(part["tRTP"] / tck_ns), DDR2_CK_MIN["tRTP"])
    rd_to_pre_ck = half_bl + rtp_ck - 2
    # A PRE on row_phase (DFI_PHASE.row_phase, TASK-047) sits row_phase CK
    # later in its MC cycle, which only shortens the CK distance owed here.
    # Every ns-derived delay above already carries a full (ck_per_mc - 1) CK
    # phase margin, so ACT on row_phase -> column on phase 0 (tRCD) is covered.
    p = max(0, ((ck_per_mc - 1) if rd_phase is None else int(rd_phase)) - int(row_phase))
    rtp_mc = max(1, ceil((rd_to_pre_ck + p) / ck_per_mc))
    rd_window_mc = (int(phy_rd_dq_busy) + 1 - (int(t_phy_wrlat) - (int(cmd_delay) - 1))
                    + int(rtw_guard))
    if phase_exact and rd_phase is not None and wr_phase is not None and row_phase is not None:
        rp_, wp_, xp_ = int(rd_phase), int(wr_phase), int(row_phase)
        col_lo = min(rp_, wp_)          # the earlier column phase: the larger ACT -> column count

        def ck_exact(name: str) -> int:   # JEDEC CK count of a ns minimum, with the CK floor
            return max(ceil(part[name] / tck_ns), DDR2_CK_MIN.get(name, 1))

        def hop(n_ck: int, a: int, b: int) -> int:   # MC cycles from a command on phase a to one on phase b
            return max(1, ceil((n_ck - (b - a)) / ck_per_mc))

        twr_x, twtr_x = ck_exact("tWR"), ck_exact("tWTR")
        # The auto-precharge path's tRP, per column path (see the docstring). The
        # self-close fires in the MC cycle its later counter reaches zero -- the
        # column's recovery count (rtp_mc, or the tWR hop) or tRAS -- and the
        # internal close is at the CK that recovery (or tRAS) ends; the ACT may
        # follow on row_phase ceil((close_ck + nRP - row_phase) / ck_per_mc)
        # cycles after the column (or the ACT), so the reload is that distance
        # less the count that fired, at least 1 (a 0 or 1 both open the slot
        # after the fire). Each field is the larger of its column-bound and the
        # tRAS-bound case.
        rp_x, ras_x = ck_exact("tRP"), ck_exact("tRAS")
        t_ras_mc, t_wr_mc = hop(ras_x, xp_, xp_), hop(wl + half_bl + twr_x, wp_, xp_)
        ras_bound = max(1, ceil((ras_x + rp_x) / ck_per_mc) - t_ras_mc)
        rp_ap_rd = max(1, ceil((rp_ + rd_to_pre_ck + rp_x - xp_) / ck_per_mc) - rtp_mc, ras_bound)
        rp_ap_wr = max(1, ceil((wp_ + wl + half_bl + twr_x + rp_x - xp_) / ck_per_mc) - t_wr_mc, ras_bound)
        return dict(
            tRCD=hop(ck_exact("tRCD"), xp_, col_lo), tRP=hop(rp_x, xp_, xp_),
            tRAS=t_ras_mc, tRC=hop(ck_exact("tRC"), xp_, xp_),
            tWR=t_wr_mc,
            tRP_AP_RD=rp_ap_rd, tRP_AP_WR=rp_ap_wr,
            tRTP=rtp_mc, tRRD=hop(ck_exact("tRRD"), xp_, xp_), tFAW=hop(ck_exact("tFAW"), xp_, xp_),
            tRFC=hop(ck_exact("tRFC"), xp_, xp_), tREFI=int(part["tREFI"] / period_ns),
            tCCD=ck(DDR2_CK_MIN["tCCD"]),
            tWTR=hop(wl + half_bl + twtr_x, wp_, rp_),
            tRTW=max(ck(cl + half_bl + 2 - wl), rd_window_mc),
        )
    return dict(
        tRCD=ns(part["tRCD"]), tRP=ns(part["tRP"]), tRAS=ns(part["tRAS"]),
        tRC=ns(part["tRC"]),
        # tWR is measured from the END of the write burst, and the RTL port
        # contract says so outright (bank_timer.sv: "WR cmd -> earliest PRE
        # (incl WL+BL/2)"). This passed the RAW ns value and broke that
        # contract by WL+BL/2. LiteDRAM adds the same two terms
        # (bankmachine.py: precharge_time = write_latency + tWR + tCCD).
        tWR=ck(wl + half_bl + twr_ck),
        # the auto-precharge path's tRP: under the margin the shared tRP (its
        # tRAS 5 + tRP 2 is the margin's tRC 7 already; the field pays only
        # phase-exact)
        tRP_AP_RD=ns(part["tRP"]), tRP_AP_WR=ns(part["tRP"]),
        tRTP=rtp_mc, tRRD=ns_or_ck("tRRD"), tFAW=ns(part["tFAW"]),
        tRFC=ns(part["tRFC"]), tREFI=int(part["tREFI"] / period_ns),   # floor: never late
        tCCD=ck(DDR2_CK_MIN["tCCD"]),
        tWTR=ck(wl + half_bl + twtr_ck),
        tRTW=max(ck(cl + half_bl + 2 - wl), rd_window_mc),
    )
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
        return applied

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

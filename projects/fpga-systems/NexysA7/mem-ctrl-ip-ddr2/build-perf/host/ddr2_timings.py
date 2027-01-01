# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""The DDR2 board timing derivation: standard library only, no host driver.

Both the host (pumice_device, ddr2_char) and the FPGA build
(granite_fixed_timings.py, run by create_project.tcl under whatever python3
Vivado finds) take the numbers from here, so a FIXED_TIMINGS bitstream and the
host that checks it cannot use two derivations.
"""
from math import ceil
from typing import Dict, Optional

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

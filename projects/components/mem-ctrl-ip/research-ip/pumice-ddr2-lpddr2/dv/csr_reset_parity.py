# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 sean galloway
"""pumice CSR reset-parity manifest (TASK-015 plane 0).

Gated by `bin/check_csr_reset_parity.py`. Every `sw=rw` field in
`pumice_csr.rdl` appears here exactly once, under exactly one of:

    ships=<v>     the reset value IS what we ship. The top suite runs resets, so
                  declaring this says "the suite is testing the shipping design".
                  The gate fails if the reset stops matching <v>.
    swept=(..)    the reset is deliberately NOT a single shipping value because
                  DV varies the field; needs by= (the artifact) and oracle=
                  (what fails if a value is wrong).
    waived="..."  neither, with a reason. Command strobes and counters live here.

`ships` and `swept` are not mutually exclusive in reality -- `policy_mode` both
resets to its shipping value and is swept 0..5. Where both are true this file
records `swept`, because that is the stronger statement: the field is exercised
at more than its reset. `ships` is for the fields where the reset is the ONLY
value anything runs, which is precisely the population pumice BUG-003 came from.

WHY THE FILE IS THIS LONG. It is 103 decisions. Before it existed they were
defaults nobody had read, and one of them (policy_mode resetting to the legacy
build default while the board programmed mode 3) is what BUG-003 was. The
population churns: 73 at TASK-015, 65 after BUG-020 retired the 27 undriven
OBS_* registers, +10 writable fields with the 2026-10-07 LPDDR2 calibration
block, 78 by 2026-11-01 (three added without the count moving), +20 with
the MON_* Ocelus block that day; 101 by 2026-11-30 with the count left at 98 (three
more added without it moving), 103 with TIMINGS_RP_AP that day (MC-031). 111 on 2026-12-06 (pumice TASK-063: the seven SCHED_DIR_* fields, and the
count re-based from 103 to the 104 already listed). 114 on 2026-12-10 (memory-controllers MC-043: SCHED_FAIR_CFG.streak_en / streak_cap, and the count re-based from 111 to the 112 already listed). 117 on 2026-12-17 (the CSR reset ruling: DFI_PHASE.gear_ratio became read-only, driven by the build, and the count re-based from 114 to the 117 already listed -- it had drifted again). 140 on 2026-12-28 (memory-controllers MC-063: SCHED_POLICY.dir_mode, SCHED_DIR_RP, SCHED_KNOBS and SCHED_FR_DIR, 23 fields that were build parameters). DOCUMENTED_FIELD_COUNT below must always
equal len(FIELDS) --
bin/tests/test_check_csr_reset_parity.py enforces it, because a count pinned
anywhere else went stale and red for ten days (BUG-023).

Read-only status is outside the gate (no sw=rw field, nothing to ship):
pumice TASK-063 added SCHED_BANK_CNT_RD0..3 / SCHED_BANK_CNT_WR0..3 (0x1B0 -
0x1CC, the head-record CAM store's per-bank counts, hw-written) with no entry
here and no change to the count; their reset (0, and 0 forever on a build
without HEAD_REC_STORE) is checked by test_pumice_top_csr's bank-count cell.
"""

# Paths are relative to THIS file.
REGMAP = "../regs/generated/pumice_csr_regmap.py"
RDL = "../rtl/macro/pumice_csr.rdl"

# Clock parity. TASK-015: the "54% in sim vs 3% on board" conversion comparison
# in TASK-013 compared a 100 MHz DUT against a 75 MHz one and blamed silicon.
# The board is 75 MHz; the sim default must be the same number.
CLOCK = {
    "hz": 75000000,
    "env": "PUMICE_MC_CLK_HZ",
    "declared_by": "projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host/pumice_char.py",
    "note": "board_ddr2_300 in dv/tbclasses/pumice_dram_configs.py carries the "
            "same 75 MHz; that table is what the sim planes run.",
}

# The page-policy sweep lives in the pumice_top pairwise covering array. It was
# test_pumice_sched_matrix.py, a scheduler-plane matrix; that test targeted a
# plane that moved to common-ip and was removed from the pumice area (Micro Architect
# ruling 2026-10-13: pumice tests must not point at common-ip DUTs).
_SWEEP = "projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/dv/tests/top/test_pumice_config_sweep.py"
_SWEEP_ORACLE = ("golden data integrity through the DFI slave MemoryModel plus the "
                 "telemetry invariants (dv/tbclasses/pumice_telemetry_invariants.py), "
                 "checked in every covering-array cell")
_CONFIGS = "projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/dv/tbclasses/pumice_dram_configs.py"
_JEDEC = ("the JEDEC command-stream checker (dv/tbclasses/pumice_cmd_stream_checker.py) "
          "asserts on the emitted command stream, so a wrong value shows up as a "
          "state or timing violation rather than as a slow run")

# The authoritative population count. bin/tests/test_check_csr_reset_parity.py
# asserts len(FIELDS) == this number; the tripwire only works if the count
# moves in the SAME commit as the fields. BUG-023: the old floor (>= 70) lived
# in bin/tests, was never re-based at BUG-020, and was red for ten days.
DOCUMENTED_FIELD_COUNT = 140

_MON_TEST = "projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/dv/tbclasses/mc_ocelus_tb.py"  # run by dv/tests/top/test_pumice_ocelus.py
_MON_ORACLE = "packets land in the programmed windows with the expected types and counts; with a source off, none do"

FIELDS = {
    # ---- swept: DV runs more than the reset, with an oracle ------------------
    "PAGE_POLICY_CFG.policy_mode": dict(
        swept=(0, 1, 2, 3, 4, 5), by=_SWEEP, oracle=_SWEEP_ORACLE,
        note="All six encodings appear in the covering array: build_default/static_open/"
             "static_close/fixed_open, plus the two retired encodings as a fallthrough regression. Resets to 3, "
             "the shipping default (board: +9.1% col_major, +35.1% col_major_interleaved).",
    ),
    "PAGE_TIMEOUT_CFG.tr_init": dict(
        swept=(0, 1, 2, 4, 8), by=_SWEEP, oracle=_SWEEP_ORACLE,
        note="Only meaningful for the background-close modes. Resets to 0 since 2026-10-23 "
             "(TASK-048: the armed close-on-drain replaced the timer; 2 was the TASK-013 optimum "
             "before close-on-drain existed and cost 3 percent of streaming writes at eight threads).",
    ),
    "DFI_PHASE.bl": dict(
        drives="BL",
        swept=(4, 8), by=_CONFIGS, oracle=_JEDEC,
        note="Six of the twelve named operating points are BL8. One BL per "
             "controller instance, fixed at init. NOTE the reset is 8 while this "
             "board build is BL4 (DDR2CharDriver.BOARD_DRAM_BL), re-written by "
             "program_geometry after every soft_reset -- same divergence as "
             "gear_ratio and MR0, recorded in pumice ISSUE-016. It is `swept` "
             "rather than `waived` because DV genuinely runs both widths.",
    ),

    # ---- ships: the reset is the only value anything runs --------------------
    # MC-044 aggregation CAM: read only when AGG_DEPTH > 0 (not built in the
    # BL4 SKU); the resets are the ruled defaults (Q4 / Q5, 2026-12-14)
    "AGG.enable": dict(ships=0x1, note="gather sub-burst transactions when the CAM is built (ruled Q4)"),
    "AGG.age": dict(ships=0x10, note="16 cycles from allocation, the ruled default (Q4)"),
    "AGG.bypass_thresh": dict(ships=0x00, note="wait only while any record of the direction is queued (ruled Q5)"),
    "AGG.idle": dict(ships=0x2, note="idle evict after 2 idle host cycles, the measured default (2026-12-14)"),
    "ADDR_MAP.bank_lsb": dict(ships=0x0A, note="bits [12:10] of the AXI address select the bank at the shipping geometry"),
    "ADDR_MAP.hash_en": dict(ships=0x0, note="address hashing OFF at reset; MC-054 board 2026-12-21: 2.13x/1.58x/1.28x on "
                                "col_major bl4/bl8/bl16 (one bank per burst), 0.98x on col_major_interleaved, "
                                "0.89x to 1.03x on placed mixed, neutral elsewhere; the host enables it per client"),
    "ADDR_MAP.hash_seed": dict(ships=0x00, note="unused while hash_en=0"),
    # LPDDR2 mode-register OP values the init plane writes with MRW (added
    # 2026-10-15, d6297336c, without a line here -- the gate first ran on
    # 2026-10-23 when TASK-048 staged this file). JEDEC JESD209-2 defaults;
    # consumed only when memtype selects LPDDR2 (TASK-042 board enablement).
    "LP_MR1_OP.VAL": dict(ships=0x23, note="MR1: BL4, sequential, nWR=3 -- the JEDEC default OP; LPDDR2 only"),
    "LP_MR2_OP.VAL": dict(ships=0x01, note="MR2: RL3/WL1 -- the JEDEC default OP; LPDDR2 only"),
    "LP_MR3_OP.VAL": dict(ships=0x02, note="MR3: 40-ohm drive strength -- the JEDEC default OP; LPDDR2 only"),

    # DFI_PHASE.gear_ratio left the gate 2026-12-17 (CSR reset ruling): it is
    # sw=r now, driven by pumice_top from DFI_RATE, so it has no reset to ship.
    "DFI_PHASE.rd_phase": dict(ships=0x0, note="board bring-up tuple, ILA-verified 2026-09-05"),
    "DFI_PHASE.wr_phase": dict(ships=0x0, note="board bring-up tuple, ILA-verified 2026-09-05"),
    "DFI_PHASE.row_phase": dict(ships=0x0, note="TASK-047: every non-column command on phase 0, the legacy placement; the dual-issue lane (deferred) needs 1"),

    "INIT_TIMING0.t_dll_wait": dict(ships=0x0100, note="DDR2 DLL lock, 200 CK at the shipping clock"),
    "INIT_TIMING0.t_init_wait": dict(ships=0x0200, note="power-on wait"),
    "INIT_TIMING1.t_mrd_wait": dict(ships=0x08, note="tMRD; asserted by the init JEDEC check (TASK-016)"),
    "INIT_TIMING1.t_rfc_wait": dict(ships=0x10, note="tRFC during init; asserted by the init JEDEC check"),
    "INIT_TIMING1.t_rp_wait": dict(ships=0x08, note="tRP during init; asserted by the init JEDEC check"),
    "INIT_TUNING.init_timeout_ms": dict(ships=0x0A, note="10 ms init watchdog"),
    "INIT_TUNING.zq_retries": dict(ships=0x3, note="LPDDR2 ZQ calibration retries; inert on DDR2"),

    "MR0.VAL": dict(
        waived="Same class as DFI_PHASE.gear_ratio: the reset 0x0433 is not what the "
               "board runs. DDR2CharDriver.BOARD_MR0 is 0x0432 (BL4/CL3/tWR3) and is "
               "re-written by program_geometry after every soft_reset, then the MRS "
               "chain is restarted (init_force_restart) so the DRAM takes it. "
               "pumice ISSUE-016."),
    "MR1.VAL": dict(ships=0x0000, note="MR1 all-zero is correct for this part"),
    "MR2.VAL": dict(ships=0x0000, note="MR2 is 0 on DDR2"),
    "MR3.VAL": dict(ships=0x0000, note="MR3 is 0 on DDR2"),

    "PASR_BANK_MASK_RANK0.pasr_banks": dict(ships=0x00, note="partial-array self-refresh off; all banks retained"),
    "PASR_SEG_MASK_RANK0.pasr_segs": dict(ships=0x00, note="PASR segment mask unused while PASR is off"),

    "PHY_TIMING.memtype": dict(ships=0x0, note="0 = DDR2, the only part on this board"),
    "PHY_TIMING.refresh_burst": dict(ships=0x1, note="one REF per interval; burst refresh unused"),
    "PHY_TIMING.t_phy_wrlat": dict(
        ships=0x1,
        note="BOTH board host paths program 1 -- pumice_master.SimpleTest (what "
             "`init` uses) and pumice_char.ControllerConfig. The reset was 0x00, "
             "agreeing with neither; this entry is what caught that, and the reset "
             "was changed to 1 rather than the divergence waived.",
    ),
    "PHY_TIMING.t_rddata_en": dict(
        ships=0x6,
        note="Follows `init`: pumice_master.SimpleTest programs t_rddata_en=6 with "
             "rddata_delay=7, the ILA-validated tuple. pumice_char.ControllerConfig "
             "programs 1 with rddata_delay=2 -- a different valid point on the "
             "measured diagonal rddata_delay = t_rddata_en + 1, because the "
             "a7ddrphy data-vs-valid offset is a fixed 1 cycle. Two host paths "
             "disagreeing is pumice ISSUE-015; the reset follows the bring-up "
             "authority. I briefly changed this reset to 1 on the strength of "
             "ControllerConfig alone, before reading what `init` actually programs "
             "-- one host default is not evidence of the shipping value.",
    ),

    "REFRESH_TUNING.page_policy_or": dict(ships=0x0, note="refresh does not override the page policy"),
    "REF_CTRL.mode": dict(ships=0x0, note="all-bank refresh; per-bank refresh is a DDR3/LPDDR3 path"),
    "REF_CTRL.postpone_limit": dict(ships=0x0, note="no refresh postponement; TASK-002 measured tREFI as the only tunable that pays"),
    "REF_CTRL.pullin_limit": dict(ships=0x0, note="no refresh pull-in, same measurement"),
    "REF_TIMING_PB.trefi_pb": dict(ships=0x0000, note="per-bank refresh interval; unused while REF_CTRL.mode=0"),
    "REF_TIMING_PB.trfc_pb": dict(ships=0x00, note="per-bank tRFC; unused while REF_CTRL.mode=0"),

    "SCHED_POLICY.dual_issue": dict(ships=0x1, note="TASK-047 row lane: resets ON since 2026-12-17 (CSR reset ruling; the recommended setting). Inert until DFI_PHASE.row_phase is moved off the column phases, which the host does (row_phase 1), as granite does"),
    "SCHED_POLICY.fast_rd_release": dict(ships=0x1, note="fast read release ON again (2026-11-07): BUG-033 was a lost release token in the scheduler plane (e91fb524e), 24 interleaved board runs clean since; the bit is 6 cycles of read latency"),
    "SCHED_POLICY.fast_rearm_span": dict(ships=0x1, note="memory-controllers BUG-009: the span re-arm of the fast release, reset ON since 2026-12-09 (the Micro Architect); proved in formal/mc_common/mc_cmd_release, measured in test_pumice_core_fast_rearm"),
    "SCHED_POLICY.order_mode": dict(ships=0x0, note="FR-FCFS. TASK-002 measured reordering worth 3.9x, so this is the shipping choice"),
    "SCHED_POLICY.prio_sub": dict(ships=0x0, note="no sub-priority within a pick"),
    "SCHED_POLICY.row_sel": dict(ships=0x0, note="default row selector"),
    "SCHED_POLICY.col_sel": dict(ships=0x0, note="default column selector"),
    "SCHED_POLICY.access_pref": dict(ships=0x0, note="no read/write preference"),
    "SCHED_POLICY.qos_en": dict(ships=0x0, note="QoS off; mechanisms complete (TASK-001) but not in the shipping config"),
    "SCHED_POLICY.age_thresh": dict(ships=0x00, note="unused while order_mode != age_threshold"),

    "SCHED_WR_WM.wr_batch_max": dict(ships=0x10, note="16-command write batch; TASK-007 measured +12.2% bus"),
    "SCHED_WR_WM.wr_high_wm": dict(ships=0x02, note="matches pumice_char TEST_WR_HIGH_WM default"),
    "SCHED_WR_WM.wr_low_wm": dict(ships=0x01, note="matches pumice_char TEST_WR_LOW_WM default"),

    # JEDEC timings. All twelve named operating points in pumice_dram_configs.py
    # derive these, so DV does run other values -- but the RESET set is the board
    # part (MT47H64M16 at DDR2-300 CL3) and that is what ships.
    "TIMINGS_CL_CWL_WR.CL": dict(ships=0x06, note="CL in MC cycles at 75 MHz, board part"),
    "TIMINGS_CL_CWL_WR.CWL": dict(ships=0x04, note="CWL in MC cycles, board part"),
    "TIMINGS_CL_CWL_WR.tWR": dict(ships=0x0F, note="tWR; anchor corrected in the timing-derivation fix"),
    "TIMINGS_CL_CWL_WR.tRFCpb": dict(ships=0x46, note="per-bank tRFC; unused while REF_CTRL.mode=0"),
    "TIMINGS_RC_RCD_RP_RAS.tRC": dict(ships=0x3C, note="board part at 75 MHz"),
    "TIMINGS_RC_RCD_RP_RAS.tRCD": dict(ships=0x0F, note="board part at 75 MHz"),
    "TIMINGS_RC_RCD_RP_RAS.tRP": dict(ships=0x0F, note="board part at 75 MHz"),
    "TIMINGS_RC_RCD_RP_RAS.tRAS": dict(ships=0x28, note="board part at 75 MHz"),
    "TIMINGS_RFC_REFI.tREFI": dict(ships=0x079E, note="7.8 us at 75 MHz; TASK-002: the only refresh tunable that pays"),
    "TIMINGS_RFC_REFI.tRFC": dict(ships=0x0010, note="board part at 75 MHz"),
    "TIMINGS_RRD_FAW_WTR_CCD.tRRD": dict(ships=0x06, note="board part"),
    "TIMINGS_RRD_FAW_WTR_CCD.tFAW": dict(ships=0x23, note="board part"),
    "TIMINGS_RRD_FAW_WTR_CCD.tWTR": dict(ships=0x04, note="board part"),
    "TIMINGS_RRD_FAW_WTR_CCD.tCCD": dict(
        ships=0x04,
        note="the board tCCD CSR was left unprogrammed once (pumice ISSUE-009 family) "
             "-- that is why this field is named here rather than left to a default.",
    ),
    "TIMINGS_RTP_RTW.tRTP": dict(ships=0x04, note="board part"),
    "TIMINGS_RTP_RTW.tRTW": dict(ships=0x06, note="derived from MEASURED DQ occupancy (BUG-014), not a formula"),
    "TIMINGS_RP_AP.tRP_AP_RD": dict(ships=0x0F, note="= tRP's reset, so an unprogrammed field is the shared tRP the self-close reloaded before the register (memory-controllers MC-031); the host programs the derived hop by name (1 at 75 MHz)"),
    "TIMINGS_RP_AP.tRP_AP_WR": dict(ships=0x0F, note="= tRP's reset, as tRP_AP_RD (MC-031); the host programs 2 at 75 MHz"),

    # ---- LPDDR2 calibration / training --------------------------------------
    "CAL_CTRL.zq_en": dict(ships=0x0, note="ZQ periodic calibration disabled by default"),
    "CAL_CTRL.zq_defer_en": dict(ships=0x0, note="ZQ Mode-C deferral disabled by default"),
    "CAL_CTRL.zq_overdue_max": dict(ships=0x0, note="no ZQ overdue limit by default"),
    "CTRL.restart_quiesce_en": dict(ships=0x0, note="restart quiesce off (MC-041); inert unless pumice_core is built with RESTART_QUIESCE=1"),
    "CAL_ZQ_INTERVAL.VAL": dict(ships=0x0, note="ZQ interval 0 = disabled"),
    "CAL_ZQ_TIMING.t_zqcs": dict(ships=0x0, note="ZQCS hold disabled by default"),
    "CAL_ZQ_TIMING.t_zqcl": dict(ships=0x0, note="ZQCL hold disabled by default"),
    "CAL_TRAIN_TIMING.t_mrr": dict(ships=0x2, note="MRR-to-MRR spacing default = 2 MC cycles"),
    "CAL_TRAIN_TIMING.t_readout": dict(ships=0x0, note="MRR readout timeout disabled by default; programmed before cal_start"),

    # ---- waived: command strobes ---------------------------------------------
    "CTRL.init_start": dict(waived="write-1 command strobe, not configuration; reset 0 is the only correct reset"),
    "CAL_CTRL.cal_start": dict(waived="write-1 command (singlepulse since BUG-017, reads 0); not configuration"),
    "CAL_CTRL.cal_abort": dict(waived="write-1 command (singlepulse since BUG-017, reads 0); not configuration"),
    "CTRL.init_force_restart": dict(waived="write-1 command strobe"),
    "CTRL.soft_reset": dict(waived="write-1 command strobe; clears every instrument by design"),
    "CTRL.pwr_req_active": dict(waived="power-state request strobe"),
    "CTRL.pwr_req_low_power": dict(waived="power-state request strobe"),
    "CTRL.pwr_req_self_refresh": dict(waived="power-state request strobe"),
    "CTRL.pwr_req_dpd": dict(waived="power-state request strobe (deep power down)"),

    # ---- Ocelus observability (MON_*, 2026-11-01; inert at HAS_MON = 0) ------
    # The enables are swept by the ocelus top tests; they ship OFF because the
    # windows reset to 0 and a source writing before they are programmed would
    # land on address 0. The windows have no shipping value: the integrator owns
    # the memory map. Every other field ships its reset.
    "MON_CTRL.RD_EN": dict(swept=(0, 1), by=_MON_TEST, oracle=_MON_ORACLE),
    "MON_CTRL.WR_EN": dict(swept=(0, 1), by=_MON_TEST, oracle=_MON_ORACLE),
    "MON_CTRL.CORE_EN": dict(swept=(0, 1), by=_MON_TEST, oracle=_MON_ORACLE),
    "MON_CTRL.ERROR_EN": dict(ships=0x1, note="port monitors report errors once enabled"),
    "MON_CTRL.COMPL_EN": dict(swept=(0, 1), by=_MON_TEST, oracle=_MON_ORACLE),
    "MON_CTRL.TIMEOUT_EN": dict(ships=0x1, note="port monitors report a stuck transaction once enabled"),
    "MON_CTRL.THRESH_EN": dict(ships=0x0, note="threshold packets are trace volume; off unless asked for"),
    "MON_CTRL.FREQ_SEL": dict(ships=0x0, note="counter_freq_invariant index 0: the build's ACLK_MHZ"),
    "MON_CTRL.TIMEOUT_US": dict(ships=0x3E8, note="1 ms of no progress is a stuck transaction"),
    "MON_LATENCY_THRESH.VAL": dict(ships=0x1000, note="threshold packet above 4096 cycles (THRESH_EN)"),
    "MON_ROUTE.PKT_MASK": dict(ships=0x0, note="the port monitors drop nothing by type"),
    "MON_ROUTE.ERR_SELECT": dict(ships=0x9, note="Error and Timeout packets to the error window"),
    "MON_CORE_EV.EV_EN": dict(swept=(0x007F, 0xFFFF), by=_MON_TEST, oracle=_MON_ORACLE),
    "MON_CORE_EV.ACTIVE_THRESH": dict(ships=0x8, note="threshold at the lite's table depth"),
    "MON_WATERMARK.FLUSH": dict(ships=0x8, note="trace beats buffered before a write-out"),
    "MON_WATERMARK.ERR_FLUSH": dict(ships=0x3, note="every error record written as it completes"),
    "MON_BASE_ADDR.VAL": dict(waived="the integrator's memory map; no shipping value. Sources stay off until programmed"),
    "MON_LIMIT_ADDR.VAL": dict(waived="the integrator's memory map; no shipping value"),
    "MON_ERR_BASE_ADDR.VAL": dict(waived="the integrator's memory map; no shipping value"),
    "MON_ERR_LIMIT_ADDR.VAL": dict(waived="the integrator's memory map; no shipping value"),
    # ---- pumice TASK-063: the adaptive read / write switch (HEAD_REC_STORE
    #      builds; inert on the FR-FCFS default). The resets ARE the
    #      recommended values the head-record bitstream runs. ----
    "SCHED_DIR_ADAPT.en": dict(ships=0x1, note="adaptive switch on (BANK_PICK, HEAD_REC_STORE builds only)"),
    "SCHED_DIR_ADAPT.wr_hi": dict(ships=0x0, note="no write watermark: read priority with the starvation bound, as FR-FCFS RD_PRIO (12 cost concurrent col_major_interleaved 0.69x in the proxy)"),
    "SCHED_DIR_ADAPT.wr_lo": dict(ships=0x4, note="write drain released at 4"),
    "SCHED_DIR_ADAPT.idle": dict(ships=0x20, note="32-cycle own-column drought (FR-FCFS FR_DIR_IDLE), raised to the turnaround"),
    "SCHED_DIR_ADAPT.close": dict(ships=0x0, note="the owner closes the other side's open row at once (the 64-column-run fix; 1/2/4 measured worse)"),
    "SCHED_DIR_ADAPT.close_excl": dict(ships=0x0, note="tweak 2 candidate; reset per the TASK-063 measurement"),
    "SCHED_DIR_STARVE.starve": dict(ships=0x80, note="128-cycle starvation bound (512 until 2026-12-17, ISSUE-025)"),
    # ---- memory-controllers MC-043: the MC-037 streak cap, always built on
    #      the record store; the resets are the Micro Architect's rulings ----
    "SCHED_FAIR_CFG.streak_en": dict(ships=0x1, note="streak cap on under records (MC-043 ruled Q6)"),
    "SCHED_FAIR_CFG.streak_cap": dict(ships=0x20, note="32 consecutive column commands per (bank, row) (MC-043 ruled NQ3; tuned in the perf gate)"),
    # MC-063, the shared scheduler register block: the policy knobs that were
    # build parameters on pumice are registers, as on scoria. Each resets to the
    # value the build parameter had (pumice_sched_cfg.svh); the name-for-name
    # equality is gated by common-ip dv/tests/macro/test_mc_sched_cfg_alignment.py.
    # mc_scheduler_plane latches them only at a quiescent point.
    "SCHED_POLICY.dir_mode": dict(ships=0x1, note="CFG_RD_PRIO_EN: read priority, what the build ran before the field existed"),
    "SCHED_DIR_RP.wr_starve": dict(ships=0x200, note="CFG_WR_STARVE: 512 controller cycles a write head may wait under read priority"),
    "SCHED_DIR_RP.wr_burst": dict(ships=0x80, note="CFG_WR_BURST: 128-column write hold cap under read priority"),
    "SCHED_KNOBS.close_on_drain": dict(ships=0x1, note="CFG_CLOSE_ON_DRAIN; pumice_top ANDs the field with the CLOSE_ON_DRAIN build parameter"),
    "SCHED_KNOBS.fr_prepick_ap_last": dict(ships=0x0, note="CFG_PREPICK_AP_LAST"),
    "SCHED_KNOBS.fr_ap_next_row_early": dict(ships=0x1, note="CFG_AP_NEXT_ROW_EARLY"),
    "SCHED_KNOBS.fr_ap_guard_same_row": dict(ships=0x1, note="CFG_AP_GUARD_SAME_ROW"),
    "SCHED_KNOBS.fr_pre_early": dict(ships=0x1, note="CFG_PRE_EARLY"),
    "SCHED_KNOBS.fr_ap_on_conflict": dict(ships=0x1, note="CFG_AP_ON_CONFLICT"),
    "SCHED_KNOBS.fr_ap_drain_open": dict(ships=0x0, note="CFG_FR_AP_DRAIN_OPEN"),
    "SCHED_KNOBS.fr_anre_lane": dict(ships=0x1, note="CFG_FR_ANRE_LANE"),
    "SCHED_KNOBS.fr_ref_early": dict(ships=0x1, note="CFG_FR_REF_EARLY"),
    "SCHED_KNOBS.fr_pre_hold_hit": dict(ships=0x1, note="CFG_FR_PRE_HOLD_HIT"),
    "SCHED_KNOBS.fr_rd_prio": dict(ships=0x1, note="CFG_FR_RD_PRIO"),
    "SCHED_KNOBS.pp_open_drain_arm": dict(ships=0x1, note="CFG_PP_OPEN_DRAIN_ARM"),
    "SCHED_KNOBS.bank_ap_drain_armed": dict(ships=0x1, note="CFG_BANK_AP_DRAIN_ARMED"),
    "SCHED_KNOBS.bank_ap_sibling_hold": dict(ships=0x1, note="CFG_BANK_AP_SIBLING_HOLD"),
    "SCHED_KNOBS.bank_row_fire_stale": dict(ships=0x1, note="CFG_BANK_ROW_FIRE_STALE"),
    "SCHED_KNOBS.bank_dir_owns_rows": dict(ships=0x0, note="CFG_DIR_OWNS_ROWS"),
    "SCHED_KNOBS.bank_dir_hold_idle": dict(ships=0x0, note="CFG_DIR_HOLD_IDLE"),
    "SCHED_FR_DIR.wr_starve": dict(ships=0x200, note="CFG_FR_WR_STARVE"),
    "SCHED_FR_DIR.wr_burst": dict(ships=0x80, note="CFG_FR_WR_BURST"),
    "SCHED_FR_DIR.dir_idle": dict(ships=0x20, note="CFG_FR_DIR_IDLE"),
}

# OBS_ROW_HIT[8] used to appear here as eight sw=rw waivers ("write clears").
# They are sw=r now: pumice BUG-020 wired them and made them free-running like
# every other counter, because onread=rclr could never have worked against a
# field the hardware drives every cycle. Not software-writable, so out of this
# gate's scope -- this gate is about configuration nobody decided about.

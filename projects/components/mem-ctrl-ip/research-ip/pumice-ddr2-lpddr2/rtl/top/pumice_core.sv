// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: pumice_core
// Purpose: The rearchitected pumice DDR2/LPDDR2 controller core. Wires the
//          common-ip planes directly (no pumice-local plane or wrapper):
//            mc_axi4_plane (the single axi4-plane: record intakes, write
//              padder, issue-order read return; RD_RETURN_RING = 0) and
//            mc_store_cam (record CAMs, exact head records; memory-
//              controllers MC-043, split from mc_axi4_rec_plane 2026-12-27),
//            mc_init_plane (JEDEC init + MR shadow + PHY handshake),
//            mc_scheduler_plane (BANK_PICK with the record lock and the
//            MC-037 streak cap + timers + refresh/page; external-init mode), mc_training_plane (LPDDR2 ZQ + DQ cal),
//            mc_dfi_2p1_plane (DFI)
//
//          Host AXI + scheduler + CAMs run on aclk; the DFI phase-packer + PHY
//          run on dfi_clk; the datapath crossing lives in mc_dfi_2p1_plane's
//          CDC (async gaxi FIFOs only). Internal data unit = the DFI word
//          (DFI_DATA_WIDTH); the host AXI data width is the DFI word too (an
//          external 64<->128 dwidth shim is a separate edge concern).
//
//          Config (timings / phases / policy) is delivered on ports here and
//          driven by name from the pumice_csr register block in pumice_top.
//
// Documentation: docs/uarch/PUMICE_DFI_PLANE_UARCH.md (+ the IFC / scheduler specs)
`timescale 1ns / 1ps

`include "reset_defs.svh"

module pumice_core
    import pumice_pkg::*;
    import mc_common_pkg::*;   // Vivado: pkg export of the family symbols is not honored; import explicitly
#(
    // the scheduler settings (CFG_*): one file per controller, see its header
`include "pumice_sched_cfg.svh"
    parameter int AXI_ID_WIDTH   = 8,
    // Ocelus observability (mc_ocelus_plane): lite monitors on the AXI port,
    // mc_monlite on internal events, one AXI-Lite master writing packets to
    // memory (m_axil_mon_*). 0 = not built: the m_axil port idles, status 0.
    parameter bit HAS_MON           = 1'b0,
    parameter int MON_ACLK_MHZ      = 100,      // the monitors' microsecond timeout tick
    parameter logic [7:0]  MON_UNIT_ID   = 8'h20,
    parameter logic [15:0] MON_AGENT_RD  = 16'h0010,
    parameter logic [15:0] MON_AGENT_WR  = 16'h0011,
    parameter logic [15:0] MON_AGENT_CORE = 16'h0012,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int NUM_RANKS      = 1,
    parameter int NUM_BANKS      = 8,
    parameter int ROW_WIDTH      = 14,
    parameter int COL_WIDTH      = 10,
    parameter int DFI_RATE       = 2,
    parameter int DRAM_BEAT_WIDTH = 64,
    // Physical DRAM device word width. When < DRAM_BEAT_WIDTH (e.g. an x16
    // device behind a 32b pumice beat) one pumice beat packs
    // DRAM_BEAT_WIDTH/DRAM_DEVICE_WIDTH physical beats. Default == beat => the
    // legacy 1:1 behaviour (no column/burst scaling).
    parameter int DRAM_DEVICE_WIDTH = DRAM_BEAT_WIDTH,
    parameter int DRAM_BL             = 8,        // burst length, JEDEC device beats (MR0)
    parameter int NUM_ENTRIES    = CFG_NUM_ENTRIES,   // per direction (MC-031)
    // REC_MAX_BURSTS: the record store's longest record in DRAM bursts
    // (mc_rec_wr_cam / mc_rec_rd_cam; MC-043 width ruling 2026-12-11). Longer AXI bursts
    // are cut into more records, so this only sizes counters. 255 = the
    // longest burst the host side issues at the shipping geometry.
    parameter int REC_MAX_BURSTS = 255,
    // MC-043 fairness age gate: the streak cap triggers only once a waiting
    // other-id record has been in the store REC_FAIR_AGE cycles (a power of
    // 2; sized above the suite's longest normal wait, 2026-12-12)
    parameter int REC_FAIR_AGE   = CFG_REC_FAIR_AGE,   // suite max normal wait 1,303 cycles (2026-12-12)
    // MC-044 aggregation CAM (common-ip/docs/mc_agg_cam.md): entries per
    // direction in front of the record intakes, PRD range 2..8 (starting
    // point 4); 0 = not built (the BL4 SKU). Runtime: AGG.enable / age /
    // bypass_thresh.
    parameter int AGG_DEPTH      = 0,
    // MC-048: one pipeline stage on the read head-record lookup (the read
    // issue registered before the record store; mc_store_cam
    // RD_ISS_PIPE, common-ip/docs/mc_record_store.md section 13). 0 = the
    // c31 controller, cycle for cycle.
    parameter bit RD_ISS_PIPE    = 1'b0,
    parameter int N_SRAM_SLOTS   = NUM_ENTRIES,
    parameter int RD_RET_DEPTH   = 32,   // read bursts in flight, issue to R (the return FIFO), power of 2
    parameter bit RD_RET_BYPASS  = 1'b0,  // retired (MC-043): an option of the old mc_rd_return_ring; must be 0 (elaboration error otherwise)
    parameter bit RD_RET_FALLTHRU = 1'b0, // retired (MC-043): as RD_RET_BYPASS; must be 0
    // ----------------------------------------------------------------------
    // RETIRED SELECTORS (MC-043). pumice builds ONE configuration: the record
    // store (mc_store_cam, pooled, exact head records) under the
    // BANK_PICK pick core. The parameters below that once chose among the
    // per-burst path (FR-FCFS core, lagged / per-bank CAM stores, combining,
    // snarf, narrow pack) stay on the port list only so existing
    // instantiations elaborate; the guards after the parameter list
    // ($error, "the retired path") reject any value that asks for the old
    // path, and the rest are unread (the core uses its BP_* localparams).
    // The per-parameter notes below record what each knob did.
    // ----------------------------------------------------------------------
    // Scheduler pick core (mc_common_pkg MC_SCHED_*). MUST be BANK_PICK (1):
    // any other value is an elaboration error. (Until MC-043, 0 built the
    // per-entry FR-FCFS arbiter, mc_cmd_arb_frfcfs, pumice's default
    // 2026-10-22 .. 12-08; it is retired for pumice.)
    parameter int SCHED_CORE     = 1,
    // LPDDR2 training plane (ZQ calibration, DQ calibration) built in. 1 =
    // the research default; a DDR2-only build sets 0 and the plane's generate
    // branches tie the LPDDR2 machinery off (231 LUT / 518 FF on the board,
    // mem-ctrl recovery Phase 3 report 5.10).
    parameter bit HAS_LPDDR2 = 1'b1,
    // pumice BUG-034: write Bs leave in AW order. Unread since MC-043: the
    // record store's write intake always releases one B per AW in AW order.
    parameter bit WR_B_AW_ORDER = 1'b1,
    // memory-controllers MC-034: the per-bank head records rank row hits
    // first (FR-FCFS inside a bank) for the BANK_PICK core; 0 = oldest first.
    parameter bit HEAD_HIT_FIRST = 1'b0,
    // memory-controllers MC-034 step 2: the per-bank CAM store. N > 0 splits
    // each direction's CAM into NUM_BANKS CAMs of N entries (NUM_BANKS x N per
    // direction, NUM_ENTRIES then unused): admission per bank, age order per
    // bank, the head records scanning one bank's CAM. Needs SCHED_CORE =
    // BANK_PICK. BANK_CAM_WR_POOL = the write-data SRAM slots shared by the bank
    // CAMs (0 = one per entry). 0 = one pooled CAM, the only value built (MC-043).
    parameter int BANK_CAM_DEPTH = 0,
    parameter int BANK_CAM_WR_POOL    = 0,
    // memory-controllers MC-034: BANK_PICK auto-precharges on the armed
    // drain close under the runtime page policy, as the FR-FCFS core does.
    parameter bit BANK_AP_DRAIN_ARMED = 1'b0,
    // memory-controllers MC-034: BANK_PICK direction ownership (mc_cmd_arb_bank
    // DIR_OWNS_ROWS / DIR_HOLD_IDLE, granite's 1 / 8): the direction holding
    // the bus may close the other direction's row and keeps the bus while it
    // has a queued head for up to N idle cycles. 0 / 0 = off. FR-FCFS ignores both.
    parameter bit BANK_DIR_OWNS_ROWS = CFG_DIR_OWNS_ROWS,
    parameter int BANK_DIR_HOLD_IDLE = CFG_DIR_HOLD_IDLE,
    // memory-controllers MC-034: BANK_PICK withholds a close-page auto-precharge
    // while a same-row entry is live behind the column (FR-FCFS's !sibling).
    parameter bit BANK_AP_SIBLING_HOLD = 1'b0,
    // memory-controllers MC-034: a main-lane row command masks its pair one
    // more cycle, so the row lane does not load a pair just activated.
    parameter bit BANK_ROW_FIRE_STALE = 1'b0,
    // memory-controllers MC-034: BANK_PICK's read-priority direction register
    // (mc_cmd_arb_bank HAS_RD_PRIO, MC-024): reads run uncapped, a write hold
    // is capped at BANK_WR_BURST columns (0 = no cap), and the bus leaves the
    // reads after a write head waits BANK_WR_STARVE cycles (0 = never).
    // Constants here: pumice has no SCHED_POLICY.dir_mode / SCHED_DIR_RP CSRs
    // (granite carries both). 0 = the symmetric register, bit-identical.
    parameter bit BANK_RD_PRIO   = 1'b0,
    parameter int BANK_WR_STARVE = CFG_WR_STARVE,
    parameter int BANK_WR_BURST  = CFG_WR_BURST,
    // pumice TASK-063 (from scoria TASK-013): the HEAD-RECORD CAM STORE
    // configuration, one switch. 1 builds:
    //   - SCHED_CORE forced to BANK_PICK (the family core);
    //   - on the pooled CAM store (BANK_CAM_DEPTH 0, HEAD_HIT_FIRST 0): EXACT
    //     per-bank head / head2 records off flops (mc_bank_head_records
    //     HEAD_EXACT; mc_cmd_arb_bank EXACT_REC, no pop shadow); on the
    //     per-bank CAM store (BANK_CAM_DEPTH > 0) or with HEAD_HIT_FIRST the
    //     lagged records (one cycle behind; the pick core's pop shadow);
    //   - the CAM lookups CAM_LOOKUP (below) on the store and the pick core;
    //   - the per-bank allocated-entry counts (BANK_CNT), out on
    //     stat_bank_cnt_{wr,rd}_o -> SCHED_BANK_CNT_{WR,RD}0..3 CSRs;
    //   - MC-034's BANK_PICK knobs (BANK_AP_DRAIN_ARMED, BANK_AP_SIBLING_HOLD,
    //     BANK_ROW_FIRE_STALE, BANK_RD_PRIO) on: the configuration that took
    //     BANK_PICK level with FR-FCFS on pumice (MC-034's "rf").
    // Since MC-043 it MUST be 1 (elaboration error otherwise): the record
    // store is the pooled exact head-record store, BANK_PICK the only core.
    parameter bit HEAD_REC_STORE = (SCHED_CORE == 1),
    // pumice TASK-063: with HEAD_REC_STORE on the pooled CAM store, 1 = the
    // EXACT records (the CAM's next-edge events, no lag; scoria TASK-013), 0 =
    // the lagged records (registered from the CAM flops alone, one cycle
    // behind; the pick core's pop shadow and lookup shadow cover the lag).
    // The exact form puts the scheduler's fire -> CAM pop -> record next state
    // in one cycle: 19 levels, -1.13 ns at 75 MHz on the Nexys A7 (2026-12-06).
    // UNREAD since MC-043: the record store's head records are always exact
    // (HR_EXACT), whatever this is set to.
    parameter bit HEAD_REC_EXACT = 1'b0,
    // memory-controllers MC-037 row-hit streak cap with AXI-id batch fairness
    // (mc_scheduler_plane HAS_STREAK_CAP), as scoria builds it. pumice does
    // not ship it (0 = not built, bit-identical); it is here so the cap can
    // be exercised on BANK_PICK with the LAGGED head-record store and its
    // lookup lanes, the one combination no product builds
    // (memory-controllers BUG-009 follow-up). fair_en_i / fair_cap_i shape it.
    parameter bit HAS_STREAK_CAP = 1'b0,
    // pumice TASK-063: the CAM lookups the head-record CAM store builds and
    // BANK_PICK consumes (mc_common_pkg MC_LU_* bit mask; MC_LU_ROW_HIT = the
    // per-bank oldest row hit, FR-FCFS inside the bank). Read only with
    // HEAD_REC_STORE = 1; '0 there = the store without lookups (ablation).
    parameter logic [mc_common_pkg::MC_LU_N-1:0] CAM_LOOKUP = mc_common_pkg::MC_LU_N'(1) << mc_common_pkg::MC_LU_ROW_HIT,
    parameter bit WR_MERGE_EN = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; 1 is an elaboration error since MC-043 (not built on the record store) // write combining in the wr CAM: two partial writes to one DRAM burst commit once (pumice TASK-060)
    // FPGA SKU knobs (memory-controllers MC-006, ISSUE-001 rows 3, 9, 12): the
    // snarf read-your-write forward and the narrow-transfer pack are AXI4
    // latency / generality features the DDR2 board never exercises; both sit
    // on the same-cycle cones the 75 MHz review named (snarf = the rd_cam
    // failing set, narrow = the AW/AR rewrite through the host edge). Both are
    // 0 and must stay 0: neither is built on the record store (MC-043; the
    // narrow pack needs the read return ring, which pumice does not build).
    parameter bit HAS_SNARF   = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; 1 is an elaboration error since MC-043 (not built on the record store)
    parameter bit RD_PER_ID      = !HAS_SNARF, // MUST be 1 (MC-043): R interleaves ids (the axi4-plane's return FIFO, RD_RETURN_RING 0, answers in issue order, one id's bursts in AR order); also feeds mc_perf_counters R_PER_ID
    parameter bit NARROW_EN   = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; 1 is an elaboration error since MC-043 (not built on the record store)
    // Performance counters (mc_perf_counters; Micro Architect 2026-12-09):
    // 1 builds them and drives perf_stat_o, the PERF_* CSRs. 0 (default) = no
    // counter logic, perf_stat_o reads 0, the core bit-identical to before.
    parameter bit PUMICE_PERF_CNT = 1'b0,
    parameter bit RUNTIME_PICK_MODES = 1'b0, // passed to mc_scheduler_plane, where it feeds only the retired FR-FCFS core (SCHED_POLICY order / row / col / access knobs, MC-009 c); inert on BANK_PICK, the only pumice core since MC-043
    parameter bit RD_MERGE_EN = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; 1 is an elaboration error since MC-043 (not built on the record store) // read combining in the rd CAM: two reads of one unissued DRAM burst issue once, the ring returns it twice (pumice TASK-060)
    parameter bit DFI_CDC_EN = 1'b1, // 0 = aclk and dfi_clk are one clock: no DFI crossing, synchronous FIFOs
    // DFI command CDC FIFO depth (mc_dfi_cdc CMD_DEPTH). It sits DOWNSTREAM
    // of the scheduler's fire, so a stall on its write side would be
    // invisible to the arbiter's JEDEC counters and would compress the
    // in-order stream behind it (the TASK-007 class). Suspected for pumice
    // BUG-033 (2026-11-07) and cleared: the formal LINERATE task proves the
    // plane default of 8 streams a burst at one command per cycle, and the
    // board failed identically at 32. Kept at 32 as margin for the real
    // two-clock crossing; the write-side stall counter in mc_dfi_cdc is the
    // check that it never fills.
    parameter int DFI_CMD_FIFO_DEPTH = 32,
    parameter bit FAST_RD_RELEASE = CFG_FAST_RD_RELEASE, // build the mc_scheduler_plane fast release (commands skip the CMD_DELAY write-data lead while no write is in the line); runtime enable SCHED_POLICY.fast_rd_release (reset ON since 2026-11-07; it was reset OFF 11-04..11-07 as the pumice BUG-033 workaround)
    parameter bit FAST_REARM_SPAN = CFG_FAST_REARM_SPAN, // build the span re-arm of the fast release (memory-controllers BUG-009, mc_cmd_release); runtime select SCHED_POLICY.fast_rearm_span (reset ON = the span rule since 2026-12-09; 0 = the idle-run rule)
    parameter bit CLOSE_ON_DRAIN = CFG_CLOSE_ON_DRAIN, // last same-row column carries auto-precharge.
    // The FR-FCFS-core knobs below (PREPICK_AP_LAST .. ROW_HIT_HELD) are still
    // passed to mc_scheduler_plane but are read only by the FR-FCFS core,
    // retired for pumice at MC-043: inert on this build. Notes kept as history.
    // PREPICK_AP_LAST (memory-controllers MC-031): 0 = the FR-FCFS core decides
    // close-on-drain at the fire stage alone (w_ap_last && !w_ap_sibling on the
    // live pool); the pre-pick's age-order hint was the arbiter's worst path at
    // NUM_ENTRIES 16 (-1.49 ns at 75 MHz) and adds a close only when the page
    // policy disarms the bank in the two cycles before the fire.
    parameter bit PREPICK_AP_LAST = 1'b0,
    // AP_NEXT_ROW_EARLY (memory-controllers MC-032): the FR-FCFS core's read
    // row turn behind an RDA at the JEDEC floor (tRTP + tRP_AP + tRCD): the
    // next row's ACT classifies from the RDA as it fires (while no column
    // waits in the arbiter's snapshot), and the new row's speculative column
    // skips the AP column guard (the fire stage checks the live row).
    // col_major read 353 -> 381 MB/s on the proxy at 75 MHz.
    parameter bit AP_NEXT_ROW_EARLY = 1'b1,
    // AP_GUARD_SAME_ROW (memory-controllers BUG-007): under an auto-precharge
    // page mode the FR-FCFS core spaced a row's columns one pick-pipeline
    // transit apart (4 cycles), guarding against an AP that the fire stage
    // drops anyway while a same-row entry is live. With it, the guard holds
    // only against a column on a different row: close_page col_major AxLEN 4
    // 123 / 136 -> 232 / 286 MB/s on the proxy (floor 240 / 300).
    parameter bit AP_GUARD_SAME_ROW = 1'b1,
    // PRE_EARLY (memory-controllers BUG-007 gap 1): the FR-FCFS demand PRE
    // classifies while its bank's last column is still in the pick pipeline
    // and holds at the fire stage for tRTP / tWR, instead of waiting for the
    // column to clear the pipe and walking the three pick stages behind it.
    parameter bit PRE_EARLY = 1'b1,
    // AP_ON_CONFLICT (memory-controllers BUG-007 gap 2): an FR-FCFS column
    // auto-precharges when no same-row entry is live and another row's demand
    // is queued on its bank, in every page mode (page mode 0 never arms the
    // drain close, so it paid a demand PRE per row).
    parameter bit AP_ON_CONFLICT = 1'b1,
    // FR_AP_DRAIN_OPEN (memory-controllers BUG-007 gap 2): under page mode 0
    // with the legacy policy OPEN (the board's open_page preset) an FR-FCFS
    // column would auto-precharge whenever no same-row entry is live, as
    // BANK_PICK's build close-on-drain does there. Measured and NOT taken:
    // +22 MB/s on open_page random and +4 / +6 on col_ilv in the char proxy,
    // but it chops page-hit streams whose window runs dry and breaks the
    // fixed_open mode switch (eight pumice_core cells; BUG-007).
    parameter bit FR_AP_DRAIN_OPEN = 1'b0,
    // FR_RD_PRIO (memory-controllers BUG-007 gap 4): the FR-FCFS core's
    // read-priority direction register in place of the SCHED_WR_WM watermark
    // drain: reads own the column bus uncapped, the writes take it after
    // FR_WR_STARVE cycles of waiting, when the reads run dry or stall
    // FR_DIR_IDLE cycles, and hold it for at most FR_WR_BURST columns. The
    // other direction's row commands only prepare banks the owner is not
    // using. Constants (BANK_PICK's MC-024 values); the watermark CSRs are
    // inert with it on.
    parameter bit FR_RD_PRIO   = 1'b1,
    // FR_REF_EARLY (memory-controllers BUG-007): the FR-FCFS refresh turn on
    // the floor -- the drain PRE held at the fire stage for tWR instead of
    // re-guarded behind the last column, the ACT behind the REF classified
    // while tRFC counts and held for the rest.
    parameter bit FR_REF_EARLY = 1'b1,
    // FR_ANRE_LANE (memory-controllers BUG-007 gap 3): with the row lane on,
    // the read auto-precharge's next-row ACT classifies in the RDA's fire
    // cycle even beside other banks' pending columns (it rides lane 2), so
    // bank_interleave col_major AxLEN 4 reads each bank at tRC, not tRC + 1.
    parameter bit FR_ANRE_LANE = 1'b1,
    // FR_PRE_HOLD_HIT (memory-controllers ISSUE-012): no FR-FCFS demand PRE
    // on a bank whose open row still has live demand outside the pick pipe.
    // A column's auto-precharge is demoted while a same-row entry is live, so
    // the row stays open for it; without this a younger row-miss's PRE (on
    // the row lane, beside another bank's column) closed the row under the
    // waiting entry, which then re-opened it: bank_interleave col_major
    // AxLEN 16, 568 write-phase PRE + same-row ACT pairs.
    parameter bit FR_PRE_HOLD_HIT = 1'b1,
    // PP_OPEN_DRAIN_ARM (memory-controllers MC-035): page mode 0 (the board's
    // open_page preset) closes a bank on drain where the page policy's
    // predictor has armed it (short rows followed by another row), as
    // fixed_open does; streams keep their rows. The predictor's history
    // restarts on every page-mode change.
    parameter bit PP_OPEN_DRAIN_ARM = CFG_PP_OPEN_DRAIN_ARM,
    parameter int FR_WR_STARVE = 512,
    parameter int FR_WR_BURST  = 128,
    parameter int FR_DIR_IDLE  = 32,
    // ROW_HIT_HELD (memory-controllers MC-033 cut 1): the FR-FCFS classify
    // reads a row-hit bit held per CAM slot (mc_row_hit_track) instead of
    // comparing every entry's row against its bank's open row. Same pick,
    // shorter classify cone. The held bit's load path takes the AR / AW
    // push, which is the slot's row only without write combining, so it is
    // built only with WR_MERGE_EN = 0 (the FPGA SKU).
    parameter bit ROW_HIT_HELD = 1'b1,
    // DUAL_ISSUE (TASK-047): build the scheduler's row lane -- a demand ACT /
    // PRE in the same DFI word as a column, on DFI_PHASE.row_phase. Runtime
    // enable SCHED_POLICY.dual_issue; the lane runs only on DDR2 with row_phase
    // off both column phases and one column command per DFI word. BUILT BY
    // DEFAULT since 2026-11-27 (TASK-047 closed: board-clean at 75 MHz,
    // mixed_bl8 +9 / +40 percent, every +19 / +25); the CSR resets OFF, so a
    // build with the lane and the enable clear is cycle-identical to 0.
    parameter bit DUAL_ISSUE     = CFG_DUAL_ISSUE,
    // RESTART_QUIESCE (memory-controllers MC-041; scoria TASK-012 parity, the
    // Micro Architect 2026-12-06): a runtime init restart (CTRL.init_force_
    // restart) quiesces first when CTRL.restart_quiesce_en is set -- init_done
    // drops, demand stops, the pick core (FR-FCFS or BANK_PICK) closes every
    // open bank through its normal PRE path, issued reads return and
    // committed writes drain, then the DDR2 / LPDDR2 init chain re-runs
    // (mc_xddr2_init_sequencer RESTART_QUIESCE). 0 (default) = not built,
    // bit-identical: a restart re-runs the init chain at once.
    parameter bit RESTART_QUIESCE = CFG_RESTART_QUIESCE,
                                         // Off since BUG-027 (the "youngest schedulable"
                                         // predicate chopped page-hit write streams); back
                                         // on with the exact predicate of TASK-044 (a
                                         // pending same-row write counts as demand).
    parameter int CMD_DELAY      = 0,    // command release delay (aclk); 0 = auto: 5 + 2*BURST_WORDS (WR data must lead)
    parameter int AGE_WIDTH      = 16,
    // DV knob: arm the scheduler's command-history scoreboard (JEDEC same-bank
    // sequencing audit, $fatal on violation). 0 = generate-off, zero cost.
    parameter int CMD_HISTORY_EN = 0,
    // Windows for the DFI-WIRE checker (common mc_dfi_cmd_path). Separate from the
    // scheduler's HIST_T_*: same numbers, but a TB may want the wire checker
    // armed while the scheduler one is not, or vice versa.
    parameter int HIST_T_RFC_CORE = 0,
    parameter int HIST_T_RTW_CORE = 0,
    parameter int HIST_T_WTR_CORE = 0,

    // Narrow-device derivations: addr_mapper column stride is the physical
    // device word (BYTE_OFFSET_WIDTH), and the JEDEC burst length scales down
    // to pumice DRAM beats (BL_PUMICE). Ratio 1 => BYTE_OFFSET_WIDTH=log2(beat
    // bytes) and BL_PUMICE=DRAM_BL, i.e. exactly the legacy values.
    parameter int BYTE_OFFSET_WIDTH = $clog2(DRAM_DEVICE_WIDTH / 8),
    parameter int BL_SHIFT   = (DRAM_BEAT_WIDTH > DRAM_DEVICE_WIDTH)
                             ? $clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH) : 0,
    parameter int BL_PUMICE  = DRAM_BL >> BL_SHIFT,

    // ---- sub-DFI-word burst framing (task #146) --------------------------
    // A JEDEC burst is BL_PUMICE DRAM beats. In DFI words that is
    // BL_PUMICE/DFI_RATE. Two regimes, exactly one active for a given build:
    //   * burst >= one DFI word (legacy, incl. x64 BL8 and rate2 x16):
    //       BURST_WORDS = BL_PUMICE/DFI_RATE DFI words per burst, N_SUBCMD = 1.
    //       One AXI beat == one DFI word feeds BURST_WORDS beats/burst as today.
    //   * burst <  one DFI word (the board: gear 1:4 + x16 BL4):
    //       one DFI word holds N_SUBCMD = DFI_RATE/BL_PUMICE JEDEC bursts, so
    //       BURST_WORDS clamps to 1 (the DFI word IS the transfer unit) and the
    //       DFI plane issues N_SUBCMD consecutive-column DRAM commands per word.
    // Both quantities are derived from the compile params (build-for-max sizes
    // every bus); N_SUBCMD>1 is a normal config, not a special case. Legacy
    // (N_SUBCMD==1) is bit-identical: BURST_WORDS==BL_PUMICE/DFI_RATE as before.
    parameter int BURST_WORDS = (BL_PUMICE >= DFI_RATE) ? (BL_PUMICE / DFI_RATE) : 1,
    parameter int N_SUBCMD    = (DFI_RATE > BL_PUMICE) ? (DFI_RATE / BL_PUMICE) : 1,
    // Column stride (device-word units, addr_mapper granularity) between the
    // N_SUBCMD sub-bursts of one DFI word = one JEDEC burst = DRAM_BL device beats.
    parameter int SUB_COL_STRIDE = DRAM_BL,
    // DFI-phase stride between the packed sub-bursts (= BL_PUMICE = the phases
    // one JEDEC burst occupies). The N_SUBCMD sub anchors {0, BL_PUMICE, ...}
    // tile the DFI cycle: N_SUBCMD*BL_PUMICE == DFI_RATE in the sub-word regime.
    parameter int SUB_PHASE_STRIDE = (N_SUBCMD > 1) ? (DFI_RATE / N_SUBCMD) : 1,

    // internal data unit = DFI word
    parameter int DFI_DATA_WIDTH = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DW  = DFI_DATA_WIDTH,      // host AXI data width == DFI word
    parameter int SW  = DW / 8,
    parameter int IW  = AXI_ID_WIDTH,
    parameter int AW  = AXI_ADDR_WIDTH,
    parameter int UW  = 1,
    parameter int RKW = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1,
    parameter int BKW = $clog2(NUM_BANKS),
    parameter int PHW = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 1,
    parameter int N_LU = NUM_BANKS,
    // DFI geometry
    parameter int DFI_STRB_WIDTH = DW / 8,
    parameter int DFI_EN_WIDTH   = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int DFI_ADDR_BUS_W = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W = BKW * DFI_RATE,
    parameter int DFI_CTRL_BUS_W = 1 * DFI_RATE,
    parameter int DFI_CS_BUS_W   = NUM_RANKS * DFI_RATE
) (
    // ---- controller clock (host AXI + scheduler + CAMs) ----
    input  logic                       aclk,
    input  logic                       aresetn,
    // ---- DFI/PHY clock ----
    input  logic                       dfi_clk,
    input  logic                       dfi_rstn,

    // ---- config (ports; CSR rebuild is a follow-up) ----
    input  memtype_e                   memtype_i,
    input  page_policy_e               page_policy_i,

    // ---- runtime page-policy (TASK-001 Axis 2); all-zero = legacy ----
    input  logic [2:0]                 page_mode_i,
    input  logic [7:0]                 page_tr_init_i,
    input  logic [1:0]                 sched_order_mode_i,
    input  logic [1:0]                 sched_row_sel_i,
    input  logic [1:0]                 sched_col_sel_i,
    input  logic [1:0]                 sched_access_pref_i,
    input  logic [7:0]                 sched_wr_high_wm_i,
    input  logic [7:0]                 sched_wr_batch_max_i,
    input  logic [7:0]                 sched_wr_low_wm_i,
    input  logic [1:0]                 sched_prio_sub_i,
    input  logic                       sched_qos_en_i,
    input  logic [7:0]                 sched_age_thresh_i,
    // stall-cause attribution (TASK-006)
    output logic [31:0]                stall_bp_o,
    output logic [31:0]                stall_refresh_o,
    output logic [31:0]                stall_turnaround_o,
    output logic [31:0]                stall_tccd_o,
    output logic [31:0]                stall_actlimit_o,
    output logic [31:0]                stall_banktimer_o,
    output logic [31:0]                stall_noreq_o,
    output logic [31:0]                stat_page_hit_o,
    output logic [31:0]                stat_row_hit_o [NUM_BANKS],  // per-bank row hits (BUG-020)
    output logic [31:0]                stat_page_miss_o,
    output logic [31:0]                stat_page_empty_o,
    output logic [31:0]                stat_act_o,
    output logic [31:0]                stat_pre_o,
    output logic [31:0]                stat_ref_o,
    output logic [31:0]                stat_ref_busy_o,   // TASK-012
    // performance counters (PUMICE_PERF_CNT; '0 and snap unread otherwise)
    input  logic                       perf_snap_i,       // PERF_CTRL.snap
    output mc_perf_stat_t              perf_stat_o,
    output logic [31:0]                stat_merge_o,      // TASK-060: write merges
    output logic [31:0]                stat_rd_merge_o,   // TASK-060: read merges (MC-044: aggregation joins)
    // MC-044 aggregation CAM controls (AGG CSR); unread when AGG_DEPTH = 0
    input  wire logic                  agg_enable_i        = 1'b0,
    input  wire logic [5:0]            agg_age_i           = '0,
    input  wire logic [4:0]            agg_bypass_thresh_i = '0,
    input  wire logic [3:0]            agg_idle_i          = '0,
    // pumice TASK-063: allocated entries per bank in the write / read CAM,
    // 0..entries (HEAD_REC_STORE; 0 otherwise) -- the SCHED_BANK_CNT_* CSRs.
    // Flopped in the store on aclk, the CSR block's clock.
    output logic [7:0]                 stat_bank_cnt_wr_o [NUM_BANKS],
    output logic [7:0]                 stat_bank_cnt_rd_o [NUM_BANKS],
    // pumice TASK-063: the adaptive read / write switch (HEAD_REC_STORE builds;
    // unread otherwise) -- SCHED_DIR_ADAPT / SCHED_DIR_STARVE. Defaults are
    // the recommended values (the CSR resets): on, no write watermark (read
    // priority, as FR-FCFS RD_PRIO; 12 / 4 turned the bus every ~100 cycles on
    // concurrent col_major_interleaved, proxy 0.69x), release 4, 32 idle
    // cycles (FR-FCFS's FR_DIR_IDLE),
    // 128-cycle starvation bound (CFG_DIR_STARVE).
    input  wire logic                  dir_adapt_en_i = CFG_DIR_ADAPT,
    input  wire logic [5:0]            dir_wr_hi_i    = 6'(CFG_DIR_WR_HI),
    input  wire logic [5:0]            dir_wr_lo_i    = 6'(CFG_DIR_WR_LO),
    input  wire logic [7:0]            dir_idle_i     = 8'(CFG_DIR_IDLE),
    input  wire logic [11:0]           dir_starve_i   = 12'(CFG_DIR_STARVE),
    input  wire logic [3:0]            dir_close_i    = 4'd0,    // the owner closes a row the other side holds at once (FR-FCFS's ownership)
    input  wire logic                  dir_close_excl_i = 1'b0,  // ... only when it has no column request elsewhere (tweak 2)

    input  logic [4:0]                 bank_lsb_i,
    input  logic                       hash_en_i,
    input  logic [7:0]                 hash_seed_i,
    input  logic [7:0]                 t_rcd_i, t_rp_i, t_ras_i, t_rc_i, t_wr_i, t_rtp_i,
    input  logic [7:0]                 t_rp_ap_rd_i, t_rp_ap_wr_i,   // the self-close's tRP per path (TIMINGS_RP_AP, MC-020; pumice since MC-031)
    input  logic [7:0]                 t_faw_i, t_rrd_i, t_wtr_i, t_rtw_i, t_ccd_i,
    input  logic [15:0]                t_refi_i,
    // DV/bring-up knob: pulse to reload the tREFI countdown immediately
    // with the current t_refi_i (it otherwise reloads only on expiry).
    // Tie to 0 in production -- no effect unless pulsed.
    input  logic                       refi_reload_i,
    input  logic [15:0]                t_rfc_i,
    input  logic [3:0]                 refresh_burst_i,
    input  logic [3:0]                 ref_postpone_i,
    input  logic [3:0]                 ref_pullin_i,
    input  logic [1:0]                 ref_mode_i,
    input  logic [15:0]                ref_trefi_pb_i,
    input  logic [7:0]                 ref_trfc_pb_i,
    input  logic [15:0]                t_init_wait_i, t_dll_wait_i,
    input  logic [7:0]                 t_mrd_wait_i, t_rp_wait_i, t_rfc_wait_i,
    input  logic [15:0]                mr0_i, mr1_i, mr2_i, mr3_i,  // CSR MR0..MR3.VAL
    input  logic [7:0]                 lp_mr1_op_i, lp_mr2_op_i, lp_mr3_op_i, // CSR LP_MR1/2/3_OP
    input  logic                       init_restart_i,              // CTRL.init_force_restart
    // CTRL.restart_quiesce_en (RESTART_QUIESCE builds; unread otherwise),
    // sampled at the init_restart_i rising edge
    input  wire logic                  restart_quiesce_en_i = 1'b0,
    input  logic [PHW-1:0]             rd_phase_i, wr_phase_i,
    input  logic [PHW-1:0]             row_phase_i,     // DFI_PHASE.row_phase: every non-column command
    input  logic                       dual_issue_en_i, // SCHED_POLICY.dual_issue (DUAL_ISSUE builds)
    input  logic                       fast_rd_en_i,    // SCHED_POLICY.fast_rd_release (FAST_RD_RELEASE builds)
    input  logic                       fast_rearm_span_i, // SCHED_POLICY.fast_rearm_span (FAST_REARM_SPAN builds; BUG-009)
    // the MC-037 streak cap's runtime enable and cap (SCHED_FAIR_CFG); on / 32
    // under the record store (ruled Q6 / NQ3)
    input  wire logic                  fair_en_i  = 1'b1,
    input  wire logic [7:0]            fair_cap_i = 8'(CFG_FAIR_CAP),
    input  logic [7:0]                 t_phy_wrlat_i, t_rddata_en_i,
    // Active DFI gear = log2(active DFI rate). DFI_RATE is the compile-time MAX
    // that sizes all buses; gear_i selects the active phase count at runtime.
    // gear_i = log2(DFI_RATE) (board/default) => active_rate == DFI_RATE => the
    // DFI en masks are all-ones => behaviour is bit-identical to today.
    input  logic [1:0]                 gear_i,
    // JEDEC burst length (device beats: 4/8/16) — the single source of truth for
    // the burst geometry (task #146, DFI_PHASE.bl CSR). Combined with gear_i it
    // derives the ACTIVE sub-DFI-word framing (n_subcmd / col stride) below. The
    // datapath is BUILT for MAX (compile params); this is the runtime selector,
    // so a wrong value is bad config, never a synth mismatch. Board/default value
    // (== compile DRAM_BL) reproduces the compile-time framing bit-for-bit.
    input  logic [3:0]                 bl_i,
    output logic [3:0]                 cl_o, cwl_o, bl_o,
    output logic                       init_done_o,

    // ---- training plane controls / status (CSR) ----
    input  logic                       zq_en_i,
    input  logic                       zq_defer_en_i,
    input  logic [31:0]                zq_interval_i,
    input  logic [15:0]                t_zqcs_i,
    input  logic [15:0]                t_zqcl_i,
    input  logic [12:0]                zq_overdue_max_i,
    input  logic                       cal_start_i,
    input  logic                       cal_abort_i,
    input  logic [15:0]                t_mrr_i,
    input  logic [15:0]                t_readout_i,
    output logic [DFI_DATA_WIDTH-1:0]  mrr32_data_o,
    output logic [DFI_DATA_WIDTH-1:0]  mrr40_data_o,
    output logic                       cal_busy_o,
    output logic                       cal_done_o,
    output logic                       cal_err_o,
    output logic                       zq_busy_o,
    output logic                       zq_overdue_o,
    output logic [15:0]                zqcs_total_o,

    // ---- Ocelus observability (HAS_MON) ----
    input  mc_mon_cfg_t    mon_cfg_i,
    output mc_mon_stat_t   mon_stat_o,
    output logic           mon_irq_o,          // one pulse per error record landed
    output logic           m_axil_mon_awvalid,
    input  logic           m_axil_mon_awready,
    output logic [31:0]    m_axil_mon_awaddr,
    output logic [2:0]     m_axil_mon_awprot,
    output logic           m_axil_mon_wvalid,
    input  logic           m_axil_mon_wready,
    output logic [63:0]    m_axil_mon_wdata,
    output logic [7:0]     m_axil_mon_wstrb,
    input  logic           m_axil_mon_bvalid,
    output logic           m_axil_mon_bready,
    input  logic [1:0]     m_axil_mon_bresp,
    // ---- host AXI4 (data width = DFI word; external dwidth shim separate) ----
    input  logic [IW-1:0]  s_axi_awid,   input logic [AW-1:0] s_axi_awaddr,
    input  logic [7:0]     s_axi_awlen,  input logic [2:0]    s_axi_awsize,
    input  logic [1:0]     s_axi_awburst,input logic          s_axi_awlock,
    input  logic [3:0]     s_axi_awcache,input logic [2:0]    s_axi_awprot,
    input  logic [3:0]     s_axi_awqos,  input logic [3:0]    s_axi_awregion,
    input  logic [UW-1:0]  s_axi_awuser, input logic          s_axi_awvalid,
    output logic           s_axi_awready,
    input  logic [DW-1:0]  s_axi_wdata,  input logic [SW-1:0] s_axi_wstrb,
    input  logic           s_axi_wlast,  input logic [UW-1:0] s_axi_wuser,
    input  logic           s_axi_wvalid, output logic         s_axi_wready,
    output logic [IW-1:0]  s_axi_bid,    output logic [1:0]   s_axi_bresp,
    output logic [UW-1:0]  s_axi_buser,  output logic         s_axi_bvalid,
    input  logic           s_axi_bready,
    input  logic [IW-1:0]  s_axi_arid,   input logic [AW-1:0] s_axi_araddr,
    input  logic [7:0]     s_axi_arlen,  input logic [2:0]    s_axi_arsize,
    input  logic [1:0]     s_axi_arburst,input logic          s_axi_arlock,
    input  logic [3:0]     s_axi_arcache,input logic [2:0]    s_axi_arprot,
    input  logic [3:0]     s_axi_arqos,  input logic [3:0]    s_axi_arregion,
    input  logic [UW-1:0]  s_axi_aruser, input logic          s_axi_arvalid,
    output logic           s_axi_arready,
    output logic [IW-1:0]  s_axi_rid,    output logic [DW-1:0] s_axi_rdata,
    output logic [1:0]     s_axi_rresp,  output logic          s_axi_rlast,
    output logic [UW-1:0]  s_axi_ruser,  output logic          s_axi_rvalid,
    input  logic           s_axi_rready,

    // ---- DFI 2.1 pin bus (to PHY) ----
    output logic [DFI_ADDR_BUS_W-1:0]  dfi_address_o,
    output logic [DFI_BANK_BUS_W-1:0]  dfi_bank_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_cas_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_ras_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_we_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cs_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_odt_o,
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i
);

    // ======================================================================
    // memory-controllers MC-043: pumice is ON THE RECORD STORE, outright
    // (Micro Architect: "this won't be a parameter"). One CAM record per page
    // chunk of an AR / AW, NUM_ENTRIES records per direction, the pooled
    // EXACT head-record store, BANK_PICK with the record lock (REC_LOCK) and
    // the MC-037 streak cap. The per-burst path (splitter / chopper, the
    // per-entry FR-FCFS arbiter, the lagged and per-bank stores, combining,
    // snarf) is not built here. The parameters that selected among those
    // stay on the port list only so existing instantiations elaborate; a
    // value that asks for the retired path is an elaboration error:
    //   SCHED_CORE        must be BANK_PICK (1)
    //   HEAD_REC_STORE    must be 1; HEAD_REC_EXACT is unread (always exact)
    //   BANK_CAM_DEPTH / BANK_CAM_WR_POOL must be 0; HEAD_HIT_FIRST 0
    //   WR_MERGE_EN / RD_MERGE_EN / HAS_SNARF / NARROW_EN must be 0
    //   RD_PER_ID must be 1 (R interleaves ids: the record return is a FIFO in
    //   issue order, ruling 2026-12-10); RD_RET_BYPASS / RD_RET_FALLTHRU 0
    //   (ring options; the return FIFO has neither)
    //   HAS_STREAK_CAP is unread: the cap is always built (ruled Q6); the
    //   runtime enable / cap are fair_en_i / fair_cap_i (SCHED_FAIR_CFG)
    // ======================================================================
    localparam int CAM_N      = NUM_ENTRIES;
    localparam int CAM_SRAM_N = N_SRAM_SLOTS;
    generate
        if (SCHED_CORE != mc_common_pkg::MC_SCHED_BANK_PICK) begin : g_bad_core
            $error("pumice_core: SCHED_CORE must be BANK_PICK (1): pumice is on the record store (MC-043); mc_cmd_arb_frfcfs is retired for pumice");
        end
        if (!HEAD_REC_STORE || (BANK_CAM_DEPTH != 0) || (BANK_CAM_WR_POOL != 0) || HEAD_HIT_FIRST) begin : g_bad_store
            $error("pumice_core: the record store is the pooled exact head-record CAM store: HEAD_REC_STORE 1, BANK_CAM_DEPTH 0, BANK_CAM_WR_POOL 0, HEAD_HIT_FIRST 0 (MC-043)");
        end
        if (WR_MERGE_EN || RD_MERGE_EN) begin : g_bad_merge
            $error("pumice_core: WR_MERGE_EN / RD_MERGE_EN are not carried into the record store (MC-043 spec section 8)");
        end
        if (HAS_SNARF) begin : g_bad_snarf
            $error("pumice_core: HAS_SNARF is not built on the record store (MC-043 spec section 8, Q7)");
        end
        if (NARROW_EN) begin : g_bad_narrow
            $error("pumice_core: NARROW_EN = 1 is not supported on the record store (MC-043 open point: the narrow pack replays R in AR order, the per-id return interleaves ids)");
        end
        if (!RD_PER_ID || RD_RET_BYPASS || RD_RET_FALLTHRU) begin : g_bad_ret
            $error("pumice_core: the record store's read return is a FIFO in issue order (R interleaves ids): RD_PER_ID 1, RD_RET_BYPASS 0, RD_RET_FALLTHRU 0 (MC-043)");
        end
    endgenerate
    // the plane's MC-037 streak-block mask
    logic [CAM_N-1:0]       w_wr_sch_blk, w_rd_sch_blk;
    logic                   w_sch_blk_act, w_sch_blk_chg;
    logic [NUM_BANKS-1:0]   w_sch_blk_chg_rd_bank, w_sch_blk_chg_wr_bank, w_ins_hold;   // MC-043 B1/B2
    logic [$clog2(NUM_BANKS)-1:0] w_cand_bank;   // MC-043 timing round 4: the pick core's winner bank -> the record head records
    localparam int PTRW = $clog2(CAM_N);
    // The effective core and knobs: BANK_PICK on exact records, with the
    // head-record store's MC-034 knobs on (the configuration that took
    // BANK_PICK level with FR-FCFS on pumice, MC-034's "rf").
    localparam int  SCHED_CORE_EFF = mc_common_pkg::MC_SCHED_BANK_PICK;
    localparam bit  HR_EXACT   = 1'b1;
    localparam logic [MC_LU_N-1:0] HR_LOOKUP = CAM_LOOKUP;
    localparam bit  BP_AP_DRAIN_ARMED  = CFG_BANK_AP_DRAIN_ARMED;
    // pumice ISSUE-029: page mode 0 keeps pumice's open-page build default --
    // a drained bank closes only where the page policy's predictor arms it
    localparam bit  BP_DRAIN_CLOSE_ARMED = CFG_BANK_DRAIN_CLOSE_ARMED;
    localparam bit  BP_AP_SIBLING_HOLD = CFG_BANK_AP_SIBLING_HOLD;
    localparam bit  BP_ROW_FIRE_STALE  = CFG_BANK_ROW_FIRE_STALE;
    localparam bit  BP_RD_PRIO         = CFG_HAS_RD_PRIO;
    // ... and the ADAPTIVE read / write switch (mc_cmd_arb_bank DIR_ADAPT;
    // thresholds on the dir_* ports, the SCHED_DIR_ADAPT / SCHED_DIR_STARVE
    // CSRs; pumice TASK-063).
    localparam bit  BP_DIR_ADAPT       = CFG_DIR_ADAPT;
    localparam int  CNTW = $clog2(CAM_N + 1);
    // a record's column step per DRAM burst, in mapper column units: one CAM
    // burst is BURST_WORDS DFI words (the sub-word regime's N_SUBCMD JEDEC
    // bursts ride one DFI word, so this is N_SUBCMD x SUB_COL_STRIDE there)
    localparam int  REC_COL_STRIDE = (BURST_WORDS * (DW / 8)) >> BYTE_OFFSET_WIDTH;
    localparam int CMD_DW = $bits(dram_op_e) + RKW + BKW + ROW_WIDTH + COL_WIDTH + 1 + 1
                          + (DUAL_ISSUE ? (2 + BKW + ROW_WIDTH) : 0);
    localparam int WD_DW  = 1 + DFI_STRB_WIDTH + DFI_DATA_WIDTH;
    localparam int RD_DW  = 1 + 2 + DFI_DATA_WIDTH;

    // ---- runtime sub-DFI-word framing from the bl (device beats) + gear CSRs --
    // BL_SHIFT is a compile device-geometry constant (DRAM_BEAT/DRAM_DEVICE).
    //   bl_pumice = bl_i >> BL_SHIFT            (active DRAM beats / burst)
    //   active_rate = 1 << gear_i               (active DFI phases)
    //   n_subcmd  = active_rate > bl_pumice ? active_rate/bl_pumice : 1
    //   stride    = bl_i                        (device-word column stride)
    // Sized/clamped to the compile MAX (N_SUBCMD) — a value beyond MAX is bad
    // config, never a synth mismatch. Board/default (bl_i==DRAM_BL, gear==log2 rate)
    // => n_subcmd==N_SUBCMD, stride==SUB_COL_STRIDE => bit-identical framing.
    localparam int SUBW_MAX = $clog2(N_SUBCMD + 1);
    // Command release delay so a WR's data (rate-matched drain: fixed pipeline
    // ~5 + its own BURST_WORDS fetch + at most one burst queued ahead) reaches
    // the DFI before the command. Measured: BL8/4-word bursts held up to 6
    // cycles at CMD_DELAY=6 -> 13; BL4 x16 (1 word) needs 7.
    localparam int CMD_DELAY_EFF = (CMD_DELAY == 0) ? (5 + 2 * BURST_WORDS) : CMD_DELAY;
    // tCCD can never be shorter than a column's DQ occupancy (BURST_WORDS DFI
    // words). This clamp is LOAD-BEARING: the DFI cmd path no longer paces
    // columns (it must never stall -- see common mc_dfi_cmd_path), so this is the
    // ONLY thing standing between a too-small tCCD CSR and columns issued on
    // top of the previous burst's data on the shared DQ bus.
    logic [7:0] w_t_ccd_eff;
    assign w_t_ccd_eff = (t_ccd_i < 8'(BURST_WORDS)) ? 8'(BURST_WORDS) : t_ccd_i;
    logic [3:0]          w_bl_pumice;
    logic [4:0]          w_active_rate;
    logic [SUBW_MAX-1:0] w_n_subcmd;
    logic [COL_WIDTH-1:0] w_sub_col_stride;
    logic [PHW-1:0]      w_sub_phase_stride;
    always_comb begin
        w_bl_pumice   = bl_i >> BL_SHIFT;
        w_active_rate = 5'(1) << gear_i;
        if ((w_bl_pumice != '0) && (w_active_rate > 5'(w_bl_pumice)))
            w_n_subcmd = SUBW_MAX'(w_active_rate / 5'(w_bl_pumice));
        else
            w_n_subcmd = SUBW_MAX'(1);
        w_sub_col_stride = COL_WIDTH'(bl_i);
        // Active DFI-phase stride between packed sub-bursts = active bl_pumice
        // (the phases one JEDEC burst occupies). Board/default == SUB_PHASE_STRIDE.
        w_sub_phase_stride = PHW'(w_bl_pumice);
    end

    // DUAL_ISSUE effective enable: DDR2 (an LPDDR2 command fills the CA word),
    // the row phase clear of both column phases, and one column command per
    // DFI word (sub-word packing uses the other phases). Static CSRs; the
    // arbiter samples the result in the controller domain.
    logic w_dual_en;
    assign w_dual_en = DUAL_ISSUE && dual_issue_en_i && (memtype_i == MEMTYPE_DDR2)
                    && (row_phase_i != rd_phase_i) && (row_phase_i != wr_phase_i)
                    && (w_n_subcmd == SUBW_MAX'(1));

    // ---- scheduler <-> IFC CAM per-entry vectors ----
    logic [CAM_N-1:0]             w_wr_sch_v,     w_rd_sch_v;
    logic [CAM_N*BKW-1:0]         w_wr_sch_bank,  w_rd_sch_bank;
    logic [CAM_N*ROW_WIDTH-1:0]   w_wr_sch_row,   w_rd_sch_row;
    logic [CAM_N*COL_WIDTH-1:0]   w_wr_sch_col,   w_rd_sch_col;
    logic [CAM_N*CAM_N-1:0] w_wr_sch_older, w_rd_sch_older;
    logic [CAM_N-1:0]             w_wr_sch_pend;   // allocated, data not landed
    logic [CAM_N-1:0]             w_wr_sch_agex,  w_rd_sch_agex;
    logic [CAM_N-1:0]             w_wr_sch_old,   w_rd_sch_old;    // MC-043 age gate
    logic [CAM_N*4-1:0]           w_wr_sch_qos,   w_rd_sch_qos;
    logic                      w_wr_commit_v, w_wr_commit_rdy;
    logic w_wr_commit_rdy_now;
    logic [PTRW-1:0]           w_wr_commit_slot;
    logic                      w_rd_issue_v, w_rd_issue_rdy;
    logic [PTRW-1:0]           w_rd_issue_slot;
    logic [NUM_ENTRIES-1:0]    w_rd_opening;     // MC-043 hop bubble

    // ---- IFC wr commit-data -> DFI wrdata ; DFI rddata -> IFC rd return ----
    logic                      w_cm_v, w_cm_rdy, w_cm_last;
    logic [DW-1:0]             w_cm_data;
    logic [SW-1:0]             w_cm_strb;
    logic                      w_ret_v, w_ret_rdy, w_ret_last;
    logic [DW-1:0]             w_ret_data;
    logic [1:0]                w_ret_resp;
    logic                      w_rd_ret_busy;

    // ---- scheduler cmd stream -> DFI cmd (packed) ----
    logic                      w_cmd_v, w_cmd_rdy;
    dram_op_e                  w_cmd_op;
    logic [RKW-1:0]            w_cmd_rank;
    logic [BKW-1:0]            w_cmd_bank;
    logic [ROW_WIDTH-1:0]      w_cmd_row;
    logic [COL_WIDTH-1:0]      w_cmd_col;
    logic                      w_cmd_ap, w_cmd_mrr;
    logic [CMD_DW-1:0]         w_cmd_data;
    // DUAL_ISSUE row lane, valid with w_cmd_v
    logic                      w_cmd2_act, w_cmd2_pre;
    logic [BKW-1:0]            w_cmd2_bank;
    logic [ROW_WIDTH-1:0]      w_cmd2_row;
    // the scheduler's fired command AT THE PICK (mc_scheduler_plane
    // pick_evt_o): the perf counters' row outcome reads it, not w_cmd_*,
    // which trail the pick by the release delay (MC-042)
    mc_pick_evt_t              w_pick_evt;
    generate if (DUAL_ISSUE) begin : g_cmd2_word
        assign w_cmd_data = {w_cmd2_act, w_cmd2_pre, w_cmd2_bank, w_cmd2_row,
                             w_cmd_mrr, w_cmd_ap, w_cmd_col, w_cmd_row, w_cmd_bank, w_cmd_rank, w_cmd_op};
    end else begin : g_cmd1_word
        assign w_cmd_data = {w_cmd_mrr, w_cmd_ap, w_cmd_col, w_cmd_row, w_cmd_bank, w_cmd_rank, w_cmd_op};
        wire _unused_cmd2 = &{1'b0, w_cmd2_act, w_cmd2_pre, w_cmd2_bank, w_cmd2_row};
    end endgenerate

    // ---- scheduler <-> training plane ----
    logic                      w_trn_req, w_trn_grant;
    dram_op_e                  w_trn_op;
    logic [BKW-1:0]            w_trn_bank;
    logic [ROW_WIDTH-1:0]      w_trn_row;
    logic                      w_trn_mrr;
    logic                      w_cal_busy;      // maintenance owns the bus (scheduler)
    logic                      w_dq_cal_busy;   // the DQ calibration is running
    assign cal_busy_o = w_dq_cal_busy;   // CAL_STATUS.cal_busy

    // ---- DFI plane <-> training plane calibration sideband ----
    logic                      w_cal_expect;
    logic [DFI_DATA_WIDTH-1:0] w_cal_data;
    logic                      w_cal_valid;

    // ---- init handshake init plane <-> DFI (ctl side) ----
    logic                      w_init_start, w_init_complete;
    // ---- internal-event taps for mc_ocelus_plane (pruned at HAS_MON 0) ----
    logic                      w_ev_aw_ragged, w_ev_ret_orphan, w_ev_rd_beat_lost;
    logic [4:0]                w_ev_init_state;
    logic                      w_ev_accept, w_ev_to_pre;
    dram_op_e                  w_ev_accept_op;
    logic                      w_ev_dir_flip, w_ev_dir;
    logic [1:0]                w_ev_dir_cause;
    logic [7:0]                w_ev_dir_batch;
    logic [3:0]                w_ev_ref_pending;

    // ---- init plane -> scheduler plane init command injection ----
    logic                      w_init_cmd_v;
    dram_op_e                  w_init_cmd_op;
    logic [BKW-1:0]            w_init_cmd_bank;
    logic [ROW_WIDTH-1:0]      w_init_cmd_row;

    // ======================================================================
    // Plane 1: the single axi4-plane and the record CAM storage-plane
    // (memory-controllers MC-043): host AXI -> record intakes -> record CAMs
    // -> exact head records; the per-id read return with tickets at issue;
    // one B per AW. No splitter / chopper per-burst path.
    // ======================================================================
    // the record lock's per-slot facts and the per-record ids for the streak cap
    logic [CAM_N-1:0][MC_HX_W-1:0] w_rd_slot_x, w_wr_slot_x;
    logic [IW-1:0]                 w_rd_push_id, w_wr_push_id;
    logic                          w_ev_aw_stall, w_ev_ar_stall, w_ev_ring_full;
    // storage -> scheduler per-bank head records (registered contract), and
    // the scheduler's registered row image back to the storage edge (the
    // records' hit flag is classified there)
    mc_head_rec_t [NUM_BANKS-1:0] w_wr_head, w_wr_head2, w_rd_head, w_rd_head2;
    mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] w_wr_lu, w_rd_lu;
    logic [NUM_BANKS-1:0][CNTW-1:0]            w_wr_bcnt, w_rd_bcnt;
    always_comb
        for (int b = 0; b < NUM_BANKS; b++) begin
            stat_bank_cnt_wr_o[b] = 8'(w_wr_bcnt[b]);
            stat_bank_cnt_rd_o[b] = 8'(w_rd_bcnt[b]);
        end
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                w_bank_row_active;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0][ROW_WIDTH-1:0] w_bank_open_row;
    // No combining in the record store (spec section 8). With the MC-044
    // aggregation CAM built, the merge counters count the members that joined
    // an entry (free-running, read as a delta); otherwise they read 0.
    logic w_agg_wr_merge, w_agg_rd_merge;
    generate if (AGG_DEPTH > 0) begin : g_agg_cnt
        logic [31:0] r_agg_wr_merges, r_agg_rd_merges;
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_agg_wr_merges <= '0;
                r_agg_rd_merges <= '0;
            end else begin
                r_agg_wr_merges <= r_agg_wr_merges + 32'(w_agg_wr_merge);
                r_agg_rd_merges <= r_agg_rd_merges + 32'(w_agg_rd_merge);
            end
        )
        assign stat_merge_o    = r_agg_wr_merges;
        assign stat_rd_merge_o = r_agg_rd_merges;
    end else begin : g_no_agg_cnt
        assign stat_merge_o    = 32'd0;
        assign stat_rd_merge_o = 32'd0;
    end endgenerate

    // ---- the single axi4-plane -> the record CAM storage-plane ------------
    // (Micro Architect 2026-12-27: one mc_axi4_plane for every controller;
    // the store is mc_store_cam. Pumice's issue order is AR order per id, so
    // the plane's read return is the issue-order FIFO: RD_RETURN_RING = 0.)
    logic                   w_aw_rec_v, w_aw_rec_rdy, w_ar_rec_v, w_ar_rec_rdy;
    mc_rec_pkg::mc_rec_wr_t w_aw_rec;
    mc_rec_pkg::mc_rec_rd_t w_ar_rec;
    logic [BURST_WORDS-1:0] w_ar_rec_mlast, w_rda_mlast;
    logic                   w_swd_v, w_swd_rdy, w_swd_last;
    logic [DW-1:0]          w_swd_data;
    logic [SW-1:0]          w_swd_strb;
    logic                   w_wdone_v, w_wdone_rdy;
    logic [IW-1:0]          w_wdone_id;
    logic                   w_rda_v, w_rda_rdy, w_rda_last;
    logic [IW-1:0]          w_rda_id;
    logic [((BURST_WORDS > 1) ? $clog2(BURST_WORDS) : 1)-1:0] w_rda_skip, w_rda_keep;
    logic [$clog2(CAM_N + 1)-1:0] w_wr_live, w_rd_live;

    mc_axi4_plane #(
        .AXI_ID_WIDTH       (IW),
        .AXI_ADDR_WIDTH     (AW),
        .AXI_DATA_WIDTH     (DW),
        .AXI_USER_WIDTH     (UW),
        .NUM_RANKS          (NUM_RANKS),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .BYTE_OFFSET_WIDTH  (BYTE_OFFSET_WIDTH),
        .AXI_BEATS_PER_BURST(BURST_WORDS),
        .NUM_ENTRIES        (CAM_N),
        .REC_MAX_BURSTS     (REC_MAX_BURSTS),
        .RD_RET_DEPTH       (RD_RET_DEPTH),
        .RD_RETURN_RING     (1'b0),
        .AGG_DEPTH          (AGG_DEPTH),
        .NARROW_EN          (1'b0)
    ) u_axi_plane (
        .aclk               (aclk),
        .aresetn            (aresetn),

        .s_axi_awid    (s_axi_awid),    .s_axi_awaddr  (s_axi_awaddr),  .s_axi_awlen   (s_axi_awlen),
        .s_axi_awsize  (s_axi_awsize),  .s_axi_awburst (s_axi_awburst), .s_axi_awlock  (s_axi_awlock),
        .s_axi_awcache (s_axi_awcache), .s_axi_awprot  (s_axi_awprot),  .s_axi_awqos   (s_axi_awqos),
        .s_axi_awregion(s_axi_awregion),.s_axi_awuser  (s_axi_awuser),  .s_axi_awvalid (s_axi_awvalid),
        .s_axi_awready (s_axi_awready),
        .s_axi_wdata   (s_axi_wdata),   .s_axi_wstrb   (s_axi_wstrb),   .s_axi_wlast   (s_axi_wlast),
        .s_axi_wuser   (s_axi_wuser),   .s_axi_wvalid  (s_axi_wvalid),  .s_axi_wready  (s_axi_wready),
        .s_axi_bid     (s_axi_bid),     .s_axi_bresp   (s_axi_bresp),   .s_axi_buser   (s_axi_buser),
        .s_axi_bvalid  (s_axi_bvalid),  .s_axi_bready  (s_axi_bready),
        .s_axi_arid    (s_axi_arid),    .s_axi_araddr  (s_axi_araddr),  .s_axi_arlen   (s_axi_arlen),
        .s_axi_arsize  (s_axi_arsize),  .s_axi_arburst (s_axi_arburst), .s_axi_arlock  (s_axi_arlock),
        .s_axi_arcache (s_axi_arcache), .s_axi_arprot  (s_axi_arprot),  .s_axi_arqos   (s_axi_arqos),
        .s_axi_arregion(s_axi_arregion),.s_axi_aruser  (s_axi_aruser),  .s_axi_arvalid (s_axi_arvalid),
        .s_axi_arready (s_axi_arready),
        .s_axi_rid     (s_axi_rid),     .s_axi_rdata   (s_axi_rdata),   .s_axi_rresp   (s_axi_rresp),
        .s_axi_rlast   (s_axi_rlast),   .s_axi_ruser   (s_axi_ruser),   .s_axi_rvalid  (s_axi_rvalid),
        .s_axi_rready  (s_axi_rready),
        .bank_lsb_i         (bank_lsb_i),
        .hash_en_i          (hash_en_i),
        .hash_seed_i        (hash_seed_i),
        .rd_dfi_ret_valid_i (w_ret_v),
        .rd_dfi_ret_ready_o (w_ret_rdy),
        .rd_dfi_ret_data_i  (w_ret_data),
        .rd_dfi_ret_resp_i  (w_ret_resp),
        .rd_dfi_ret_last_i  (w_ret_last),
        .ev_ring_full_o     (w_ev_ring_full),
        .dbg_aw_slverr_o    (w_ev_aw_ragged),  // the ragged-AW event now means "an AW answered SLVERR" (FIXED / WRAP),
        .dbg_ar_slverr_o    (),
        .dbg_ret_orphan_o   (w_ev_ret_orphan),
        .agg_enable_i       (agg_enable_i),
        .agg_age_i          (agg_age_i),
        .agg_bypass_thresh_i(agg_bypass_thresh_i),
        .agg_idle_i         (agg_idle_i),
        .agg_wr_merge_o     (w_agg_wr_merge),
        .agg_rd_merge_o     (w_agg_rd_merge),
        .aw_rec_valid_o     (w_aw_rec_v),
        .aw_rec_ready_i     (w_aw_rec_rdy),
        .aw_rec_o           (w_aw_rec),
        .wd_valid_o         (w_swd_v),
        .wd_ready_i         (w_swd_rdy),
        .wd_data_o          (w_swd_data),
        .wd_strb_o          (w_swd_strb),
        .wd_last_o          (w_swd_last),
        .wr_done_valid_i    (w_wdone_v),
        .wr_done_ready_o    (w_wdone_rdy),
        .wr_done_id_i       (w_wdone_id),
        .ar_rec_valid_o     (w_ar_rec_v),
        .ar_rec_ready_i     (w_ar_rec_rdy),
        .ar_rec_o           (w_ar_rec),
        .ar_rec_mlast_o     (w_ar_rec_mlast),
        .rd_alloc_valid_i   (w_rda_v),
        .rd_alloc_ready_o   (w_rda_rdy),
        .rd_alloc_id_i      (w_rda_id),
        .rd_alloc_skip_i    (w_rda_skip),
        .rd_alloc_keep_i    (w_rda_keep),
        .rd_alloc_last_i    (w_rda_last),
        .rd_alloc_mlast_i   (w_rda_mlast),
        .rd_alloc_ticket_o  (),
        .rd_iss_valid_i     (1'b0),
        .rd_iss_ready_o     (),
        .rd_iss_ticket_i    ('0),
        .agg_wr_live_i      (w_wr_live),
        .agg_rd_live_i      (w_rd_live),
        .busy_o             ()
    );

    mc_store_cam #(
        .AXI_ID_WIDTH       (IW),
        .AXI_DATA_WIDTH     (DW),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        // Intake/CAM stay DFI-word granular (one AXI beat == one DFI word):
        // a CAM burst is BURST_WORDS DFI words; N_SUBCMD > 1 (sub-DFI-word
        // bursts) is expanded downstream in the DFI plane.
        .AXI_BEATS_PER_BURST(BURST_WORDS),
        .COL_STRIDE         (REC_COL_STRIDE),
        .NUM_ENTRIES        (CAM_N),
        .REC_MAX_BURSTS     (REC_MAX_BURSTS),
        .FAIR_OLD_AGE       (REC_FAIR_AGE),
        .N_SRAM_SLOTS       (CAM_SRAM_N),
        .AGE_WIDTH          (AGE_WIDTH),
        .CAM_LOOKUP         (HR_LOOKUP),
        .BANK_CNT           (1'b1),
        .ISS_FROM_BANK      (1'b1),               // MC-043 timing round 4: BANK_PICK REC_LOCK drives it
        .AGG_DEPTH          (AGG_DEPTH),
        .RD_ISS_PIPE        (RD_ISS_PIPE)
    ) u_store (
        .aclk               (aclk),
        .aresetn            (aresetn),
        .aw_rec_valid_i     (w_aw_rec_v),
        .aw_rec_ready_o     (w_aw_rec_rdy),
        .aw_rec_i           (w_aw_rec),
        .wd_valid_i         (w_swd_v),
        .wd_ready_o         (w_swd_rdy),
        .wd_data_i          (w_swd_data),
        .wd_strb_i          (w_swd_strb),
        .wd_last_i          (w_swd_last),
        .wr_done_valid_o    (w_wdone_v),
        .wr_done_ready_i    (w_wdone_rdy),
        .wr_done_id_o       (w_wdone_id),
        .ar_rec_valid_i     (w_ar_rec_v),
        .ar_rec_ready_o     (w_ar_rec_rdy),
        .ar_rec_i           (w_ar_rec),
        .ar_rec_mlast_i     (w_ar_rec_mlast),
        .rd_alloc_valid_o   (w_rda_v),
        .rd_alloc_ready_i   (w_rda_rdy),
        .rd_alloc_id_o      (w_rda_id),
        .rd_alloc_skip_o    (w_rda_skip),
        .rd_alloc_keep_o    (w_rda_keep),
        .rd_alloc_last_o    (w_rda_last),
        .rd_alloc_mlast_o   (w_rda_mlast),
        .wr_live_o          (w_wr_live),
        .rd_live_o          (w_rd_live),
        .sched_age_thresh_i (sched_age_thresh_i),
        .wr_sch_valid_o     (w_wr_sch_v),
        .wr_sch_pend_o      (w_wr_sch_pend),
        .wr_sch_bank_o      (w_wr_sch_bank),
        .wr_sch_row_o       (w_wr_sch_row),
        .wr_sch_col_o       (w_wr_sch_col),
        .wr_sch_older_o     (w_wr_sch_older),
        .wr_sch_age_exceed_o(w_wr_sch_agex),
        .wr_sch_old_o       (w_wr_sch_old),
        .wr_sch_qos_o       (w_wr_sch_qos),
        .rd_sch_valid_o     (w_rd_sch_v),
        .rd_sch_bank_o      (w_rd_sch_bank),
        .rd_sch_row_o       (w_rd_sch_row),
        .rd_sch_col_o       (w_rd_sch_col),
        .rd_sch_older_o     (w_rd_sch_older),
        .rd_sch_age_exceed_o(w_rd_sch_agex),
        .rd_sch_old_o       (w_rd_sch_old),
        .rd_sch_qos_o       (w_rd_sch_qos),
        .rd_slot_x_o        (w_rd_slot_x),
        .wr_slot_x_o        (w_wr_slot_x),
        .rd_push_id_o       (w_rd_push_id),
        .wr_push_id_o       (w_wr_push_id),
        .bank_row_active_i  (w_bank_row_active[0]),
        .bank_open_row_i    (w_bank_open_row[0]),
        .wr_head_o          (w_wr_head),
        .wr_head2_o         (w_wr_head2),
        .rd_head_o          (w_rd_head),
        .rd_head2_o         (w_rd_head2),
        .wr_lu_o            (w_wr_lu),
        .rd_lu_o            (w_rd_lu),
        .wr_bank_cnt_o      (w_wr_bcnt),
        .rd_bank_cnt_o      (w_rd_bcnt),
        .wr_sch_blk_i       (w_wr_sch_blk),   // MC-037 streak block, applied by the exact records,
        .rd_sch_blk_i       (w_rd_sch_blk),
        .sch_blk_act_i      (w_sch_blk_act),
        .sch_blk_chg_i      (w_sch_blk_chg),
        .rd_opening_i       (w_rd_opening),
        .sch_blk_chg_rd_bank_i (w_sch_blk_chg_rd_bank),
        .sch_blk_chg_wr_bank_i (w_sch_blk_chg_wr_bank),
        .ins_hold_o         (w_ins_hold),
        .iss_bank_i         (w_cand_bank),        // MC-043 timing round 4: the pick core's winner bank,
        .wr_commit_valid_i  (w_wr_commit_v),
        .wr_commit_slot_i   (w_wr_commit_slot),
        .wr_commit_ready_o  (w_wr_commit_rdy),
        .wr_commit_ready_now_o(w_wr_commit_rdy_now),
        .rd_issue_valid_i   (w_rd_issue_v),
        .rd_issue_slot_i    (w_rd_issue_slot),
        .rd_issue_ready_o   (w_rd_issue_rdy),
        .wr_cm_rd_valid_o   (w_cm_v),
        .wr_cm_rd_ready_i   (w_cm_rdy),
        .wr_cm_rd_data_o    (w_cm_data),
        .wr_cm_rd_strb_o    (w_cm_strb),
        .wr_cm_rd_last_o    (w_cm_last),
        .ev_aw_stall_o      (w_ev_aw_stall),
        .ev_ar_stall_o      (w_ev_ar_stall),
        .busy_o             ()
    );

    // ======================================================================
    // Plane 1d: init plane (JEDEC sequencing + MR shadow + PHY handshake)
    // ======================================================================
    // ======================================================================
    // Runtime init restart: the quiesce condition (RESTART_QUIESCE; gabbro
    // TASK-001's counters, as scoria_core). init_done drops on the restart
    // edge, the pick core closes every open bank, and the init chain waits
    // for: no bank open in the timers' image, every issued read returned to
    // the AXI plane, every committed write handed to the DFI plane. The
    // enable is sampled at the restart edge for the core (r_rq_en) as the
    // sequencer samples it.
    // ======================================================================
    localparam int INFLW = $clog2(((RD_RET_DEPTH > CAM_N) ? RD_RET_DEPTH : CAM_N) + 1) + 1;
    logic             w_quiesce_done, r_rq_en;
    generate if (RESTART_QUIESCE) begin : g_rq
        logic [INFLW-1:0] r_rd_infl, r_wr_infl;
        logic             r_restart_d;
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_rd_infl   <= '0;
                r_wr_infl   <= '0;
                r_restart_d <= 1'b0;
                r_rq_en     <= 1'b0;
            end else begin
                r_rd_infl <= r_rd_infl + INFLW'(w_rd_issue_v && w_rd_issue_rdy)
                                       - INFLW'(w_ret_v && w_ret_rdy && w_ret_last);
                r_wr_infl <= r_wr_infl + INFLW'(w_wr_commit_v && w_wr_commit_rdy)
                                       - INFLW'(w_cm_v && w_cm_rdy && w_cm_last);
                r_restart_d <= init_restart_i;
                if (init_restart_i && !r_restart_d) r_rq_en <= restart_quiesce_en_i;
            end
        )
        assign w_quiesce_done = !(|w_bank_row_active[0]) && (r_rd_infl == '0)
                             && (r_wr_infl == '0);
    end else begin : g_no_rq
        assign w_quiesce_done = 1'b1;
        assign r_rq_en        = 1'b0;
        wire _unused_rq = &{1'b0, restart_quiesce_en_i};
    end endgenerate

    mc_init_plane #(
        .NUM_RANKS (NUM_RANKS),
        .NUM_BANKS (NUM_BANKS),
        .ROW_WIDTH (ROW_WIDTH),
        .RESTART_QUIESCE(RESTART_QUIESCE)
    ) u_init_plane (
        .mc_clk             (aclk),
        .mc_rst_n           (aresetn),
        .memtype_i          (memtype_i),
        .t_init_wait_i      (t_init_wait_i),
        .t_dll_wait_i       (t_dll_wait_i),
        .t_mrd_wait_i       (t_mrd_wait_i),
        .t_rp_wait_i        (t_rp_wait_i),
        .t_rfc_wait_i       (t_rfc_wait_i),
        .mr0_i              (mr0_i),
        .mr1_i              (mr1_i),
        .mr2_i              (mr2_i),
        .mr3_i              (mr3_i),
        .lp_mr1_op_i        (lp_mr1_op_i),
        .lp_mr2_op_i        (lp_mr2_op_i),
        .lp_mr3_op_i        (lp_mr3_op_i),
        .init_restart_i     (init_restart_i),
        .quiesce_done_i     (w_quiesce_done),
        .restart_quiesce_en_i(restart_quiesce_en_i),
        .dfi_init_start_o   (w_init_start),
        .dfi_init_complete_i(w_init_complete),
        .init_cmd_valid_o   (w_init_cmd_v),
        .init_cmd_op_o      (w_init_cmd_op),
        .init_cmd_bank_o    (w_init_cmd_bank),
        .init_cmd_row_o     (w_init_cmd_row),
        .init_busy_o        (),
        .init_done_o        (init_done_o),
        .init_state_o       (w_ev_init_state),
        .cl_o               (cl_o),
        .cwl_o              (cwl_o),
        .bl_o               (bl_o)
    );

    // ======================================================================
    // Plane 2: command scheduler (external-init mode; init lives in
    // u_init_plane)
    // ======================================================================
    mc_scheduler_plane #(
        .NUM_RANKS     (NUM_RANKS),
        .NUM_BANKS     (NUM_BANKS),
        .ROW_WIDTH     (ROW_WIDTH),
        .COL_WIDTH     (COL_WIDTH),
        .AXI_ID_WIDTH  (IW),
        .NUM_ENTRIES   (CAM_N),
        .AGE_WIDTH     (AGE_WIDTH),
        .CMD_HISTORY_EN(CMD_HISTORY_EN),
        .HAS_CMD_HISTORY(CMD_HISTORY_EN != 0),   // DV: build the scheduler-side scoreboard when armed
        .CMD_DELAY     (CMD_DELAY_EFF),
        // Init is owned by u_init_plane; the scheduler plane takes its
        // external-init mode (the same mode scoria's wrapper uses).
        .HAS_INIT_SEQUENCER(1'b0),
        .HAS_MODE_REGISTER (1'b0),
        .CLOSE_ON_DRAIN    (CLOSE_ON_DRAIN),
        .BANK_AP_DRAIN_ARMED(BP_AP_DRAIN_ARMED),
        .BANK_DRAIN_CLOSE_ARMED(BP_DRAIN_CLOSE_ARMED),
        .BANK_AP_SIBLING_HOLD(BP_AP_SIBLING_HOLD),
        .BANK_ROW_FIRE_STALE(BP_ROW_FIRE_STALE),
        .HAS_RD_PRIO       (BP_RD_PRIO),
        .DIR_OWNS_ROWS     (BANK_DIR_OWNS_ROWS),   // not taken: the adaptive switch's blocked-owner close replaces it
        .DIR_HOLD_IDLE     (BANK_DIR_HOLD_IDLE),
        .DIR_ADAPT         (BP_DIR_ADAPT),     // pumice TASK-063
        .DEMAND_PIPE       (CFG_DEMAND_PIPE),             // pumice TASK-063 round 7: the open-row demand veto one stage later (75 MHz)
        .LANE_AGED         (CFG_LANE_AGED),
        .PRE_COURTESY_AGED (CFG_PRE_COURTESY_AGED),
        .BANK_TW           (CFG_BANK_TW),
        .BANK_EVT_REG      (CFG_BANK_EVT_REG),
        .PREPICK_AP_LAST   (PREPICK_AP_LAST),
        .AP_NEXT_ROW_EARLY (AP_NEXT_ROW_EARLY),
        .AP_GUARD_SAME_ROW (AP_GUARD_SAME_ROW),
        .PRE_EARLY         (PRE_EARLY),
        .AP_ON_CONFLICT    (AP_ON_CONFLICT),
        .FR_RD_PRIO        (FR_RD_PRIO),
        .FR_REF_EARLY      (FR_REF_EARLY),
        .FR_ANRE_LANE      (FR_ANRE_LANE),
        .FR_PRE_HOLD_HIT   (FR_PRE_HOLD_HIT),
        .PP_OPEN_DRAIN_ARM (PP_OPEN_DRAIN_ARM),
        .FR_AP_DRAIN_OPEN  (FR_AP_DRAIN_OPEN),
        .FR_WR_STARVE      (FR_WR_STARVE),
        .FR_WR_BURST       (FR_WR_BURST),
        .FR_DIR_IDLE       (FR_DIR_IDLE),
        .ROW_HIT_HELD      (ROW_HIT_HELD && !WR_MERGE_EN),
        .FAST_RD_RELEASE   (FAST_RD_RELEASE),
        .FAST_REARM_SPAN   (FAST_REARM_SPAN),
        .DUAL_ISSUE        (DUAL_ISSUE),
        .SCHED_CORE        (SCHED_CORE_EFF),
        .HEAD_EXACT        (HR_EXACT),        // pumice TASK-063
        .HAS_STREAK_CAP    (1'b1),            // MC-043: always on under records (ruled Q6)
        .REC_LOCK          (1'b1),            // MC-043: the record lock
        .CAM_LOOKUP        (HR_LOOKUP),
        .RUNTIME_PICK_MODES(RUNTIME_PICK_MODES),
        .RESTART_QUIESCE   (RESTART_QUIESCE)
    ) u_sched_plane (
        .aclk               (aclk),
        .aresetn            (aresetn),
        .page_policy_i      (page_policy_i),
        .dual_issue_en_i    (w_dual_en),
        .fast_rd_en_i       (fast_rd_en_i),
        .fast_rearm_span_i  (fast_rearm_span_i),
        .fair_en_i          (fair_en_i),
        .fair_cap_i         (fair_cap_i),
        .rd_push_id_i       (w_rd_push_id),
        .wr_push_id_i       (w_wr_push_id),
        .restart_quiesce_en_i(r_rq_en),          // RESTART_QUIESCE (latched at the restart edge)
        .memtype_i          (memtype_i),
        .page_mode_i        (page_mode_i),
        .page_tr_init_i     (page_tr_init_i),
        .stall_bp_o         (stall_bp_o),
        .stall_refresh_o    (stall_refresh_o),
        .stall_turnaround_o (stall_turnaround_o),
        .stall_tccd_o       (stall_tccd_o),
        .stall_actlimit_o   (stall_actlimit_o),
        .stall_banktimer_o  (stall_banktimer_o),
        .stall_noreq_o      (stall_noreq_o),
        .stat_page_hit_o    (stat_page_hit_o),
        .stat_row_hit_o     (stat_row_hit_o),
        .stat_page_miss_o   (stat_page_miss_o),
        .stat_page_empty_o  (stat_page_empty_o),
        .stat_act_o         (stat_act_o),
        .stat_pre_o         (stat_pre_o),
        .stat_ref_o         (stat_ref_o),
        .stat_ref_busy_o    (stat_ref_busy_o),
        .t_rcd_i            (t_rcd_i),
        .t_rp_i             (t_rp_i),
        .t_rp_ap_rd_i       (t_rp_ap_rd_i),
        .t_rp_ap_wr_i       (t_rp_ap_wr_i),
        .t_ras_i            (t_ras_i),
        .t_rc_i             (t_rc_i),
        .t_wr_i             (t_wr_i),
        .t_rtp_i            (t_rtp_i),
        .t_faw_i            (t_faw_i),
        .t_rrd_i            (t_rrd_i),
        .t_wtr_i            (t_wtr_i),
        .t_rtw_i            (t_rtw_i),
        .t_ccd_i            (w_t_ccd_eff),
        .t_ccd_l_i          (8'd0),
        .t_ccd_s_i          (8'd0),
        .t_rrd_l_i          (8'd0),
        .t_rrd_s_i          (8'd0),
        .t_refi_i           (t_refi_i),
        .refi_reload_i      (refi_reload_i),
        .t_rfc_i            (t_rfc_i),
        .refresh_burst_i    (refresh_burst_i),
        .ref_postpone_i     (ref_postpone_i),
        .ref_pullin_i       (ref_pullin_i),
        .ref_mode_i         (ref_mode_i),
        .ref_trefi_pb_i     (ref_trefi_pb_i),
        .ref_trfc_pb_i      (ref_trfc_pb_i),
        .t_init_wait_i      (t_init_wait_i),
        .t_dll_wait_i       (t_dll_wait_i),
        .t_mrd_wait_i       (t_mrd_wait_i),
        .t_rp_wait_i        (t_rp_wait_i),
        .t_rfc_wait_i       (t_rfc_wait_i),
        .mr0_i              (mr0_i),
        .mr1_i              (mr1_i),
        .mr2_i              (mr2_i),
        .mr3_i              (mr3_i),
        .init_restart_i     (init_restart_i),
        .dfi_init_start_o   (),
        .dfi_init_complete_i(1'b0),
        .init_done_o        (),
        .cl_o               (),
        .cwl_o              (),
        .bl_o               (),
        .refresh_grant_o    (),
        .init_done_i        (init_done_o),
        .init_cmd_valid_i   (w_init_cmd_v),
        .init_cmd_op_i      (w_init_cmd_op),
        .init_cmd_bank_i    (w_init_cmd_bank),
        .init_cmd_row_i     (w_init_cmd_row),
        .refresh_req_i      (1'b0),
        .refresh_drain_i    (1'b0),
        .refresh_kind_i     (1'b0),
        .refresh_bank_i     ('0),
        .ap_mode_en_i       (1'b0),
        .ap_close_i         ('0),
        .timeout_pre_req_i  (1'b0),
        .timeout_pre_bank_i ('0),
        // wr CAM per-entry vectors + commit
        .wr_sch_valid_i     (w_wr_sch_v),
        .wr_sch_bank_i      (w_wr_sch_bank),
        .wr_sch_row_i       (w_wr_sch_row),
        .wr_sch_col_i       (w_wr_sch_col),
        .wr_sch_older_i     (w_wr_sch_older),
        .wr_sch_pend_i      (w_wr_sch_pend),
        .rd_sch_pend_i      ('0),
        .wr_sch_age_exceed_i(w_wr_sch_agex),
        .wr_sch_old_i       (w_wr_sch_old),
        .wr_sch_qos_i       (w_wr_sch_qos),
        .wr_sch_head_rel_i  (16'd0),           // the FR-FCFS core's input; unread on BANK_PICK
        .wr_commit_ready_i  (w_wr_commit_rdy),
        .wr_commit_ready_now_i  (w_wr_commit_rdy_now),
        .wr_commit_valid_o  (w_wr_commit_v),
        .wr_commit_slot_o   (w_wr_commit_slot),
        // rd CAM per-entry vectors + issue
        .rd_sch_valid_i     (w_rd_sch_v),
        .rd_sch_bank_i      (w_rd_sch_bank),
        .rd_sch_row_i       (w_rd_sch_row),
        .rd_sch_col_i       (w_rd_sch_col),
        .rd_sch_older_i     (w_rd_sch_older),
        .rd_sch_age_exceed_i(w_rd_sch_agex),
        .rd_sch_old_i       (w_rd_sch_old),
        .rd_sch_qos_i       (w_rd_sch_qos),
        .rd_sch_head_rel_i  (16'd0),
        .rd_push_bank_i     ('0),              // ROW_HIT_HELD (FR-FCFS only): unread
        .rd_push_row_i      ('0),
        .wr_push_bank_i     ('0),
        .wr_push_row_i      ('0),
        .rd_slot_x_i        (w_rd_slot_x),     // MC-043 record lock: the CAMs' per-slot facts
        .wr_slot_x_i        (w_wr_slot_x),
        .wr_head_i          (w_wr_head),
        .wr_head2_i         (w_wr_head2),
        .rd_head_i          (w_rd_head),
        .rd_head2_i         (w_rd_head2),
        .wr_lu_i            (w_wr_lu),    // pumice TASK-063
        .rd_lu_i            (w_rd_lu),
        .dir_adapt_en_i     (dir_adapt_en_i),
        .dir_wr_hi_i        (dir_wr_hi_i),
        .dir_wr_lo_i        (dir_wr_lo_i),
        .dir_idle_i         (dir_idle_i),
        .dir_starve_i       (dir_starve_i),
        .dir_close_i        (dir_close_i),
        .dir_close_excl_i   (dir_close_excl_i),
        .wr_sch_blk_o       (w_wr_sch_blk),   // streak-block export (HAS_STREAK_CAP; all 0 without it)
        .rd_sch_blk_o       (w_rd_sch_blk),
        .sch_blk_act_o      (w_sch_blk_act),
        .sch_blk_chg_o      (w_sch_blk_chg),
        .sch_blk_chg_rd_bank_o (w_sch_blk_chg_rd_bank),
        .sch_blk_chg_wr_bank_o (w_sch_blk_chg_wr_bank),
        .ins_hold_i         (w_ins_hold),
        .rd_issue_ready_i   (w_rd_issue_rdy),
        .rd_issue_valid_o   (w_rd_issue_v),
        .rd_issue_slot_o    (w_rd_issue_slot),
        .rd_opening_o       (w_rd_opening),
        .wr_commit_cand_o   (),
        .rd_issue_cand_o    (),
        .cand_bank_o        (w_cand_bank),
        .cand_second_o      (),
        .rd_ret_busy_i      (w_rd_ret_busy),
        // scheduling knobs
        .sched_order_mode_i (sched_order_mode_i),
        .sched_row_sel_i    (sched_row_sel_i),
        .sched_col_sel_i    (sched_col_sel_i),
        .sched_access_pref_i(sched_access_pref_i),
        .sched_wr_high_wm_i (sched_wr_high_wm_i),
        .sched_wr_batch_max_i(sched_wr_batch_max_i),
        .sched_wr_low_wm_i  (sched_wr_low_wm_i),
        .sched_rd_prio_en_i (BP_RD_PRIO && CFG_RD_PRIO_EN),  // CFG_RD_PRIO_EN, no CSR (memory-controllers MC-034)
        .sched_wr_starve_i  (12'(BANK_WR_STARVE)),
        .sched_wr_burst_i   (8'(BANK_WR_BURST)),
        .sched_prio_sub_i   (sched_prio_sub_i),
        .sched_qos_en_i     (sched_qos_en_i),
        // command stream out
        .cmd_valid_o        (w_cmd_v),
        .cmd_ready_i        (w_cmd_rdy),
        .cmd_op_o           (w_cmd_op),
        .cmd_rank_o         (w_cmd_rank),
        .cmd_bank_o         (w_cmd_bank),
        .cmd_row_o          (w_cmd_row),
        .cmd_col_o          (w_cmd_col),
        .cmd_ap_o           (w_cmd_ap),
        .cmd_extra_o        (w_cmd_mrr),
        .cmd2_act_o         (w_cmd2_act),
        .cmd2_pre_o         (w_cmd2_pre),
        .cmd2_bank_o        (w_cmd2_bank),
        .cmd2_row_o         (w_cmd2_row),
        // maintenance-class command channel (from training plane)
        .maint_req_i        (w_trn_req),
        .maint_grant_o      (w_trn_grant),
        .maint_op_i         (w_trn_op),
        .maint_bank_i       (w_trn_bank),
        .maint_row_i        (w_trn_row),
        .maint_col_i        ('0),
        .maint_extra_i      (w_trn_mrr),
        .maint_busy_i       (w_cal_busy),
        .maint_hold_i       (zq_busy_o),
        .busy_o             (),
        // common-macro ports unused by pumice (ZQ is handled inside mc_training_plane)
        .stall_zq_o         (),
        .zq_req_i           (1'b0),
        .zq_grant_o         (),
        .t_zqcs_i           (16'd0),
        .cmd_bg_o           (),
        .bank_row_active_o  (w_bank_row_active),
        .bank_open_row_o    (w_bank_open_row),
        .cmd_accept_o       (w_ev_accept),
        .pick_evt_o         (w_pick_evt),     // the pick (PERF row outcome)
        .cmd_accept_op_o    (w_ev_accept_op),
        .dbg_dir_flip_o     (w_ev_dir_flip),
        .dbg_dir_o          (w_ev_dir),
        .dbg_dir_cause_o    (w_ev_dir_cause),
        .dbg_dir_batch_o    (w_ev_dir_batch),
        .dbg_ref_pending_o  (w_ev_ref_pending),
        .dbg_accept_to_pre_o(w_ev_to_pre)
    );

    // =======================================================================
    // Plane 2b: training plane (ZQ periodic cal + MRR DQ cal)
    // =======================================================================
    mc_training_plane #(
        .NUM_SLOTS      (2),
        .BKW            (BKW),
        .ROW_WIDTH      (ROW_WIDTH),
        .EXTRA_WIDTH    (1),
        .CAL_DATA_WIDTH (DFI_DATA_WIDTH),
        .HAS_LP_ZQ      (HAS_LPDDR2),
        .HAS_LP_DQ_CAL  (HAS_LPDDR2)
    ) u_train_plane (
        .mc_clk          (aclk),
        .mc_rst_n        (aresetn),
        .init_done_i     (init_done_o),
        .memtype_i       (memtype_i),
        .demand_i        ((|w_wr_sch_v) || (|w_rd_sch_v)),
        .zq_en_i         (zq_en_i),
        .zq_defer_en_i   (zq_defer_en_i),
        .zq_interval_i   (zq_interval_i),
        .t_zqcs_i        (t_zqcs_i),
        .t_zqcl_i        (t_zqcl_i),
        .zq_overdue_max_i(zq_overdue_max_i),
        .cal_start_i     (cal_start_i),
        .cal_abort_i     (cal_abort_i),
        .t_mrr_i         (t_mrr_i),
        .t_readout_i     (t_readout_i),
        .trn_cmd_req_o   (w_trn_req),
        .trn_cmd_grant_i (w_trn_grant),
        .trn_cmd_op_o    (w_trn_op),
        .trn_cmd_bank_o  (w_trn_bank),
        .trn_cmd_row_o   (w_trn_row),
        .trn_cmd_mrr_o   (w_trn_mrr),
        .dfi_clk         (dfi_clk),
        .dfi_rstn        (dfi_rstn),
        .cal_expect_o    (w_cal_expect),
        .cal_data_i      (w_cal_data),
        .cal_valid_i     (w_cal_valid),
        .cal_busy_o      (w_cal_busy),
        .dq_cal_busy_o   (w_dq_cal_busy),
        .cal_done_o      (cal_done_o),
        .cal_err_o       (cal_err_o),
        .mrr32_data_o    (mrr32_data_o),
        .mrr40_data_o    (mrr40_data_o),
        .zq_busy_o       (zq_busy_o),
        .zq_overdue_o    (zq_overdue_o),
        .zqcs_total_o    (zqcs_total_o)
    );

    // =======================================================================
    // Plane 3: DFI plane (single CDC + datapath)
    // =======================================================================
    mc_dfi_2p1_plane #(
        .NUM_RANKS       (NUM_RANKS),
        .NUM_BANKS       (NUM_BANKS),
        .ROW_WIDTH       (ROW_WIDTH),
        .COL_WIDTH       (COL_WIDTH),
        .DFI_RATE        (DFI_RATE),
        .DRAM_BEAT_WIDTH (DRAM_BEAT_WIDTH),
        .DFI_BEATS_PER_BURST  (BL_PUMICE),
        .N_SUBCMD        (N_SUBCMD),
        .SUB_COL_STRIDE  (SUB_COL_STRIDE),
        .SUB_PHASE_STRIDE(SUB_PHASE_STRIDE),
        .SUBW_MAX        (SUBW_MAX),
        .BURST_WORDS     (BURST_WORDS),
        // The read return has NO backpressure at the PHY (rddata_valid cannot
        // stall), so the aligner's tracking and the return CDC FIFO must cover
        // every read the ring can hold in flight: RD_RET_DEPTH reads x
        // BURST_WORDS DFI words each. Sized here, asserted in the aligner.
        .HAS_CAL_CAPTURE (HAS_LPDDR2 ? 1 : 0),
        .RD_MAX_OUTSTANDING(RD_RET_DEPTH),
        .RD_FIFO_DEPTH   (RD_RET_DEPTH * BURST_WORDS),
        // Write data is STAGED for CMD_DELAY cycles before its command arrives
        // (that is the point), so the wrdata CDC must hold CMD_DELAY/BURST_WORDS
        // + 2 bursts without stalling the CAM drain -- or the lag comes back.
        .WD_FIFO_DEPTH   (32),
        .CMD_FIFO_DEPTH  (DFI_CMD_FIFO_DEPTH),
        .DFI_CDC_EN      (DFI_CDC_EN),
        .CMD_HISTORY_EN  (CMD_HISTORY_EN),
        .HIST_T_RFC      (HIST_T_RFC_CORE),
        .HIST_T_RTW      (HIST_T_RTW_CORE),
        .HIST_T_WTR      (HIST_T_WTR_CORE),
        .DUAL_ISSUE      (DUAL_ISSUE)
    ) u_dfi_plane (
        .ctl_clk            (aclk),
        .ctl_rstn           (aresetn),
        .cmd_valid_i        (w_cmd_v),
        .cmd_ready_o        (w_cmd_rdy),
        .cmd_data_i         (w_cmd_data),
        .wd_valid_i         (w_cm_v),
        .wd_ready_o         (w_cm_rdy),
        .wd_data_i          ({w_cm_last, w_cm_strb, w_cm_data}),
        .rd_valid_o         (w_ret_v),
        .rd_ready_i         (w_ret_rdy),
        .rd_data_o          ({w_ret_last, w_ret_resp, w_ret_data}),
        .rd_ret_busy_o      (w_rd_ret_busy),
        .init_start_i       (w_init_start),
        .init_complete_o    (w_init_complete),
        .rd_beat_lost_o     (w_ev_rd_beat_lost),
        .dfi_clk            (dfi_clk),
        .dfi_rstn           (dfi_rstn),
        .memtype_i          (memtype_i),
        .rd_phase_i         (rd_phase_i),
        .wr_phase_i         (wr_phase_i),
        .row_phase_i        (row_phase_i),
        .t_phy_wrlat_i      (t_phy_wrlat_i),
        .t_rddata_en_i      (t_rddata_en_i),
        .gear_i             (gear_i),
        .n_subcmd_i         (w_n_subcmd),
        .sub_col_stride_i   (w_sub_col_stride),
        .sub_phase_stride_i (w_sub_phase_stride),
        .dfi_address_o      (dfi_address_o),
        .dfi_bank_o         (dfi_bank_o),
        .dfi_cas_n_o        (dfi_cas_n_o),
        .dfi_ras_n_o        (dfi_ras_n_o),
        .dfi_we_n_o         (dfi_we_n_o),
        .dfi_cs_n_o         (dfi_cs_n_o),
        .dfi_odt_o          (dfi_odt_o),
        .dfi_wrdata_o       (dfi_wrdata_o),
        .dfi_wrdata_en_o    (dfi_wrdata_en_o),
        .dfi_wrdata_mask_o  (dfi_wrdata_mask_o),
        .dfi_rddata_en_o    (dfi_rddata_en_o),
        .dfi_rddata_i       (dfi_rddata_i),
        .dfi_rddata_valid_i (dfi_rddata_valid_i),
        .cal_expect_i       (w_cal_expect),
        .cal_data_o         (w_cal_data),
        .cal_valid_o        (w_cal_valid),
        .dfi_init_start_o   (dfi_init_start_o),
        .dfi_init_complete_i(dfi_init_complete_i)
    );

    // ======================================================================
    // Performance counters (PUMICE_PERF_CNT): mc_perf_counters
    // ======================================================================
    // Taps, as gabbro_core's and granite_core's (all aclk, all already nets of
    // this core):
    //   commands   the scheduler's command stream at its accept into the DFI
    //              plane (w_cmd_v && w_cmd_rdy), plus the row lane (w_cmd2_*)
    //              that rides the same word; before the DDR2 / LPDDR2 formatter
    //   row class  at the PICK: the plane's pick_evt_o (the command as the
    //              pick core fires it, before the release delay), the
    //              read issue (w_rd_issue_v / slot), the bank image, and (w_rd_head) and the
    //              store's per-slot rows (w_rd_sch_row). The BANK_PICK core
    //              (SCHED_CORE_EFF, pumice's only core since MC-043) has head
    //              records, so ROW_CLASS_EN is always 1 here.
    //   AXI read   s_axi_ar* / s_axi_r* at the core. R interleaves across ids
    //              (the record store's return FIFO answers in issue order), so the
    //              first-beat tracking is per id: R_PER_ID = RD_PER_ID.
    generate if (PUMICE_PERF_CNT) begin : g_perf
        mc_perf_counters #(
            .NUM_BANKS    (NUM_BANKS),
            .ROW_WIDTH    (ROW_WIDTH),
            .NUM_ENTRIES  (NUM_ENTRIES),
            .AXI_ID_WIDTH (IW),
            .HEAD_LAG     (1'b0),             // the record store's head records are exact
            .R_PER_ID     (RD_PER_ID),
            .ROW_CLASS_EN (SCHED_CORE_EFF == mc_common_pkg::MC_SCHED_BANK_PICK)
        ) u_perf (
            .aclk          (aclk),
            .aresetn       (aresetn),
            .snap_i        (perf_snap_i),
            .cmd_fire_i    (w_cmd_v && w_cmd_rdy),
            .cmd_op_i      (w_cmd_op),
            .cmd_ap_i      (w_cmd_ap),
            .cmd2_act_i    (DUAL_ISSUE && w_cmd2_act),
            .cmd2_pre_i    (DUAL_ISSUE && w_cmd2_pre),
            .pick_i        (w_pick_evt),
            .rd_head_i     (w_rd_head),
            .rd_head2_i    (w_rd_head2),
            .rd_slot_row_i (w_rd_sch_row),
            .rd_issue_i    (w_rd_issue_v && w_rd_issue_rdy),
            .rd_issue_slot_i(w_rd_issue_slot),
            .bank_open_i   (w_bank_row_active[0]),
            .arvalid_i     (s_axi_arvalid),
            .arready_i     (s_axi_arready),
            .rvalid_i      (s_axi_rvalid),
            .rready_i      (s_axi_rready),
            .rlast_i       (s_axi_rlast),
            .rid_i         (s_axi_rid),
            .cycles_o      (perf_stat_o.cycles),
            .cmd_rd_o      (perf_stat_o.cmd_rd),
            .cmd_rda_o     (perf_stat_o.cmd_rda),
            .cmd_wr_o      (perf_stat_o.cmd_wr),
            .cmd_wra_o     (perf_stat_o.cmd_wra),
            .cmd_act_o     (perf_stat_o.cmd_act),
            .cmd_pre_o     (perf_stat_o.cmd_pre),
            .row_hit_o     (perf_stat_o.row_hit),
            .row_empty_o   (perf_stat_o.row_empty),
            .row_conflict_o(perf_stat_o.row_conflict),
            .ar_stall_o    (perf_stat_o.ar_stall),
            .rdq_occ_sum_o (perf_stat_o.rdq_occ_sum),
            .rdq_occ_max_o (perf_stat_o.rdq_occ_max),
            .rd_lat_sum_o  (perf_stat_o.rd_lat_sum),
            .rd_lat_cnt_o  (perf_stat_o.rd_lat_cnt)
        );
    end else begin : g_no_perf
        assign perf_stat_o = '0;
        wire _unused_perf = &{1'b0, perf_snap_i, w_pick_evt};
    end endgenerate

    // ======================================================================
    // Ocelus observability plane (HAS_MON): port monitors on s_axi_*, the
    // internal events above, everything out on m_axil_mon_*
    // ======================================================================
    mc_ocelus_plane #(
        .HAS_MON         (HAS_MON),
        .AXI_ID_WIDTH    (IW),
        .AXI_ADDR_WIDTH  (AW),
        .MON_ADDR_WIDTH  (32),
        .ACLK_MHZ        (MON_ACLK_MHZ),
        .UNIT_ID         (MON_UNIT_ID),
        .AGENT_RD        (MON_AGENT_RD),
        .AGENT_WR        (MON_AGENT_WR),
        .AGENT_CORE      (MON_AGENT_CORE)
    ) u_ocelus_plane (
        .aclk                    (aclk),
        .aresetn                 (aresetn),
        .tap_arid                (s_axi_arid),
        .tap_araddr              (s_axi_araddr),
        .tap_arlen               (s_axi_arlen),
        .tap_arvalid             (s_axi_arvalid),
        .tap_arready             (s_axi_arready),
        .tap_rid                 (s_axi_rid),
        .tap_rresp               (s_axi_rresp),
        .tap_rlast               (s_axi_rlast),
        .tap_rvalid              (s_axi_rvalid),
        .tap_rready              (s_axi_rready),
        .tap_awid                (s_axi_awid),
        .tap_awaddr              (s_axi_awaddr),
        .tap_awlen               (s_axi_awlen),
        .tap_awvalid             (s_axi_awvalid),
        .tap_awready             (s_axi_awready),
        .tap_wlast               (s_axi_wlast),
        .tap_wvalid              (s_axi_wvalid),
        .tap_wready              (s_axi_wready),
        .tap_bid                 (s_axi_bid),
        .tap_bresp               (s_axi_bresp),
        .tap_bvalid              (s_axi_bvalid),
        .tap_bready              (s_axi_bready),
        .ev_cal_err_i            (cal_err_o),
        .ev_zq_overdue_i         (zq_overdue_o),
        .ev_ref_pending_i        (w_ev_ref_pending),
        .ev_aw_ragged_i          (w_ev_aw_ragged),
        .ev_rd_beat_lost_i       (w_ev_rd_beat_lost),
        .ev_ret_orphan_i         (w_ev_ret_orphan),
        .ev_init_done_i          (init_done_o),
        .ev_init_state_i         (w_ev_init_state),
        .ev_dir_flip_i           (w_ev_dir_flip),
        .ev_dir_i                (w_ev_dir),
        .ev_dir_cause_i          (w_ev_dir_cause),
        .ev_dir_batch_i          (w_ev_dir_batch),
        .ev_cmd_accept_i         (w_ev_accept),
        .ev_cmd_accept_op_i      (w_ev_accept_op),
        .ev_accept_to_pre_i      (w_ev_to_pre),
        .ev_store_wr_full_i      (w_ev_aw_stall),
        .ev_store_rd_full_i      (w_ev_ar_stall),
        .ev_ring_full_i          (w_ev_ring_full),
        .cfg_rd_enable           (mon_cfg_i.rd_enable),
        .cfg_wr_enable           (mon_cfg_i.wr_enable),
        .cfg_core_enable         (mon_cfg_i.core_enable),
        .cfg_error_enable        (mon_cfg_i.error_enable),
        .cfg_compl_enable        (mon_cfg_i.compl_enable),
        .cfg_timeout_enable      (mon_cfg_i.timeout_enable),
        .cfg_threshold_enable    (mon_cfg_i.threshold_enable),
        .cfg_timeout_us          (mon_cfg_i.timeout_us),
        .cfg_freq_sel            (mon_cfg_i.freq_sel),
        .cfg_active_threshold    (mon_cfg_i.active_threshold),
        .cfg_latency_threshold   (mon_cfg_i.latency_threshold),
        .cfg_axi_pkt_mask        (mon_cfg_i.axi_pkt_mask),
        .cfg_core_ev_en          (mon_cfg_i.core_ev_en),
        .cfg_err_select          (mon_cfg_i.err_select),
        .cfg_base_addr           (mon_cfg_i.base_addr),
        .cfg_limit_addr          (mon_cfg_i.limit_addr),
        .cfg_flush_watermark     (mon_cfg_i.flush_watermark),
        .cfg_err_base_addr       (mon_cfg_i.err_base_addr),
        .cfg_err_limit_addr      (mon_cfg_i.err_limit_addr),
        .cfg_err_flush_watermark (mon_cfg_i.err_flush_watermark),
        .m_axil_awvalid          (m_axil_mon_awvalid),
        .m_axil_awready          (m_axil_mon_awready),
        .m_axil_awaddr           (m_axil_mon_awaddr),
        .m_axil_awprot           (m_axil_mon_awprot),
        .m_axil_wvalid           (m_axil_mon_wvalid),
        .m_axil_wready           (m_axil_mon_wready),
        .m_axil_wdata            (m_axil_mon_wdata),
        .m_axil_wstrb            (m_axil_mon_wstrb),
        .m_axil_bvalid           (m_axil_mon_bvalid),
        .m_axil_bready           (m_axil_mon_bready),
        .m_axil_bresp            (m_axil_mon_bresp),
        .irq_o                   (mon_irq_o),
        .err_rec_count           (mon_stat_o.err_rec_count),
        .rd_error_count          (mon_stat_o.rd_error_count),
        .wr_error_count          (mon_stat_o.wr_error_count),
        .rd_compl_count          (mon_stat_o.rd_compl_count),
        .wr_compl_count          (mon_stat_o.wr_compl_count),
        .core_error_count        (mon_stat_o.core_error_count),
        .dropped_count           (mon_stat_o.dropped_count)
    );

endmodule : pumice_core

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_cmd_arb_frfcfs
// Purpose: Common command arbiter for the mem-ctrl family scheduler plane.
//          Parameterized superset of the pumice/scoria/andesite schedulers.
//          Each cycle it picks ONE abstract DRAM command and pushes it into the
//          scheduler->DFI command interface. PHY/nphases-agnostic; single-issue.
//          JEDEC timing is enforced via the per-bank (mc_bank_timers) and global
//          (mc_global_timers) readiness inputs.
//
//          - NUM_BG > 1 enables DDR4 bank-group long/short (L/S) admission.
//          - HAS_ZQ == 1 enables the DDR3/DDR4 ZQ calibration branch and the
//            tZQCS fire-stage block (scoria BUG-002 / andesite).
//          - The per-rock training/maintenance requesters collapse to a single
//            generic maintenance slot {req,grant,op,bank,row,extra} plus a
//            maint_busy_i demand-block. ZQCS keeps its own external contract.
//
//          The fire-stage policy is the union of the three rocks:
//            - pumice w_out_hold is kept for ACTs blocked only by tFAW/tRRD.
//            - !w_zq_busy is added to every demand-class w_out_safe.
//            - tfaw_ok_i/trrd_ok_i are re-checked at the fire stage.
//            - L/S group windows are re-checked when NUM_BG > 1.
//
//          Dependent hops land on the JEDEC floor (pumice TASK-044, 2026-10-23).
//          The classify stage reads a bank image that is two registers behind
//          the fire (timer flop + the arbiter's input flop), and the pick is
//          three registers deep (STAGE-1a mask, pre-pick, output), so a hop
//          whose candidate only appears once the image has moved -- a column
//          after its ACT, an ACT after its PRE -- paid the image lag plus the
//          pipe: 5 cycles for ACT -> column at tRCD 2, 6 for PRE -> ACT at
//          tRP 2, measured 24 cycles per 8-column row on col_major against a
//          floor of 13 / 15. Three forward paths remove the lag; the fire stage
//          stays the only JEDEC authority:
//            - a column classifies as a row HIT against the ACT in the output
//              register (same bank and row) or the ACT fired last cycle
//              (r_actsh_*), with the image-staleness guards waived, and the
//              fire stage now requires the LIVE row to be open AND equal to the
//              column's row (w_col_row_ok) -- so a column that reached the
//              output on a speculation whose ACT was rejected is dropped, and
//              one whose tRCD is still counting HOLDS (bounded by tRCD;
//              bank_rdwr_ready_la_i says it is within reach) instead of paying
//              a re-pick.
//            - an ACT classifies early when its bank's PRE is in the output
//              register or has fired and the image has not dropped yet
//              (r_pre_closing, the demand-PRE twin of the CLOSE_ON_DRAIN
//              r_ap_closing), and the fire stage HOLDS an ACT whose bank is
//              closed but still inside tRP / tRC (bounded) rather than
//              dropping it.
//            - ACT candidates are guarded only against ACTs in flight or fired
//              within two cycles (w_act_guard); a column or PRE fire on the
//              bank no longer blocks the ACT that depends on it.
//
// Documentation: projects/components/mem-ctrl-ip/common-ip/docs/mc_scheduler_knobs.md
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_cmd_arb_frfcfs
    import mc_common_pkg::*;   // Vivado: pkg export of the family symbols is not honored; import explicitly
#(
    parameter int NUM_RANKS   = 1,
    parameter int NUM_BANKS   = 8,
    parameter int NUM_BG      = 1,   // bank groups; 1 = no L/S pair windows
    parameter int ROW_WIDTH   = 14,
    parameter int COL_WIDTH   = 10,
    parameter int AXI_ID_WIDTH = 8,
    parameter int NUM_ENTRIES = 8,
    parameter int AGE_WIDTH   = 16,
    parameter bit HAS_ZQ      = 1'b0, // include ZQ calibration branch + tZQCS block
    // CLOSE_ON_DRAIN: pool-aware last-column auto-precharge. A column op that
    // is the LAST demand for its (bank,row) in the scheduling window issues as
    // RDA/WRA; the bank timer's autonomous AP path closes the row (no explicit
    // PRE command, no extra pick-pipeline transit), and the next row's ACT
    // classifies early (r_ap_closing) and holds at the fire stage until the
    // live bank image says tRP/tRC are met. On same-bank row walks this is the
    // difference between the 13-cycle ACT->RDA->ACT architectural floor and
    // the ~24-cycle demand-driven-PRE path (LiteDRAM's per-bank close). No
    // effect on rows with younger same-row demand still in the window, so
    // page-hit streams keep their open-row behavior.
    parameter bit CLOSE_ON_DRAIN = 1'b1,
    // PREPICK_AP_LAST (memory-controllers MC-031): the pre-pick's close-on-drain
    // hint (w_rd_ylast / w_wr_ylast: "the selected column is the youngest
    // same-row demand") folded into rd_col_ap / wr_col_ap. It is evaluated on
    // the STAGE-1b SELECTION -- argmax, then a mux of the winner's bank and row,
    // then a compare against every entry -- and at NUM_ENTRIES 16 it is the
    // arbiter's worst path (17 levels, -1.49 ns at 75 MHz). The fire stage
    // decides the same close on the live pool (w_ap_last && !w_ap_sibling,
    // TASK-044), at least as strictly, so with CLOSE_ON_DRAIN the hint adds a
    // close only when drain_close_ok_i drops in the two cycles between 1b and
    // the fire. 1 = the hint (the arbiter before); 0 = the fire stage alone.
    parameter bit PREPICK_AP_LAST = 1'b1,
    // AP_NEXT_ROW_EARLY (memory-controllers MC-032): the read-side row turn
    // behind an auto-precharge, one cycle shorter. Two terms, both needed (each
    // alone measured nothing: the cycle moves to the other):
    //   * the next row's ACT classifies as closing from the RDA in the output
    //     register as it fires (w_ap_fire_bank, reads only), one cycle before
    //     r_ap_closing; the fire stage holds it for tRTP + tRP_AP as before.
    //     Reads only: a write-side ACT this early waits out tWR + tRP_AP_WR
    //     at the fire stage and freezes the pipe (MC-031, writes 326 -> 306).
    //   * a speculative column for a row OTHER than the bank image's open row
    //     (phit_spec && !phit: the new row, its ACT picked / in flight) is
    //     exempt from the two-cycle AP column guard. The guard exists for the
    //     closing row's stale image; a new-row column is checked at the fire
    //     stage against the live row and held for tRCD.
    // Proxy, col_major bl8 at 75 MHz: read 352.5 -> 381.1 MB/s, RD row gap
    // 6 -> 5 (tRTP + tRP_AP + tRCD); writes and the other families unchanged.
    // 0 = the arbiter before.
    parameter bit AP_NEXT_ROW_EARLY = 1'b0,
    // ROW_HIT_HELD (memory-controllers MC-033 cut 1): an entry's row hit
    // comes from rd_sch_hit_i / wr_sch_hit_i, a bit held beside each store
    // slot (mc_row_hit_track in mc_scheduler_plane), instead of a compare of
    // the entry's row against its bank's registered open row through an 8:1
    // mux. The held bit IS that compare (proven in
    // formal/mc_common/mc_row_hit_track), so the pick is unchanged; the
    // classify cone loses 2N row compares and bank muxes. 0 = the compare.
    parameter bit ROW_HIT_HELD = 1'b0,
    // AP_GUARD_SAME_ROW (memory-controllers BUG-007): under an auto-precharge
    // page mode (static close, or ap_close_i) the AP column guard -- the
    // classify term in w_bk_col_com and the pre-pick exclusion in w_*_x_col
    // -- refuses every column to a bank while another column to it is in the
    // pick pipeline, as though that column will close the row. It cannot
    // while a same-row entry is live: the fire stage drops the AP on a
    // sibling (w_ap_sibling), and the candidate IS that sibling. So a row's
    // columns went out one per pipeline transit, not one per tCCD: 4 cycles
    // apart on close_page col_major (123 / 136 MB/s against a 240 / 300
    // floor). With this set the guard applies only to a candidate on a
    // different row from a column in flight on its bank (pre-pick either
    // direction, output register). 0 = the guard before.
    parameter bit AP_GUARD_SAME_ROW = 1'b0,
    // PRE_EARLY (memory-controllers BUG-007 gap 1): the demand PRE classifies
    // while its bank's last column is still in the pick pipeline. A PRE used
    // to wait until every column to the bank had left the pipe and the
    // fired-command guards (r_guard0/1) had run out, then walk the three pick
    // stages: RD -> PRE 6 cycles against tRTP 1 (open_page col_major). With
    // this set a row-miss entry classifies as a PRE once no live entry still
    // hits the bank's open row outside the pipeline (w_bk_open_dmd), no row
    // command to the bank is in flight or just fired, and the bank is not
    // auto-precharging; the column guards are waived for it. STAGE-1b still
    // keeps it out of the pre-pick while a column to the bank sits there, so
    // it can never overtake that column. The fire stage HOLDS a PRE whose
    // bank is open and whose tRTP / tWR / tRAS is still counting within the
    // lookahead (w_pre_hold) instead of dropping it. 0 = the arbiter before.
    parameter bit PRE_EARLY = 1'b0,
    // AP_ON_CONFLICT (memory-controllers BUG-007 gap 2): a column also
    // auto-precharges when no same-row entry is live in either direction
    // (w_ap_sibling, as for every AP) and another row's demand is queued on
    // its bank (w_ap_conflict: a live entry, valid or pending, on the bank and
    // another row -- the sibling scan's other half). That close is due
    // anyway -- the queued miss needs a PRE
    // -- and the AP takes it for free at tRTP / tWR + tRP_AP instead of a
    // demand PRE through the pick. Independent of the page mode: page mode 0
    // (legacy open page) never arms drain_close_ok_i, so FR-FCFS paid a
    // demand PRE per row there where BANK_PICK's build close-on-drain
    // auto-precharged. Only a known conflict closes; a drained queue still
    // leaves the row open (the open-page promise to a late same-row access).
    // 0 = the arbiter before.
    parameter bit AP_ON_CONFLICT = 1'b0,
    // RD_PRIO (memory-controllers BUG-007 gap 4): a direction register owns
    // the column bus, in place of the write-drain watermarks. FR-FCFS had no
    // direction state: outside a write drain a read column was preferred, but
    // a read whose row was closed needed a PRE on a bank the writers kept
    // hitting, row hits beat it every cycle, and the reads waited out the
    // whole write stream (four-generator mixed: read latency max 2,960
    // cycles). With this set:
    //   * only the owning direction's columns are picked (STAGE-1b drops the
    //     other's, the pick comb gates them); the other direction's ACT / PRE
    //     only on banks where the owner has no live entry (r_bk_*_dmd), so it
    //     prepares idle banks and never closes the owner's rows;
    //   * reads own by default and run uncapped; the register turns to the
    //     writes when a write has waited RD_PRIO_WR_STARVE cycles with no
    //     write column fired, when the reads run dry, or when the owner has
    //     fired no column for RD_PRIO_IDLE cycles with the other side queued;
    //   * a write hold ends after RD_PRIO_WR_BURST columns (0 = none) with
    //     reads queued, or when the writes run dry (valid or pending).
    // The same policy as BANK_PICK's HAS_RD_PRIO register (MC-024), on the
    // FR-FCFS pick. 0 = the watermark drain, bit-identical.
    // ANRE_LANE (memory-controllers BUG-007 gap 3): AP_NEXT_ROW_EARLY's
    // RDA-fire-cycle ACT classify, also with other banks' columns pending
    // when the row lane is running (it rides lane 2 and holds there), and
    // with the fired-ACT guard waived for it. bank_interleave col_major
    // AxLEN 4: each bank's next ACT one cycle after tRC, 378 MB/s reads
    // against BANK_PICK's 448. Needs AP_NEXT_ROW_EARLY. 0 = the arbiter before.
    parameter bit ANRE_LANE         = 1'b0,
    // REF_EARLY (memory-controllers BUG-007, the refresh turn): a refresh
    // cost FR-FCFS four cycles more than BANK_PICK on a streaming row (proxy
    // row_major: last WR -> drain PRE 4 against tWR 3, PRE -> first ACT 18
    // against 15). Two terms: the refresh drain PRE is guarded only against
    // row commands in flight or just fired (not the fired-column guard; the
    // fire stage holds it for tWR / tRTP, as PRE_EARLY's hold), and the ACT
    // behind a REF classifies while tRFC is still counting -- the classify at
    // three cycles to go, STAGE-1b at two, the pick at one -- and the fire
    // stage, which now checks tRFC itself, HOLDS it for the rest. 0 = the
    // arbiter before. Needs PRE_EARLY for the PRE hold.
    parameter bit REF_EARLY         = 1'b0,
    // PRE_HOLD_HIT (memory-controllers ISSUE-012): a demand PRE does not
    // classify on a bank while a live entry (valid or pending) still hits its
    // open row outside the pick pipeline -- under RD_PRIO, an entry of the
    // owning direction (the same per-bank scan as PRE_EARLY's w_bk_open_dmd).
    // The fire stage demotes a column's auto-precharge while a same-row
    // sibling is live (w_ap_sibling), and the row stays open for it; but the
    // plain PRE classify (w_bk_pre_ok) checked only the column guards, so a
    // younger row-miss on the bank took a PRE -- usually on the row lane,
    // beside another bank's column -- while the sibling waited its turn in
    // age order, and the sibling then re-opened the SAME row. Proxy,
    // bank_interleave col_major AxLEN 16 (8 banks, two columns per bank per
    // burst): 568 write-phase and 760 read-phase PREs each followed by an ACT
    // to the row it closed, two cycles later. A per-bank in-order core
    // (BANK_PICK) cannot do this: the miss queues behind the row's entries.
    // Refresh / ZQ drain PREs are not held (w_guarded_drain path).
    // 0 = the arbiter before.
    parameter bit PRE_HOLD_HIT      = 1'b0,
    // AP_DRAIN_OPEN (memory-controllers BUG-007 gap 2, the decision): under
    // the legacy page policy OPEN with no runtime policy (ap_mode_en_i 0:
    // page mode 0, the board's open_page preset) a column auto-precharges
    // whenever no same-row entry is live in either direction (w_ap_sibling)
    // -- the close-on-drain BANK_PICK's build applies there, which page mode
    // 0 never armed for FR-FCFS (drain_close_ok_i stays 0). Measured before
    // taking it, against AP_ON_CONFLICT alone on the open_page preset (proxy,
    // MB/s write / read): random 524 / 552 -> 536 / 562, col_ilv 573 / 565
    // -> 577 / 571, incremental and row_major unchanged or up, col_major and
    // mixed unchanged. NOT TAKEN for pumice (pumice_core 0): it fails eight
    // pumice_core cells on the two geometries -- a page-hit read stream under
    // a 200-cycle read latency closes its row whenever the window runs dry
    // (window throughput 0.91 -> 0.80, board geometry 0.30 -> 0.23), the
    // write-ceiling / refresh-bubble / paging-sweep W runs chop, and
    // fixed_open's mode switch fails because mc_page_policy records a mode-0
    // auto-precharge as a predicted close and then vetoes the mode-3 timeout
    // (BANK_PICK's build close fails that cell the same way, MC-034). Page
    // mode 4 (hybrid) also runs with ap_mode_en_i 0, so with this set its
    // drained-queue close would not be history-gated. 0 = the arbiter before.
    parameter bit AP_DRAIN_OPEN     = 1'b0,
    parameter bit RD_PRIO           = 1'b0,
    parameter int RD_PRIO_WR_STARVE = 512,
    parameter int RD_PRIO_WR_BURST  = 128,
    parameter int RD_PRIO_IDLE      = 32,
    parameter int MAINT_EXTRA_WIDTH = 1, // width of maint_extra_i; pumice maps trn_cmd_mrr, andesite maps mpc[5:0]
    // DUAL_ISSUE (pumice TASK-047): a second, ROW-only output lane. While the
    // main lane carries a demand column, a ready demand ACT or PRE to a
    // different bank rides the same command word in row2_*; the DFI command
    // path places it on its own phase. Build gate; dual_issue_en_i is the
    // runtime enable. 0 = single issue, the lane is constant-0 and trims away.
    // Single-rank, NUM_BG == 1 only (the L/S windows are not lane-aware).
    // RUNTIME_PICK_MODES = 0 (the FPGA SKU, memory-controllers MC-009 step c,
    // ISSUE-001 row 14): the SCHED_POLICY pick knobs -- order_mode, row_sel,
    // col_sel, access_pref, prio_sub, qos_en -- become their reset values
    // inside the arbiter and the CSR inputs are ignored, so the ORDER_MODE
    // overlay, the QoS top filter, the population-weighted selectors and the
    // sub-priority rotation fold out of the netlist. The research build
    // (default 1) keeps every one of them live.
    parameter bit RUNTIME_PICK_MODES = 1'b1,
    // RUNTIME_POLICY_KNOBS (scoria TASK-012): the behavioural knobs above --
    // CLOSE_ON_DRAIN, PREPICK_AP_LAST, AP_NEXT_ROW_EARLY, AP_GUARD_SAME_ROW,
    // PRE_EARLY, AP_ON_CONFLICT, AP_DRAIN_OPEN, ANRE_LANE, REF_EARLY,
    // PRE_HOLD_HIT, RD_PRIO and the RD_PRIO_* thresholds -- come from knobs_i
    // instead of the parameters, and the RD_PRIO / REF_EARLY registers are
    // built so either value works. knobs_i must only change while the core is
    // quiescent (mc_scheduler_plane latches it so). ROW_HIT_HELD, DUAL_ISSUE
    // and the structural parameters stay parameters. 0 = the parameters,
    // bit-identical (knobs_i unread).
    parameter bit RUNTIME_POLICY_KNOBS = 1'b0,
    // RESTART_QUIESCE (scoria TASK-012 / memory-controllers MC-041): a runtime
    // init restart quiesces, as mc_cmd_arb_bank's (gabbro TASK-001). While
    // init_done_i is low and the init sequencer has no command, the override
    // closes every open bank with a PRE through the normal path (the refresh
    // drain's pick: open, pre-ready, not guarded; the fire stage re-checks the
    // live bank). Demand never fires with init_done_i low on this core (the
    // pick comb's init branch has always been first). The sequencer
    // (mc_xddr3/xddr2_init_sequencer RESTART_QUIESCE) holds the DRAM reset /
    // MRS chain until the core reports every bank closed and nothing in
    // flight. restart_quiesce_en_i is the runtime enable (hold it stable
    // across a restart). At power-up nothing is open, so the close is a no-op.
    // 0 = bit-identical.
    parameter bit RESTART_QUIESCE = 1'b0,
    // FAST_CLASSIFY (scoria TASK-010, 100 MHz on the Genesys2): the same
    // classify, restructured so the late pick signals select precomputed
    // terms instead of feeding compares. Cycle-identical, no decision moves:
    //   * speculative row hit (phit_spec): the ACT being picked this cycle
    //     (main lane, lane 2) used to be muxed to a bank and row and THEN
    //     compared against every entry -- the lane's pick, the row mux, a
    //     14-bit carry compare, the column mask and the QoS tree in one cycle
    //     (29 levels, -2.35 ns at 100 MHz). The compares are now against the
    //     pre-pick ACT registers alone (rd_act_* / wr_act_*), and the pick
    //     only chooses between the two results. Lane 2's ACT and PRE come
    //     from the pre-pick's candidate of the riding direction: act_req /
    //     pre_req carry one pair per direction and the lane is built
    //     ACT_SAME_DIR with its PRE always same-direction, so the lane's pick
    //     pair is {that candidate's bank, w2_dir_wr} -- no priority encode on
    //     the path.
    //   * QoS top filter: "no masked entry has a higher QoS" from a QoS
    //     greater-than matrix of the CAM registers, in place of the max tree
    //     over masked values and the per-entry equality.
    // Proven equal to FAST_CLASSIFY 0 (yosys equiv, unbounded) at scoria's
    // configuration, 8 entries (formal/mc_common/mc_cmd_arb_frfcfs
    // equiv_fast). 0 = the arbiter before.
    parameter bit FAST_CLASSIFY = 1'b0,
    parameter bit DUAL_ISSUE = 1'b0,
    parameter int RKW  = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int PTRW = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1,
    parameter int IW   = AXI_ID_WIDTH,
    parameter int BGW_EFF = (NUM_BG > 1) ? $clog2(NUM_BG) : 1
) (
    input  logic                      aclk,
    input  logic                      aresetn,
    input  page_policy_e              page_policy_i,
    input  logic                      dual_issue_en_i,   // DUAL_ISSUE runtime enable
    // RUNTIME_POLICY_KNOBS: the policy knobs (unread otherwise)
    input  wire mc_sched_knobs_t      knobs_i = '0,
    // RESTART_QUIESCE: runtime enable (unread otherwise; default on)
    input  wire logic                 restart_quiesce_en_i = 1'b1,

    // ---- SCHED_POLICY order mode (TASK-001 Axis 1) ----
    input  logic [1:0]                sched_order_mode_i,
    input  logic [1:0]                sched_row_sel_i,
    input  logic [1:0]                sched_col_sel_i,
    input  logic [1:0]                sched_access_pref_i,
    input  logic [7:0]                sched_wr_high_wm_i,
    input  logic [7:0]                sched_wr_batch_max_i,
    input  logic [7:0]                sched_wr_low_wm_i,
    input  logic [1:0]                sched_prio_sub_i,
    input  logic                      sched_qos_en_i,
    input  logic [NUM_ENTRIES*4-1:0]  rd_sch_qos_i,
    input  logic [NUM_ENTRIES*4-1:0]  wr_sch_qos_i,
    input  logic [NUM_ENTRIES-1:0]    rd_sch_age_exceed_i,
    input  logic [NUM_ENTRIES-1:0]    wr_sch_age_exceed_i,
    input  logic [AGE_WIDTH-1:0]      rd_sch_head_rel_i,
    input  logic [AGE_WIDTH-1:0]      wr_sch_head_rel_i,

    // ---- runtime page-policy engine ----
    input  logic                      ap_mode_en_i,
    input  logic [NUM_BANKS-1:0]      ap_close_i,
    input  logic                      timeout_pre_req_i,
    input  logic [BKW-1:0]            timeout_pre_bank_i,

    // ---- init passthrough (from rock-specific init_sequencer) ----
    input  logic                      init_done_i,
    input  logic                      init_cmd_valid_i,
    input  dram_op_e                  init_cmd_op_i,
    input  logic [BKW-1:0]            init_cmd_bank_i,
    input  logic [ROW_WIDTH-1:0]      init_cmd_row_i,

    // ---- refresh (from rock-specific refresh_ctrl) ----
    input  logic                      refresh_req_i,
    input  logic                      refresh_drain_i,
    input  logic                      refresh_kind_i,   // 0=REFab, 1=REFpb
    input  logic [BKW-1:0]            refresh_bank_i,   // rotor mirror
    output logic                      refresh_grant_o,
    input  logic [15:0]               t_rfc_i,
    input  logic [7:0]                t_rfc_pb_i,       // REFpb recovery; 0 = t_rfc_i

    // ---- ZQ calibration (rock-side source; present when HAS_ZQ=1) ----
    input  logic                      zq_req_i,
    output logic                      zq_grant_o,
    // tZQCS in MC cycles, max(64 nCK, 80 ns) for MT41J256M16. Enforced HERE,
    // not in the rock zq_ctrl: JESD79-3F 3.10 forbids EVERY command during the
    // window (a refresh included), and only the arbiter can block the pick.
    input  logic [15:0]               t_zqcs_i,

    // ---- generic maintenance-class training commands (rock-side source) ----
    input  logic                      maint_req_i,
    output logic                      maint_grant_o,
    input  dram_op_e                  maint_op_i,
    input  logic [BKW-1:0]            maint_bank_i,
    input  logic [ROW_WIDTH-1:0]      maint_row_i,
    input  logic [COL_WIDTH-1:0]      maint_col_i,
    input  logic [MAINT_EXTRA_WIDTH-1:0] maint_extra_i,
    input  logic                      maint_busy_i,     // demand-class block (pumice cal_busy_i semantics)

    // ---- per-bank readiness (from mc_bank_timers) ----
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_act_ready_i,
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_rdwr_ready_i,
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_pre_ready_i,
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_act_ready_la_i,
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_rdwr_ready_la_i,
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_pre_ready_la_i,
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                 bank_row_active_i,
    input  logic [NUM_RANKS-1:0][NUM_BANKS-1:0][ROW_WIDTH-1:0]  bank_open_row_i,

    // ---- global readiness (from mc_global_timers) ----
    input  logic [NUM_RANKS-1:0]      tfaw_ok_i,
    input  logic [NUM_RANKS-1:0]      trrd_ok_i,
    input  logic                      twtr_ok_i,
    input  logic                      trtw_ok_i,
    input  logic                      tccd_ok_i,
    // L/S pair readiness when NUM_BG > 1 (tied off / constant-1 otherwise).
    // ANDESITE L/S DELTA: the long/short pair CSRs (tCCD_L/S, tRRD_L/S) drive
    // per-group column windows and per-(rank,group) ACT windows, plus an
    // ANY-group short window each. l_ok for a candidate = its group's long
    // window has expired; s_ok = the short window since the LAST column/ACT
    // anywhere has expired. The same-group term lets the long window govern
    // same-group spacing while the short window governs cross-group spacing.
    input  logic                      tccd_l_ok_i,
    input  logic                      trrd_l_ok_i,
    output logic [BGW_EFF-1:0]        pick_group_o,
    // tCCD in MC cycles, for the FORWARD column-spacing gate
    input  logic [7:0]                t_ccd_i,

    // ---- wr CAM per-entry vectors (registered) + commit ----
    input  logic [NUM_ENTRIES-1:0]              wr_sch_valid_i,
    input  logic [NUM_ENTRIES*BKW-1:0]          wr_sch_bank_i,
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0]    wr_sch_row_i,
    input  logic [NUM_ENTRIES*COL_WIDTH-1:0]    wr_sch_col_i,
    input  logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  wr_sch_older_i,
    // allocated, not yet schedulable (a write whose data has not landed).
    // Read by the close-on-drain predicate ONLY: a pending same-row entry
    // behind a column means the row has more to come (pumice TASK-044;
    // the "youngest in window" rule that ignored these is BUG-027).
    input  logic [NUM_ENTRIES-1:0]              wr_sch_pend_i,
    // per-bank permission to close on drain, from the page policy's mistake
    // predictor (mc_page_policy drain_close_ok_o): armed once a predicted
    // close on the bank was followed by a different row, disarmed when one
    // is reopened by the same row. All-ones = ungated (external policy).
    input  logic [NUM_BANKS-1:0]                drain_close_ok_i,
    input  logic                                wr_commit_ready_i,
    output logic                                wr_commit_valid_o,
    output logic [PTRW-1:0]                     wr_commit_slot_o,

    // ---- rd CAM per-entry vectors (registered) + issue ----
    input  logic [NUM_ENTRIES-1:0]              rd_sch_valid_i,
    input  logic [NUM_ENTRIES*BKW-1:0]          rd_sch_bank_i,
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0]    rd_sch_row_i,
    input  logic [NUM_ENTRIES*COL_WIDTH-1:0]    rd_sch_col_i,
    input  logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  rd_sch_older_i,
    input  logic [NUM_ENTRIES-1:0]              rd_sch_pend_i,   // reads are schedulable at insert; tied 0 by every backend today
    // ROW_HIT_HELD: per-slot row hit against the registered bank image
    // (unused, and defaulted, otherwise)
    input  wire logic [NUM_ENTRIES-1:0]              rd_sch_hit_i = '0,
    input  wire logic [NUM_ENTRIES-1:0]              wr_sch_hit_i = '0,
    input  logic                                rd_issue_ready_i,
    output logic                                rd_issue_valid_o,
    output logic [PTRW-1:0]                     rd_issue_slot_o,

    // ---- event strobes to bank + global timers ----
    output logic                      evt_act_o,
    output logic                      evt_rd_o,
    output logic                      evt_wr_o,
    output logic                      evt_pre_o,
    output logic                      evt_ap_o,
    output logic [RKW-1:0]            evt_rank_o,
    output logic [BKW-1:0]            evt_bank_o,
    output logic [ROW_WIDTH-1:0]      evt_row_o,

    // ---- command push (scheduler -> DFI command FIFO) ----
    output logic                      cmd_valid_o,
    // the PRE on cmd_op_o is the page policy's timeout close (not a demand
    // conflict); valid with cmd_valid_o. The policy classifies on this, not
    // on its own expired flag, which is ambiguous when both apply (BUG-030)
    output logic                      cmd_timeout_pre_o,
    input  logic                      cmd_ready_i,
    output dram_op_e                  cmd_op_o,
    output logic [RKW-1:0]            cmd_rank_o,
    output logic [BKW-1:0]            cmd_bank_o,
    output logic [ROW_WIDTH-1:0]      cmd_row_o,
    output logic [COL_WIDTH-1:0]      cmd_col_o,
    output logic                      cmd_ap_o,
    output logic [MAINT_EXTRA_WIDTH-1:0] cmd_extra_o,

    // ---- DUAL_ISSUE row lane: FIRES this cycle with the command push --------
    // row2_act_o / row2_pre_o strobe when the lane-2 command fires (it is
    // pushed in the same FIFO word as cmd_*_o, which may itself be idle, and
    // it doubles as the lane's bank-timer / global-timer event). Always to a
    // different bank than a main-lane command firing in the same cycle.
    output logic                      row2_act_o,
    output logic                      row2_pre_o,
    output logic [BKW-1:0]            row2_bank_o,
    output logic [ROW_WIDTH-1:0]      row2_row_o,

    // ---- stall-cause attribution (TASK-006) ----
    output logic [31:0]               stall_bp_o,
    output logic [31:0]               stall_refresh_o,
    output logic [31:0]               stall_turnaround_o,
    output logic [31:0]               stall_tccd_o,
    output logic [31:0]               stall_actlimit_o,
    output logic [31:0]               stall_banktimer_o,
    output logic [31:0]               stall_noreq_o,
    output logic [31:0]               stall_zq_o
);

    // ---- effective pick knobs: the CSR inputs, or constants on the FPGA SKU ----
    logic [1:0] w_order_mode, w_row_sel, w_col_sel, w_access_pref, w_prio_sub;
    logic       w_qos_en;
    assign w_order_mode  = RUNTIME_PICK_MODES ? sched_order_mode_i  : 2'd0;   // FR-FCFS
    assign w_row_sel     = RUNTIME_PICK_MODES ? sched_row_sel_i     : 2'd0;
    assign w_col_sel     = RUNTIME_PICK_MODES ? sched_col_sel_i     : 2'd0;
    assign w_access_pref = RUNTIME_PICK_MODES ? sched_access_pref_i : 2'd0;
    assign w_prio_sub    = RUNTIME_PICK_MODES ? sched_prio_sub_i    : 2'd0;
    assign w_qos_en      = RUNTIME_PICK_MODES ? sched_qos_en_i      : 1'b0;

    localparam int RK0 = 0;   // v1 single-rank pick

    // ---- effective policy knobs: the parameters, or knobs_i (RUNTIME_POLICY_KNOBS) ----
    logic k_close_on_drain, k_prepick_ap_last, k_ap_next_row_early, k_ap_guard_same_row;
    logic k_pre_early, k_ap_on_conflict, k_ap_drain_open, k_anre_lane, k_ref_early;
    logic k_pre_hold_hit, k_rd_prio;
    assign k_close_on_drain    = RUNTIME_POLICY_KNOBS ? knobs_i.close_on_drain    : CLOSE_ON_DRAIN;
    assign k_prepick_ap_last   = RUNTIME_POLICY_KNOBS ? knobs_i.prepick_ap_last   : PREPICK_AP_LAST;
    assign k_ap_next_row_early = RUNTIME_POLICY_KNOBS ? knobs_i.ap_next_row_early : AP_NEXT_ROW_EARLY;
    assign k_ap_guard_same_row = RUNTIME_POLICY_KNOBS ? knobs_i.ap_guard_same_row : AP_GUARD_SAME_ROW;
    assign k_pre_early         = RUNTIME_POLICY_KNOBS ? knobs_i.pre_early         : PRE_EARLY;
    assign k_ap_on_conflict    = RUNTIME_POLICY_KNOBS ? knobs_i.ap_on_conflict    : AP_ON_CONFLICT;
    assign k_ap_drain_open     = RUNTIME_POLICY_KNOBS ? knobs_i.ap_drain_open     : AP_DRAIN_OPEN;
    assign k_anre_lane         = RUNTIME_POLICY_KNOBS ? knobs_i.anre_lane         : ANRE_LANE;
    assign k_ref_early         = RUNTIME_POLICY_KNOBS ? knobs_i.ref_early         : REF_EARLY;
    assign k_pre_hold_hit      = RUNTIME_POLICY_KNOBS ? knobs_i.pre_hold_hit      : PRE_HOLD_HIT;
    assign k_rd_prio           = RUNTIME_POLICY_KNOBS ? knobs_i.rd_prio           : RD_PRIO;
    // knobs_i fields the other core reads (and all of it at RUNTIME_POLICY_KNOBS 0)
    wire _unused_knobs = &{1'b0, knobs_i};
    logic w_rq_en;   // RESTART_QUIESCE active
    assign w_rq_en = RESTART_QUIESCE && restart_quiesce_en_i;

    // Column auto-precharge bit from the page policy.
    logic w_ap;
    assign w_ap = (page_policy_i == PAGE_POLICY_CLOSE);

    // Per-bank auto-precharge choice, as one vector. This replaced a function
    // f_ap(b) called with a loop-constant bank: yosys evaluates a call whose
    // arguments are all constant as a constant function, and a body that
    // reads ports then folds to undef, so every SBY model of r_ap_snap was
    // wrong until 2026-11-30 (Vivado and Verilator inline it correctly).
    logic [NUM_BANKS-1:0] w_ap_bank;
    assign w_ap_bank = ap_mode_en_i ? ap_close_i : {NUM_BANKS{w_ap}};

    // Per-bank ACT/PRE re-issue GUARD.
    logic [NUM_BANKS-1:0] r_guard0, r_guard1;

    // ---- output pipeline: the registered arbiter DECISION ------------------
    logic                 r_pick_valid;
    dram_op_e             r_op;
    logic [BKW-1:0]       r_bank;
    logic [ROW_WIDTH-1:0] r_row;
    logic [COL_WIDTH-1:0] r_col_out;
    logic                 r_ap_out;
    logic                 r_do_act, r_do_rd, r_do_wr, r_do_pre, r_grant;
    logic                 r_do_to_pre;   // r_do_pre came from the timeout branch
    logic                 r_zq_grant;
    logic                 r_maint_grant;
    logic                 r_wr_commit, r_rd_issue;
    logic [PTRW-1:0]      r_commit_slot, r_issue_slot;
    logic [MAINT_EXTRA_WIDTH-1:0] r_cmd_extra;

    // ---- DUAL_ISSUE row lane (TASK-047) -------------------------------------
    // r2_*: the lane-2 register, a demand ACT (r2_pre = 0) or PRE (r2_pre = 1).
    // Loaded at the same edge as the main output register, from the same
    // pre-pick registers, so the pre-pick advances past the command it took and
    // the classify guards below see it in flight exactly as they see the main
    // lane's. w2_*: the lane-2 pick this cycle (registers only).
    // The lane itself is mc_row_lane (memory-controllers MC-028): r2_* are
    // its register, read back; w2_* its pick and fire.
    logic                 w_dual;
    logic                 r2_valid, r2_pre;
    logic [BKW-1:0]       r2_bank;
    logic [ROW_WIDTH-1:0] r2_row;
    logic                 w2_load, w2_pre;
    logic [BKW-1:0]       w2_bank;
    logic [ROW_WIDTH-1:0] w2_row;
    logic                 w2_hold, w2_fire;
    logic [NUM_BANKS-1:0] w2_act_out, w2_pre_out, w2_act_pick, w2_pre_pick;
    assign w_dual = DUAL_ISSUE && dual_issue_en_i;

    // Pre-pick registers
    logic            rd_col_f, wr_col_f, rd_act_f, wr_act_f, rd_pre_f, wr_pre_f;
    logic [PTRW-1:0] rd_col_s, wr_col_s, rd_act_s, wr_act_s, rd_pre_s, wr_pre_s;
    logic            rd_col_ap, wr_col_ap;

    // Pre-MUXED pick operands
    logic [BKW-1:0]       rd_col_bank, wr_col_bank, rd_act_bank, wr_act_bank;
    logic [BKW-1:0]       rd_pre_bank, wr_pre_bank;
    logic [COL_WIDTH-1:0] rd_col_col,  wr_col_col;
    logic [ROW_WIDTH-1:0] rd_act_row,  wr_act_row;
    logic [ROW_WIDTH-1:0] rd_col_row,  wr_col_row;

    // arg_sel COMBINATIONAL result (STAGE 1b)
    logic            w_sel_rd_col_f, w_sel_wr_col_f, w_sel_rd_act_f;
    logic            w_sel_wr_act_f, w_sel_rd_pre_f, w_sel_wr_pre_f;
    logic [PTRW-1:0] w_sel_rd_col_s, w_sel_wr_col_s, w_sel_rd_act_s;
    logic [PTRW-1:0] w_sel_wr_act_s, w_sel_rd_pre_s, w_sel_wr_pre_s;

    // Output-stage accept
    logic w_out_ready, w_fire_out;

    // ---- FINAL-STAGE TIMING ENFORCEMENT -------------------------------------
    // Union of pumice BUG-021 hold, scoria BUG-001/BUG-002 re-checks, and
    // andesite L/S re-checks. Real timing is enforced HERE.
    //
    // The pick pipeline decides on a REGISTERED bank image (r_bank_act_ready),
    // so by the time a command reaches here the timers it was judged against are
    // four register stages old. Make this stage the authority instead: the op in
    // the output register is re-checked against the LIVE, unregistered bank
    // readiness, and may not fire until that says safe. Everything upstream is
    // advisory.
    //
    // A rejected pick is usually DROPPED, never held: dropping is lossless (every
    // CAM commit/issue is qualified by w_fire_out, so an unfired entry stays
    // schedulable and is simply re-picked), while holding freezes w_out_ready and
    // head-of-line blocks the whole pipeline behind one command -- measured as a
    // REGRESSION (close-page 30.77% -> 28.57%) when a stalled column occupied the
    // slot and blocked the ACT it was waiting for.
    //
    // The ONE exception is the rank-global ACT gate (w_out_hold below): while
    // tFAW/tRRD are shut no ACT can fire ANYWHERE, the wait is bounded by the
    // window itself, and dropping instead costs a full 3-4 cycle re-pick that
    // arrives at the same closing window again -- measured on pumice BUG-021 A/B
    // at board geometry (perf_paging_sweep static_close, ISSUE-002 floor =
    // 26.95%): 30.77% accepted calibration -> 21.12% at HEAD pre-fix -> 18.57%
    // with the gate DROPping -> 30.14% with the gate HOLDing, back at the
    // accepted calibration. scoria BUG-001 independently measured the same class
    // of failure: 3/3 seeds with bound history checker reporting "GLOBAL tRRD
    // violation -- ACT only 1 cyc after another ACT (need 2)".
    //
    // tFAW/tRRD are RANK-GLOBAL, so an ACT re-validates them HERE, at the fire,
    // not only at the STAGE-1b pre-pick two registers up (pumice BUG-021 / scoria
    // BUG-001: the pre-pick re-check let a second ACT fire one cycle after the
    // first while trrd_ok_i was already 0). The global_timers ok outputs are
    // strict flops of the counters, so this adds no comb loop.
    //
    // Refresh and init commands carry no bank and are never gated here.
    //
    // !w_zq_busy on every demand class: BUG-002. The tZQCS window is checked in
    // the pick cone, but the window counter loads on the ACCEPTED FIRE, so
    // during the ZQCS's own fire cycle w_zq_busy is still 0 and the cone picks
    // freely. That pick lands in the output register and fires one cycle later,
    // INSIDE the window -- and JESD79-3F 3.10 forbids every command while the
    // device calibrates. Rejecting here is the proven path; w_out_reject
    // returns the slot to the CAM, which is what the tFAW/tRRD terms rely on.
    logic [15:0] r_zqcs_cnt;
    logic        w_zq_busy;
    assign w_zq_busy = (r_zqcs_cnt != 16'd0);

    // L/S admission declarations (active when NUM_BG > 1)
    logic [BGW_EFF-1:0] w_pick_group, r_last_col_bg, r_last_act_bg;
    logic               w_tccd_ls_ok, w_trrd_ls_ok;

    // TASK-044: a column fires only onto the LIVE open row it was classified
    // for. The registered image the classify stage reads is two cycles
    // stale, and the speculative hit paths below classify against an ACT
    // that may still be rejected; this compare is what makes both safe.
    logic w_col_row_ok;
    assign w_col_row_ok = bank_row_active_i[RK0][r_bank]
                        && (bank_open_row_i[RK0][r_bank] == r_row);

    // ---- REF recovery (tRFC) -----------------------------------------------
    logic [15:0] r_rfc_cnt;
    logic        w_rfc_busy;
    assign w_rfc_busy = (r_rfc_cnt != 16'd0);
    // REF_EARLY: the ACT gates by stage -- classify, STAGE-1b, pick -- each
    // open once tRFC ends within the stages left to the fire (3 / 2 / 1);
    // the fire stage holds the ACT for what remains (w_act_hold). Off, all
    // three are w_rfc_busy.
    // The three thresholds are flops loaded from the counter's NEXT value
    // (handbook registered-status-outputs), cycle-exact to the compares on
    // r_rfc_cnt: a 16-bit magnitude compare at the head of the ACT gate sat
    // on the arbiter's worst path with REF_EARLY on (the gate -> the lane-2
    // pick -> the speculative-hit compare -> classify; OOC 2026-12-04, 18
    // levels, 0.16 ns against 1.3 registered). Off, they are unused.
    logic        r_rfc_gt1, r_rfc_gt2, r_rfc_gt3;
    logic        w_rfc_cls_blk, w_rfc_1b_blk, w_rfc_pick_blk;
    assign w_rfc_cls_blk  = k_ref_early ? r_rfc_gt3 : w_rfc_busy;
    assign w_rfc_1b_blk   = k_ref_early ? r_rfc_gt2 : w_rfc_busy;
    assign w_rfc_pick_blk = k_ref_early ? r_rfc_gt1 : w_rfc_busy;
    logic w_out_safe, w_out_reject, w_out_hold;
    always_comb begin
        w_out_safe = 1'b1;
        if      (r_do_act)            w_out_safe = !maint_busy_i
                                                  && bank_act_ready_i [RK0][r_bank]
                                                  && tfaw_ok_i[RK0] && trrd_ok_i[RK0]
                                                  && w_trrd_ls_ok
                                                  && !w_zq_busy
                                                  && !(k_ref_early && w_rfc_busy);
        else if (r_do_rd || r_do_wr)  w_out_safe = !maint_busy_i && bank_rdwr_ready_i[RK0][r_bank]
                                                  && w_col_row_ok
                                                  && w_tccd_ls_ok
                                                  && !w_zq_busy;
        else if (r_do_pre)            w_out_safe = !maint_busy_i && bank_pre_ready_i [RK0][r_bank]
                                                  && !w_zq_busy;
    end
    // CLOSE_ON_DRAIN: "this bank is auto-precharging" tracker. Set at an
    // AP column's fire (RDA/WRA), held until the bank-timer row image drops.
    // Consumed by (a) the early-ACT classify term in pool_act_m and (b) the
    // w_out_hold extension below -- declared ahead of both per the decl-order
    // lint. Guard-update and clear live with the other guard registers.
    logic [NUM_BANKS-1:0] r_ap_closing, w_ap_fire_bank;
    logic                 w_ap_sibling, w_ap_fire;
    assign w_ap_fire_bank = (w_fire_out && (r_do_rd || r_do_wr) && w_ap_fire)
                          ? (NUM_BANKS'(1) << r_bank) : '0;

    // HOLD an ACT whose only obstacle is the rank-global windows, or an ACT
    // whose bank is CLOSED on the live image but still inside tRP / tRC (the
    // early ACT behind a PRE, TASK-044), or whose bank is still draining an
    // auto-precharge (r_ap_closing: the row is open on the live image until
    // the device's internal close, which is bounded by tWR / tRTP + tRP).
    // Hold, don't drop: the wait is bounded by the timer, and dropping would
    // cost a 4-cycle pipeline refill that arrives at the same window
    // (measured: the AP -> ACT hop paid 8 instead of 6 without the AP term).
    // An ACT whose bank is OPEN on the live image for any other reason (its
    // speculative PRE was rejected, or the image was stale) is dropped.
    //
    // HOLD a column whose live row is open and matches but whose tRCD is
    // still counting (the speculative column behind its ACT): bounded by
    // tRCD, and bank_rdwr_ready_la_i confirms the wait is within the
    // lookahead depth -- a column that is not within reach (an AP pending on
    // the bank, say) is dropped.
    //
    // PRE_EARLY: HOLD a PRE whose bank is open on the live image and whose
    // tRAS / tRTP / tWR is still counting within the lookahead (the early PRE
    // behind its bank's last column): bounded by the timer, like the column
    // hold. A PRE whose bank is not open, or is auto-precharging (the
    // lookahead reads not-safe then), is dropped as before.
    logic w_act_hold, w_col_hold, w_pre_hold;
    assign w_pre_hold   = k_pre_early && r_do_pre
                          && bank_row_active_i[RK0][r_bank]
                          && !bank_pre_ready_i[RK0][r_bank]
                          && bank_pre_ready_la_i[RK0][r_bank];
    assign w_act_hold   = r_do_act
                          && ((bank_act_ready_i[RK0][r_bank]
                               && !(tfaw_ok_i[RK0] && trrd_ok_i[RK0]))
                              || (!bank_row_active_i[RK0][r_bank]
                                  && !bank_act_ready_i[RK0][r_bank])
                              || (k_close_on_drain && r_ap_closing[r_bank]
                                  && !bank_act_ready_i[RK0][r_bank])
                              || (k_ref_early && w_rfc_busy));
    assign w_col_hold   = (r_do_rd || r_do_wr) && w_col_row_ok
                          && !bank_rdwr_ready_i[RK0][r_bank]
                          && bank_rdwr_ready_la_i[RK0][r_bank];
    assign w_out_hold   = r_pick_valid && !maint_busy_i && !w_zq_busy
                          && (w_act_hold || w_col_hold || w_pre_hold);
    assign w_out_reject = r_pick_valid && !w_out_safe && !w_out_hold;
    assign w_out_ready  = !r_pick_valid || (cmd_ready_i && !w_out_hold) || w_out_reject;
    assign w_fire_out   = r_pick_valid && cmd_ready_i && w_out_safe;

    // Pre-pick forward-guard
    logic w_prepick_col, w_prepick_preact;
    assign w_prepick_col    = rd_col_f || wr_col_f;
    assign w_prepick_preact = rd_act_f || wr_act_f || rd_pre_f || wr_pre_f;

    // Forward-masks covering the extra output-register cycle
    logic w_inflight_col, w_inflight_preact;
    assign w_inflight_col    = r_pick_valid && (r_do_rd || r_do_wr);
    // the lane-2 register is a row command in flight too (DUAL_ISSUE)
    assign w_inflight_preact = (r_pick_valid && (r_do_act || r_do_pre)) || r2_valid;

    // =====================================================================
    // IN-FLIGHT SHADOW -- what has this arbiter already committed that the
    // bank timers have not been told about yet?
    // =====================================================================
    // Since MC-009 (2026-11-07) every shadow here is REGISTERED: the pre-pick
    // (_pre) and the output register (_out). The same-cycle STAGE-1b
    // selection is applied at STAGE-1b itself, never fed back into this
    // cycle's classify or pick (see the 1b exclusion block).
    logic [NUM_BANKS-1:0] w_if_preact_pre, w_if_preact_out;
    logic [NUM_BANKS-1:0] w_if_col_pre,    w_if_col_out;
    // ACT-only half of the pre-pick shadow, for the refresh/ZQ DRAIN-PRE
    // guard (w_guarded_drain below).
    logic [NUM_BANKS-1:0] w_if_act_pre;
    always_comb begin
        w_if_act_pre = '0;
        if (rd_act_f) w_if_act_pre |= (NUM_BANKS'(1) << rd_act_bank);
        if (wr_act_f) w_if_act_pre |= (NUM_BANKS'(1) << wr_act_bank);

        w_if_preact_pre = '0;
        if (rd_act_f) w_if_preact_pre |= (NUM_BANKS'(1) << rd_act_bank);
        if (wr_act_f) w_if_preact_pre |= (NUM_BANKS'(1) << wr_act_bank);
        if (rd_pre_f) w_if_preact_pre |= (NUM_BANKS'(1) << rd_pre_bank);
        if (wr_pre_f) w_if_preact_pre |= (NUM_BANKS'(1) << wr_pre_bank);

        w_if_preact_out = (r_pick_valid && (r_do_act || r_do_pre)) ? (NUM_BANKS'(1) << r_bank) : '0;
        if (r2_valid) w_if_preact_out |= (NUM_BANKS'(1) << r2_bank);

        w_if_col_pre = '0;
        if (rd_col_f) w_if_col_pre |= (NUM_BANKS'(1) << rd_col_bank);
        if (wr_col_f) w_if_col_pre |= (NUM_BANKS'(1) << wr_col_bank);

        w_if_col_out = w_inflight_col ? (NUM_BANKS'(1) << r_bank) : '0;
    end

    logic [NUM_BANKS-1:0] w_prepick_guard;
    assign w_prepick_guard = w_if_preact_pre;            // registered shadow only (MC-009)

    // ---- TASK-044 forward paths -------------------------------------------
    // r_actsh_*  : the ACT fired LAST cycle (bank one-hot + its row). The
    //              arbiter's registered image shows that row one cycle later,
    //              so one register bridges the gap; the cycle of the fire
    //              itself is covered by reading the output register (w_act_out).
    // r_pre_closing : a PRE fired on the bank and the registered image has not
    //              dropped yet (the demand-PRE twin of r_ap_closing).
    // r_actg0/1  : an ACT fired on the bank within two cycles (the ACT-only
    //              part of r_guard0/1, for ACT candidates).
    logic [NUM_BANKS-1:0] r_actsh_vld, r_pre_closing, r_actg0, r_actg1;
    logic [ROW_WIDTH-1:0] r_actsh_row [NUM_BANKS];
    // w_act_pick / w_pre_pick: the ACT / PRE the pick comb takes THIS cycle,
    // i.e. the command being loaded into the output register at this edge (it
    // fires next cycle at the earliest). Classifying the dependent hop against
    // it is what lands ACT -> column and PRE -> ACT exactly on tRCD / tRP: the
    // three pipeline registers between classify and fire equal the two-cycle
    // timer plus the fire cycle itself.
    //
    // RECONSTRUCTED FROM REGISTERS, not taken from the pick comb's outputs.
    // The first cut read w_do_act / w_bank / w_row, which chained STAGE-1b's
    // arg_sel, the pick mux and the fire-stage safe cone (through
    // w_rd_turn_live and w_out_ready) into the classify cone and back into
    // the STAGE-1a flops: 18 levels, 15.7 ns, -2.2 ns at 75 MHz on the board
    // (2026-10-23). The demand ACT / PRE branches of the pick comb are a pure
    // function of pre-pick registers, the class priority and single-bit live
    // gates once the higher branches (init, tZQCS, refresh, ZQ, maintenance)
    // are known not taken, so the same decision is rebuilt here from those
    // registers alone; the refresh-drain and timeout PREs are not predicted
    // (the ACT behind them classifies against the output register, one cycle
    // later). Exact for the demand branches: see the pick comb below.
    logic [NUM_BANKS-1:0] w_act_out, w_pre_out, w_act_pick, w_pre_pick, w_act_guard;
    logic [ROW_WIDTH-1:0] w_pick_row;
    // FAST_CLASSIFY: the two picks' ACT, as selects (driven with the picks
    // below): main lane taken / its read side; lane 2 taken an ACT / its
    // write side.
    logic                 w_fc_main_act, w_fc_main_rd, w_fc_lane_act, w_fc_lane_wr;
    assign w_act_out   = (r_pick_valid && r_do_act) ? (NUM_BANKS'(1) << r_bank) : '0;
    assign w_pre_out   = (r_pick_valid && r_do_pre) ? (NUM_BANKS'(1) << r_bank) : '0;
    // DUAL_ISSUE: the lane-2 ACT in its register (w2_act_out) or being loaded
    // (w2_act_pick) guards its bank the same way; r_actg0/1 take its fire.
    assign w2_act_out  = (r2_valid && !r2_pre) ? (NUM_BANKS'(1) << r2_bank) : '0;
    assign w2_pre_out  = (r2_valid &&  r2_pre) ? (NUM_BANKS'(1) << r2_bank) : '0;
    // MC-009 (2026-11-07): the same-cycle STAGE-1b term (w_if_act_sel) is no
    // longer in any classify guard. It is applied one cycle later, at
    // STAGE-1b itself, from the pre-pick register -- see the 1b exclusion
    // block below. Same for w_prepick_guard, w_col_inflight_guard, the
    // per-entry inflight masks and the forward tCCD flag.
    assign w_act_guard = w_if_act_pre | w_act_out | w_act_pick | r_actg0 | r_actg1
                       | w2_act_out | w2_act_pick;
    // ANRE_LANE: the same guard without the fired-ACT history
    logic [NUM_BANKS-1:0] w_act_guard_nf;
    assign w_act_guard_nf = w_if_act_pre | w_act_out | w_act_pick | w2_act_out | w2_act_pick;

    logic [NUM_BANKS-1:0] w_col_inflight_guard;
    assign w_col_inflight_guard = w_if_col_pre;          // registered shadow only (MC-009)

    // Per-entry double-issue mask
    logic [NUM_ENTRIES-1:0] w_rd_col_inflight_ent, w_wr_col_inflight_ent;
    always_comb begin
        w_rd_col_inflight_ent = '0;
        w_wr_col_inflight_ent = '0;
        if (rd_col_f)       w_rd_col_inflight_ent[rd_col_s]       = 1'b1;
        if (wr_col_f)       w_wr_col_inflight_ent[wr_col_s]       = 1'b1;
        if (r_pick_valid && r_do_rd) w_rd_col_inflight_ent[r_issue_slot]  = 1'b1;
        if (r_pick_valid && r_do_wr) w_wr_col_inflight_ent[r_commit_slot] = 1'b1;
    end

    // Classify-time ACT gate, retained ONLY under row_first (access_pref == 2).
    // See the ISSUE-002 rationale in the classify block below.
    logic w_act_classify_gate;
    assign w_act_classify_gate = (w_access_pref == 2'd2)
                               ? (tfaw_ok_i[RK0] && trrd_ok_i[RK0]) : 1'b1;

    logic [NUM_BANKS-1:0] w_col_inflight_bank;
    assign w_col_inflight_bank = w_col_inflight_guard
                               | (w_inflight_col ? (NUM_BANKS'(1) << r_bank) : '0);

    // ---- FORWARD tCCD (column spacing at classify time) --------------------
    // MC-009: driven from the pre-pick register (a column selected LAST
    // cycle), not from this cycle's 1b selection. The old form blocked the
    // classify in the selection cycle t and then for r_tccd_fwd > 1 from
    // t_ccd-1 at t+1, i.e. cycles t .. t+t_ccd-2, so the next column entered
    // the snapshot at t+t_ccd-1 and was selected at t+t_ccd. The same
    // spacing now: STAGE-1b refuses every column at t+1 (w_tccd_1b_block,
    // the pre-pick holds a column), the classify is blocked at t+1 by the
    // register when t_ccd > 2, and the counter loads t_ccd-2 at t+2 so
    // r_tccd_fwd > 1 holds for t+2 .. t+t_ccd-2 exactly as before. At
    // t_ccd = 2 (the board) nothing is blocked beyond the 1b cycle. The
    // fire stage (w_tccd_ls_ok, tccd_ok) remains the JEDEC authority.
    //
    // Two different questions, two different terms. "Is a column in the
    // pre-pick?" pairs with the SNAPSHOT: the pre-pick and the STAGE-1a
    // registers advance together, so while the pre-pick holds a column the
    // snapshot beside it is the one classified in that column's selection
    // cycle, which the old form left column-free; the 1b block mirrors that
    // and holds for as long as the pair holds (w_tccd_1b_block). "Was a
    // column selected LAST cycle?" is the edge the classify block and the
    // counter load key on (w_col_sel_last): the old w_col_sel_now fired once
    // per selection, and a pre-pick HELD under w_out_ready = 0 (an ACT
    // waiting for tRP at the fire stage, every access in static_close) is
    // not a new selection. Keying them on the held flag re-blocked the
    // classify and reloaded the counter on the release cycle, one lost
    // column per hold, and static_close's unbroken W run fell 128 -> 112
    // of 768 beats in the paging sweep (bisected 2026-11-07).
    // The three t_ccd_i terms are decoded once into flops: the CSR is
    // host-written and static during traffic, and the live compare sat on
    // the sys75 worst-path list (field_storage[tCCD] -> wr_col_ap_reg).
    logic [7:0] r_tccd_fwd, r_tccd_ld;
    logic       r_tccd_gt1, r_tccd_gt2;
    logic       r_pp_adv;                 // the pre-pick register advanced at the last edge
    logic       w_col_in_prepick, w_col_sel_last, w_tccd_fwd_ok, w_tccd_1b_block;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_pp_adv <= 1'b0; r_tccd_gt1 <= 1'b0; r_tccd_gt2 <= 1'b0; r_tccd_ld <= '0;
        end else begin
            r_pp_adv   <= w_out_ready;
            r_tccd_gt1 <= (t_ccd_i > 8'd1);
            r_tccd_gt2 <= (t_ccd_i > 8'd2);
            r_tccd_ld  <= (t_ccd_i > 8'd2) ? (t_ccd_i - 8'd2) : 8'd0;
        end
    )
    assign w_col_in_prepick = rd_col_f || wr_col_f;
    assign w_col_sel_last   = r_pp_adv && w_col_in_prepick;
    assign w_tccd_1b_block  = w_col_in_prepick && r_tccd_gt1;
    assign w_tccd_fwd_ok    = (r_tccd_fwd <= 8'd1) && !(w_col_sel_last && r_tccd_gt2);
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn))      r_tccd_fwd <= '0;
        else if (w_col_sel_last)         r_tccd_fwd <= r_tccd_ld;
        else if (r_tccd_fwd != 8'd0)     r_tccd_fwd <= r_tccd_fwd - 8'd1;
    )
    logic [NUM_BANKS-1:0] w_guarded;
    assign w_guarded = r_guard0 | r_guard1 | w_prepick_guard | w_col_inflight_guard
                     | w_if_preact_out | w_if_col_out;
    // TASK-045 timing: the idle-timeout close branch of the pick comb reads a
    // guard built from REGISTERED shadows only (pre-pick and output register,
    // not the STAGE-1b selection of this cycle). With the 1b terms, the
    // arbiter's r_rd_pop -> arg_sel -> shadow -> guard -> r_bank path was the
    // board's critical path (-0.200 ns at 75 MHz, deterministic across two
    // builds, 80 percent route). Dropping them is safe for this branch: an
    // ACT can be selected at 1b for an OPEN bank only while that bank is
    // closing (pclosing), which a timeout close of the same bank cannot be;
    // a column or demand PRE selected at 1b for the bank the timer names
    // would, at worst, meet a closed row at its fire stage and be rejected
    // there (w_col_row_ok / pre_ready) -- a lost slot, not a hazard, and the
    // page policy's open-row-demand veto already refuses such a bank a cycle
    // earlier. (Historical: until MC-009, 2026-11-07, w_guarded and the
    // drain guard still carried the same-cycle 1b terms and this was the one
    // guard without them; since MC-009 every guard in the arbiter is built
    // from registered shadows and the 1b selection is applied at 1b itself,
    // so w_guarded_to and w_guarded now differ only by the pre-pick's demand
    // PRE shadow, which w_guarded keeps.)
    logic [NUM_BANKS-1:0] w_guarded_to;
    assign w_guarded_to = r_guard0 | r_guard1 | w_if_preact_pre | w_if_col_pre
                        | w_if_preact_out | w_if_col_out;

    // DRAIN-PRE guard (refresh / ZQ all-banks-idle drains). Same as w_guarded
    // MINUS the pre-pick/Stage-1b shadow of a DEMAND PRE to the same bank.
    //
    // pumice BUG-028 (2026-10-21, col_major at board timings, CLOSE_ON_DRAIN=0):
    // a row-miss entry behind an open row keeps a demand-PRE candidate for
    // that bank in the pre-pick register every cycle. When a refresh is then
    // requested, the refresh branch (higher in the priority chain) wants a
    // drain PRE on that bank but w_guarded carries the demand-PRE shadow, so
    // w_rfsh_pre_found stays 0; the refresh branch shadows every demand class,
    // so the demand PRE never fires either. Nothing is ever picked: writer
    // deadlock with the CAM full (snapshot: refresh_req=drain=1,
    // row_active=0x1, pre_ready=0x1, w_guarded=0x1, r_guard0/1=0,
    // w_inflight_preact=0, r_pick_valid=0). CLOSE_ON_DRAIN=1 hid it because the
    // last column was an AP and no demand PRE existed.
    //
    // A drain PRE and a pending demand PRE for the same bank are the same
    // command, not a hazard: once the drain PRE fires, r_guard0 masks the bank
    // and the row image drops, so the demand-PRE candidate dies in the mask
    // before the refresh branch ever lets a demand class through. The ACT
    // shadows and every fired/in-flight guard are kept.
    logic [NUM_BANKS-1:0] w_guarded_drain;
    // Registered shadows only (MC-009 step a, second cut, 2026-11-07). The
    // first cut left the same-cycle 1b terms (w_if_act_sel, w_if_col_sel)
    // here because this guard sits in the pick comb, not the classify cone;
    // with the classify cone fixed, r_rd_pop -> arg_sel -> this guard ->
    // w_rfsh_pre_found -> r_bank became the worst path of the sys75 FPGA-SKU
    // build (+0.010 ns). Dropping them is safe for the same reason it was
    // for w_guarded_to: a drain PRE picked beside a same-bank ACT or column
    // selected this cycle leaves that candidate in the pre-pick behind a
    // refresh request that shadows every demand class; by the time demand
    // resumes the ACT holds for tRP / tRFC at the fire stage, and a column
    // to the closed row has re-classified (the row image drops within three
    // cycles of the PRE fire, tRFC is far longer) or is rejected by
    // w_col_row_ok. The formal double-issue family and the refresh model
    // are the gate.
    assign w_guarded_drain = r_guard0 | r_guard1 | w_if_act_pre | w_if_col_pre
                           | w_if_preact_out | w_if_col_out;

    // in-flight ACT/PRE bank guard for the COLUMN masks
    logic [NUM_BANKS-1:0] w_preact_bank_guard;
    assign w_preact_bank_guard = w_prepick_guard | w_if_preact_out;

    // ---- direction-turnaround guard ----------------------------------------
    logic r_wrfire0, r_wrfire1, r_rdfire0, r_rdfire1;
    logic w_rd_turn_block, w_wr_turn_block;
    assign w_rd_turn_block = r_wrfire0 || r_wrfire1;
    assign w_wr_turn_block = r_rdfire0 || r_rdfire1;

    // ---- auto-precharge column guard ---------------------------------------
    // AUTO-PRECHARGE same-bank serialization (CLOSE/AP): each RDA/WRA closes its
    // bank, so a same-bank column may not issue until the close lands and the row
    // is re-ACTed. Two spans, column masks ONLY, gated by w_ap_bank[b]:
    //   * w_col_inflight_bank: a column to b anywhere in the pick pipeline --
    //     reuses w_col_inflight_guard (selection + pre-pick; reads the REGISTERED
    //     STAGE-1a snapshot for the selection term, so NO comb loop) plus the
    //     output stage. Covers RDA1's ~3 pipeline cycles.
    //   * r_ap_closing[b]: set on an AP-column fire, HELD until
    //     r_bank_row_active[b] drops (measured 6 cyc RDA-fire->drop, > the
    //     pipeline depth) -- bridges the stale-row window the pipeline span alone
    //     cannot. Together: continuous coverage selection..close, so no same-bank
    //     AP read hits the closed row.
    logic [NUM_BANKS-1:0] r_apguard0, r_apguard1;
    logic [NUM_BANKS-1:0] w_ap_col_guard;
    assign w_ap_col_guard = r_apguard0 | r_apguard1;

    // PRE-only column guard
    // THREE stages: the registered bank image is up to 3 cycles stale end-to-end
    // (bank_timer update + its output register + the arbiter's input register) —
    // a 2-deep guard left a 1-cycle hole that still wedged the parked-victim
    // pattern intermittently.
    //
    // !w_pre_col_guard: a PRE fired on this bank within the last 3 cycles — the
    // registered row image is STALE and a column picked against it lands on the
    // just-closed row (the RD issues, its data never returns, and the AR-order
    // drain wedges behind it forever). PRE-only on purpose: the general w_guarded
    // also covers RD/WR fires and would throttle back-to-back same-bank columns.
    // Found by the parked-victim pattern in test_pumice_core_sched_order; latent
    // since the bank-parallel refactor.
    logic [NUM_BANKS-1:0] r_preguard0, r_preguard1, r_preguard2;
    logic [NUM_BANKS-1:0] w_pre_col_guard;
    assign w_pre_col_guard = r_preguard0 | r_preguard1 | r_preguard2;

    // REF_EARLY: the refresh drain PRE's guard without the column terms (the
    // fired-column r_guard0/1, a column in the pre-pick or the output
    // register). The refresh branch outranks every demand column in the pick,
    // so a column in the pre-pick cannot fire ahead of the drain anyway (and
    // meets a closed row at the fire stage if it comes later); a column in
    // the output register leaves before the PRE can enter it; the fire stage
    // holds the PRE for tWR / tRTP (w_pre_hold). What stays: a row command
    // to the bank in flight or fired within the image lag, and a bank
    // closing on its own (auto-precharge).
    logic [NUM_BANKS-1:0] w_guarded_drain_rf;
    assign w_guarded_drain_rf = r_actg0 | r_actg1 | w_pre_col_guard | r_pre_closing
                              | r_ap_closing | w_ap_col_guard
                              | w_if_act_pre | w_if_preact_out;

    // A granted REF / REFpb sitting in the output register (pumice BUG-033,
    // 2026-11-07). It fires this cycle at the earliest and r_rfc_cnt loads the
    // cycle AFTER the fire, so w_rfc_busy is still 0 in the fire cycle. The
    // pick chain shielded that cycle only through refresh_req_i: the refresh
    // branch picks nothing while r_grant is set. A pull-in request is a
    // function of idle (mc_xddr2_refresh_ctrl w_req), so it drops the cycle
    // demand returns -- exactly when an ACT becomes pickable -- and the ACT
    // picked in the REF's fire cycle left one cycle behind it. Board ILA
    // (Nexys A7, 50 MHz, fast release on): REF, then ACT bank7 two DFI cycles
    // later, tRFC 7; the DRAM dropped the ACT and the bank's reads returned an
    // undriven bus. The in-flight grant gates the ACT the way the loaded
    // counter will from the next cycle on; the same hole for a ZQCS is
    // closed in the pick chain's tZQCS branch.
    logic        w_ref_inflight;
    assign w_ref_inflight = r_pick_valid && r_grant;

    // ---- pipeline: register the bank-timer fan-in at the arbiter input ------
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                r_bank_act_ready, r_bank_rdwr_ready;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                r_bank_pre_ready,  r_bank_row_active;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0][ROW_WIDTH-1:0] r_bank_open_row;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_bank_act_ready <= '0; r_bank_rdwr_ready <= '0;
            r_bank_pre_ready <= '0; r_bank_row_active <= '0; r_bank_open_row <= '0;
        end else begin
            r_bank_act_ready  <= bank_act_ready_la_i;
            r_bank_rdwr_ready <= bank_rdwr_ready_la_i;
            r_bank_pre_ready  <= bank_pre_ready_la_i;
            r_bank_row_active <= bank_row_active_i;
            r_bank_open_row   <= bank_open_row_i;
        end
    )

    // ---- per-entry field extractors --------------------------------------
    function automatic logic [BKW-1:0]       f_bank(input logic [NUM_ENTRIES*BKW-1:0] v, input logic [PTRW-1:0] e);
        return v[e*BKW +: BKW];
    endfunction
    function automatic logic [ROW_WIDTH-1:0] f_row (input logic [NUM_ENTRIES*ROW_WIDTH-1:0] v, input logic [PTRW-1:0] e);
        return v[e*ROW_WIDTH +: ROW_WIDTH];
    endfunction
    function automatic logic [COL_WIDTH-1:0] f_col (input logic [NUM_ENTRIES*COL_WIDTH-1:0] v, input logic [PTRW-1:0] e);
        return v[e*COL_WIDTH +: COL_WIDTH];
    endfunction
    // One-hot (AND-OR) forms of the extractors, for the STAGE-1b -> pre-pick
    // hop (memory-controllers MC-031): the winner's fields straight off the
    // argmax's one-hot vector instead of encode-to-slot then an N:1 mux by
    // slot. `oh` is the lowest set bit of the argmax vector (f_lowbit), which
    // is exactly the entry the slot encode names, so the values are identical.
    function automatic logic [BKW-1:0]       f_bank_oh(input logic [NUM_ENTRIES*BKW-1:0] v, input logic [NUM_ENTRIES-1:0] oh);
        logic [BKW-1:0] r; r = '0;
        for (int i = 0; i < NUM_ENTRIES; i++) r |= v[i*BKW +: BKW] & {BKW{oh[i]}};
        return r;
    endfunction
    function automatic logic [ROW_WIDTH-1:0] f_row_oh (input logic [NUM_ENTRIES*ROW_WIDTH-1:0] v, input logic [NUM_ENTRIES-1:0] oh);
        logic [ROW_WIDTH-1:0] r; r = '0;
        for (int i = 0; i < NUM_ENTRIES; i++) r |= v[i*ROW_WIDTH +: ROW_WIDTH] & {ROW_WIDTH{oh[i]}};
        return r;
    endfunction
    function automatic logic [COL_WIDTH-1:0] f_col_oh (input logic [NUM_ENTRIES*COL_WIDTH-1:0] v, input logic [NUM_ENTRIES-1:0] oh);
        logic [COL_WIDTH-1:0] r; r = '0;
        for (int i = 0; i < NUM_ENTRIES; i++) r |= v[i*COL_WIDTH +: COL_WIDTH] & {COL_WIDTH{oh[i]}};
        return r;
    endfunction
    function automatic logic [NUM_ENTRIES-1:0] f_lowbit(input logic [NUM_ENTRIES-1:0] x);
        return x & (~x + NUM_ENTRIES'(1));
    endfunction
    function automatic logic [PTRW-1:0] f_enc(input logic [NUM_ENTRIES-1:0] oh);
        logic [PTRW-1:0] r; r = '0;
        for (int i = 0; i < NUM_ENTRIES; i++) if (oh[i]) r |= PTRW'(i);
        return r;
    endfunction

    // ---- CLOSE_ON_DRAIN fire-stage qualifier --------------------------------
    // The pre-pick age-youngest term is only a CANDIDATE auto-precharge. A
    // same-row sibling can still be ahead out of age order (transient mask:
    // tCCD forward gate, sink-FIFO gate, double-issue guard) -- closing the
    // row behind the younger of the pair would force the older sibling
    // through a re-activate and drain it AFTER the younger, swapping write
    // data on the DFI (granite gate-8-12, 2026-10-14). So at the FIRE stage
    // the close is re-qualified against the LIVE pool: any same-(bank,row)
    // entry in either direction -- except the slot firing right now (its
    // sch_valid has not dropped yet) -- downgrades RDA/WRA to a plain RD/WR
    // (row stays open, the sibling issues in order). The firing slot's own
    // row rides r_row, so columns must carry their row into the output
    // register (w_row in the pick comb below).
    //
    // TASK-045: the close is also PROMOTED here. The pre-pick's candidate is
    // the age-YOUNGEST same-row column, which is the last one only while the
    // column pick runs strictly oldest-first. Once a row command can take the
    // output slot between two columns (bank preparation), the column that was
    // in the pre-pick drops back to classify for a two-cycle round trip and
    // re-issues behind its younger sibling -- so the candidate fires with a
    // sibling still in the window (demoted, correctly) and the true last
    // column arrives with no candidate flag. Measured on the bank-interleaved
    // bench: 61 of 128 read rows left open, closed later by a demand PRE at
    // +2 slots each. The fire stage knows the live answer: a column with no
    // same-(bank,row) entry anywhere in the window -- valid or pending, either
    // direction -- is the row's last visible demand, and when the page
    // policy has armed the bank (drain_close_ok_i) it closes on it. Same
    // predicate as the candidate (CLOSE_ON_DRAIN, the arming), evaluated once
    // on the live pool instead of on an age-order proxy.
    // AP_ON_CONFLICT: the same scan's other half -- a live entry on the
    // column's bank and a DIFFERENT row (w_ap_conflict). From the live pool
    // against the column's own row, so it is exact the cycle a row opens
    // (a registered bank image would miss the first column after an ACT).
    logic w_ap_conflict;
    always_comb begin
        w_ap_sibling  = 1'b0;
        w_ap_conflict = 1'b0;
        if (r_pick_valid && (r_do_rd || r_do_wr)) begin
            for (int j = 0; j < NUM_ENTRIES; j++) begin
                if ((rd_sch_valid_i[j] || rd_sch_pend_i[j])
                    && !(r_do_rd && (j == int'(r_issue_slot)))
                    && (f_bank(rd_sch_bank_i, PTRW'(j)) == r_bank)) begin
                    if (f_row(rd_sch_row_i, PTRW'(j)) == r_row) w_ap_sibling  = 1'b1;
                    else                                        w_ap_conflict = 1'b1;
                end
                if ((wr_sch_valid_i[j] || wr_sch_pend_i[j])
                    && !(r_do_wr && (j == int'(r_commit_slot)))
                    && (f_bank(wr_sch_bank_i, PTRW'(j)) == r_bank)) begin
                    if (f_row(wr_sch_row_i, PTRW'(j)) == r_row) w_ap_sibling  = 1'b1;
                    else                                        w_ap_conflict = 1'b1;
                end
            end
        end
    end
    logic w_ap_last;
    assign w_ap_last = (k_close_on_drain && drain_close_ok_i[r_bank])
                     || (k_ap_on_conflict && w_ap_conflict)
                     || (k_ap_drain_open && !ap_mode_en_i && (page_policy_i == PAGE_POLICY_OPEN));
    assign w_ap_fire = r_pick_valid && (r_do_rd || r_do_wr)
                     && (r_ap_out || w_ap_last) && !w_ap_sibling;

    // ---- unified rd/wr prospect pool (2N entries) ----------------------------
    localparam int POOL = 2*NUM_ENTRIES;
    localparam int PTXW = PTRW + 1;
    logic [POOL-1:0]           pool_valid;
    logic [POOL*BKW-1:0]       pool_bank;
    logic [POOL*ROW_WIDTH-1:0] pool_row;
    logic [POOL*COL_WIDTH-1:0] pool_col;
    assign pool_valid = {wr_sch_valid_i, rd_sch_valid_i};
    // valid OR pending: the close-on-drain populations below count an
    // allocated-not-landed write as demand for its row (TASK-044)
    logic [POOL-1:0]           pool_live;
    assign pool_live  = {wr_sch_valid_i | wr_sch_pend_i, rd_sch_valid_i | rd_sch_pend_i};
    assign pool_bank  = {wr_sch_bank_i,  rd_sch_bank_i};
    assign pool_row   = {wr_sch_row_i,   rd_sch_row_i};
    assign pool_col   = {wr_sch_col_i,   rd_sch_col_i};
    logic [POOL-1:0]           pool_hit;
    assign pool_hit   = {wr_sch_hit_i,   rd_sch_hit_i};
    function automatic logic [BKW-1:0]       f_pool_bank(input logic [PTXW-1:0] e);
        return pool_bank[e*BKW +: BKW];
    endfunction
    function automatic logic [ROW_WIDTH-1:0] f_pool_row (input logic [PTXW-1:0] e);
        return pool_row[e*ROW_WIDTH +: ROW_WIDTH];
    endfunction
    function automatic logic [COL_WIDTH-1:0] f_pool_col (input logic [PTXW-1:0] e);
        return pool_col[e*COL_WIDTH +: COL_WIDTH];
    endfunction

    // ---- classify each pool entry into column / activate / precharge --------
    // ISSUE-002: tFAW/tRRD gate the FIRE, not the classify. Both are rank-global
    // (not per-bank), so gating the MASK zeroed every ACT candidate the moment
    // tRRD closed; the 3-stage pick pipeline then drained completely and cost 3
    // more cycles to refill once it reopened. Under CLOSE page that is an ACT per
    // access, so the stream ran 6 commands then stalled 5 cycles -- 30.77%
    // against a 49% command-bus ceiling. Letting candidates flow costs nothing:
    // the classes are separate pipeline registers picked by priority at the
    // output, so an ACT waiting on tRRD does not block a column, and
    // w_act_gate_live re-checks both at the STAGE-1b pre-pick.
    //
    // tFAW/tRRD are deliberately NOT gated here: both are rank-global, and
    // zeroing the mask on a closed window drains the whole 3-stage pick pipeline
    // at a 3-cycle refill cost. They are re-checked live at STAGE-1b
    // (w_act_gate_live) and again at the fire stage (w_out_safe, pumice BUG-021
    // / scoria BUG-001).
    //
    // The classify-time ACT gate (w_act_classify_gate) is retained ONLY under
    // row_first. Under COLUMN_FIRST it is free -- columns still win the class,
    // they just no longer get 3 slots by default purely because no ACT could be
    // in flight. Under ROW_FIRST it is NOT free: ACT beats COL by definition, so
    // candidates arriving earlier take column slots that the drained pipeline
    // used to leave to them, and pref_row_first drops from ~80% to 72.45% under
    // the close-biased paging modes. That mode's arbitration is a characterized
    // result (TASK-002), so it keeps the old gate and the old numbers.
    logic [POOL-1:0]        pool_col_m, pool_act_m, pool_pre_m;
    logic [NUM_ENTRIES-1:0] rd_col_m, rd_act_m, rd_pre_m;
    logic [NUM_ENTRIES-1:0] wr_col_m, wr_act_m, wr_pre_m;
    assign rd_col_m = pool_col_m[NUM_ENTRIES-1:0];
    assign rd_act_m = pool_act_m[NUM_ENTRIES-1:0];
    assign rd_pre_m = pool_pre_m[NUM_ENTRIES-1:0];
    assign wr_col_m = pool_col_m[POOL-1:NUM_ENTRIES];
    assign wr_act_m = pool_act_m[POOL-1:NUM_ENTRIES];
    assign wr_pre_m = pool_pre_m[POOL-1:NUM_ENTRIES];
    logic [NUM_BANKS-1:0] w_ref_col_block;

    // Per-bank classify terms, combined ONCE per bank. Every x[pbank] read
    // inside the pool loop below is its own NUM_BANKS:1 mux per entry, so
    // folding a bank's predicates here first leaves one lookup per entry per
    // mask instead of one per term (about -900 LUT at the pumice board
    // config, 16-entry pool, and a shorter classify cone). Logic unchanged.
    logic                 w_col_pend;    // a column in the STAGE-1a snapshot
    logic [NUM_BANKS-1:0] w_bk_hit_ok;   // a row hit may classify as a column
    logic [NUM_BANKS-1:0] w_bk_col_com;  // column terms common to hit and spec
    logic [NUM_BANKS-1:0] w_bk_col_hitx; // AP_GUARD_SAME_ROW: the in-flight guard's other terms
    logic [NUM_BANKS-1:0] w_bk_act_ok;   // a miss may classify as an ACT
    logic [NUM_BANKS-1:0] w_bk_pre_ok;   // a conflict may classify as a PRE
    logic [NUM_BANKS-1:0] w_bk_pre_early; // PRE_EARLY: ... with its last column still in the pipe

    // Per-entry row hit against the registered bank image (the held bit, or
    // the compare), shared by the classify and the per-bank demand scans.
    logic [POOL-1:0] w_pool_phit;
    always_comb begin
        for (int e = 0; e < POOL; e++) begin
            automatic logic [BKW-1:0]       hbank = f_pool_bank(PTXW'(e));
            automatic logic [ROW_WIDTH-1:0] hrow  = f_pool_row(PTXW'(e));
            w_pool_phit[e] = ROW_HIT_HELD ? pool_hit[e]
                                          : (r_bank_row_active[RK0][hbank]
                                             && (hrow == r_bank_open_row[RK0][hbank]));
        end
    end

    // Per-bank demand on the open row (PRE_EARLY), over the live pool (valid
    // or pending, either direction), leaving out the columns already in the
    // pick pipeline (pre-pick, output register): those leave before the PRE
    // can.
    // RD_PRIO: under the direction register only the OWNER's open-row demand
    // holds the early PRE back -- the other direction's columns cannot fire.
    // r_bk_rd_dmd / r_bk_wr_dmd: a live entry of that direction on the bank
    // (registered), for the non-owner row-command exclusion at STAGE-1b.
    logic                 r_dir_w;   // RD_PRIO: 1 = the writes own the column bus
    logic [NUM_BANKS-1:0] w_bk_open_dmd, w_bk_open_own;
    logic [NUM_BANKS-1:0] w_bk_open_rd, w_bk_open_wr, w_bk_rd_dmd, w_bk_wr_dmd;
    logic [NUM_BANKS-1:0] r_bk_rd_dmd, r_bk_wr_dmd;
    always_comb begin
        w_bk_open_rd = '0; w_bk_open_wr = '0;
        w_bk_rd_dmd  = '0; w_bk_wr_dmd  = '0;
        for (int e = 0; e < POOL; e++) begin
            automatic logic           mdir  = (e >= NUM_ENTRIES);
            automatic logic [PTRW-1:0] mslot = PTRW'(mdir ? (e - NUM_ENTRIES) : e);
            automatic logic [BKW-1:0] mbank = f_pool_bank(PTXW'(e));
            automatic logic           minfl = mdir ? w_wr_col_inflight_ent[mslot]
                                                   : w_rd_col_inflight_ent[mslot];
            if (pool_live[e] && w_pool_phit[e] && !minfl) begin
                if (mdir) w_bk_open_wr[mbank] = 1'b1;
                else      w_bk_open_rd[mbank] = 1'b1;
            end
            if (pool_live[e]) begin
                if (mdir) w_bk_wr_dmd[mbank] = 1'b1;
                else      w_bk_rd_dmd[mbank] = 1'b1;
            end
        end
        w_bk_open_own = !k_rd_prio ? (w_bk_open_rd | w_bk_open_wr)
                      : r_dir_w  ? w_bk_open_wr : w_bk_open_rd;
        w_bk_open_dmd = !k_pre_early ? '0 : w_bk_open_own;
    end
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_bk_rd_dmd <= '0; r_bk_wr_dmd <= '0;
        end else begin
            r_bk_rd_dmd   <= k_rd_prio ? w_bk_rd_dmd : '0;
            r_bk_wr_dmd   <= k_rd_prio ? w_bk_wr_dmd : '0;
        end
    )

    always_comb begin
        for (int b = 0; b < NUM_BANKS; b++) begin
            // TASK-044 early ACT: the bank is closing (AP drain, demand PRE
            // fired and not yet in the image, or the PRE is being picked /
            // in the output register). The fire stage holds the ACT until the
            // live bank is closed AND tRP / tRC are met. MC-032: with
            // AP_NEXT_ROW_EARLY a read AP column firing this cycle already
            // counts as closing, a cycle ahead of r_ap_closing -- but only
            // while no column is waiting in the snapshot (w_col_pend). That
            // ACT reaches the fire stage before tRP is met and holds there;
            // with other banks' columns ready, the hold costs them more than
            // the cycle it saves (bank_interleave col_major BL16 read 571 ->
            // 544 on the proxy, 574 -> 542 on the board, ungated).
            // ANRE_LANE: with the row lane running, the read AP's next-row ACT
            // classifies in the RDA's fire cycle even with other banks'
            // columns pending -- it rides lane 2 beside them and holds there,
            // not in the main lane -- and the fired-ACT guard (r_actg0/1, the
            // stale image after the ACT that opened the closing row) is
            // waived for it: the bank is closing, so a new ACT is the next
            // row's, held at the fire stage for tRTP + tRP_AP and tRC.
            automatic logic bap_now = k_ap_next_row_early && k_close_on_drain
                                    && w_ap_fire_bank[b] && r_do_rd
                                    && (!w_col_pend || (k_anre_lane && w_dual));
            automatic logic bclosing = (k_close_on_drain && r_ap_closing[b])
                                     || bap_now
                                     || r_pre_closing[b] || w_pre_out[b]
                                     || w_pre_pick[b]
                                     || w2_pre_out[b] || w2_pre_pick[b];
            w_bk_hit_ok[b]  = r_bank_rdwr_ready[RK0][b] && !r_ap_closing[b]
                            && !w_pre_col_guard[b] && !w_preact_bank_guard[b]
                            && !w_ap_col_guard[b];
            w_bk_col_com[b] = !(w_ap_bank[b] && w_col_inflight_bank[b])
                            && !w_ref_col_block[b];
            w_bk_col_hitx[b] = k_ap_guard_same_row && !w_ref_col_block[b];
            // CLOSE_ON_DRAIN early-ACT: when this bank is closing via an
            // auto-precharge (r_ap_closing holds from the AP column's fire
            // until the row image drops), a pending next-row entry may
            // classify as ACT immediately and pipeline through the pick
            // stages DURING the AP drain, instead of waiting for the row
            // image to drop and then walking the pipe. The fire stage is
            // the JEDEC authority: bank_act_ready_i (live) still requires
            // tRP/tRC, so an early ACT holds (w_out_hold) until truly safe.
            // Guarded against ACTs only (w_act_guard): the column or PRE
            // fire this ACT depends on must not block it (TASK-044). The
            // lookahead readiness is waived while the bank is closing;
            // the fire stage holds for tRP / tRC.
            w_bk_act_ok[b]  = ((!r_bank_row_active[RK0][b] && r_bank_act_ready[RK0][b])
                               || bclosing)
                            && !((k_anre_lane && bap_now) ? w_act_guard_nf[b] : w_act_guard[b]);
            // PRE_HOLD_HIT: not while the open row still has live demand
            // outside the pipe (ISSUE-012; PRE_EARLY's path already has it)
            w_bk_pre_ok[b]  = r_bank_row_active[RK0][b] && !w_guarded[b]
                            && r_bank_pre_ready[RK0][b]
                            && !(k_pre_hold_hit && w_bk_open_own[b]);
            // PRE_EARLY: the column guards (fired-column r_guard0/1, a
            // column in the pre-pick or the output register) are waived;
            // what stays is every row-command guard -- an ACT or PRE to the
            // bank in flight, being picked, or fired within the image lag
            // (w_act_guard, r_pre_closing, r_preguard*) -- the auto-precharge
            // terms (static AP: the column in flight closes the row; a
            // closing bank), and the open row's demand outside the pipe.
            w_bk_pre_early[b] = k_pre_early && r_bank_row_active[RK0][b]
                              && r_bank_pre_ready[RK0][b]
                              && !w_bk_open_dmd[b]
                              && !w_ap_bank[b] && !r_ap_closing[b] && !w_ap_col_guard[b]
                              && !w_act_guard[b]
                              && !w_if_preact_pre[b] && !w_if_preact_out[b]
                              && !w_pre_pick[b] && !w2_pre_pick[b]
                              && !r_pre_closing[b] && !w_pre_col_guard[b];
        end
    end

    // FAST_CLASSIFY: each entry against the pre-pick's ACT candidates, from
    // registers only (the CAM fields and rd_act_* / wr_act_*). The ACT being
    // picked this cycle is one of the two; the pick selects the result.
    logic [POOL-1:0] w_fc_eq_rd_act, w_fc_eq_wr_act, w_fc_spec_pick;
    always_comb begin
        for (int e = 0; e < POOL; e++) begin
            automatic logic [BKW-1:0]       qbank = f_pool_bank(PTXW'(e));
            automatic logic [ROW_WIDTH-1:0] qrow  = f_pool_row(PTXW'(e));
            w_fc_eq_rd_act[e] = (rd_act_bank == qbank) && (rd_act_row == qrow);
            w_fc_eq_wr_act[e] = (wr_act_bank == qbank) && (wr_act_row == qrow);
            // = (w_act_pick[qbank] && w_pick_row == qrow)
            //   || (w2_act_pick[qbank] && w2_row == qrow)   (see FAST_CLASSIFY)
            w_fc_spec_pick[e] = (w_fc_main_act && (w_fc_main_rd ? w_fc_eq_rd_act[e]
                                                                : w_fc_eq_wr_act[e]))
                              || (w_fc_lane_act && (w_fc_lane_wr ? w_fc_eq_wr_act[e]
                                                                 : w_fc_eq_rd_act[e]));
        end
    end

    always_comb begin
        pool_col_m = '0; pool_act_m = '0; pool_pre_m = '0;
        for (int e = 0; e < POOL; e++) begin
            automatic logic           pdir = (e >= NUM_ENTRIES);
            automatic int             pslot = pdir ? (e - NUM_ENTRIES) : e;
            automatic logic [BKW-1:0] pbank = f_pool_bank(PTXW'(e));
            automatic logic [ROW_WIDTH-1:0] prow = f_pool_row(PTXW'(e));
            automatic logic           phit = w_pool_phit[e];
            // TASK-044 speculative hit: the ACT for this row is being picked
            // this cycle, is in the output register, or fired last cycle. The
            // fire stage re-reads the live row (w_col_row_ok) and holds for
            // tRCD, so the image-staleness guards below do not apply to this
            // path; a speculation whose ACT never fired is dropped there.
            automatic logic           phit_pick = FAST_CLASSIFY
                                                ? w_fc_spec_pick[e]
                                                : ((w_act_pick[pbank] && (w_pick_row == prow))
                                                   || (w2_act_pick[pbank] && (w2_row == prow)));
            automatic logic           phit_spec = phit_pick
                                                || (w_act_out[pbank] && (r_row == prow))
                                                || (w2_act_out[pbank] && (r2_row == prow))
                                                || (r_actsh_vld[pbank] && (r_actsh_row[pbank] == prow));
            // AP_GUARD_SAME_ROW: every column in flight on this entry's bank
            // (pre-pick either direction, output register) is to this
            // entry's row, so none of them can auto-precharge (the entry is
            // their live sibling) and the AP in-flight guard does not apply.
            automatic logic           psame = !(rd_col_f && (rd_col_bank == pbank) && (rd_col_row != prow))
                                           && !(wr_col_f && (wr_col_bank == pbank) && (wr_col_row != prow))
                                           && !(w_inflight_col && (r_bank == pbank) && (r_row != prow));
            if (pool_valid[e]) begin
                // COLUMN. The sink-FIFO gate is direction-specific and
                // correctness-critical: an RD may only fire when the rd CAM's
                // issue-order FIFO has room (rd_issue_ready_i), a WR only when
                // the wr CAM's drain FIFO has room (wr_commit_ready_i) --
                // otherwise the column issues to DRAM but its CAM drops it
                // (double-issue + misrouted return for RD, stale-DRAM write for
                // WR). ACT/PRE touch no CAM and stay free, so the arbiter keeps
                // working while a sink is full. The pdir-conditioned turnaround
                // terms are the tWTR (RD-after-WR) / tRTW (WR-after-RD)
                // direction-crossing masks; the per-entry inflight term stops a
                // slot queued anywhere in the pick pipeline being re-selected;
                // !w_pre_col_guard covers a PRE fired on this bank within the
                // last 3 cycles (the registered row image is stale -- a column
                // picked against it lands on the just-closed row and the
                // AR-order drain wedges behind it forever: parked-victim pattern
                // in test_pumice_core_sched_order). MC-032: a speculative hit
                // on a NEW row (phit_spec && !phit) skips the AP column guard
                // under AP_NEXT_ROW_EARLY -- that guard protects the closing
                // row, and the fire stage re-checks the live row anyway.
                pool_col_m[e] = ((phit && w_bk_hit_ok[pbank])
                                 || (phit_spec && (!w_ap_col_guard[pbank]
                                                   || (k_ap_next_row_early && !phit))))
                              && w_tccd_fwd_ok
                              && (pdir ? trtw_ok_i : twtr_ok_i)
                              && (pdir ? wr_commit_ready_i : rd_issue_ready_i)
                              && (w_bk_col_com[pbank] || (psame && w_bk_col_hitx[pbank]))
                              && !(pdir ? w_wr_col_inflight_ent[pslot] : w_rd_col_inflight_ent[pslot])
                              && (pdir ? !w_wr_turn_block : !w_rd_turn_block)
                              && w_tccd_ls_ok;
                pool_act_m[e] = w_bk_act_ok[pbank]
                              && w_act_classify_gate
                              && !w_rfc_cls_blk;
                pool_pre_m[e] = (w_bk_pre_ok[pbank] || w_bk_pre_early[pbank]) && !phit;
            end
        end
    end

    // ---- refresh-pending column block ------------------------------------
    always_comb begin
        for (int b = 0; b < NUM_BANKS; b++)
            w_ref_col_block[b] = (refresh_req_i || refresh_drain_i)
                               && (!refresh_kind_i || (BKW'(b) == refresh_bank_i));
    end

    // ---- oldest-in-mask via the age-order matrix ---------------------------
    // Returns the winner ONE-HOT (the lowest set bit of is_old -- the entry the
    // slot encode used to name); found = |oh, slot = f_enc(oh) (MC-031).
    function automatic logic [NUM_ENTRIES-1:0] oh_oldest(
        input logic [NUM_ENTRIES-1:0]              mask,
        input logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  older
    );
        logic [NUM_ENTRIES-1:0] is_old;
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            automatic logic [NUM_ENTRIES-1:0] orow = older[i*NUM_ENTRIES +: NUM_ENTRIES];
            automatic logic ge_all = 1'b1;
            for (int j = 0; j < NUM_ENTRIES; j++)
                if ((j != i) && mask[j] && !orow[j]) ge_all = 1'b0;
            is_old[i] = mask[i] && ge_all;
        end
        return f_lowbit(is_old);
    endfunction

    // ---- ORDER_MODE overlay -----------------------------------------------
    // in_order and age_threshold are BASE-build modes (2026-09-09): in_order
    // masks each CAM down to its oldest entry (two levels off the older matrix
    // FR-FCFS already reads) and lets the arbiter's normal read/write preference
    // (drain watermarks, round robin, age-boost tiebreak) choose the side -- each
    // channel is strictly FIFO, which is what the mode is for as a test baseline;
    // AXI orders nothing between AR and AW, and the read-after-write hazard is
    // the CAM snarf's. age_threshold ANDs the CAMs' registered age flags into the
    // masks.
    //
    // What stays ENHANCED (+define+PUMICE_ENHANCED) is GLOBAL age order in
    // in_order: read-head vs write-head decided by comparing the two CAMs' oldest
    // relative ages (w_rd_head_wins). That compare -- CAM older matrix -> oldest
    // select -> 16-bit rel-age mux -> export -> compare -> mask -> pick -- is the
    // cone that missed 75 MHz by 21 ps (pumice ISSUE-007 (was PUMICE-024));
    // without the define the sch_head_rel export constant-propagates away. On a
    // base bitstream in_order therefore orders WITHIN each channel and may issue
    // a read behind a younger write (or vice versa) at the arbiter's preference.
    localparam logic [1:0] ORDER_IN_ORDER = 2'd1;
    localparam logic [1:0] ORDER_AGE_THR  = 2'd3;

`ifdef PUMICE_ENHANCED
    localparam bit SUPPORT_GLOBAL_ORDER = 1'b1;
`else
    localparam bit SUPPORT_GLOBAL_ORDER = 1'b0;
`endif

    logic [NUM_ENTRIES-1:0] w_rd_head, w_wr_head;
    always_comb begin
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            automatic logic older_rd = 1'b0;
            automatic logic older_wr = 1'b0;
            for (int j = 0; j < NUM_ENTRIES; j++) begin
                if ((j != i) && rd_sch_valid_i[j]
                    && rd_sch_older_i[j*NUM_ENTRIES + i]) older_rd = 1'b1;
                if ((j != i) && wr_sch_valid_i[j]
                    && wr_sch_older_i[j*NUM_ENTRIES + i]) older_wr = 1'b1;
            end
            w_rd_head[i] = rd_sch_valid_i[i] && !older_rd;
            w_wr_head[i] = wr_sch_valid_i[i] && !older_wr;
        end
    end

    logic w_rd_head_wins;
    assign w_rd_head_wins = !(|wr_sch_valid_i)
                          || ((|rd_sch_valid_i)
                              && (rd_sch_head_rel_i >= wr_sch_head_rel_i));

    logic w_boost_any;
    assign w_boost_any = (|rd_sch_age_exceed_i) || (|wr_sch_age_exceed_i);

    logic [NUM_ENTRIES-1:0] rd_col_me, rd_act_me, rd_pre_me;
    logic [NUM_ENTRIES-1:0] wr_col_me, wr_act_me, wr_pre_me;
    always_comb begin
        rd_col_me = rd_col_m; rd_act_me = rd_act_m; rd_pre_me = rd_pre_m;
        wr_col_me = wr_col_m; wr_act_me = wr_act_m; wr_pre_me = wr_pre_m;
        if (w_order_mode == ORDER_IN_ORDER) begin
            rd_col_me &= w_rd_head; rd_act_me &= w_rd_head; rd_pre_me &= w_rd_head;
            wr_col_me &= w_wr_head; wr_act_me &= w_wr_head; wr_pre_me &= w_wr_head;
            if (SUPPORT_GLOBAL_ORDER) begin
                if (w_rd_head_wins) begin
                    wr_col_me = '0; wr_act_me = '0; wr_pre_me = '0;
                end else begin
                    rd_col_me = '0; rd_act_me = '0; rd_pre_me = '0;
                end
            end
        end else if (w_order_mode == ORDER_AGE_THR && w_boost_any) begin
            rd_col_me &= rd_sch_age_exceed_i; rd_act_me &= rd_sch_age_exceed_i;
            rd_pre_me &= rd_sch_age_exceed_i;
            wr_col_me &= wr_sch_age_exceed_i; wr_act_me &= wr_sch_age_exceed_i;
            wr_pre_me &= wr_sch_age_exceed_i;
        end
    end

    // ---- per-entry pending population --------------------------------------
    localparam int POPW = $clog2(NUM_ENTRIES + 1);
    logic [POPW-1:0] rd_pop [NUM_ENTRIES];
    logic [POPW-1:0] wr_pop [NUM_ENTRIES];
    // CLOSE_ON_DRAIN cross-direction population: for rd entry i, rd_xpop[i] =
    // number of WR-pool entries on the SAME bank+row -- and symmetrically
    // wr_xpop[i] over the RD pool. A column op is the LAST demand for its row
    // iff its own-direction population is exactly 1 (itself) and its cross
    // population is 0. This is what lets the pre-pick arm an auto-precharge
    // (RDA/WRA) on the final same-row column: the precise, pool-aware version
    // of close-on-drain (LiteDRAM closes its per-bank machine the same way).
    // Same-direction only counts same-direction by construction ((j>=N)==pdir),
    // so the cross term needs the complementary comparison. The cross term
    // counts PENDING entries too (pool_live): a write burst allocated on the
    // row but still landing its data is demand the close must wait for.
    logic [POPW-1:0] rd_xpop [NUM_ENTRIES];
    logic [POPW-1:0] wr_xpop [NUM_ENTRIES];
    always_comb begin
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            rd_pop[i] = '0;
            wr_pop[i] = '0;
            rd_xpop[i] = '0;
            wr_xpop[i] = '0;
        end
        for (int e = 0; e < POOL; e++) begin
            automatic logic           pdir = (e >= NUM_ENTRIES);
            automatic int             pslot = pdir ? (e - NUM_ENTRIES) : e;
            automatic logic [BKW-1:0] ppbk = f_pool_bank(PTXW'(e));
            automatic logic [ROW_WIDTH-1:0] pprw = f_pool_row(PTXW'(e));
            for (int j = 0; j < POOL; j++) begin
                if (pool_valid[j] && ((j >= NUM_ENTRIES) == pdir)
                    && (f_pool_bank(PTXW'(j)) == ppbk)
                    && (f_pool_row (PTXW'(j)) == pprw)) begin
                    if (pdir) wr_pop[pslot] = wr_pop[pslot] + POPW'(1);
                    else      rd_pop[pslot] = rd_pop[pslot] + POPW'(1);
                end
                // cross-direction: same bank+row, opposite direction (valid or pending)
                if (pool_live[j] && ((j >= NUM_ENTRIES) != pdir)
                    && (f_pool_bank(PTXW'(j)) == ppbk)
                    && (f_pool_row (PTXW'(j)) == pprw)) begin
                    if (pdir) wr_xpop[pslot] = wr_xpop[pslot] + POPW'(1);
                    else      rd_xpop[pslot] = rd_xpop[pslot] + POPW'(1);
                end
            end
        end
    end

    // ---- oldest-with-population-policy pick --------------------------------
    function automatic logic [NUM_ENTRIES-1:0] oh_sel(
        input logic [1:0]                          sel,
        input logic [NUM_ENTRIES-1:0]              mask,
        input logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  older,
        input logic [POPW-1:0]                     pops [NUM_ENTRIES]
    );
        logic [NUM_ENTRIES-1:0] is_best;
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            automatic logic [NUM_ENTRIES-1:0] orow = older[i*NUM_ENTRIES +: NUM_ENTRIES];
            automatic logic best = 1'b1;
            for (int j = 0; j < NUM_ENTRIES; j++) begin
                if ((j != i) && mask[j]) begin
                    automatic logic j_pop_wins =
                        (sel == 2'd1) ? (pops[j] > pops[i]) :
                        (sel == 2'd2) ? (pops[j] < pops[i]) : 1'b0;
                    automatic logic pop_tie =
                        (sel == 2'd0) || (pops[j] == pops[i]);
                    if (j_pop_wins || (pop_tie && !orow[j])) best = 1'b0;
                end
            end
            is_best[i] = mask[i] && best;
        end
        return f_lowbit(is_best);
    endfunction

    // ---- ACCESS_PREF / QoS -------------------------------------------------
    typedef enum logic [1:0] {CL_NONE, CL_COL, CL_ACT, CL_PRE} pick_class_e;

    // The highest AxQOS among the masked entries, then every masked entry at
    // that level. The maximum is a balanced pairwise tree (clog2(NUM_ENTRIES)
    // compare-select levels). It was a serial `if (q > best) best = q` walk,
    // one compare-select per entry -- 16 in series at NUM_ENTRIES = 16, at the
    // END of the classify -> STAGE-1a cone, so it was most of the arbiter's
    // critical path whether or not QoS was enabled (w_qos_en is runtime):
    // ASAP7 2.15 of 3.27 ns, and the last ~15 LUT levels of the 27-level
    // Vivado path that missed 50 MHz (pumice ISSUE-027). Masked-out entries
    // enter the tree as 0, which is what the walk's initial best did.
    localparam int QL = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1;
    function automatic logic [NUM_ENTRIES-1:0] qos_top(
        input logic [NUM_ENTRIES-1:0]     mask,
        input logic [NUM_ENTRIES*4-1:0]   qosv
    );
        logic [3:0] v [NUM_ENTRIES];
        logic [NUM_ENTRIES-1:0] out;
        for (int i = 0; i < NUM_ENTRIES; i++)
            v[i] = mask[i] ? qosv[i*4 +: 4] : 4'd0;
        for (int l = 0; l < QL; l++)
            for (int i = 0; i < NUM_ENTRIES; i += (2 << l))
                if (i + (1 << l) < NUM_ENTRIES)
                    if (v[i + (1 << l)] > v[i]) v[i] = v[i + (1 << l)];
        for (int i = 0; i < NUM_ENTRIES; i++)
            out[i] = mask[i] && (qosv[i*4 +: 4] == v[0]);
        return out;
    endfunction

    // FAST_CLASSIFY: the same filter as "no masked entry has a higher QoS".
    // An entry in the mask is at the maximum iff no other masked entry is
    // above it (the max over the mask is at least its own level; masked-out
    // entries entered the tree as 0, which no level is below). qgt[i][j] =
    // entry j's QoS is above entry i's, from the CAM registers alone, so the
    // late mask meets one AND-OR per entry instead of the compare tree.
    logic [NUM_ENTRIES-1:0] w_rd_qgt [NUM_ENTRIES];
    logic [NUM_ENTRIES-1:0] w_wr_qgt [NUM_ENTRIES];
    always_comb begin
        for (int i = 0; i < NUM_ENTRIES; i++)
            for (int j = 0; j < NUM_ENTRIES; j++) begin
                w_rd_qgt[i][j] = rd_sch_qos_i[j*4 +: 4] > rd_sch_qos_i[i*4 +: 4];
                w_wr_qgt[i][j] = wr_sch_qos_i[j*4 +: 4] > wr_sch_qos_i[i*4 +: 4];
            end
    end
    function automatic logic [NUM_ENTRIES-1:0] qos_top_gt(
        input logic [NUM_ENTRIES-1:0] mask,
        input logic [NUM_ENTRIES-1:0] qgt [NUM_ENTRIES]
    );
        logic [NUM_ENTRIES-1:0] out;
        for (int i = 0; i < NUM_ENTRIES; i++)
            out[i] = mask[i] && !(|(mask & qgt[i]));
        return out;
    endfunction

    logic [NUM_ENTRIES-1:0] rd_col_q, rd_act_q, rd_pre_q;
    logic [NUM_ENTRIES-1:0] wr_col_q, wr_act_q, wr_pre_q;
    always_comb begin
        if (FAST_CLASSIFY) begin
            rd_col_q = w_qos_en ? qos_top_gt(rd_col_me, w_rd_qgt) : rd_col_me;
            rd_act_q = w_qos_en ? qos_top_gt(rd_act_me, w_rd_qgt) : rd_act_me;
            rd_pre_q = w_qos_en ? qos_top_gt(rd_pre_me, w_rd_qgt) : rd_pre_me;
            wr_col_q = w_qos_en ? qos_top_gt(wr_col_me, w_wr_qgt) : wr_col_me;
            wr_act_q = w_qos_en ? qos_top_gt(wr_act_me, w_wr_qgt) : wr_act_me;
            wr_pre_q = w_qos_en ? qos_top_gt(wr_pre_me, w_wr_qgt) : wr_pre_me;
        end else begin
            rd_col_q = w_qos_en ? qos_top(rd_col_me, rd_sch_qos_i) : rd_col_me;
            rd_act_q = w_qos_en ? qos_top(rd_act_me, rd_sch_qos_i) : rd_act_me;
            rd_pre_q = w_qos_en ? qos_top(rd_pre_me, rd_sch_qos_i) : rd_pre_me;
            wr_col_q = w_qos_en ? qos_top(wr_col_me, wr_sch_qos_i) : wr_col_me;
            wr_act_q = w_qos_en ? qos_top(wr_act_me, wr_sch_qos_i) : wr_act_me;
            wr_pre_q = w_qos_en ? qos_top(wr_pre_me, wr_sch_qos_i) : wr_pre_me;
        end
    end

    // ---- STAGE 1a ----------------------------------------------------------
    logic [NUM_ENTRIES-1:0]             r_rd_col_q, r_rd_act_q, r_rd_pre_q;
    logic [NUM_ENTRIES-1:0]             r_wr_col_q, r_wr_act_q, r_wr_pre_q;
    logic [NUM_ENTRIES*NUM_ENTRIES-1:0] r_rd_older, r_wr_older;
    logic [POPW-1:0]                    r_rd_pop [NUM_ENTRIES];
    logic [POPW-1:0]                    r_wr_pop [NUM_ENTRIES];
    logic [POPW-1:0]                    r_rd_xpop [NUM_ENTRIES];
    logic [POPW-1:0]                    r_wr_xpop [NUM_ENTRIES];
    logic [1:0]                         r_col_sel, r_row_sel;
    logic [NUM_BANKS-1:0]               r_ap_snap;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_rd_col_q <= '0; r_rd_act_q <= '0; r_rd_pre_q <= '0;
            r_wr_col_q <= '0; r_wr_act_q <= '0; r_wr_pre_q <= '0;
            r_rd_older <= '0; r_wr_older <= '0;
            r_col_sel  <= '0; r_row_sel  <= '0;
            r_ap_snap  <= '0;
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                r_rd_pop[i] <= '0; r_wr_pop[i] <= '0;
            end
        end else if (w_out_ready) begin
            r_rd_col_q <= rd_col_q; r_rd_act_q <= rd_act_q; r_rd_pre_q <= rd_pre_q;
            r_wr_col_q <= wr_col_q; r_wr_act_q <= wr_act_q; r_wr_pre_q <= wr_pre_q;
            r_rd_older <= rd_sch_older_i; r_wr_older <= wr_sch_older_i;
            r_col_sel  <= w_col_sel; r_row_sel <= w_row_sel;
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                r_rd_pop[i]  <= rd_pop[i];  r_wr_pop[i]  <= wr_pop[i];
                r_rd_xpop[i] <= rd_xpop[i]; r_wr_xpop[i] <= wr_xpop[i];
            end
            r_ap_snap  <= w_ap_bank;
        end
    )
    assign w_col_pend = (|r_rd_col_q) || (|r_wr_col_q);

    // ---- STAGE 1b ----------------------------------------------------------
    // Per-class selection (the deep argmax, now on registers). arg_sel/
    // arg_oldest run on the STAGE-1a snapshot, so the argmax cone is a clean
    // register-to-register hop. The result (w_sel_*) feeds the registered
    // pre-pick flop, so the pick is now CAM-match+mask -> FLOP(1a) -> arg_sel
    // -> FLOP(pre-pick). See pumice ISSUE-005 (was PUMICE-017)/018.
    //
    // DOUBLE-ISSUE RE-VALIDATION (critical). The snapshot mask is 1 cycle stale,
    // so a slot committed/issued in the gap -- its CAM sch_valid dropped -- must
    // not be re-picked and issued twice. INTERSECT each registered candidate mask
    // with the LIVE per-CAM schedulable signal (rd/wr_sch_valid_i, which the CAM
    // drops the cycle a slot is committed) before the argmax: a slot that left
    // the schedulable set is excluded, and an empty intersected mask yields
    // found=0 (a bubble, always safe). This is the SECOND line of defense; the
    // forward guards stop the same-slot re-pick during the cycles before
    // sch_valid has had time to drop.
    //
    // LIVE ACT-GATE RE-VALIDATION (critical, PUMICE-018). sch_valid alone is NOT
    // enough for ACTIVATE: the snapshot also freezes the rank-global ACT gates
    // (tRFC recovery w_rfc_busy, tFAW, tRRD), and those are NOT covered by the
    // per-bank re-issue guards. If a REF fires in the snapshot gap, w_rfc_busy
    // rises the NEXT cycle -- but the snapshot captured its ACT candidates with
    // w_rfc_busy=0, so a stale ACT would issue inside tRFC. Re-apply these LIVE,
    // single-bit rank gates to the ACT picks here (cheap: no deep match, and
    // they cannot form a loop -- they depend on a counter/inputs, not on the
    // guards they would feed). Squashing the class is safe; the ACT re-arms once
    // the timer clears.
    //
    // LIVE TURNAROUND RE-VALIDATION (TASK-007 board, 2026-09-17). Exactly the
    // same class of bug as the ACT gate above, fixed the same way. The column
    // MASKS apply trtw_ok_i/twtr_ok_i and the fire-history guards at CLASSIFY
    // time, ~3 pick-pipeline cycles before the command actually issues. A WRITE
    // selected while no read had recently fired therefore issues INTO a read
    // burst that began in the meantime. Board ILA, batching on: @2025 RD b0
    // @2026 RD b0 @2027 RD b0 @2028 WR b2 @2029 RD b0 -- a RD->WR turnaround of
    // ONE cycle where tRTW is 20, four times in one 4096-sample capture. The DFI
    // command path used to absorb this with a pacer of its own; that pacer is
    // gone -- all JEDEC timing belongs to the scheduler -- so the gate has to
    // hold HERE, in the cycle the command actually leaves.
    //
    // ONE-CYCLE BLIND SPOT (board round 2). The turnaround guards above are not
    // sufficient on their own: r_rdfire0 loads from `w_fire_out && r_do_rd`,
    // i.e. the cycle AFTER a read leaves the output register, while this pick is
    // evaluated the cycle BEFORE its own command leaves. So a WRITE picked in the
    // very cycle a READ fires out sees r_rdfire0 still 0 and issues one cycle
    // behind it -- exactly the surviving `RD@2027 -> WR@2028 gap=1`. Adding the
    // in-flight fire term (`!(w_fire_out && r_do_wr)`) closes the seam between
    // "firing now" and "fired, recorded". w_fire_out is r_pick_valid &&
    // cmd_ready_i -- registers and an input, never the combinational pick, so
    // this cannot form a loop.
    logic w_act_gate_live, w_act_gate_1b;
    assign w_act_gate_live = !w_rfc_pick_blk && !w_ref_inflight
                           && tfaw_ok_i[RK0] && trrd_ok_i[RK0] && w_trrd_ls_ok;
    // REF_EARLY: STAGE-1b lets an ACT through one cycle further from the end of tRFC
    assign w_act_gate_1b   = !w_rfc_1b_blk && !w_ref_inflight
                           && tfaw_ok_i[RK0] && trrd_ok_i[RK0] && w_trrd_ls_ok;

    logic w_rd_turn_live, w_wr_turn_live;
    assign w_rd_turn_live = twtr_ok_i && !w_rd_turn_block
                         && !(w_fire_out && r_do_wr);
    assign w_wr_turn_live = trtw_ok_i && !w_wr_turn_block
                         && !(w_fire_out && r_do_rd);
    // STAGE-1b EXCLUSION FROM THE PRE-PICK REGISTER (memory-controllers
    // MC-009, ISSUE-001 row 14, 2026-11-07). Until today the classify
    // guards carried this cycle's 1b selection (w_if_*_sel, the w_sel_*
    // entries, w_col_sel_now): the arg_sel cone fed straight back into the
    // masks the STAGE-1a flops capture, and r_rd_pop -> arg_sel -> shadow ->
    // classify -> r_wr_col_q was the worst path of every pumice build since
    // 10-27 (~20 LUT levels; -5.0 ns at 75 MHz on 2026-11-07). The classify
    // now sees only registered shadows (pre-pick, output register, fired
    // history), so the snapshot taken at t may still hold what 1b selected
    // at t; the pre-pick register holds exactly that selection at t+1, and
    // the exclusions below remove it from the t+1 candidate masks instead,
    // term for term:
    //   * the selected column ENTRY (the per-entry double-issue mask);
    //   * ACT candidates in a bank whose ACT is in the pre-pick (w_act_guard's
    //     w_if_act_sel);
    //   * PRE candidates in a bank with an ACT, PRE or column in the
    //     pre-pick (w_guarded's w_if_preact_sel | w_if_col_sel);
    //   * column candidates in a bank with an ACT or PRE in the pre-pick
    //     (w_preact_bank_guard's w_if_preact_sel), or with a column in the
    //     pre-pick when the bank is in auto-precharge (w_col_inflight_bank's
    //     w_if_col_sel under w_ap_bank, read from the same r_ap_snap);
    //   * every column while a column sits in the pre-pick and t_ccd > 1
    //     (the forward tCCD block, see w_tccd_1b_block).
    // The classify at t had already excluded sel(t-1) through the registered
    // shadows, so the two cycles tile with no gap and no double count; the
    // formal arbiter proof (tRRD / tFAW / tRFC / double issue) is the gate.
    // The compares are per entry against the pre-pick's bank registers --
    // NUM_ENTRIES x BKW bits, one level -- on the 1b -> pre-pick hop, which
    // had slack.
    logic [NUM_ENTRIES-1:0] w_rd_x_act, w_rd_x_pre, w_rd_x_col;
    logic [NUM_ENTRIES-1:0] w_wr_x_act, w_wr_x_pre, w_wr_x_col;
    always_comb begin
        for (int j = 0; j < NUM_ENTRIES; j++) begin
            automatic logic [BKW-1:0] rb = f_bank(rd_sch_bank_i, PTRW'(j));
            automatic logic [BKW-1:0] wb = f_bank(wr_sch_bank_i, PTRW'(j));
            // an ACT / PRE / column to this entry's bank sits in the pre-pick
            automatic logic rd_act_b = (rd_act_f && (rb == rd_act_bank)) || (wr_act_f && (rb == wr_act_bank));
            automatic logic rd_pre_b = (rd_pre_f && (rb == rd_pre_bank)) || (wr_pre_f && (rb == wr_pre_bank));
            automatic logic rd_col_b = (rd_col_f && (rb == rd_col_bank)) || (wr_col_f && (rb == wr_col_bank));
            automatic logic wr_act_b = (rd_act_f && (wb == rd_act_bank)) || (wr_act_f && (wb == wr_act_bank));
            automatic logic wr_pre_b = (rd_pre_f && (wb == rd_pre_bank)) || (wr_pre_f && (wb == wr_pre_bank));
            automatic logic wr_col_b = (rd_col_f && (wb == rd_col_bank)) || (wr_col_f && (wb == wr_col_bank));
            // AP_GUARD_SAME_ROW: the AP exclusion only for a pre-pick column
            // to a DIFFERENT row; a same-row one keeps its AP off (sibling)
            automatic logic [ROW_WIDTH-1:0] rr = f_row(rd_sch_row_i, PTRW'(j));
            automatic logic [ROW_WIDTH-1:0] wr = f_row(wr_sch_row_i, PTRW'(j));
            automatic logic rd_col_bx = (rd_col_f && (rb == rd_col_bank) && !(k_ap_guard_same_row && (rr == rd_col_row)))
                                     || (wr_col_f && (rb == wr_col_bank) && !(k_ap_guard_same_row && (rr == wr_col_row)));
            automatic logic wr_col_bx = (rd_col_f && (wb == rd_col_bank) && !(k_ap_guard_same_row && (wr == rd_col_row)))
                                     || (wr_col_f && (wb == wr_col_bank) && !(k_ap_guard_same_row && (wr == wr_col_row)));
            // RD_PRIO: the non-owner's columns never enter the pre-pick, and
            // its row commands only on a bank the owner has no live entry on
            automatic logic rd_xdir_row = k_rd_prio && r_dir_w  && r_bk_wr_dmd[rb];
            automatic logic wr_xdir_row = k_rd_prio && !r_dir_w && r_bk_rd_dmd[wb];
            w_rd_x_act[j] = rd_act_b || rd_xdir_row;
            w_wr_x_act[j] = wr_act_b || wr_xdir_row;
            w_rd_x_pre[j] = rd_act_b || rd_pre_b || rd_col_b || rd_xdir_row;
            w_wr_x_pre[j] = wr_act_b || wr_pre_b || wr_col_b || wr_xdir_row;
            w_rd_x_col[j] = rd_act_b || rd_pre_b || (rd_col_bx && r_ap_snap[rb]) || w_tccd_1b_block
                          || (rd_col_f && (rd_col_s == PTRW'(j))) || (k_rd_prio && r_dir_w);
            w_wr_x_col[j] = wr_act_b || wr_pre_b || (wr_col_bx && r_ap_snap[wb]) || w_tccd_1b_block
                          || (wr_col_f && (wr_col_s == PTRW'(j))) || (k_rd_prio && !r_dir_w);
        end
    end

    // The STAGE-1b winners, one-hot (MC-031): the pre-pick takes the winner's
    // bank / row / col by AND-OR off these, and the slot by encode.
    logic [NUM_ENTRIES-1:0] w_oh_rd_col, w_oh_wr_col, w_oh_rd_act, w_oh_wr_act, w_oh_rd_pre, w_oh_wr_pre;
    always_comb begin
        w_oh_rd_col = oh_sel(r_col_sel, r_rd_col_q & rd_sch_valid_i & ~w_rd_x_col, r_rd_older, r_rd_pop);
        w_oh_wr_col = oh_sel(r_col_sel, r_wr_col_q & wr_sch_valid_i & ~w_wr_x_col, r_wr_older, r_wr_pop);
        w_oh_rd_act = oh_sel(r_row_sel, r_rd_act_q & rd_sch_valid_i & ~w_rd_x_act, r_rd_older, r_rd_pop);
        w_oh_wr_act = oh_sel(r_row_sel, r_wr_act_q & wr_sch_valid_i & ~w_wr_x_act, r_wr_older, r_wr_pop);
        w_oh_rd_pre = oh_oldest(r_rd_pre_q & rd_sch_valid_i & ~w_rd_x_pre, r_rd_older);
        w_oh_wr_pre = oh_oldest(r_wr_pre_q & wr_sch_valid_i & ~w_wr_x_pre, r_wr_older);
        w_sel_rd_col_f = |w_oh_rd_col; w_sel_rd_col_s = f_enc(w_oh_rd_col);
        w_sel_wr_col_f = |w_oh_wr_col; w_sel_wr_col_s = f_enc(w_oh_wr_col);
        w_sel_rd_act_f = |w_oh_rd_act; w_sel_rd_act_s = f_enc(w_oh_rd_act);
        w_sel_wr_act_f = |w_oh_wr_act; w_sel_wr_act_s = f_enc(w_oh_wr_act);
        w_sel_rd_pre_f = |w_oh_rd_pre; w_sel_rd_pre_s = f_enc(w_oh_rd_pre);
        w_sel_wr_pre_f = |w_oh_wr_pre; w_sel_wr_pre_s = f_enc(w_oh_wr_pre);
        if (!w_act_gate_1b) begin
            w_sel_rd_act_f = 1'b0;
            w_sel_wr_act_f = 1'b0;
        end
    end

    // CLOSE_ON_DRAIN last-column detect, evaluated on the STAGE-1b selection
    // being captured THIS cycle (w_sel_*, not the pre-pick register -- using
    // rd_col_s here would evaluate the PREVIOUS selection, an off-by-one that
    // misfires whenever the group has >1 member). The selected column is the
    // LAST same-row demand in the window: no younger same-row entry behind it
    // in its own direction -- schedulable OR pending (allocated, data not yet
    // landed) -- and no same-row entry at all in the other direction. Age
    // uses the STAGE-1a matrix snapshot; same-row membership uses the live
    // CAM fields (fixed at insert). Pending entries are the TASK-044 fix for
    // BUG-027: the write CAM allocates a burst's entries at AW and fills them
    // beat by beat, so "youngest SCHEDULABLE" was true of every streaming
    // write that happened to be the last one landed, and the row closed under
    // the burst behind it every NUM_ENTRIES columns. This is the predicate
    // mc_bank_head_records gives the per-bank core (behind_same_row).
    // The col_sel==0 gate keeps this on the default age-ordered column pick:
    // under a population-weighted col_sel a younger sibling can be picked
    // first, and closing on the age-youngest would truncate the row.
    // drain_close_ok_i: even the exact predicate cannot see a burst whose
    // AW has not arrived, so a just-in-time stream still lost a row per
    // burst; the page policy's predictor arms the close per bank only when
    // the bank's closes are being followed by different rows (TASK-044).
    logic w_rd_ylast, w_wr_ylast;
    always_comb begin
        w_rd_ylast = k_close_on_drain && (r_col_sel == 2'd0)
                   && drain_close_ok_i[f_bank(rd_sch_bank_i, w_sel_rd_col_s)]
                   && (r_rd_xpop[w_sel_rd_col_s] == POPW'(0));
        for (int j = 0; j < NUM_ENTRIES; j++) begin
            if ((rd_sch_valid_i[j] || rd_sch_pend_i[j]) && (j != int'(w_sel_rd_col_s))
                && (f_bank(rd_sch_bank_i, PTRW'(j)) == f_bank(rd_sch_bank_i, w_sel_rd_col_s))
                && (f_row (rd_sch_row_i,  PTRW'(j)) == f_row (rd_sch_row_i,  w_sel_rd_col_s))
                && !r_rd_older[j*NUM_ENTRIES + int'(w_sel_rd_col_s)])
                w_rd_ylast = 1'b0;
        end
    end
    always_comb begin
        w_wr_ylast = k_close_on_drain && (r_col_sel == 2'd0)
                   && drain_close_ok_i[f_bank(wr_sch_bank_i, w_sel_wr_col_s)]
                   && (r_wr_xpop[w_sel_wr_col_s] == POPW'(0));
        for (int j = 0; j < NUM_ENTRIES; j++) begin
            if ((wr_sch_valid_i[j] || wr_sch_pend_i[j]) && (j != int'(w_sel_wr_col_s))
                && (f_bank(wr_sch_bank_i, PTRW'(j)) == f_bank(wr_sch_bank_i, w_sel_wr_col_s))
                && (f_row (wr_sch_row_i,  PTRW'(j)) == f_row (wr_sch_row_i,  w_sel_wr_col_s))
                && !r_wr_older[j*NUM_ENTRIES + int'(w_sel_wr_col_s)])
                w_wr_ylast = 1'b0;
        end
    end

    // ---- registered pre-pick -----------------------------------------------
    // Fed by STAGE-1b arg_sel. Every consumer below (the write-first decision,
    // the class-priority mux, and the main pick) reads these, so the names are
    // unchanged from the pre-pipeline version -- only their source moved
    // (combinational -> STAGE-1b argmax on the STAGE-1a snapshot). The register
    // advances with the output stage (w_out_ready): it HOLDS its decision under
    // cmd-FIFO backpressure rather than dropping or re-deriving it, which is why
    // a plain flop is right here and a skid buffer would be wrong (the pre-pick
    // is a re-evaluated decision, not a stream that must not lose a beat). See
    // pumice ISSUE-005 (was PUMICE-017)/018.
    //
    // Pre-MUXED pick operands (pumice ISSUE-005 (was PUMICE-017), 2026-09-09).
    // The output stage used to index the CAM's flat {bank,row,col} vectors with
    // the REGISTERED slot -- six wide NUM_ENTRIES:1 muxes sitting AFTER the
    // pre-pick flop and feeding r_bank/r_row/r_col, which is the arbiter's
    // 75 MHz critical path (r_*_pop -> ... -> r_bank). Muxing at the pre-pick
    // flop instead moves them into the STAGE-1b cycle, where arg_sel has already
    // resolved and there is slack, and leaves the output stage with only the
    // small class-priority mux over already-narrow values. Sampling one cycle
    // earlier is safe AND more coherent: a CAM entry's {bank,row,col} are fixed
    // at insert and the forward guards stop a just-selected slot being
    // re-selected, so these read the same epoch the decision was made in.
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            rd_col_f <= 1'b0; wr_col_f <= 1'b0; rd_act_f <= 1'b0;
            wr_act_f <= 1'b0; rd_pre_f <= 1'b0; wr_pre_f <= 1'b0;
            rd_col_ap <= 1'b0; wr_col_ap <= 1'b0;
        end else if (w_out_ready) begin
            rd_col_f <= w_sel_rd_col_f; rd_col_s <= w_sel_rd_col_s;
            wr_col_f <= w_sel_wr_col_f; wr_col_s <= w_sel_wr_col_s;
            rd_col_ap <= r_ap_snap[f_bank_oh(rd_sch_bank_i, w_oh_rd_col)]
                       || (k_prepick_ap_last && w_rd_ylast);
            wr_col_ap <= r_ap_snap[f_bank_oh(wr_sch_bank_i, w_oh_wr_col)]
                       || (k_prepick_ap_last && w_wr_ylast);
            rd_act_f <= w_sel_rd_act_f; rd_act_s <= w_sel_rd_act_s;
            wr_act_f <= w_sel_wr_act_f; wr_act_s <= w_sel_wr_act_s;
            rd_pre_f <= w_sel_rd_pre_f; rd_pre_s <= w_sel_rd_pre_s;
            wr_pre_f <= w_sel_wr_pre_f; wr_pre_s <= w_sel_wr_pre_s;
            rd_col_bank <= f_bank_oh(rd_sch_bank_i, w_oh_rd_col);
            rd_col_col  <= f_col_oh (rd_sch_col_i,  w_oh_rd_col);
            rd_col_row  <= f_row_oh (rd_sch_row_i,  w_oh_rd_col);
            wr_col_bank <= f_bank_oh(wr_sch_bank_i, w_oh_wr_col);
            wr_col_col  <= f_col_oh (wr_sch_col_i,  w_oh_wr_col);
            wr_col_row  <= f_row_oh (wr_sch_row_i,  w_oh_wr_col);
            rd_act_bank <= f_bank_oh(rd_sch_bank_i, w_oh_rd_act);
            rd_act_row  <= f_row_oh (rd_sch_row_i,  w_oh_rd_act);
            wr_act_bank <= f_bank_oh(wr_sch_bank_i, w_oh_wr_act);
            wr_act_row  <= f_row_oh (wr_sch_row_i,  w_oh_wr_act);
            rd_pre_bank <= f_bank_oh(rd_sch_bank_i, w_oh_rd_pre);
            wr_pre_bank <= f_bank_oh(wr_sch_bank_i, w_oh_wr_pre);
        end
    )

    // ---- write-batching drain state ----------------------------------------
    localparam int OCCW = $clog2(NUM_ENTRIES + 1);
    logic [OCCW-1:0] w_wr_occ;
    always_comb begin
        w_wr_occ = '0;
        for (int i = 0; i < NUM_ENTRIES; i++)
            if (wr_sch_valid_i[i]) w_wr_occ = w_wr_occ + OCCW'(1);
    end

    logic r_dir_rr;

    localparam int WR_BATCH_W = 8;
    logic                    r_wr_drain;
    logic [WR_BATCH_W-1:0]   r_wr_batch_cnt;
    logic                    r_rd_owed;
    logic w_wr_col_fire, w_rd_col_fire, w_batch_done;
    assign w_wr_col_fire = w_fire_out && r_do_wr;
    assign w_rd_col_fire = w_fire_out && r_do_rd;
    assign w_batch_done  = r_wr_drain && w_wr_col_fire
                         && (sched_wr_batch_max_i != 8'd0)
                         && (r_wr_batch_cnt >= (sched_wr_batch_max_i - 8'd1));

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_wr_drain     <= 1'b0;
            r_wr_batch_cnt <= '0;
            r_rd_owed      <= 1'b0;
        end else begin
            if (w_rd_col_fire) r_rd_owed <= 1'b0;

            if (sched_wr_high_wm_i == 8'd0) begin
                r_wr_drain     <= 1'b0;
                r_wr_batch_cnt <= '0;
                r_rd_owed      <= 1'b0;
            end else if (w_batch_done) begin
                r_wr_drain     <= 1'b0;
                r_wr_batch_cnt <= '0;
                r_rd_owed      <= 1'b1;
            end else if (8'(w_wr_occ) <= sched_wr_low_wm_i) begin
                r_wr_drain     <= 1'b0;
                r_wr_batch_cnt <= '0;
            end else if (8'(w_wr_occ) >= sched_wr_high_wm_i && !r_rd_owed) begin
                r_wr_drain     <= 1'b1;
                if (w_wr_col_fire) r_wr_batch_cnt <= r_wr_batch_cnt + 1'b1;
            end else if (r_wr_drain && w_wr_col_fire) begin
                r_wr_batch_cnt <= r_wr_batch_cnt + 1'b1;
            end
        end
    )

    // ---- RD_PRIO direction register (BUG-007 gap 4) -------------------------
    // r_dir_w: 1 = the writes own the column bus. Reads own by default and
    // keep it until a write starves (a write live RD_PRIO_WR_STARVE cycles
    // with no write column fired), the reads run dry, or the owner stalls
    // (no column of its own for RD_PRIO_IDLE cycles) with writes live. The
    // writes keep it until RD_PRIO_WR_BURST of their columns have fired with
    // reads queued, they run dry, or they stall the same way. Every term is a
    // register or a fire strobe; the counters' compares are registered, so
    // the next-state logic reads flops.
    localparam int RPW = 12;
    logic           r_wr_starved, r_own_stalled, r_burst_done;
    logic           w_rd_live_any, w_wr_live_any, w_dir_nxt;
    assign w_rd_live_any = |(rd_sch_valid_i | rd_sch_pend_i);
    assign w_wr_live_any = |(wr_sch_valid_i | wr_sch_pend_i);
    always_comb begin
        w_dir_nxt = r_dir_w;
        if (!r_dir_w) begin
            if (w_wr_live_any && (r_wr_starved || !w_rd_live_any || r_own_stalled))
                w_dir_nxt = 1'b1;
        end else begin
            if (w_rd_live_any && (r_burst_done || !w_wr_live_any || r_own_stalled))
                w_dir_nxt = 1'b0;
        end
    end
    generate if (RD_PRIO || RUNTIME_POLICY_KNOBS) begin : g_rd_prio
        logic [RPW-1:0] r_wr_wait, r_own_idle;
        logic [7:0]     r_dir_cols;
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_dir_w <= 1'b0; r_wr_wait <= '0; r_own_idle <= '0; r_dir_cols <= '0;
                r_wr_starved <= 1'b0; r_own_stalled <= 1'b0; r_burst_done <= 1'b0;
            end else begin
                // RUNTIME_POLICY_KNOBS: knobs_i.rd_prio 0 parks the register
                // at reads (every consumer also gates on k_rd_prio)
                r_dir_w <= w_dir_nxt && (!RUNTIME_POLICY_KNOBS || k_rd_prio);
                // write starvation: a write live with no write column fired
                if (w_wr_col_fire || !w_wr_live_any)      r_wr_wait <= '0;
                else if (r_wr_wait != {RPW{1'b1}})        r_wr_wait <= r_wr_wait + 1'b1;
                r_wr_starved <= RUNTIME_POLICY_KNOBS
                              ? ((knobs_i.rd_prio_wr_starve != 12'd0)
                                 && (r_wr_wait >= RPW'(knobs_i.rd_prio_wr_starve)))
                              : ((RD_PRIO_WR_STARVE != 0) && (r_wr_wait >= RPW'(RD_PRIO_WR_STARVE)));
                // owner progress: cycles since the owner's last column
                if ((w_dir_nxt != r_dir_w) || (r_dir_w ? w_wr_col_fire : w_rd_col_fire))
                                                          r_own_idle <= '0;
                else if (r_own_idle != {RPW{1'b1}})       r_own_idle <= r_own_idle + 1'b1;
                r_own_stalled <= RUNTIME_POLICY_KNOBS
                               ? ((knobs_i.rd_prio_idle != 8'd0)
                                  && (r_own_idle >= RPW'(knobs_i.rd_prio_idle)))
                               : ((RD_PRIO_IDLE != 0) && (r_own_idle >= RPW'(RD_PRIO_IDLE)));
                // the write hold's column count
                if (w_dir_nxt != r_dir_w)                 r_dir_cols <= '0;
                else if (r_dir_w && w_wr_col_fire && (r_dir_cols != 8'hFF))
                                                          r_dir_cols <= r_dir_cols + 8'd1;
                r_burst_done <= (RUNTIME_POLICY_KNOBS ? (knobs_i.rd_prio_wr_burst != 8'd0)
                                                      : (RD_PRIO_WR_BURST != 0))
                              && (w_dir_nxt == r_dir_w) && r_dir_w
                              && ((r_dir_cols
                                   + ((w_wr_col_fire && (r_dir_cols != 8'hFF)) ? 8'd1 : 8'd0))
                                  >= (RUNTIME_POLICY_KNOBS ? knobs_i.rd_prio_wr_burst
                                                           : 8'(RD_PRIO_WR_BURST)));
            end
        )
    end else begin : g_no_rd_prio
        assign r_dir_w = 1'b0;
        assign r_wr_starved = 1'b0; assign r_own_stalled = 1'b0; assign r_burst_done = 1'b0;
        wire _unused_rp = &{1'b0, w_dir_nxt};
    end endgenerate

    // ---- stall-cause attribution (TASK-006) --------------------------------
    logic w_any_pending, w_stalled;
    assign w_any_pending = (|rd_sch_valid_i) || (|wr_sch_valid_i);
    assign w_stalled     = !w_fire_out;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            stall_bp_o         <= 32'h0;
            stall_refresh_o    <= 32'h0;
            stall_turnaround_o <= 32'h0;
            stall_tccd_o       <= 32'h0;
            stall_actlimit_o   <= 32'h0;
            stall_banktimer_o  <= 32'h0;
            stall_noreq_o      <= 32'h0;
            stall_zq_o         <= 32'h0;
        end else if (w_stalled) begin
            if (w_out_reject)
                stall_banktimer_o  <= stall_banktimer_o + 32'h1;
            else if (w_out_hold)
                stall_actlimit_o   <= stall_actlimit_o + 32'h1;
            else if (r_pick_valid)
                stall_bp_o         <= stall_bp_o + 32'h1;
            // Ordered ahead of refresh to match the cone: inside tZQCS the
            // refresh branch cannot run, so charging those cycles to refresh
            // would name a blocker that was not blocking.
            else if (HAS_ZQ && (w_zq_busy || zq_req_i))
                stall_zq_o         <= stall_zq_o + 32'h1;
            else if (refresh_req_i || refresh_drain_i)
                stall_refresh_o    <= stall_refresh_o + 32'h1;
            else if (!w_any_pending)
                stall_noreq_o      <= stall_noreq_o + 32'h1;
            else if (!twtr_ok_i || !trtw_ok_i)
                stall_turnaround_o <= stall_turnaround_o + 32'h1;
            else if (!tccd_ok_i)
                stall_tccd_o       <= stall_tccd_o + 32'h1;
            else if (!tfaw_ok_i[RK0] || !trrd_ok_i[RK0])
                stall_actlimit_o   <= stall_actlimit_o + 32'h1;
            else
                stall_banktimer_o  <= stall_banktimer_o + 32'h1;
        end
    )

    // Per-class "write goes first" decision
    logic w_col_wrf, w_act_wrf, w_pre_wrf;
    always_comb begin
        automatic logic rr = (w_prio_sub == 2'd1) && r_dir_rr;
        w_col_wrf = r_wr_drain || rr
                  || ((w_prio_sub == 2'd3)
                      && wr_sch_age_exceed_i[wr_col_s]
                      && !rd_sch_age_exceed_i[rd_col_s]);
        w_act_wrf = r_wr_drain || rr
                  || ((w_prio_sub == 2'd3)
                      && wr_sch_age_exceed_i[wr_act_s]
                      && !rd_sch_age_exceed_i[rd_act_s]);
        w_pre_wrf = r_wr_drain || rr
                  || ((w_prio_sub == 2'd3)
                      && wr_sch_age_exceed_i[wr_pre_s]
                      && !rd_sch_age_exceed_i[rd_pre_s]);
        // RD_PRIO: the direction register decides every class
        if (k_rd_prio) begin
            w_col_wrf = r_dir_w; w_act_wrf = r_dir_w; w_pre_wrf = r_dir_w;
        end
    end

    // ---- DUAL_ISSUE row lane: candidates ------------------------------------
    // The pre-pick's demand ACT / PRE that may ride lane 2: not the bank of
    // either column candidate, so the two lanes of one word never touch one
    // bank. Registers only. The class priority below reads them too.
    // As per-pair vectors for mc_row_lane (pair = {bank, is_wr}); the lane
    // excludes the banks the column candidates name (col_pend) and, DIR_RULE,
    // the other direction.
    localparam int NPAIR = 2*NUM_BANKS;
    localparam int PAIRW = (NPAIR > 1) ? $clog2(NPAIR) : 1;
    logic [NPAIR-1:0] w2_act_req, w2_pre_req, w2_col_pend;
    logic             w2_act_v, w2_pre_v;
    // The lane serves the DIRECTION of the column it rides beside, never the
    // other one (2026-11-27). Taking the other direction's demand row command
    // closed and re-opened banks under the running batch: on the concurrent
    // mixed family (4 writers + 4 readers, bank-paired, one row apart) the
    // lane precharged a write bank for the readers' row mid-batch, the next
    // write found its row gone, and the arbiter turned. Write batches halved
    // (~64 -> ~32 columns), turnarounds doubled, ACT +22 / PRE +81 percent,
    // and the union fell 343 -> 291 MB/s on the board and in the proxy alike.
    // The direction is the write-first rule's, from registers like the rest
    // of this cone: write when the write column is preferred (or the only
    // one), read otherwise.
    logic w2_dir_wr;
    assign w2_dir_wr = wr_col_f && (w_col_wrf || !rd_col_f);
    always_comb begin
        w2_act_req = '0; w2_pre_req = '0; w2_col_pend = '0;
        if (rd_act_f && w_act_gate_live) w2_act_req[{rd_act_bank, 1'b0}] = 1'b1;
        if (wr_act_f && w_act_gate_live) w2_act_req[{wr_act_bank, 1'b1}] = 1'b1;
        if (rd_pre_f)                    w2_pre_req[{rd_pre_bank, 1'b0}] = 1'b1;
        if (wr_pre_f)                    w2_pre_req[{wr_pre_bank, 1'b1}] = 1'b1;
        if (rd_col_f)                    w2_col_pend[{rd_col_bank, 1'b0}] = 1'b1;
        if (wr_col_f)                    w2_col_pend[{wr_col_bank, 1'b1}] = 1'b1;
    end
    // w2_act_v / w2_pre_v (mc_row_lane's ride flags, w_dual-gated) are driven
    // with the lane below.

    // ---- class priority ------------------------------------------------------
    // access_pref 0 (default, TASK-045): BANK PREPARATION. The classes
    // alternate the way mc_cmd_arb_bank's do -- after a column, a ready row
    // command (an ACT to an idle bank, the demand PRE of a drained one) takes
    // the slot; after a row command, columns. With one class pending the other
    // falls through, so a single-bank stream is untouched. Column-first
    // (encoding 1, the pre-TASK-045 default) held every ACT behind the column
    // stream: at the board geometry one column per cycle saturates the command
    // slot as well as the data bus, so the next bank's ACT waited for the run
    // to end and tRCD was then paid in the open -- 12 command slots per
    // 8-column row on col_ilv against the 9 (8 columns + the ACT) a prepared
    // bank needs; measured 383 vs 455 MB/s one thread, 469 vs 502 eight
    // threads (perf proxy, 2026-10-23). At the default geometry (tCCD 4) the
    // ACT already landed in the column's dead time and the two encodings
    // measure the same. A row command never takes a column's ELIGIBLE slot:
    // it follows the column that just fired, inside that column's tCCD, which
    // is what row_first (2) gets wrong ("one slot in five", TASK-002).
    // 2 = row_first, 3 = precharge_first: fixed orders, characterized (TASK-002).
    logic r_last_was_col;   // the output register last accepted a column pick
    // RD_PRIO: only the owner's column may fire (the pre-pick can still hold
    // the other's for the one cycle after a turn; STAGE-1b keeps it out
    // otherwise). Gated at the column branches of the pick, NOT in the class
    // priority below: there it sat on the lane-2 load and the speculative-hit
    // path back into the classify, -0.42 ns OOC (2026-12-04); left out, the
    // turn cycle's class may name a column that cannot fire, one idle slot.
    logic w_rd_dir_ok, w_wr_dir_ok;
    assign w_rd_dir_ok = !k_rd_prio || !r_dir_w;
    assign w_wr_dir_ok = !k_rd_prio ||  r_dir_w;
    logic w_c_col, w_c_act, w_c_pre;
    pick_class_e w_pick_class;
    always_comb begin
        w_c_col = rd_col_f || wr_col_f;
        w_c_act = (rd_act_f || wr_act_f) && w_act_gate_live;
        w_c_pre = rd_pre_f || wr_pre_f;
        unique case (w_access_pref)
            2'd1:    w_pick_class = w_c_col ? CL_COL
                                  : w_c_act ? CL_ACT
                                  : w_c_pre ? CL_PRE : CL_NONE;
            2'd2:    w_pick_class = w_c_act ? CL_ACT
                                  : w_c_col ? CL_COL
                                  : w_c_pre ? CL_PRE : CL_NONE;
            2'd3:    w_pick_class = w_c_pre ? CL_PRE
                                  : w_c_col ? CL_COL
                                  : w_c_act ? CL_ACT : CL_NONE;
            // DUAL_ISSUE: a row command that can ride lane 2 beside the
            // column does not take the column's slot; one that cannot (its
            // bank is a column candidate's) still does, as bank preparation
            // places it. Column-first outright cost streams and col_major
            // about 1 percent against this order (proxy, 2026-11-03).
            default: w_pick_class = (r_last_was_col && w_c_act && !(w_dual && w2_act_v)) ? CL_ACT
                                  : (r_last_was_col && w_c_pre
                                     && !(w_dual && (w2_act_v || w2_pre_v))) ? CL_PRE
                                  : w_c_col ? CL_COL
                                  : w_c_act ? CL_ACT
                                  : w_c_pre ? CL_PRE : CL_NONE;
        endcase
    end

    // ---- refresh: pick the lowest active bank that can precharge ------------
    logic            w_any_active, w_rfsh_pre_found, w_ref_safe;
    logic [BKW-1:0]  w_rfsh_pre_bank;
    always_comb begin
        w_any_active     = |r_bank_row_active[RK0];
        w_rfsh_pre_found = 1'b0;
        w_rfsh_pre_bank  = '0;
        for (int j = NUM_BANKS-1; j >= 0; j--)
            if (r_bank_row_active[RK0][j] && r_bank_pre_ready[RK0][j]
                && !(k_ref_early ? w_guarded_drain_rf[j] : w_guarded_drain[j])) begin
                w_rfsh_pre_found = 1'b1;
                w_rfsh_pre_bank  = BKW'(j);
            end
    end
    assign w_ref_safe = !w_any_active && !w_inflight_preact
                      && (r_guard0 == '0) && (r_guard1 == '0)
                      && !w_rfc_busy && !r_grant && !r_maint_grant;

    logic w_refpb_safe;
    assign w_refpb_safe = !r_bank_row_active[RK0][refresh_bank_i]
                        && !w_inflight_preact
                        && (r_guard0 == '0) && (r_guard1 == '0)
                        && !w_rfc_busy && !r_grant && !r_maint_grant;

    // Generic maintenance grant safety: all banks idle, no row-affecting command
    // in flight or inside its guard window, and no REF/ZQ recovery. !r_grant /
    // !r_maint_grant / !r_zq_grant stop a held request from re-picking while the
    // granted command sits in the output register.
    logic w_maint_safe;
    assign w_maint_safe = !w_any_active && !w_inflight_preact
                        && (r_guard0 == '0) && (r_guard1 == '0)
                        && !w_rfc_busy && !w_zq_busy && !r_grant && !r_maint_grant
                        && !(HAS_ZQ && r_zq_grant);

    // ZQCS safety (when HAS_ZQ)
    logic w_zq_safe;
    assign w_zq_safe = !w_any_active && !w_inflight_preact
                     && (r_guard0 == '0) && (r_guard1 == '0)
                     && !w_rfc_busy && !w_zq_busy && !r_grant && !r_maint_grant;

    // ========================================================================
    // Priority pick (combinational)
    // ========================================================================
    // ZQCS safety. JESD79-3F 3.10: all banks idle and tRP met before ZQCL or
    // ZQCS. That is the same precondition REFab has, so w_zq_safe reuses the
    // same terms -- including the !r_zq_grant term, which exists for exactly the
    // reason !r_grant does on w_ref_safe: zq_req_o stays asserted for one cycle
    // past the grant (both it and obs_busy_o are Q of r_state, so the request
    // has not yet seen the state move), and without this the branch would
    // re-pick a SECOND ZQCS while the first sits in the output register --
    // r_zqcs_cnt loads a cycle too late to stop it. Also !w_zq_busy, so a ZQCS
    // cannot land inside another one's window.
    //
    // The refresh branch sits ABOVE ZQCS on purpose: inside tZQCS the refresh
    // branch cannot run, so charging those cycles to refresh would name a
    // blocker that was not blocking.
    //
    // tZQCS — the DRAM is calibrating and accepts NO command (JESD79-3F 3.10).
    // Idle; do NOT fall through to refresh or to a column pick. A refresh that
    // comes due inside the window is absorbed by the rock refresh_ctrl's
    // postpone credit: tZQCS is ~16 MC cycles at 1:4 against a tREFI of ~1950,
    // so the window costs at most one postponed refresh and never a missed one.
    //
    // ZQCS — periodic output-driver calibration. Precharge every open bank first
    // (JESD79-3F 3.10 requires all banks idle), then issue. Same two-step shape
    // as REFab and it reuses the same precharge picker; it also idles rather
    // than falling through while it waits for the banks to close -- a fall-through
    // would let column traffic reopen rows behind it and the calibration would
    // never find an all-idle moment.
    //
    // ACTIVATE the oldest pending op's idle+ready bank (bank-parallel).
    // w_act_gate_live (tRFC / tFAW / tRRD) is re-checked HERE as well as at
    // STAGE-1b: an ACT selected in the one cycle between a refresh's tRFC
    // expiring and the NEXT REF firing (pulled-in refreshes 10 cycles apart)
    // reached this stage with rfc_busy already set, and the refresh branch no
    // longer shielded it because the pull-in path drops refresh_req the cycle
    // after the grant. Probed 2026-09-09: REF pushed at 39480 ns, ACT bank7 at
    // 39500 ns -- 2 cycles.
    dram_op_e        w_op;
    logic [BKW-1:0]  w_bank;
    logic [ROW_WIDTH-1:0] w_row;
    logic [COL_WIDTH-1:0] w_col;
    logic            w_ap_out;
    logic            w_valid;
    logic            w_do_act, w_do_rd, w_do_wr, w_do_pre, w_grant;
    logic            w_do_to_pre;
    logic            w_zq_grant;
    logic            w_maint_grant;
    logic            w_wr_commit, w_rd_issue;
    logic [PTRW-1:0] w_commit_slot, w_issue_slot;

    always_comb begin
        w_op = OP_NOP; w_bank = '0; w_row = '0; w_col = '0; w_ap_out = 1'b0;
        w_valid = 1'b0;
        w_do_act = 1'b0; w_do_rd = 1'b0; w_do_wr = 1'b0; w_do_pre = 1'b0; w_do_to_pre = 1'b0;
        w_grant = 1'b0; w_zq_grant = 1'b0; w_maint_grant = 1'b0;
        w_wr_commit = 1'b0; w_rd_issue = 1'b0;
        w_commit_slot = '0; w_issue_slot = '0;

        if (!init_done_i) begin
            if (init_cmd_valid_i) begin
                w_valid = 1'b1; w_op = init_cmd_op_i;
                w_bank = init_cmd_bank_i; w_row = init_cmd_row_i;
            end else if (w_rq_en && w_rfsh_pre_found) begin
                // restart quiesce: close the open banks (the refresh drain's
                // pick; the fire stage re-checks the live pre-ready)
                w_valid = 1'b1; w_op = OP_PRE; w_bank = w_rfsh_pre_bank;
                w_do_pre = 1'b1;
            end
        end else if (HAS_ZQ && (w_zq_busy || (r_pick_valid && r_zq_grant))) begin
            // tZQCS window: DRAM calibrating, no command may issue. The
            // granted ZQCS in the output register counts as the window too:
            // r_zqcs_cnt loads the cycle after it fires (pumice BUG-033's
            // shape, on the calibration path).
            w_valid = 1'b0;
        end else if (refresh_req_i || refresh_drain_i) begin
            if (refresh_kind_i) begin
                if (r_bank_row_active[RK0][refresh_bank_i]) begin
                    if (r_bank_pre_ready[RK0][refresh_bank_i]
                        && !w_guarded[refresh_bank_i]) begin
                        w_valid = 1'b1; w_op = OP_PRE; w_bank = refresh_bank_i;
                        w_do_pre = 1'b1;
                    end
                end else if (w_refpb_safe) begin
                    w_valid = 1'b1; w_op = OP_REFPB; w_bank = refresh_bank_i;
                    w_grant = 1'b1;
                end
            end else if (w_any_active) begin
                if (w_rfsh_pre_found) begin
                    w_valid = 1'b1; w_op = OP_PRE; w_bank = w_rfsh_pre_bank;
                    w_do_pre = 1'b1;
                end
            end else if (w_ref_safe) begin
                w_valid = 1'b1; w_op = OP_REF; w_grant = 1'b1;
            end
        end else if (HAS_ZQ && zq_req_i) begin
            if (w_any_active) begin
                if (w_rfsh_pre_found) begin
                    w_valid = 1'b1; w_op = OP_PRE; w_bank = w_rfsh_pre_bank;
                    w_do_pre = 1'b1;
                end
            end else if (w_zq_safe) begin
                w_valid = 1'b1; w_op = OP_ZQCS; w_zq_grant = 1'b1;
            end
        end else if (maint_req_i && w_maint_safe) begin
            w_valid = 1'b1; w_op = maint_op_i;
            w_bank = maint_bank_i; w_row = maint_row_i; w_col = maint_col_i;
            w_maint_grant = 1'b1;
        end else if (w_pick_class == CL_COL && rd_col_f && rd_issue_ready_i
                     && w_rd_turn_live && w_rd_dir_ok
                     && !(w_col_wrf && wr_col_f && wr_commit_ready_i
                          && w_wr_turn_live)) begin
            w_bank = rd_col_bank; w_col = rd_col_col; w_row = rd_col_row;
            w_valid = 1'b1; w_op = rd_col_ap ? OP_RDA : OP_RD;
            w_ap_out = rd_col_ap; w_do_rd = 1'b1; w_rd_issue = 1'b1; w_issue_slot = rd_col_s;
        end else if (w_pick_class == CL_COL && wr_col_f && wr_commit_ready_i
                     && w_wr_turn_live && w_wr_dir_ok) begin
            w_bank = wr_col_bank; w_col = wr_col_col; w_row = wr_col_row;
            w_valid = 1'b1; w_op = wr_col_ap ? OP_WRA : OP_WR;
            w_ap_out = wr_col_ap; w_do_wr = 1'b1; w_wr_commit = 1'b1; w_commit_slot = wr_col_s;
        // ACTIVATE the oldest pending op's idle+ready bank (bank-parallel).
        // Qualified by the LIVE ACT gate (tRFC/tFAW/tRRD). The fire stage
        // re-checks it and simply falls through when it is low, so an ACT class
        // chosen while the gate is shut spends the output slot and issues
        // nothing. That was invisible while the classify mask also gated on
        // tFAW/tRRD -- no ACT candidate could exist with the gate shut. Now that
        // candidates flow through the pipeline during the window (ISSUE-002),
        // the class must not be selected unless it can actually fire, or
        // row_first loses a column slot to every blocked ACT: static_close
        // measured 72.45% against its 75% floor.
        end else if (w_pick_class == CL_ACT && rd_act_f && w_act_gate_live
                     && !(w_act_wrf && wr_act_f)) begin
            w_valid = 1'b1; w_op = OP_ACT;
            w_bank = rd_act_bank; w_row = rd_act_row;
            w_do_act = 1'b1;
        end else if (w_pick_class == CL_ACT && wr_act_f && w_act_gate_live) begin
            w_valid = 1'b1; w_op = OP_ACT;
            w_bank = wr_act_bank; w_row = wr_act_row;
            w_do_act = 1'b1;
        end else if (w_pick_class == CL_PRE && rd_pre_f
                     && !(w_pre_wrf && wr_pre_f)) begin
            w_valid = 1'b1; w_op = OP_PRE; w_bank = rd_pre_bank;
            w_do_pre = 1'b1;
        end else if (w_pick_class == CL_PRE && wr_pre_f) begin
            w_valid = 1'b1; w_op = OP_PRE; w_bank = wr_pre_bank;
            w_do_pre = 1'b1;
        end else if (timeout_pre_req_i
                     && r_bank_row_active[RK0][timeout_pre_bank_i]
                     && r_bank_pre_ready[RK0][timeout_pre_bank_i]
                     && !w_guarded_to[timeout_pre_bank_i]) begin
            w_valid = 1'b1; w_op = OP_PRE; w_bank = timeout_pre_bank_i;
            w_do_pre = 1'b1; w_do_to_pre = 1'b1;
        end
    end

    // TASK-044: the demand ACT / PRE the pick comb above takes this cycle,
    // rebuilt from registers for the classify stage's forward paths (declared
    // with them above). Mirrors the branch order of the comb: a demand class is
    // reached only when init is done, no tZQCS window, no refresh request or
    // drain, no ZQ request and no maintenance grant; the ACT branch is taken
    // when the class priority says CL_ACT (which already carries the live ACT
    // gate), the read side unless the write-first rule hands it to the write
    // side; the PRE branch likewise. Whether the output register ACCEPTS the
    // pick this cycle is deliberately not a term: a held pipe repeats the same
    // classification next cycle, and w_out_ready would put the fire-stage
    // cone back into this path.
    logic w_dmd_reach, w_act_pick_rd, w_act_pick_vld, w_pre_pick_rd, w_pre_pick_vld;
    assign w_dmd_reach    = init_done_i && !(HAS_ZQ && w_zq_busy)
                          && !(refresh_req_i || refresh_drain_i)
                          && !(HAS_ZQ && zq_req_i) && !(maint_req_i && w_maint_safe);
    assign w_act_pick_vld = w_dmd_reach && (w_pick_class == CL_ACT) && w_act_gate_live
                          && (rd_act_f || wr_act_f);
    assign w_act_pick_rd  = rd_act_f && !(w_act_wrf && wr_act_f);
    assign w_pre_pick_vld = w_dmd_reach && (w_pick_class == CL_PRE) && (rd_pre_f || wr_pre_f);
    assign w_pre_pick_rd  = rd_pre_f && !(w_pre_wrf && wr_pre_f);
    assign w_act_pick = w_act_pick_vld
                      ? (NUM_BANKS'(1) << (w_act_pick_rd ? rd_act_bank : wr_act_bank)) : '0;
    assign w_pick_row = w_act_pick_rd ? rd_act_row : wr_act_row;
    assign w_pre_pick = w_pre_pick_vld
                      ? (NUM_BANKS'(1) << (w_pre_pick_rd ? rd_pre_bank : wr_pre_bank)) : '0;

    // ---- DUAL_ISSUE row lane: pick -----------------------------------------
    // While the main lane's class is the column, the pre-pick's rideable demand
    // ACT -- or, with none, its rideable demand PRE (w2_*_v above) -- is loaded
    // into lane 2 at the same edge, side by side with the read/write choice the
    // main ACT/PRE branches would make. Built from registers only, like
    // w_act_pick: the main pick comb's outputs never enter this cone.
    logic             w2_load_en, w2_pick_act, w2_core_ok, w2_r_act;
    logic [PAIRW-1:0] w2_pick_pair;
    logic [NUM_BANKS-1:0] w2_closing;
    assign w2_load_en = w_dual && w_dmd_reach && (w_pick_class == CL_COL);
    assign w2_pre     = !w2_pick_act;
    assign w2_bank    = BKW'(w2_pick_pair >> 1);
    assign w2_row     = w2_pick_act ? (w2_pick_pair[0] ? wr_act_row : rd_act_row) : '0;
    // FAST_CLASSIFY: the classify's view of both picks. Lane 2's pair is the
    // riding direction's candidate: act_req / pre_req hold one pair per
    // direction ({rd_*_bank, 0}, {wr_*_bank, 1}) and the lane takes an ACT
    // only in ride_wr_i's direction (ACT_SAME_DIR, set on the instance) and
    // a PRE only in it always, so with w2_load the picked pair is
    // {w2_dir_wr ? wr_*_bank : rd_*_bank, w2_dir_wr} -- the bank straight
    // from the pre-pick registers, not through the lane's encode.
    assign w_fc_main_act = w_act_pick_vld;
    assign w_fc_main_rd  = w_act_pick_rd;
    assign w_fc_lane_act = w2_load && w2_pick_act;
    assign w_fc_lane_wr  = w2_dir_wr;
    generate if (FAST_CLASSIFY) begin : g_fc_lane_pick
        assign w2_act_pick = w_fc_lane_act
                           ? (NUM_BANKS'(1) << (w2_dir_wr ? wr_act_bank : rd_act_bank)) : '0;
        assign w2_pre_pick = (w2_load && !w2_pick_act)
                           ? (NUM_BANKS'(1) << (w2_dir_wr ? wr_pre_bank : rd_pre_bank)) : '0;
    end else begin : g_lane_pick
        assign w2_act_pick = (w2_load && !w2_pre) ? (NUM_BANKS'(1) << w2_bank) : '0;
        assign w2_pre_pick = (w2_load &&  w2_pre) ? (NUM_BANKS'(1) << w2_bank) : '0;
    end endgenerate

    // ---- DUAL_ISSUE row lane: fire -----------------------------------------
    // Lane 2 fires on the LIVE bank image, like the main lane, and only beside
    // a main-lane COLUMN (as the bank core's lane; firing beside an idle main
    // lane too measured identical, MC-028), so one word carries at most one row
    // command and tRRD / tFAW still see at most one ACT per cycle. It never blocks the main
    // lane. A blocked lane-2 command HOLDS while its bank is in the state it
    // needs (closed or closing for an ACT, open for a PRE) -- the wait is a
    // timer, and holding costs the main lane nothing -- and is dropped
    // otherwise; a drop is lossless (row commands consume no CAM entry, the
    // demand re-classifies). The bank state, timers, tRRD / tFAW and the
    // refresh busy are mc_row_lane's; this core's terms are below.
    //
    // A refresh or ZQCS request drops the hold (memory-controllers BUG-006,
    // 2026-11-29), as the bank core's w_ref_dmd_block does. While one is
    // pending the main lane carries the drain PREs and the REF, never a
    // column, so a held lane command cannot fire -- and while it sits in the
    // register its bank is shadowed out of the drain-PRE picker
    // (w_guarded_drain) and w_inflight_preact keeps w_ref_safe / w_refpb_safe
    // / w_zq_safe low. Held, it waits for a column the refresh is waiting
    // for: the scheduler stopped for good (the board's half_pair at four
    // threads, refresh-stall counter climbing, no REF after the 138th).
    // w2_load_en already carries the same terms through w_dmd_reach, so
    // the dropped register stays empty until the refresh is through.
    assign w2_core_ok  = !maint_busy_i && !w_zq_busy
                      && !(refresh_req_i || refresh_drain_i)
                      && !(HAS_ZQ && zq_req_i)
                      && !(r_pick_valid && (r_bank == r2_bank))
                      // RESTART_QUIESCE: a restart drops a held lane command
                      && !(w_rq_en && !init_done_i);
    assign w2_closing  = (k_close_on_drain ? r_ap_closing : '0) | r_pre_closing;
    generate if (DUAL_ISSUE) begin : g_lane2
        mc_row_lane #(
            .NUM_BANKS    (NUM_BANKS),
            .ACT_SAME_DIR (1'b1)     // an ACT only in the riding column's direction
        ) u_row_lane (
            .aclk                (aclk),
            .aresetn             (aresetn),
            .en_i                (w_dual),
            .act_req_i           (w2_act_req),
            .pre_req_i           (w2_pre_req),
            .col_pend_i          (w2_col_pend),
            .ride_wr_i           (w2_dir_wr),
            .load_en_i           (w2_load_en),
            .aged_i              ('0),
            .below_i             ('0),
            .upd_i               (w_out_ready),
            .bank_row_active_i   (bank_row_active_i[RK0]),
            .bank_act_ready_i    (bank_act_ready_i[RK0]),
            .bank_pre_ready_i    (bank_pre_ready_i[RK0]),
            .closing_i           (w2_closing),
            .tfaw_ok_i           (tfaw_ok_i[RK0]),
            .trrd_ok_i           (trrd_ok_i[RK0]),
            .rfc_busy_i          (w_rfc_busy),
            .core_ok_i           (w2_core_ok),
            .core_fire_i         (cmd_ready_i && r_pick_valid && (r_do_rd || r_do_wr)),
            .ride_any_o          (),
            .ride_act_o          (w2_act_v),
            .ride_pre_o          (w2_pre_v),
            .load_o              (w2_load),
            .pick_onehot_o       (),
            .pick_pair_o         (w2_pick_pair),
            .pick_act_o          (w2_pick_act),
            .vld_o               (r2_valid),
            .pair_o              (),
            .bank_o              (r2_bank),
            .act_o               (w2_r_act),
            .fire_o              (w2_fire),
            .act_fire_o          (row2_act_o),
            .pre_fire_o          (row2_pre_o),
            .hold_o              (w2_hold)
        );
        assign r2_pre = !w2_r_act;
        // the ACT's row, latched with the pick as the lane latches the pair
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn))        r2_row <= '0;
            else if (!w2_hold && w_out_ready)  r2_row <= w2_row;
        )
    end else begin : g_no_lane2
        assign w2_act_v = 1'b0; assign w2_pre_v = 1'b0; assign w2_load = 1'b0;
        assign w2_pick_pair = '0; assign w2_pick_act = 1'b0; assign w2_r_act = 1'b0;
        assign r2_valid = 1'b0; assign r2_bank = '0; assign r2_row = '0; assign r2_pre = 1'b0;
        assign w2_fire = 1'b0;  assign w2_hold = 1'b0;
        assign row2_act_o = 1'b0; assign row2_pre_o = 1'b0;
    end endgenerate
    assign row2_bank_o = r2_bank;
    assign row2_row_o  = r2_row;

    // ---- output register ----------------------------------------------------
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_dir_rr <= 1'b0;
        else if (w_fire_out && (r_do_rd || r_do_wr || r_do_act || r_do_pre))
            r_dir_rr <= ~r_dir_rr;
    )

    // TASK-045 alternation state: what the output register last ACCEPTED (a
    // held pick repeats its classification, so acceptance, not fire, is the
    // event). Refresh / maintenance grants leave it alone.
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_last_was_col <= 1'b0;
        else if (w_out_ready && w_valid && (w_do_rd || w_do_wr || w_do_act || w_do_pre))
            r_last_was_col <= (w_do_rd || w_do_wr);
    )

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_pick_valid <= 1'b0;
            r_do_act <= 1'b0; r_do_rd <= 1'b0; r_do_wr <= 1'b0; r_do_pre <= 1'b0; r_do_to_pre <= 1'b0;
            r_grant  <= 1'b0; r_maint_grant <= 1'b0; r_zq_grant <= 1'b0; r_wr_commit <= 1'b0; r_rd_issue <= 1'b0;
            r_cmd_extra <= '0;
        end else if (w_out_ready) begin
            r_pick_valid  <= w_valid;
            r_op          <= w_op;
            r_bank        <= w_bank;
            r_row         <= w_row;
            r_col_out     <= w_col;
            r_ap_out      <= w_ap_out;
            r_do_act      <= w_do_act;
            r_do_rd       <= w_do_rd;
            r_do_wr       <= w_do_wr;
            r_do_pre      <= w_do_pre;
            r_do_to_pre   <= w_do_to_pre;
            r_grant       <= w_grant;
            r_maint_grant <= w_maint_grant;
            r_zq_grant    <= w_zq_grant;
            r_cmd_extra   <= w_maint_grant ? maint_extra_i : '0;
            r_wr_commit   <= w_wr_commit;
            r_commit_slot <= w_commit_slot;
            r_rd_issue    <= w_rd_issue;
            r_issue_slot  <= w_issue_slot;
        end
    )

    // ---- command push outputs ----------------------------------------------
    // GATED BY w_out_safe (pumice BUG-003). w_out_reject above makes w_out_ready
    // true so an unsafe pick is OVERWRITTEN next cycle, and the comment there
    // calls that "dropping". It was not dropping anything: cmd_valid_o was
    // r_pick_valid unconditionally, so while the unsafe pick sat in the output
    // register the FIFO accepted it (w_write = wr_valid && wr_ready) and the
    // DRAM executed it -- and because w_fire_out DOES include w_out_safe, evt_*_o
    // never strobed, so the bank timers and the guard chains never learned the
    // command had been issued. The controller's model and the DRAM diverged,
    // silently, in the one direction that matters.
    //
    // Measured at the macro level (test_pumice_scheduler_plane.py,
    // cocotb_test_timeout_pre_vs_pending_column) under the BOARD config, open
    // page + background timeout PRE, TR=2: 465 pushes, 9 with w_out_safe==0, all
    // 9 column RDs to a bank whose row the timeout PRE had just closed, and
    // exactly those 9 were the illegal column ops the JEDEC replay flagged (1:1,
    // no others). Both baselines -- open page with the timeout off, and static
    // close -- had 0 unsafe pushes and 0 illegal ops. The gate was never the
    // problem; it caught all nine. The drop simply did not exist.
    //
    // With this gate, w_fire_out == cmd_valid_o && cmd_ready_i identically, so
    // the fire IS the push by construction and the two cannot diverge again.
    // Retracting valid is safe here: gaxi_fifo_sync drives wr_ready from a
    // REGISTERED !r_wr_full (no combinational path back to wr_valid, so no loop)
    // and pushes only on wr_valid && wr_ready.
    assign cmd_valid_o = r_pick_valid && w_out_safe;
    assign cmd_timeout_pre_o = r_do_pre && r_do_to_pre;
    // CLOSE_ON_DRAIN: the fire-stage qualifier downgrades a candidate
    // auto-precharge to a plain column op when a same-row sibling is still
    // live in the pool -- the emitted op and the AP bit must follow the
    // QUALIFIED decision, never the registered candidate.
    assign cmd_op_o    = r_do_rd ? (w_ap_fire ? OP_RDA : OP_RD)
                       : r_do_wr ? (w_ap_fire ? OP_WRA : OP_WR) : r_op;
    assign cmd_rank_o  = RKW'(RK0);
    assign cmd_bank_o  = r_bank;
    assign cmd_row_o   = r_row;
    assign cmd_col_o   = r_col_out;
    assign cmd_ap_o    = w_ap_fire;
    assign cmd_extra_o = r_cmd_extra;

    // ---- event strobes -----------------------------------------------------
    assign evt_act_o = w_fire_out && r_do_act;
    assign evt_rd_o  = w_fire_out && r_do_rd;
    assign evt_wr_o  = w_fire_out && r_do_wr;
    assign evt_pre_o = w_fire_out && r_do_pre;
    assign evt_ap_o  = w_ap_fire;
    assign evt_rank_o = RKW'(RK0);
    assign evt_bank_o = r_bank;
    assign evt_row_o  = r_row;

    // ---- CAM commit / issue / refresh grant / maintenance grant ------------
    assign wr_commit_valid_o = w_fire_out && r_wr_commit;
    assign wr_commit_slot_o  = r_commit_slot;
    assign rd_issue_valid_o  = w_fire_out && r_rd_issue;
    assign rd_issue_slot_o   = r_issue_slot;
    assign refresh_grant_o   = w_fire_out && r_grant;
    assign zq_grant_o        = HAS_ZQ ? (w_fire_out && r_zq_grant) : 1'b0;
    assign maint_grant_o     = w_fire_out && r_maint_grant;

    // ---- guard update -------------------------------------------------------
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_guard0 <= '0;
            r_guard1 <= '0;
            r_ap_closing <= '0;
            r_pre_closing <= '0; r_actsh_vld <= '0; r_actg0 <= '0; r_actg1 <= '0;
            for (int b = 0; b < NUM_BANKS; b++) r_actsh_row[b] <= '0;
            r_wrfire0 <= 1'b0; r_wrfire1 <= 1'b0;
            r_rdfire0 <= 1'b0; r_rdfire1 <= 1'b0;
            r_apguard0 <= '0;  r_apguard1 <= '0;
            r_preguard0 <= '0; r_preguard1 <= '0; r_preguard2 <= '0;
        end else begin
            r_guard1 <= r_guard0;
            r_ap_closing <= w_ap_fire_bank | (r_ap_closing & r_bank_row_active[RK0]);
            // DUAL_ISSUE: a lane-2 fire (w2_fire, always another bank than a
            // main-lane fire in the same cycle) feeds every fired-command guard
            // the main lane's ACT / PRE fires do.
            r_guard0 <= ((w_fire_out && (r_do_act || r_do_pre || r_do_rd || r_do_wr))
                         ? (NUM_BANKS'(1) << r_bank) : '0)
                      | (w2_fire ? (NUM_BANKS'(1) << r2_bank) : '0);
            // TASK-044 forward paths
            r_pre_closing <= ((w_fire_out && r_do_pre) ? (NUM_BANKS'(1) << r_bank) : '0)
                           | (row2_pre_o ? (NUM_BANKS'(1) << r2_bank) : '0)
                           | (r_pre_closing & r_bank_row_active[RK0]);
            r_actsh_vld   <= ((w_fire_out && r_do_act) ? (NUM_BANKS'(1) << r_bank) : '0)
                           | (row2_act_o ? (NUM_BANKS'(1) << r2_bank) : '0);
            if (w_fire_out && r_do_act) r_actsh_row[r_bank] <= r_row;
            if (row2_act_o)             r_actsh_row[r2_bank] <= r2_row;
            r_actg1 <= r_actg0;
            r_actg0 <= ((w_fire_out && r_do_act) ? (NUM_BANKS'(1) << r_bank) : '0)
                     | (row2_act_o ? (NUM_BANKS'(1) << r2_bank) : '0);
            r_preguard2 <= r_preguard1;
            r_preguard1 <= r_preguard0;
            r_preguard0 <= ((w_fire_out && r_do_pre) ? (NUM_BANKS'(1) << r_bank) : '0)
                         | (row2_pre_o ? (NUM_BANKS'(1) << r2_bank) : '0);
            r_wrfire1 <= r_wrfire0;
            r_wrfire0 <= w_fire_out && r_do_wr;
            r_rdfire1 <= r_rdfire0;
            r_rdfire0 <= w_fire_out && r_do_rd;
            r_apguard1 <= r_apguard0;
            r_apguard0 <= '0;
            if (w_fire_out && (r_do_rd || r_do_wr) && w_ap_fire)
                r_apguard0 <= (NUM_BANKS'(1) << r_bank);
        end
    )

    // ---- tRFC recovery counter ---------------------------------------------
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_rfc_cnt <= '0;
        end else if (w_fire_out && r_grant) begin
            r_rfc_cnt <= (r_op == OP_REFPB && t_rfc_pb_i != 8'd0)
                       ? {8'h0, t_rfc_pb_i} : t_rfc_i;
        end else if (w_rfc_busy) begin
            r_rfc_cnt <= r_rfc_cnt - 16'd1;
        end
    )
    // REF_EARLY thresholds, registered from the counter's next value
    generate if (REF_EARLY || RUNTIME_POLICY_KNOBS) begin : g_rfc_thr
        logic [15:0] w_rfc_nxt;
        assign w_rfc_nxt = (w_fire_out && r_grant)
                         ? ((r_op == OP_REFPB && t_rfc_pb_i != 8'd0) ? {8'h0, t_rfc_pb_i}
                                                                       : t_rfc_i)
                         : w_rfc_busy ? (r_rfc_cnt - 16'd1) : r_rfc_cnt;
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_rfc_gt1 <= 1'b0; r_rfc_gt2 <= 1'b0; r_rfc_gt3 <= 1'b0;
            end else begin
                r_rfc_gt1 <= (w_rfc_nxt > 16'd1);
                r_rfc_gt2 <= (w_rfc_nxt > 16'd2);
                r_rfc_gt3 <= (w_rfc_nxt > 16'd3);
            end
        )
    end else begin : g_no_rfc_thr
        assign r_rfc_gt1 = 1'b0; assign r_rfc_gt2 = 1'b0; assign r_rfc_gt3 = 1'b0;
    end endgenerate

    // ---- tZQCS block counter ------------------------------------------------
    // Load on a FIRED ZQCS, count down to 0. Keyed on r_zq_grant, not r_grant,
    // so a refresh does not load it and a calibration does not load the tRFC
    // counter. The two windows are independent and both are honoured, but by
    // DIFFERENT mechanisms: w_zq_safe carries an explicit !w_rfc_busy term,
    // while a refresh is kept out of the tZQCS window by the cone's priority-2
    // block, not by a term on w_ref_safe. Do not "tidy" that into a symmetric
    // pair of terms -- w_ref_safe feeds the pick cone that once missed 75 MHz by
    // 21 ps, and the block already holds.
    generate if (HAS_ZQ) begin : g_zqcs_cnt
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_zqcs_cnt <= '0;
            end else if (w_fire_out && r_zq_grant) begin
                r_zqcs_cnt <= t_zqcs_i;
            end else if (w_zq_busy) begin
                r_zqcs_cnt <= r_zqcs_cnt - 16'd1;
            end
        )
    end else begin : g_no_zqcs_cnt
        assign r_zqcs_cnt = 16'd0;
    end endgenerate

    // ---- L/S group drivers --------------------------------------------------
    assign w_pick_group = (NUM_BG > 1) ? r_bank[BKW-1 -: BGW_EFF] : '0;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_last_col_bg <= '0;
            r_last_act_bg <= '0;
        end else begin
            if (w_rd_col_fire || w_wr_col_fire) r_last_col_bg <= w_pick_group;
            if (w_fire_out && r_do_act)         r_last_act_bg <= w_pick_group;
        end
    )

    // Degenerates correctly at NUM_BG==1: w_pick_group/r_last_*_bg are both
    // zero, so the same-group term is true and the long window governs.
    assign w_tccd_ls_ok = (w_pick_group != r_last_col_bg) || tccd_l_ok_i;
    assign w_trrd_ls_ok = (w_pick_group != r_last_act_bg) || trrd_l_ok_i;
    assign pick_group_o = w_pick_group;

endmodule : mc_cmd_arb_frfcfs

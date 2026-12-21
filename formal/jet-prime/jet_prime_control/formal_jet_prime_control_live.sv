// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for jet_prime_control (yosys-compatible) -- LIVENESS.
// Run with: sby jet_prime_control_live.sby
//
// Task 11 (jet MAS ch05/01): the J5/J6 deadlock corner, proven at the tiny
// geometry (SETS=16 / WAYS=2 / MSHR_COUNT=2 / VICTIM_DEPTH=2):
//   L1 oldest-entry progress: every allocated MSHR entry retires within a
//      fixed bound of its alloc (fair fill completion in any order + a bounded
//      commit pipeline = the oldest entry first);
//   L2 drain progress: a valid WB entry BRESP-retires within a fixed
//      bound;
//   L3 snoop progress: a presented snoop is granted within a fixed bound
//      (the sn_safe_o hold-off windows are all bounded);
//   L4 bounded hold-off: while the single-outstanding upgrade (CU) is in
//      flight, snoop service to its line is granted within a fixed bound
//      (the anti-livelock window: the CU-completion grant cycle plus the
//      commit window, never event-dependent);
//   L5 the composed corner: MSHR-full && WB-full && a snoop waiting ==>
//      a progress event (fill beat / fill done / capture beat / drain
//      start / BRESP / commit advance / deposit / retire / snoop grant)
//      within a fixed bound.
//
// Why a separate wrapper: the bounded-progress claims quantify over ALL
// tag-array behaviors, so the tag reads are free environment inputs here
// (top-level inputs are anyseq) -- the strongest abstraction, and it
// removes the behavioral tag model whose SMT store chains make deep BMC
// expensive (the amber Task 13 split).  Every classify outcome remains
// reachable because the free tag data makes every hit/miss/dirty-victim
// combination available at every cycle.  The real jet_prime_mshr /
// jet_prime_wb_buffer / jet_prime_rsp_seq leaves stay in the composition: the corner
// is defined by their full flags, and progress is their events.
//
// Bounds (TASK-003, 2026-11-20): every bound is a sum of the environment's
// own constants and the control's fixed commit/service lengths, written
// out where it is asserted (L1, L3); the margins are stated.  Before this
// the two end-to-end bounds were 128, a round number that forced a BMC
// depth of 192 the step-5 control could not finish in a day.  At 80 the
// prove at depth 112 PASSES in 1:07 on the TASK-002 flat (the 128 bounds
// took the step-5 flat past 15 h to step 123 without finishing: refuting
// "a counter reaches 128 in 120 steps" is a counting argument, which
// resolution does exponentially badly; refuting "an entry waits 80" is
// answered by the design's retire chain).  Mutations, one per re-derived
// bound, each on a scratch copy of the flat:
//   M1 the CU commit holds C_CU_MERGE 24 extra cycles (the age chain
//      68 -> 92): FAIL ap_age0 at step 99 in 0:23 -- past 80, under the
//      old 128, which would have passed it;
//   M2 the J6 throttle without its sn_want_i term (the historical L3
//      counterexample): FAIL ap_snoop_progress at step 100 in 0:10.
// Covers 7 of 7 on the same flat (0:49; the deep ages at steps 60/61).
//
// Assumption inventory: identical to the safety wrapper's environment
// table (see formal_jet_prime_control.sv): house reset; the exact jet_prime_top
// launch-gate accept rule; several fills in flight (one read ID per
// entry), beats in flight / in order / after the AR, done with or after
// the 8th beat (none for a CU) naming the entry, AR within 4 cycles of
// the accept and done within 24; PassDirty only on an RNSD done; drain
// done only while outstanding and within 10 cycles; CD stall at most 1
// cycle; the snoop peer holds want/addr/type until the grant and
// presents only legal snoop types.  Bounds are generous on purpose (the
// honest worst case uses roughly half); a FAIL means the RTL can
// actually be starved/stuck, and the cover statements below witness that
// the waits the bounds tolerate really do occur (a proof over
// unreachable states would be vacuous).

module formal_jet_prime_control_live (
    input  logic        clk,
    input  logic        rst_n,

    // tag-array lookups (free: every hit/miss/dirty-victim outcome is
    // possible at every cycle -- liveness quantifies over all of them)
    input  logic [1:0][24:0] tag_a_tag_state,
    input  logic [1:0][24:0] tag_b_tag_state,

    // CPU frontend (free environment)
    input  logic        lkup_valid,
    input  logic [31:0] lkup_addr,
    input  logic        lkup_we,
    input  logic [7:0]  lkup_be,

    // replacement engine (free)
    input  logic        repl_victim_way,

    // snoop peer (free want; the shim presents when the DUT is safe)
    input  logic        sn_want,
    input  logic [31:0] sn_addr,
    input  logic [2:0]  sn_type,
    input  logic        sn_cdready,

    // response frontend (free)
    input  logic        rsp_ready,

    // fill engine (free with the launch-adapter contract)
    input  logic        fill_accept,
    input  logic        fill_pass_dirty,
    input  logic        fill_beat_valid,
    input  logic        fill_beat_idx,
    input  logic [2:0]  fill_beat_num,
    input  logic        fill_done,
    input  logic        fill_done_idx,
    input  logic [1:0]  fill_done_cls,
    input  logic        fill_ar_done,
    input  logic        fill_ar_done_idx,

    // drain engine (free, fair)
    input  logic        drain_done,

    // data-array read data (free)
    input  logic [63:0] dat_a_rdata,
    input  logic [63:0] dat_b_rdata
);

    localparam SETS   = 16;
    localparam WAYS   = 2;
    localparam LINE_W = 26;

    localparam [1:0] CLS_RNSD = 2'b00;
    localparam [1:0] CLS_CU   = 2'b10;
    localparam [3:0] C_IDLE = 4'd0;

    // ------------------------------------------------------------------
    // DUT outputs
    // ------------------------------------------------------------------
    logic        dut_init_busy;
    logic        dut_lkup_ready;
    logic        dut_lkup_merge;
    logic        dut_lkup_miss_alloc;
    logic        dut_lkup_upgrade;
    logic        dut_lkup_stall;
    logic [2:0]  dut_stall_reason;
    logic        dut_wr_yield;
    logic        dut_cap_busy;
    logic [3:0]  dut_cap_set;      // the capture's (set, way): the engine's beat hold key
    logic        dut_cap_way;
    logic        dut_tag_req;
    logic        dut_cpl_valid;
    logic [1:0]  dut_cpl_tag;
    logic [63:0] dut_cpl_data;
    logic [3:0]  dut_tag_a_set;
    logic        dut_tag_a_wr_en;
    logic [1:0]  dut_tag_a_wr_way;
    logic [3:0]  dut_tag_a_wr_set;
    logic [24:0] dut_tag_a_wr_ts;
    logic        dut_tag_b_req;
    logic [3:0]  dut_tag_b_set;
    logic        dut_mshr_alloc;
    logic [25:0] dut_alloc_line;
    logic [3:0]  dut_alloc_set;
    logic [1:0]  dut_alloc_cls;
    logic        dut_alloc_install;
    logic        dut_alloc_vway;
    logic        dut_alloc_wb_slot;
    logic        dut_alloc_wb_valid;
    logic [1:0]  dut_alloc_seq;
    logic [25:0] dut_lkup_line;
    logic        dut_cpl_idx;
    logic        dut_mshr_merge;
    logic        dut_mshr_merge_idx;
    logic [1:0]  dut_mshr_merge_seq;
    logic        dut_mshr_beat;
    logic        dut_mshr_beat_idx;
    logic [2:0]  dut_mshr_beat_num;
    logic        dut_mshr_retire;
    logic        dut_mshr_retire_idx;
    logic        dut_wb_cap;
    logic [25:0] dut_wb_cap_line;
    logic        dut_wb_cap_beat;
    logic [63:0] dut_wb_cap_beat_data;
    logic [25:0] dut_wb_sn_line;
    logic [1:0]  dut_wb_sn_eff;
    logic        dut_drain_start;
    logic [25:0] dut_mshr_sn_line;
    logic        dut_mshr_sn_eff;
    logic        dut_mshr_sn_eff_idx;
    logic [1:0]  dut_mshr_sn_eff_value;
    logic        dut_sn_ready;
    logic        dut_sn_safe;
    logic [4:0]  dut_sn_crresp;
    logic [63:0] dut_sn_cddata;
    logic        dut_sn_cdlast;
    logic        dut_sn_cdvalid;
    logic        dut_fill_start;
    logic [31:0] dut_fill_addr;
    logic [1:0]  dut_fill_cls;
    logic        dut_fill_idx;
    logic [3:0]  dut_fill_set;
    logic        dut_fill_way;
    logic        dut_cmt_busy;
    logic        dut_ctrl_error;

    // exposed internals (jet_prime_control_live.sby `expose`)
    logic [3:0]  obs_cmt_state;
    logic [1:0]  obs_sn_state;
    logic [1:0]  obs_sn_src;
    logic        obs_sn_allb;
    logic        obs_upgr_valid;
    logic [25:0] obs_upgr_line;
    logic [3:0]  obs_upgr_set;
    logic        obs_upgr_way;
    logic        obs_upgr_killed;
    logic        obs_fill_pend;
    logic        obs_fill_idx;
    logic [1:0]  obs_ar_done;
    logic [1:0]  obs_claim_vld;
    logic [2:0]  obs_fq_cnt;
    logic        obs_src_wb;
    logic        obs_src_mshr;
    logic        obs_src_array;
    logic [2:0]  obs_sn_ref;
    logic        obs_sn_deliver;
    logic        obs_mshr_pre_ar;

    // leaf wiring
    logic        mshr_alloc_gnt;
    logic        mshr_alloc_idx;
    logic        mshr_full;
    logic        mshr_set_full;
    logic        mshr_lkup_reg_match;
    logic        mshr_lkup_reg_match_idx;
    logic [1:0]  mshr_lkup_reg_match_cls;
    logic        mshr_sn_match;
    logic        mshr_sn_match_idx;
    logic [7:0]  mshr_sn_beats;
    logic        mshr_sn_install;
    logic [25:0] mshr_cpl_line;
    logic [1:0]  mshr_cpl_pend_eff;
    logic [3:0]  mshr_cpl_merge_seqs;
    logic [1:0]  mshr_cpl_merge_count;
    logic        mshr_ev_alloc;
    logic        mshr_ev_retire;
    logic        mshr_ev_retire_idx;

    logic        wb_cap_gnt;
    logic        wb_cap_slot;
    logic        wb_full;
    logic        wb_drain_valid;
    logic        wb_sn_hit;
    logic        wb_sn_passed;
    logic        wb_sn_head;
    logic        wb_sn_match_idx;
    logic        wb_sn_lock;
    logic        wb_sn_rd_slot;
    logic [2:0]  wb_sn_rd_beat;
    logic [63:0] wb_sn_rd_data;
    logic        wb_sn_bresp_cycle;

    logic        seq_tag_gnt;
    logic [1:0]  seq_tag;

    // ------------------------------------------------------------------
    // Snoop transport shim: present exactly while the DUT is safe.  The
    // free want line also drives the DUT's sn_want_i (the fixed J6
    // fairness rule: a WAITING snoop throttles new CPU accepts, so the
    // safe window always opens -- L3's bound is now the pipe drain)
    // ------------------------------------------------------------------
    wire w_sn_req = sn_want & dut_sn_safe;
    wire w_sn_gnt = w_sn_req & dut_sn_ready;

    // ------------------------------------------------------------------
    // DUT
    // ------------------------------------------------------------------
    jet_prime_control dut (
        .clk                     (clk),
        .rst_n                   (rst_n),
        .init_busy_o             (dut_init_busy),
        .lkup_valid_i            (lkup_valid),
        .lkup_addr_i             (lkup_addr),
        .lkup_we_i               (lkup_we),
        .lkup_be_i               (lkup_be),
        .lkup_wdata_i            (64'd0),
        .lkup_ready_o            (dut_lkup_ready),
        .lkup_hit_o              (),
        .lkup_merge_o            (dut_lkup_merge),
        .lkup_miss_alloc_o       (dut_lkup_miss_alloc),
        .lkup_upgrade_o          (dut_lkup_upgrade),
        .lkup_stall_o            (dut_lkup_stall),
        .lkup_stall_reason_o     (dut_stall_reason),
        .lkup_wr_yield_o         (dut_wr_yield),
        .cap_busy_o              (dut_cap_busy),
        .cap_set_o               (dut_cap_set),
        .cap_way_o               (dut_cap_way),
        .tag_req_o               (dut_tag_req),
        .tag_gnt_i               (seq_tag_gnt),
        .tag_i                   (seq_tag),
        .cpl_valid_o             (dut_cpl_valid),
        .cpl_tag_o               (dut_cpl_tag),
        .cpl_data_o              (dut_cpl_data),
        .tag_a_set_o             (dut_tag_a_set),
        .tag_a_tag_state_i       (tag_a_tag_state),
        .tag_a_wr_en_o           (dut_tag_a_wr_en),
        .tag_a_wr_way_onehot_o   (dut_tag_a_wr_way),
        .tag_a_wr_set_o          (dut_tag_a_wr_set),
        .tag_a_wr_tag_state_o    (dut_tag_a_wr_ts),
        .dat_a_addr_o            (),
        .dat_a_way_o             (),
        .dat_a_rdata_i           (dat_a_rdata),
        .dat_a_wr_en_o           (),
        .dat_a_wr_way_onehot_o   (),
        .dat_a_wr_addr_o         (),
        .dat_a_wr_wdata_o        (),
        .dat_a_wr_be_o           (),
        .dat_b_addr_o            (),
        .dat_b_way_o             (),
        .dat_b_rdata_i           (dat_b_rdata),
        .repl_req_o              (),
        .repl_set_o              (),
        .repl_victim_way_i       (repl_victim_way),
        .repl_hit_o              (),
        .repl_update_o           (),
        .repl_hit_way_o          (),
        .mshr_alloc_o            (dut_mshr_alloc),
        .mshr_alloc_line_o       (dut_alloc_line),
        .mshr_alloc_set_o        (dut_alloc_set),
        .mshr_alloc_cls_o        (dut_alloc_cls),
        .mshr_alloc_install_o    (dut_alloc_install),
        .mshr_alloc_victim_way_o (dut_alloc_vway),
        .mshr_alloc_wb_slot_o    (dut_alloc_wb_slot),
        .mshr_alloc_wb_valid_o   (dut_alloc_wb_valid),
        .mshr_alloc_seq_o        (dut_alloc_seq),
        .mshr_alloc_gnt_i        (mshr_alloc_gnt),
        .mshr_alloc_idx_i        (mshr_alloc_idx),
        .mshr_full_i             (mshr_full),
        .mshr_set_full_i         (mshr_set_full),
        .mshr_lkup_line_o        (dut_lkup_line),
        .mshr_lkup_reg_match_i   (mshr_lkup_reg_match),
        .mshr_lkup_reg_match_idx_i(mshr_lkup_reg_match_idx),
        .mshr_lkup_reg_match_cls_i(mshr_lkup_reg_match_cls),
        .mshr_cpl_idx_o          (dut_cpl_idx),
        .mshr_cpl_merge_count_i  (mshr_cpl_merge_count),
        .mshr_cpl_line_i         (mshr_cpl_line),
        .mshr_cpl_pend_eff_i     (mshr_cpl_pend_eff),
        .mshr_cpl_merge_seqs_i   (mshr_cpl_merge_seqs),
        .mshr_merge_o            (dut_mshr_merge),
        .mshr_merge_idx_o        (dut_mshr_merge_idx),
        .mshr_merge_seq_o        (dut_mshr_merge_seq),
        .mshr_beat_o             (dut_mshr_beat),
        .mshr_beat_idx_o         (dut_mshr_beat_idx),
        .mshr_beat_num_o         (dut_mshr_beat_num),
        .mshr_retire_o           (dut_mshr_retire),
        .mshr_retire_idx_o       (dut_mshr_retire_idx),
        .cu_done_o               (),
        .wb_cap_o                (dut_wb_cap),
        .wb_cap_line_o           (dut_wb_cap_line),
        .wb_cap_beat_o           (dut_wb_cap_beat),
        .wb_cap_beat_data_o      (dut_wb_cap_beat_data),
        .wb_cap_gnt_i            (wb_cap_gnt),
        .wb_cap_slot_i           (wb_cap_slot),
        .wb_full_i               (wb_full),
        .wb_sn_line_o            (dut_wb_sn_line),
        .wb_sn_hit_i             (wb_sn_hit),
        .wb_sn_passed_i          (wb_sn_passed),
        .wb_sn_head_i            (wb_sn_head),
        .wb_sn_eff_o             (dut_wb_sn_eff),
        .wb_sn_match_idx_i       (wb_sn_match_idx),
        .wb_sn_lock_o            (wb_sn_lock),
        .wb_sn_rd_slot_o         (wb_sn_rd_slot),
        .wb_sn_rd_beat_o         (wb_sn_rd_beat),
        .wb_sn_rd_data_i         (wb_sn_rd_data),
        .wb_sn_bresp_cycle_i     (wb_sn_bresp_cycle),
        .wb_drain_valid_i        (wb_drain_valid),
        .drain_start_o           (dut_drain_start),
        .drain_done_i            (drain_done),
        .tag_b_req_o             (dut_tag_b_req),
        .tag_b_set_o             (dut_tag_b_set),
        .tag_b_tag_state_i       (tag_b_tag_state),
        .mshr_sn_line_o          (dut_mshr_sn_line),
        .mshr_sn_match_i         (mshr_sn_match),
        .mshr_sn_match_idx_i     (mshr_sn_match_idx),
        .mshr_sn_beats_rcvd_i    (mshr_sn_beats),
        .mshr_sn_install_i       (mshr_sn_install),
        .mshr_sn_eff_o           (dut_mshr_sn_eff),
        .mshr_sn_eff_idx_o       (dut_mshr_sn_eff_idx),
        .mshr_sn_eff_value_o     (dut_mshr_sn_eff_value),
        .sn_req_i                (w_sn_req),
        .sn_want_i               (sn_want),
        .sn_addr_i               (sn_addr),
        .sn_type_i               (sn_type),
        .sn_ready_o              (dut_sn_ready),
        .sn_safe_o               (dut_sn_safe),
        .sn_crresp_o             (dut_sn_crresp),
        .sn_cddata_o             (dut_sn_cddata),
        .sn_cdlast_o             (dut_sn_cdlast),
        .sn_cdvalid_o            (dut_sn_cdvalid),
        .sn_cdready_i            (sn_cdready),
        .fill_start_o            (dut_fill_start),
        .fill_addr_o             (dut_fill_addr),
        .fill_cls_o              (dut_fill_cls),
        .fill_idx_o              (dut_fill_idx),
        .fill_set_o              (dut_fill_set),
        .fill_way_o              (dut_fill_way),
        .fill_accept_i           (fill_accept),
        .fill_beat_valid_i       (fill_beat_valid),
        .fill_beat_idx_i         (fill_beat_idx),
        .fill_beat_num_i         (fill_beat_num),
        .fill_done_i             (fill_done),
        .fill_done_idx_i         (fill_done_idx),
        .fill_done_cls_i         (fill_done_cls),
        .fill_cu_done_i          (fill_done && (fill_done_cls == CLS_CU)),   // the fill stage's contract
        .fill_pass_dirty_i       (fill_pass_dirty),
        .fill_ar_done_i          (fill_ar_done),
        .fill_ar_done_idx_i      (fill_ar_done_idx),
        .cmt_busy_o              (dut_cmt_busy),
        .ctrl_error_o            (dut_ctrl_error),
        .r_cmt_state             (obs_cmt_state),
        .r_sn_state              (obs_sn_state),
        .r_sn_src                (obs_sn_src),
        .r_sn_allb               (obs_sn_allb),
        .r_upgr_valid            (obs_upgr_valid),
        .r_upgr_line             (obs_upgr_line),
        .r_upgr_set              (obs_upgr_set),
        .r_upgr_way              (obs_upgr_way),
        .r_upgr_killed           (obs_upgr_killed),
        .r_fill_pend             (obs_fill_pend),
        .r_fill_idx              (obs_fill_idx),
        .r_ar_done               (obs_ar_done),
        .r_claim_vld             (obs_claim_vld),
        .r_fq_cnt                (obs_fq_cnt),
        .w_src_wb                (obs_src_wb),
        .w_src_mshr              (obs_src_mshr),
        .w_src_array             (obs_src_array),
        .w_sn_ref                (obs_sn_ref),
        .w_sn_deliver            (obs_sn_deliver),
        .w_mshr_pre_ar           (obs_mshr_pre_ar)
    );

    // ------------------------------------------------------------------
    // Real leaf blocks
    // ------------------------------------------------------------------
    jet_prime_mshr #(
        .MSHR_COUNT   (2),
        .SETS         (SETS),
        .WAYS         (WAYS),
        .LINE_W       (LINE_W),
        .SEQ_W        (2),
        .VICTIM_DEPTH (2)
    ) mshr (
        .clk                 (clk),
        .rst_n               (rst_n),
        .alloc_i             (dut_mshr_alloc),
        .alloc_line_i        (dut_alloc_line),
        .alloc_set_i         (dut_alloc_set),
        .alloc_cls_i         (dut_alloc_cls),
        .alloc_install_i     (dut_alloc_install),
        .alloc_victim_way_i  (dut_alloc_vway),
        .alloc_wb_slot_i     (dut_alloc_wb_slot),
        .alloc_wb_valid_i    (dut_alloc_wb_valid),
        .alloc_seq_i         (dut_alloc_seq),
        .alloc_gnt_o         (mshr_alloc_gnt),
        .alloc_idx_o         (mshr_alloc_idx),
        .full_o              (mshr_full),
        .set_full_o          (mshr_set_full),
        .lkup_line_i         (dut_lkup_line),
        .lkup_match_o        (),
        .lkup_reg_match_o    (mshr_lkup_reg_match),
        .lkup_reg_match_idx_o(mshr_lkup_reg_match_idx),
        .lkup_reg_match_cls_o(mshr_lkup_reg_match_cls),
        .lkup_match_idx_o    (),
        .lkup_match_cls_o    (),
        .sn_line_i           (dut_mshr_sn_line),
        .sn_match_o          (mshr_sn_match),
        .sn_match_idx_o      (mshr_sn_match_idx),
        .sn_beats_rcvd_o     (mshr_sn_beats),
        .sn_install_o        (mshr_sn_install),
        .merge_i             (dut_mshr_merge),
        .merge_idx_i         (dut_mshr_merge_idx),
        .merge_seq_i         (dut_mshr_merge_seq),
        .beat_i              (dut_mshr_beat),
        .beat_idx_i          (dut_mshr_beat_idx),
        .beat_num_i          (dut_mshr_beat_num),
        .sn_eff_i            (dut_mshr_sn_eff),
        .sn_eff_idx_i        (dut_mshr_sn_eff_idx),
        .sn_eff_value_i      (dut_mshr_sn_eff_value),
        .retire_i            (dut_mshr_retire),
        .retire_idx_i        (dut_mshr_retire_idx),
        .cpl_idx_i           (dut_cpl_idx),
        .cpl_line_o          (mshr_cpl_line),
        .cpl_install_o       (),
        .cpl_pend_eff_o      (mshr_cpl_pend_eff),
        .cpl_merge_seqs_o    (mshr_cpl_merge_seqs),
        .cpl_merge_count_o   (mshr_cpl_merge_count),
        .cpl_wb_slot_o       (),
        .cpl_wb_valid_o      (),
        .occupancy_o         (),
        .alloc_o             (mshr_ev_alloc),
        .alloc_set_o         (),
        .alloc_cls_o         (),
        .merge_o             (),
        .merge_idx_o         (),
        .merge_depth_o       (),
        .retire_o            (mshr_ev_retire),
        .retire_idx_o        (mshr_ev_retire_idx)
    );

    jet_prime_wb_buffer #(
        .VICTIM_DEPTH (2),
        .LINE_W       (LINE_W),
        .ADDR_WIDTH   (32),
        .LINE_BYTES   (64),
        .BUS_WIDTH    (64)
    ) wb (
        .clk             (clk),
        .rst_n           (rst_n),
        .cap_i           (dut_wb_cap),
        .cap_line_i      (dut_wb_cap_line),
        .cap_beat_i      (dut_wb_cap_beat),
        .cap_beat_data_i (dut_wb_cap_beat_data),
        .cap_gnt_o       (wb_cap_gnt),
        .cap_slot_o      (wb_cap_slot),
        .wb_full_o       (wb_full),
        .drain_valid_o   (wb_drain_valid),
        .drain_addr_o    (),
        .drain_beat_idx_i (3'd0),
        .drain_beat_data_o(),
        .drain_start_i   (dut_drain_start),
        .drain_done_i    (drain_done),
        .sn_line_i       (dut_wb_sn_line),
        .sn_hit_o        (wb_sn_hit),
        .sn_passed_o     (wb_sn_passed),
        .sn_head_o       (wb_sn_head),
        .sn_match_idx_o  (wb_sn_match_idx),
        .sn_lock_i       (wb_sn_lock),
        .sn_rd_slot_i    (wb_sn_rd_slot),
        .sn_rd_beat_i    (wb_sn_rd_beat),
        .sn_rd_data_o    (wb_sn_rd_data),
        .sn_bresp_cycle_o(wb_sn_bresp_cycle),
        .sn_eff_i        (dut_wb_sn_eff),
        .wb_occupancy_o  ()
    );

    jet_prime_rsp_seq #(
        .RSP_DEPTH (4),
        .BUS_WIDTH (64),
        .SEQ_W     (2)
    ) rsp (
        .clk        (clk),
        .rst_n      (rst_n),
        .tag_req_i  (dut_tag_req),
        .tag_gnt_o  (seq_tag_gnt),
        .tag_o      (seq_tag),
        .cpl_i      (dut_cpl_valid),
        .cpl_tag_i  (dut_cpl_tag),
        .cpl_data_i (dut_cpl_data),
        .rsp_valid_o(),
        .rsp_data_o (),
        .rsp_ready_i(rsp_ready)
    );

    // ------------------------------------------------------------------
    // House reset protocol
    // ------------------------------------------------------------------
    reg [7:0] f_past_valid = 0;
    always @(posedge clk)
        f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);

    initial assume (!rst_n);
    always @(posedge clk) begin
        if (f_past_valid >= 2) assume (rst_n);
    end

    // ------------------------------------------------------------------
    // Environment model (identical table to the safety wrapper)
    // ------------------------------------------------------------------
    localparam SL_CU = 2'd2;
    reg [2:0]  r_sl_busy;          // accepted, not done
    reg [2:0]  r_sl_ar;            // memory-side AR handshake seen
    reg [1:0]  r_sl_cls  [3];
    reg [3:0]  r_sl_beats [3];     // beats presented so far
    reg [4:0]  r_sl_age  [3];      // cycles since the accept (saturating)

    wire [1:0] w_launch_sl = (dut_fill_cls == CLS_CU) ? SL_CU
                                                      : {1'b0, dut_fill_idx};
    wire [1:0] w_done_sl   = (fill_done_cls == CLS_CU) ? SL_CU
                                                       : {1'b0, fill_done_idx};
    // the launch: accepted combinationally the cycle it is presented
    // (TASK-001 step 5: no launch gate -- the engine's AR register and
    // FILL_INFLIGHT room never hold a launch in this environment, a fast
    // transport).  The capture contract moved to the engine's beat side:
    // jet_prime_fill holds every beat for the (set, way) the capture is
    // reading, i.e. the capturing entry's own claim; the environment
    // models that hold by entry (r_cap_sl, the dirty-victim alloc's
    // index, held while dut_cap_busy).
    wire w_eng_acceptable = dut_fill_start;
    reg  r_cap_sl;
    always @(posedge clk) begin
        if (!rst_n)
            r_cap_sl <= 1'b0;
        else if (dut_mshr_alloc && dut_alloc_wb_valid)
            r_cap_sl <= mshr_alloc_idx;
    end

    integer sl;
    always @(posedge clk) begin
        if (!rst_n) begin
            r_sl_busy <= 3'b0;
            r_sl_ar   <= 3'b0;
            for (sl = 0; sl < 3; sl = sl + 1) begin
                r_sl_cls[sl]   <= CLS_RNSD;
                r_sl_beats[sl] <= 4'd0;
                r_sl_age[sl]   <= 5'd0;
            end
        end else begin
            for (sl = 0; sl < 3; sl = sl + 1) begin
                if (r_sl_busy[sl] && (r_sl_age[sl] != 5'h1F))
                    r_sl_age[sl] <= r_sl_age[sl] + 5'd1;
            end
            if (fill_beat_valid)
                r_sl_beats[fill_beat_idx] <= r_sl_beats[fill_beat_idx] + 4'd1;
            if (fill_ar_done)
                r_sl_ar[fill_ar_done_idx] <= 1'b1;
            if (fill_done)
                r_sl_busy[w_done_sl] <= 1'b0;
            if (fill_accept) begin
                r_sl_busy[w_launch_sl]  <= 1'b1;
                r_sl_ar[w_launch_sl]    <= 1'b0;
                r_sl_cls[w_launch_sl]   <= dut_fill_cls;
                r_sl_beats[w_launch_sl] <= 4'd0;
                r_sl_age[w_launch_sl]   <= 5'd0;
            end
        end
    end

    always @(posedge clk) begin
        if (rst_n) begin
            as_accept_exact: assume (fill_accept == w_eng_acceptable);
            // beats: only for an entry in flight, after its AR, in order,
            // at most FILL_BEATS of them (one beat a cycle, any slot)
            as_beat_busy: assume (!fill_beat_valid
                || (r_sl_busy[fill_beat_idx] && r_sl_ar[fill_beat_idx]
                    && (r_sl_beats[fill_beat_idx] < 4'd8)));
            // the capture contract (the engine's beat hold): no beat for
            // the entry whose victim is being captured
            as_beat_not_captured: assume (!fill_beat_valid
                || !dut_cap_busy || (fill_beat_idx != r_cap_sl));
            as_beat_num: assume (!fill_beat_valid
                || (fill_beat_num == r_sl_beats[fill_beat_idx][2:0]));
            // done: a slot in flight, its own class, after its AR; a data
            // fill with its 8th beat landed (or landing this cycle -- the
            // engine's own alignment), a CU with none
            as_done_busy: assume (!fill_done || r_sl_busy[w_done_sl]);
            as_done_cls:  assume (!fill_done
                || (fill_done_cls == r_sl_cls[w_done_sl]));
            as_done_ar:   assume (!fill_done || (fill_done_cls == CLS_CU)
                || r_sl_ar[w_done_sl]);
            as_done_beats: assume (!fill_done
                || ((fill_done_cls == CLS_CU)
                    ? (r_sl_beats[w_done_sl] == 4'd0)
                    : ((r_sl_beats[w_done_sl] == 4'd8)
                       || ((r_sl_beats[w_done_sl] == 4'd7) && fill_beat_valid
                           && (fill_beat_idx == fill_done_idx)))));
            // the AR: once per data fill, naming an entry in flight
            as_ar_scope: assume (!fill_ar_done
                || (r_sl_busy[{1'b0, fill_ar_done_idx}]
                    && !r_sl_ar[{1'b0, fill_ar_done_idx}]
                    && (r_sl_cls[{1'b0, fill_ar_done_idx}] != CLS_CU)));
            // fairness per slot: the AR within 4 cycles of the accept, the
            // done within 24 (three fills' bursts share one beat stream:
            // 8 + 8 + the CU's beat, plus the AR waits)
`ifndef F_RSTALL
            as_ar_fair0: assume (!r_sl_busy[0] || r_sl_ar[0]
                || (r_sl_age[0] < 5'd4)
                || (fill_ar_done && (fill_ar_done_idx == 1'b0)));
`endif
`ifndef F_RSTALL
            as_ar_fair1: assume (!r_sl_busy[1] || r_sl_ar[1]
                || (r_sl_age[1] < 5'd4)
                || (fill_ar_done && (fill_ar_done_idx == 1'b1)));
`endif
`ifndef F_RSTALL
            as_done_fair0: assume (!r_sl_busy[0] || (r_sl_age[0] < 5'd24)
                || (fill_done && (w_done_sl == 2'd0)));
`endif
`ifndef F_RSTALL
            as_done_fair1: assume (!r_sl_busy[1] || (r_sl_age[1] < 5'd24)
                || (fill_done && (w_done_sl == 2'd1)));
`endif
`ifndef F_RSTALL
            as_done_fair2: assume (!r_sl_busy[2] || (r_sl_age[2] < 5'd24)
                || (fill_done && (w_done_sl == SL_CU)));
`endif
            // PassDirty is only meaningful for an RNSD done
            as_pd_scope: assume (!(fill_done && fill_pass_dirty)
                                 || (fill_done_cls == CLS_RNSD));
        end
    end

    reg       r_drain_busy_sh;
    reg [3:0] f_drain_wait;
    always @(posedge clk) begin
        if (!rst_n) begin
            r_drain_busy_sh <= 1'b0;
            f_drain_wait    <= 4'd0;
        end else begin
            if (dut_drain_start) begin
                r_drain_busy_sh <= 1'b1;
                f_drain_wait    <= 4'd0;
            end else if (r_drain_busy_sh && (f_drain_wait != 4'hF)) begin
                f_drain_wait <= f_drain_wait + 4'd1;
            end
            if (drain_done) begin
                r_drain_busy_sh <= 1'b0;
                f_drain_wait    <= 4'd0;
            end
        end
    end

    always @(posedge clk) begin
        if (rst_n) begin
            as_drain_done_busy: assume (!drain_done || r_drain_busy_sh);
            as_drain_fair: assume (!r_drain_busy_sh || (f_drain_wait < 4'd10)
                                   || drain_done);
        end
    end

    reg [1:0] f_cd_wait;
    always @(posedge clk) begin
        if (!rst_n) f_cd_wait <= 2'd0;
        else if (dut_sn_cdvalid && !sn_cdready) begin
            if (f_cd_wait != 2'h3) f_cd_wait <= f_cd_wait + 2'd1;
        end else f_cd_wait <= 2'd0;
    end

    always @(posedge clk) begin
        if (rst_n)
            as_cd_fair: assume (!(dut_sn_cdvalid && !sn_cdready)
                                || (f_cd_wait < 2'd1) || sn_cdready);
    end

    reg        r_sn_want_d, r_sn_gnt_d;
    reg [31:0] r_sn_addr_d;
    reg [2:0]  r_sn_type_d;
    always @(posedge clk) begin
        r_sn_want_d <= sn_want;
        r_sn_gnt_d  <= w_sn_gnt;
        r_sn_addr_d <= sn_addr;
        r_sn_type_d <= sn_type;
    end

    always @(posedge clk) begin
        if (rst_n && (f_past_valid >= 2)) begin
            as_sn_hold: assume (!(r_sn_want_d && !r_sn_gnt_d) || sn_want);
            as_sn_stable: assume (!(r_sn_want_d && !r_sn_gnt_d)
                || ((sn_addr == r_sn_addr_d) && (sn_type == r_sn_type_d)));
            as_sn_type: assume (!sn_want || (sn_type <= 3'd6));   // 6 = DVM (common-ip BUG-003)
        end
    end

    // ------------------------------------------------------------------
    // Shadow MSHR occupancy (the leaf's own event taps), for the per-entry
    // age timers of L1
    // ------------------------------------------------------------------
    reg [1:0] sh_vld;
    always @(posedge clk) begin
        if (!rst_n) begin
            sh_vld <= 2'b00;
        end else begin
            if (mshr_ev_alloc)
                sh_vld[mshr_alloc_idx] <= 1'b1;
            if (mshr_ev_retire)
                sh_vld[mshr_ev_retire_idx] <= 1'b0;
        end
    end

    // =========================================================================
    // Liveness (the J5/J6 deadlock corner, proven)
    // =========================================================================

    // L1 entry progress: every allocated entry retires within the bound.
    // Fills complete in any order (one read ID per entry) and the done
    // queue commits them in completion order; the engine's per-slot
    // fairness (done within 24 of the accept) and the one-at-a-time
    // commit bound the age of EACH entry.  Written out per entry:
    // MSHR_COUNT=2 at this geometry.
    //
    // The bound, derived (entry E, alloc = launch accept at age 0):
    //   done        <= 24   as_done_fair: the done lands by age 24
    //   service     <= 18   a snoop service in progress at E's done: the
    //                       grant cycle + 8 CD beats at <= 2 cycles each
    //                       (as_cd_fair: one stall per beat) + SN_EFFECT;
    //                       nothing is granted later (sn_safe_o needs the
    //                       done queue empty) and the commit never starts
    //                       during a service
    //   ahead       <= 2    FQ_DEPTH-1 entries done before E: the other
    //                       data entry F and the CU, FIFO; both done, so no
    //                       beat of theirs is in flight
    //   F's commit  =  7    start -> C_MERGE (<= 2 slots) -> INSTALL ->
    //                       PEND -> DEPOSIT -> RETIRE: retire at start+6,
    //                       next start at +7
    //   CU's commit =  4+b1 start -> CU_MERGE (1 + beat stalls) ->
    //                       CU_INSTALL -> CU_DEPOSIT: next start at +4+b1
    //   E's commit  =  6+b2 as F's, plus beat stalls in C_MERGE
    //   beat stalls b1+b2 <= 8: only a fill accepted after F's retire
    //                       (F', in F's slot) has beats left; FILL_BEATS
    //   total: 24 + 18 + 7 + 4 + 6 + 8 = 67, +1 for the done cycle = 68.
    // Asserted at 80 (18 % margin); was 128.  A commit in progress at E's
    // done instead of a service is shorter (<= 14 remaining, one ahead).
    reg [7:0] f_age0, f_age1;
    always @(posedge clk) begin
        if (!rst_n) begin
            f_age0 <= 8'd0;
            f_age1 <= 8'd0;
        end else begin
            if (mshr_ev_alloc && (mshr_alloc_idx == 1'b0))
                f_age0 <= 8'd1;
            else if (sh_vld[0] && (f_age0 != 8'hFF))
                f_age0 <= f_age0 + 8'd1;
            else if (!sh_vld[0])
                f_age0 <= 8'd0;
            if (mshr_ev_alloc && (mshr_alloc_idx == 1'b1))
                f_age1 <= 8'd1;
            else if (sh_vld[1] && (f_age1 != 8'hFF))
                f_age1 <= f_age1 + 8'd1;
            else if (!sh_vld[1])
                f_age1 <= 8'd0;
        end
    end

    always @(posedge clk) begin
        if (rst_n) begin
`ifndef F_RSTALL
            ap_age0: assert (!sh_vld[0] || (f_age0 < 8'd80));
`endif
`ifndef F_RSTALL
            ap_age1: assert (!sh_vld[1] || (f_age1 < 8'd80));
`endif
        end
    end

    // L2 drain progress: a valid WB entry BRESP-retires within the bound.
    reg [5:0] f_wb_wait;
    always @(posedge clk) begin
        if (!rst_n) f_wb_wait <= 6'd0;
        else if (drain_done || !wb_drain_valid) f_wb_wait <= 6'd0;
        else if (f_wb_wait != 6'h3F) f_wb_wait <= f_wb_wait + 6'd1;
    end

    always @(posedge clk) begin
        if (rst_n)
            ap_drain_progress: assert (f_wb_wait < 6'd24);
    end

    // L3 snoop progress: a waiting snoop is granted within the bound (the
    // grant is structural once sn_safe_o rises, so this is exactly the
    // claim that every sn_safe hold-off window is bounded).
    //
    // The bound, derived (the want rises at cycle 0): the waiting snoop
    // throttles every new CPU accept (w_sn_block_cpu has sn_want_i), so
    // what is outstanding at the want is all there will be --
    //   service     <= 18   the service in progress at the want (as L1)
    //   in flight   <= 3    two data fills and the CU, all accepted just
    //                       before the want; each done by its age 24
    //   commits     <= 18   three commits back to back once the last done
    //                       lands: 7 + 4 + 6 with no beats left (every
    //                       entry is done and nothing new is accepted),
    //                       after which the done queue is empty
    //   capture     --      a dirty-victim capture opened at the last
    //                       alloc: 8 port-B reads, paused only by the one
    //                       service; it ends inside the chain above
    //   pended write <= 2   a pended write hit fires as soon as no beat
    //                       and no commit data write owns the port
    //   total: 18 + 24 + 18 + 2 = 62.  A want during the init sequence
    //   waits <= 16 with nothing outstanding (no accept under init), so
    //   the two cases do not add.
    // Asserted at 80 (29 % margin); was 128.  L4 (hold-off, below) is the
    // same chain seen from the CU's line and keeps its 80.
    reg [7:0] f_sn_wait;
    always @(posedge clk) begin
        if (!rst_n) f_sn_wait <= 8'd0;
        else if (w_sn_gnt || !sn_want) f_sn_wait <= 8'd0;
        else if (f_sn_wait != 8'hFF) f_sn_wait <= f_sn_wait + 8'd1;
    end

    always @(posedge clk) begin
        if (rst_n)
            ap_snoop_progress: assert (f_sn_wait < 8'd80);
    end

    // L4 bounded hold-off: a snoop wanting the in-flight upgrade's own
    // line is granted within the bound (the anti-livelock window: the
    // CU-completion grant cycle plus the commit window, never
    // event-dependent).
    reg [7:0] f_holdoff;
    wire f_want_upgr = sn_want && obs_upgr_valid
                       && (sn_addr[31:6] == obs_upgr_line);
    always @(posedge clk) begin
        if (!rst_n) f_holdoff <= 8'd0;
        else if (w_sn_gnt || !f_want_upgr) f_holdoff <= 8'd0;
        else if (f_holdoff != 8'hFF) f_holdoff <= f_holdoff + 8'd1;
    end

    always @(posedge clk) begin
        if (rst_n)
            ap_holdoff: assert (f_holdoff < 8'd80);
    end

    // L5 the composed corner: MSHR-full && WB-full && a snoop waiting ==>
    // a progress event within the bound.
    reg [3:0] r_cmt_state_d;
    always @(posedge clk)
        r_cmt_state_d <= obs_cmt_state;

    wire f_corner = mshr_full & wb_full & sn_want;
    wire f_progress = fill_beat_valid | fill_done | fill_accept
                      | dut_wb_cap_beat
                      | dut_drain_start | drain_done
                      | mshr_ev_retire | w_sn_gnt | dut_cpl_valid
                      | (obs_cmt_state != r_cmt_state_d);

    reg [7:0] f_corner_cnt;
    always @(posedge clk) begin
        if (!rst_n) f_corner_cnt <= 8'd0;
        else if (!f_corner || f_progress) f_corner_cnt <= 8'd0;
        else if (f_corner_cnt != 8'hFF) f_corner_cnt <= f_corner_cnt + 8'd1;
    end

    always @(posedge clk) begin
        if (rst_n) begin
`ifndef F_RSTALL
            // fill beats count as progress here: with R held (F_RSTALL)
            // the corner's bound is not a claim; the snoop's own bound is
            ap_corner: assert (f_corner_cnt < 8'd16);
`endif
        end
    end

    // =========================================================================
    // Cover: the bounds are not vacuous -- the corner is reached, persists,
    // and the waits the bounds tolerate really do occur.
    // =========================================================================
    always @(posedge clk) begin
        if (rst_n) begin
            cp_corner:      cover (f_corner);
            // No cp_corner_deep (corner held > 1 cycle): unreachable by
            // construction.  f_progress is deliberately broad -- in the
            // corner the DUT always has a fill beat, WB beat, drain event,
            // retire, snoop grant, CPL, or commit-FSM move within one
            // cycle.  That 1-cycle resolution IS the liveness being proven
            // (ap_corner, bound 16); the corner itself is witnessed by
            // cp_corner.  Sustained-corner cover would only test that
            // L5's bound is non-vacuous at depth 1, which ap_corner at
            // 16 already tolerates.
            cp_age_deep0:   cover (sh_vld[0] && (f_age0 > 8'd40));
            cp_age_deep1:   cover (sh_vld[1] && (f_age1 > 8'd40));
            cp_holdoff:     cover (f_holdoff > 8'd4);
            cp_sn_wait:     cover (f_sn_wait > 8'd20);
            cp_wb_wait:     cover (f_wb_wait > 6'd4);
            cp_retire_full: cover (mshr_ev_retire && mshr_full);
        end
    end

endmodule

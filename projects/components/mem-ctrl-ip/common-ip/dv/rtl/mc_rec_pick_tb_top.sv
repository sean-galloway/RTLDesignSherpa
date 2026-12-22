// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: mc_rec_pick_tb_top
// Purpose: cocotb wrapper for the record lock (memory-controllers MC-043
//          package 4): the record store's read and write CAMs, their exact
//          head records (RECORD), the BANK_PICK core with REC_LOCK and the
//          row lane, and the REAL bank and global timers closing the loop
//          (the arbiter's evt_* drive the timers, whose readiness and row
//          image drive the arbiter and the records' hit). Every timing value,
//          the refresh / maintenance demand, the direction batch cap, the
//          aging threshold and the MC-037 streak block (with the lock break
//          the scheduler plane derives from it) are TB pins.
// Parameters: REC_LOCK = the arbiter's (0 = the core without the lock: the
//          RED run of the lock tests); the rest as the blocks'.
`timescale 1ns / 1ps

module mc_rec_pick_tb_top
    import mc_common_pkg::*;
    import mc_rec_pkg::*;
#(
    parameter int NUM_ENTRIES = 16,
    parameter int NUM_BANKS   = 8,
    parameter int ROW_WIDTH   = 14,
    parameter int COL_WIDTH   = 10,
    parameter int IW          = 4,
    parameter int BEATS       = 2,
    parameter int DW          = 32,
    parameter int N_SLOTS     = 16,
    parameter bit REC_LOCK    = 1'b1,
    parameter int SW   = DW / 8,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int PTRW = $clog2(NUM_ENTRIES),
    parameter int LW   = MC_REC_LEFT_W
) (
    input  logic                              clk,
    input  logic                              rst_n,
    // read record insert
    input  logic                              ar_valid,
    output logic                              ar_ready,
    input  logic [BKW-1:0]                    ar_bank,
    input  logic [ROW_WIDTH-1:0]              ar_row,
    input  logic [COL_WIDTH-1:0]              ar_col,
    input  logic [IW-1:0]                     ar_id,
    input  logic [LW-1:0]                     ar_left,
    // write record insert + W
    input  logic                              aw_valid,
    output logic                              aw_ready,
    input  logic [BKW-1:0]                    aw_bank,
    input  logic [ROW_WIDTH-1:0]              aw_row,
    input  logic [COL_WIDTH-1:0]              aw_col,
    input  logic [IW-1:0]                     aw_id,
    input  logic [LW-1:0]                     aw_left,
    input  logic                              wd_valid,
    output logic                              wd_ready,
    // environment
    input  logic                              iss_ready,       // read return ring room
    input  logic                              cm_ready,        // write drain
    input  logic                              cmd_ready,
    input  logic                              dual_issue_en,
    input  logic [7:0]                        age_thresh,
    input  logic [7:0]                        dir_batch_max,
    input  logic                              ap_mode_en,      // runtime page policy on
    input  logic [NUM_BANKS-1:0]              ap_close,        // ... its close-page bits
    input  logic                              refresh_req,
    input  logic                              refresh_drain,
    output logic                              refresh_grant,
    input  logic                              maint_req,
    output logic                              maint_grant,
    input  logic [NUM_ENTRIES-1:0]            rd_blk,
    input  logic [NUM_ENTRIES-1:0]            wr_blk,
    input  logic                              blk_act,
    input  logic                              blk_chg,
    input  logic [7:0]                        t_rcd, t_rp, t_ras, t_rc, t_wr, t_rtp,
    input  logic [7:0]                        t_faw, t_rrd, t_wtr, t_rtw, t_ccd,
    // observation
    output logic [NUM_ENTRIES-1:0]            rd_valid,
    output logic [NUM_ENTRIES-1:0]            rd_colok,
    output logic [NUM_ENTRIES*BKW-1:0]        rd_bank,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0]  rd_row,
    output logic [NUM_ENTRIES*IW-1:0]         rd_id,
    output logic [NUM_ENTRIES*LW-1:0]         rd_left,
    output logic [NUM_ENTRIES-1:0]            wr_valid,
    output logic [NUM_ENTRIES-1:0]            wr_pend,
    output logic [NUM_ENTRIES*BKW-1:0]        wr_bank,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0]  wr_row,
    output logic [NUM_ENTRIES*LW-1:0]         wr_left,
    output logic                              rd_fire,
    output logic [PTRW-1:0]                   rd_fire_slot,
    output logic                              wr_fire,
    output logic [PTRW-1:0]                   wr_fire_slot,
    output logic                              cmd_valid,
    output logic [4:0]                        cmd_op,
    output logic [BKW-1:0]                    cmd_bank,
    output logic [ROW_WIDTH-1:0]              cmd_row,
    output logic                              cmd_ap,
    output logic                              row2_act,
    output logic                              row2_pre,
    output logic [BKW-1:0]                    row2_bank,
    output logic [NUM_BANKS-1:0]              bank_open,
    output logic                              lk_vld,          // the arbiter's record lock
    output logic [BKW:0]                      lk_pair,
    output logic [2*NUM_BANKS-1:0]            pair_col_req,    // registered column request per pair
    output logic                              dir
);

    // ----------------------------------------------------------- read CAM
    mc_rec_rd_t w_ar;
    always_comb begin
        w_ar       = '0;
        w_ar.bank  = MC_REC_BANK_W'(ar_bank);
        w_ar.row   = MC_REC_ROW_W'(ar_row);
        w_ar.col   = MC_REC_COL_W'(ar_col);
        w_ar.id    = MC_REC_ID_W'(ar_id);
        w_ar.left  = ar_left;
        w_ar.keep  = MC_REC_BEAT_W'(BEATS - 1);
        w_ar.rlast = 1'b1;
    end
    mc_rec_ev_t w_rev, w_wev;
    logic [NUM_ENTRIES*COL_WIDTH-1:0] w_rd_col, w_wr_col;
    logic [NUM_ENTRIES*NUM_ENTRIES-1:0] w_rd_older, w_wr_older;
    logic [NUM_ENTRIES-1:0] w_rd_agex, w_wr_agex;
    logic        w_rd_iss_valid, w_rd_iss_ready;
    logic [PTRW-1:0] w_rd_iss_slot;

    logic [NUM_ENTRIES-1:0]              w_rd_gsoon;   // the read CAM gate-soon hint
    logic [NUM_ENTRIES-1:0]              w_rd_colok_nx, w_rd_gsoon_nx, w_wr_drop;
    logic [NUM_ENTRIES-1:0]              w_rd_colok_iss, w_rd_gsoon_iss;
    logic                                w_rd_ins_gated, w_rd_ins_gated_iss;
    logic [NUM_ENTRIES-1:0]              w_rd_iss_oh;
    logic [BKW-1:0]                      w_cand_bank;   // the core's winner bank (round 4)
    logic [NUM_ENTRIES-1:0]              w_rd_gp1_nx, w_rd_gp2_nx, w_rd_gp1_iss, w_rd_gp2_iss;  // early request
    logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] w_rd_pred_oh, w_rd_pred2_oh;
    mc_rec_rd_cam #(
        .NUM_ENTRIES(NUM_ENTRIES), .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH),
        .COL_WIDTH(COL_WIDTH), .AXI_ID_WIDTH(IW), .AXI_BEATS_PER_BURST(BEATS),
        .COL_STRIDE(BEATS)
    ) u_rd (
        .aclk(clk), .aresetn(rst_n),
        .ins_valid_i(ar_valid), .ins_ready_o(ar_ready), .ins_rec_i(w_ar),
        .sch_valid_o(rd_valid), .sch_col_ok_o(rd_colok), .sch_sid_o(), .sch_gsoon_o(w_rd_gsoon), .sch_more_o(),
        .sch_bank_o(rd_bank), .sch_row_o(rd_row), .sch_col_o(w_rd_col), .sch_id_o(rd_id),
        .sch_left_o(rd_left), .sch_older_o(w_rd_older), .age_thresh_i(age_thresh),
        .sch_age_exceed_o(w_rd_agex), .sch_old_o(), .sch_qos_o(),
        .issue_valid_i(w_rd_iss_valid), .issue_ready_o(w_rd_iss_ready), .issue_slot_i(w_rd_iss_slot),
        .iss_valid_o(), .iss_ready_i(iss_ready), .iss_id_o(), .iss_skip_o(), .iss_keep_o(),
        .iss_last_o(), .iss_mlast_o(), .ev_o(w_rev), .busy_o(),
        .sch_colok_nx_o(w_rd_colok_nx), .sch_gsoon_nx_o(w_rd_gsoon_nx),
        .ins_gated_o(w_rd_ins_gated), .sch_colok_iss_o(w_rd_colok_iss),
        .sch_gsoon_iss_o(w_rd_gsoon_iss), .ins_gated_iss_o(w_rd_ins_gated_iss),
        .sch_gp1_nx_o(w_rd_gp1_nx), .sch_gp2_nx_o(w_rd_gp2_nx), .sch_gp1_iss_o(w_rd_gp1_iss),
        .sch_gp2_iss_o(w_rd_gp2_iss), .sch_pred_oh_o(w_rd_pred_oh), .sch_pred2_oh_o(w_rd_pred2_oh), .sch_oldest_o()
    );

    // ---------------------------------------------------------- write CAM
    mc_rec_wr_t w_aw;
    always_comb begin
        w_aw       = '0;
        w_aw.bank  = MC_REC_BANK_W'(aw_bank);
        w_aw.row   = MC_REC_ROW_W'(aw_row);
        w_aw.col   = MC_REC_COL_W'(aw_col);
        w_aw.id    = MC_REC_ID_W'(aw_id);
        w_aw.left  = aw_left;
        w_aw.keep  = MC_REC_BEAT_W'(BEATS - 1);
        w_aw.first = 1'b1;
        w_aw.last  = 1'b1;
    end
    logic            w_wr_cm_valid, w_wr_cm_ready_now;
    logic [PTRW-1:0] w_wr_cm_slot;
    logic [NUM_ENTRIES*LW-1:0] w_wr_left;

    mc_rec_wr_cam #(
        .NUM_ENTRIES(NUM_ENTRIES), .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH),
        .COL_WIDTH(COL_WIDTH), .AXI_ID_WIDTH(IW), .AXI_DATA_WIDTH(DW),
        .AXI_BEATS_PER_BURST(BEATS), .COL_STRIDE(BEATS), .MAX_BURSTS(256),
        .N_SRAM_SLOTS(N_SLOTS)
    ) u_wr (
        .aclk(clk), .aresetn(rst_n),
        .ins_valid_i(aw_valid), .ins_ready_o(aw_ready), .ins_rec_i(w_aw),
        .wd_valid_i(wd_valid), .wd_ready_o(wd_ready), .wd_data_i('0), .wd_strb_i('1),
        .sch_valid_o(wr_valid), .sch_pend_o(wr_pend), .sch_lgt1_o(), .sch_lgt2_o(), .sch_lgt3_o(), .sch_bank_o(wr_bank),
        .sch_row_o(wr_row), .sch_col_o(w_wr_col), .sch_older_o(w_wr_older),
        .age_thresh_i(age_thresh), .sch_age_exceed_o(w_wr_agex), .sch_old_o(), .sch_qos_o(),
        .sch_left_o(w_wr_left), .sch_more_o(), .sch_drop_o(w_wr_drop),
        .commit_valid_i(w_wr_cm_valid), .commit_slot_i(w_wr_cm_slot),
        .commit_ready_o(), .commit_ready_now_o(w_wr_cm_ready_now),
        .cm_rd_valid_o(), .cm_rd_ready_i(cm_ready), .cm_rd_data_o(), .cm_rd_strb_o(),
        .cm_rd_last_o(), .commit_done_valid_o(), .commit_done_ready_i(1'b1),
        .commit_done_id_o(), .commit_done_nrec_o(), .ev_o(w_wev),
        .pool_head_o(), .pool_fill_o(), .pool_alloc_o(), .busy_o()
    );
    assign wr_left = w_wr_left;

    // ------------------------------------------------------- head records
    localparam logic [MC_LU_N-1:0] LU = MC_LU_N'(1) << MC_LU_ROW_HIT;
    mc_head_rec_t [NUM_BANKS-1:0] w_rh, w_rh2, w_wh, w_wh2;
    mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] w_rlu, w_wlu;
    // the CAMs' per-slot facts for the core (MC_HX_*), from their flops
    logic [NUM_ENTRIES-1:0][MC_HX_W-1:0] w_rsx, w_wsx;
    always_comb
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            w_rsx[i] = '0;
            w_rsx[i][MC_HX_MORE]  = rd_left[i*LW +: LW] > LW'(1);
            w_rsx[i][MC_HX_MORE2] = rd_left[i*LW +: LW] > LW'(2);
            w_rsx[i][MC_HX_COLOK] = rd_colok[i];
            w_rsx[i][MC_HX_GSOON] = w_rd_gsoon[i];
            w_wsx[i] = '0;
            w_wsx[i][MC_HX_MORE]  = w_wr_left[i*LW +: LW] > LW'(1);
            w_wsx[i][MC_HX_MORE2] = w_wr_left[i*LW +: LW] > LW'(2);
            w_wsx[i][MC_HX_COLOK] = 1'b1;
        end
    logic [0:0][NUM_BANKS-1:0]                 w_row_act;
    logic [0:0][NUM_BANKS-1:0][ROW_WIDTH-1:0]  w_open_row;
    logic [NUM_BANKS*ROW_WIDTH-1:0]            w_open_row_flat;
    assign w_open_row_flat = w_open_row[0];

    mc_bank_head_records #(
        .NUM_ENTRIES(NUM_ENTRIES), .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH),
        .HEAD_EXACT(1'b1), .CAM_LOOKUP(LU), .RECORD(1'b1), .LEFT_W(LW), .ISS_FROM_BANK(1'b1)
    ) u_rd_hr (
        .clk(clk), .rst_n(rst_n),
        .sch_valid_i(rd_valid), .sch_pend_i('0), .sch_bank_i(rd_bank), .sch_row_i(rd_row),
        .sch_older_i(w_rd_older), .sch_age_exceed_i(w_rd_agex),
        .bank_row_active_i(w_row_act[0]), .bank_open_row_i(w_open_row_flat),
        .ev_i(w_rev.base), .blk_i(rd_blk), .blk_act_i(blk_act), .blk_chg_i(blk_chg),
        .step_i(w_rev.step), .step_slot_i(w_rev.step_slot),
        .sch_col_ok_i(rd_colok), .sch_left_i(rd_left),
        .ins_left_i(ar_left),
        .iss_i(w_rd_iss_valid && w_rd_iss_ready), .sch_drop_i('0),
        .sch_colok_nx_i(w_rd_colok_nx), .sch_gsoon_nx_i('0),
        .ins_gated_i(w_rd_ins_gated), .sch_colok_iss_i(w_rd_colok_iss),
        .sch_gsoon_iss_i('0), .ins_gated_iss_i(w_rd_ins_gated_iss),
        .sch_gp1_nx_i(w_rd_gp1_nx), .sch_gp2_nx_i(w_rd_gp2_nx), .sch_gp1_iss_i(w_rd_gp1_iss),
        .sch_gp2_iss_i(w_rd_gp2_iss), .sch_pred_oh_i(w_rd_pred_oh), .sch_pred2_oh_i(w_rd_pred2_oh),
        .iss_bank_i(w_cand_bank),
        .head_o(w_rh), .head2_o(w_rh2), .lu_o(w_rlu), .cnt_o(), .iss_oh_o()
    );
    mc_bank_head_records #(
        .NUM_ENTRIES(NUM_ENTRIES), .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH),
        .HEAD_EXACT(1'b1), .CAM_LOOKUP(LU), .RECORD(1'b1), .LEFT_W(LW), .ISS_FROM_BANK(1'b1)
    ) u_wr_hr (
        .clk(clk), .rst_n(rst_n),
        .sch_valid_i(wr_valid), .sch_pend_i(wr_pend), .sch_bank_i(wr_bank), .sch_row_i(wr_row),
        .sch_older_i(w_wr_older), .sch_age_exceed_i(w_wr_agex),
        .bank_row_active_i(w_row_act[0]), .bank_open_row_i(w_open_row_flat),
        .ev_i(w_wev.base), .blk_i(wr_blk), .blk_act_i(blk_act), .blk_chg_i(blk_chg),
        .step_i(w_wev.step), .step_slot_i(w_wev.step_slot),
        .sch_col_ok_i('1), .sch_left_i(w_wr_left),
        .ins_left_i('0),
        .iss_i(w_wr_cm_valid && w_wr_cm_ready_now), .sch_drop_i(w_wr_drop), .iss_bank_i(w_cand_bank),
        .sch_colok_nx_i('1), .sch_gsoon_nx_i('0), .ins_gated_i(1'b0),
        .head_o(w_wh), .head2_o(w_wh2), .lu_o(w_wlu), .cnt_o(), .iss_oh_o()
    );

    // ------------------------------------------------------------- timers
    logic [0:0][NUM_BANKS-1:0] w_act_la, w_rdwr_la, w_pre_la, w_act, w_rdwr, w_pre;
    logic w_evt_act, w_evt_rd, w_evt_wr, w_evt_pre, w_evt_ap;
    logic [0:0] w_evt_rank;
    logic [BKW-1:0] w_evt_bank;
    logic [ROW_WIDTH-1:0] w_evt_row;
    logic w_a2_act, w_a2_pre;
    logic [BKW-1:0] w_a2_bank;
    logic [ROW_WIDTH-1:0] w_a2_row;
    logic [0:0] w_tfaw_ok, w_trrd_ok;
    logic w_twtr_ok, w_trtw_ok;

    mc_bank_timers #(
        .NUM_RANKS(1), .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH),
        .BANK_LA(2), .BANK_LA_AP(1'b1), .TW(8), .EVT_REG(1'b1)
    ) u_bank_timers (
        .aclk(clk), .aresetn(rst_n),
        .t_rcd_i(t_rcd), .t_rp_i(t_rp), .t_ras_i(t_ras), .t_rc_i(t_rc), .t_wr_i(t_wr),
        .t_rtp_i(t_rtp), .t_rp_ap_rd_i(t_rp), .t_rp_ap_wr_i(t_rp),
        .evt_act_i(w_evt_act), .evt_rd_i(w_evt_rd), .evt_wr_i(w_evt_wr), .evt_pre_i(w_evt_pre),
        .evt_ap_i(w_evt_ap), .evt_rank_i(w_evt_rank), .evt_bank_i(w_evt_bank), .evt_row_i(w_evt_row),
        .evt2_act_i(w_a2_act), .evt2_pre_i(w_a2_pre), .evt2_bank_i(w_a2_bank), .evt2_row_i(w_a2_row),
        .bank_act_ready_la_o(w_act_la), .bank_rdwr_ready_la_o(w_rdwr_la),
        .bank_pre_ready_la_o(w_pre_la), .bank_act_ready_o(w_act), .bank_rdwr_ready_o(w_rdwr),
        .bank_pre_ready_o(w_pre), .bank_row_active_o(w_row_act), .bank_open_row_o(w_open_row),
        .bank_state_o(), .obs_act_cnt_nz_o(), .obs_preblk_nz_o(), .obs_ras_nz_o(),
        .obs_ap_pending_o()
    );
    mc_global_timers #(
        .NUM_RANKS(1), .NUM_BANKS(NUM_BANKS), .NUM_BG(1), .BGW(1), .HAS_LS_PAIRS(1'b0)
    ) u_global_timers (
        .mc_clk(clk), .mc_rst_n(rst_n),
        .t_faw_i(t_faw), .t_rrd_i(t_rrd), .t_wtr_global_i(t_wtr), .t_rtw_i(t_rtw), .t_ccd_i(t_ccd),
        .t_ccd_l_i('0), .t_ccd_s_i('0), .t_rrd_l_i('0), .t_rrd_s_i('0),
        .evt_act_i(w_evt_act || w_a2_act), .evt_act_rank_i('0), .evt_act_bg_i('0),
        .evt_rd_i(w_evt_rd), .evt_wr_i(w_evt_wr), .evt_col_bg_i('0), .cand_rank_i('0),
        .cand_bg_i('0), .tfaw_window_ok_o(w_tfaw_ok), .trrd_window_ok_o(w_trrd_ok),
        .twtr_global_ok_o(w_twtr_ok), .trtw_window_ok_o(w_trtw_ok), .tccd_window_ok_o(),
        .tccd_l_window_ok_o(), .tccd_s_window_ok_o(), .trrd_l_window_ok_o(),
        .trrd_s_window_ok_o(), .obs_faw_nz_o(), .obs_trrd_nz_o(), .obs_twtr_nz_o(),
        .obs_trtw_nz_o(), .obs_tccd_nz_o()
    );

    // ------------------------------------------------------------ the core
    dram_op_e w_cmd_op;
    mc_cmd_arb_bank #(
        .NUM_RANKS(1), .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH), .COL_WIDTH(COL_WIDTH),
        .NUM_ENTRIES(NUM_ENTRIES), .CLOSE_ON_DRAIN(1'b1), .ROW_FIRE_STALE(1'b1),
        .LA(2), .DUAL_ISSUE(1'b1), .EXACT_REC(1'b1), .CAM_LOOKUP(LU), .REC_LOCK(REC_LOCK)
    ) u_arb (
        .rd_opening_o       (),   // MC-043: the record lock's rows-being-opened (unused here)
        .aclk(clk), .aresetn(rst_n),
        .page_policy_i(PAGE_POLICY_OPEN), .dual_issue_en_i(dual_issue_en),
        .ap_mode_en_i(ap_mode_en), .ap_close_i(ap_close), .ap_conflict_only_i(1'b0),
        .drain_close_ok_i('1), .timeout_pre_req_i(1'b0), .timeout_pre_bank_i('0),
        .wr_head_i(w_wh), .wr_head2_i(w_wh2), .rd_head_i(w_rh), .rd_head2_i(w_rh2),
        .wr_lu_i(w_wlu), .rd_lu_i(w_rlu),
        .rd_slot_x_i(w_rsx), .wr_slot_x_i(w_wsx),
        .rec_lock_brk_i(blk_chg),
        .wr_slot_row_i(wr_row), .wr_slot_col_i(w_wr_col), .rd_slot_row_i(rd_row),
        .rd_slot_col_i(w_rd_col),
        .wr_commit_ready_now_i(w_wr_cm_ready_now), .wr_commit_valid_o(w_wr_cm_valid),
        .wr_commit_slot_o(w_wr_cm_slot), .rd_issue_ready_i(iss_ready),
        .rd_issue_valid_o(w_rd_iss_valid), .rd_issue_slot_o(w_rd_iss_slot),
        .wr_commit_cand_o(), .rd_issue_cand_o(), .cand_bank_o(w_cand_bank), .cand_second_o(),
        .init_done_i(1'b1), .init_cmd_valid_i(1'b0), .init_cmd_op_i(OP_NOP),
        .init_cmd_bank_i('0), .init_cmd_row_i('0),
        .refresh_req_i(refresh_req), .refresh_drain_i(refresh_drain), .refresh_kind_i(1'b0),
        .refresh_bank_i('0), .refresh_grant_o(refresh_grant), .t_rfc_i(16'd4), .t_rfc_pb_i('0),
        .rd_ret_busy_i(1'b0), .zq_req_i(1'b0), .zq_grant_o(), .t_zqcs_i('0),
        .maint_req_i(maint_req), .maint_grant_o(maint_grant), .maint_op_i(OP_NOP),
        .maint_bank_i('0), .maint_row_i('0), .maint_col_i('0), .maint_extra_i('0),
        .maint_busy_i(1'b0),
        .maint_hold_i(1'b0),
        .bank_act_ready_i(w_act), .bank_rdwr_ready_i(w_rdwr), .bank_pre_ready_i(w_pre),
        .bank_act_ready_la_i(w_act_la), .bank_rdwr_ready_la_i(w_rdwr_la),
        .bank_pre_ready_la_i(w_pre_la), .bank_row_active_i(w_row_act),
        .tfaw_ok_i(w_tfaw_ok), .trrd_ok_i(w_trrd_ok), .twtr_ok_i(w_twtr_ok), .trtw_ok_i(w_trtw_ok),
        .t_ccd_i(t_ccd), .t_rcd_i(t_rcd), .t_rp_i(t_rp), .t_wr_i(t_wr), .t_rtp_i(t_rtp),
        .dir_batch_max_i(dir_batch_max), .rd_prio_en_i(1'b0), .wr_starve_i('0), .wr_burst_i('0),
        .evt_act_o(w_evt_act), .evt_rd_o(w_evt_rd), .evt_wr_o(w_evt_wr), .evt_pre_o(w_evt_pre),
        .evt_ap_o(w_evt_ap), .evt_rank_o(w_evt_rank), .evt_bank_o(w_evt_bank), .evt_row_o(w_evt_row),
        .cmd_valid_o(cmd_valid), .cmd_timeout_pre_o(), .cmd_ready_i(cmd_ready),
        .cmd_op_o(w_cmd_op), .cmd_rank_o(), .cmd_bank_o(cmd_bank), .cmd_row_o(cmd_row),
        .cmd_col_o(), .cmd_ap_o(cmd_ap), .cmd_extra_o(),
        .row2_act_o(w_a2_act), .row2_pre_o(w_a2_pre), .row2_bank_o(w_a2_bank), .row2_row_o(w_a2_row),
        .stall_bp_o(), .stall_refresh_o(), .stall_turnaround_o(), .stall_tccd_o(),
        .stall_actlimit_o(), .stall_banktimer_o(), .stall_noreq_o(), .stall_zq_o(),
        .dbg_dir_flip_o(), .dbg_dir_o(dir), .dbg_dir_cause_o(), .dbg_dir_batch_o()
    );
    assign cmd_op       = 5'(w_cmd_op);
    assign rd_fire      = w_rd_iss_valid && iss_ready;
    assign rd_fire_slot = w_rd_iss_slot;
    assign wr_fire      = w_wr_cm_valid && w_wr_cm_ready_now;
    assign wr_fire_slot = w_wr_cm_slot;
    assign row2_act     = w_a2_act;
    assign row2_pre     = w_a2_pre;
    assign row2_bank    = w_a2_bank;
    assign bank_open    = w_row_act[0];
    assign lk_vld       = u_arb.r_win_vld && u_arb.r_win_lock;
    assign lk_pair      = (BKW+1)'(u_arb.r_win_pair);
    always_comb
        for (int p = 0; p < 2*NUM_BANKS; p++)
            pair_col_req[p] = u_arb.r_req[p] && u_arb.r_is_col[p];

endmodule : mc_rec_pick_tb_top

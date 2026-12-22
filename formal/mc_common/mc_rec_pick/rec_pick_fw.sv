// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal-only wrapper (memory-controllers MC-043 package 4): mc_rec_rd_cam ->
// mc_bank_head_records (HEAD_EXACT, CAM_LOOKUP MC_LU_ROW_HIT, RECORD) ->
// mc_cmd_arb_bank (EXACT_REC, CAM_LOOKUP, REC_LOCK), the read direction of
// the record store closed through the pick core. The write side is empty
// (no write records). Every DRAM-side input is free. FREE_ISSUE = 1 drives
// the CAM's issue port from free inputs instead of the core (the head-record
// exactness proof sees arbitrary STEP / pop sequences). Plain vector ports.
`timescale 1ns / 1ps

module rec_pick_fw
    import mc_common_pkg::*;
    import mc_rec_pkg::*;
#(
    parameter int NE   = 4,
    parameter int NB   = 2,
    parameter int RW   = 2,
    parameter int CW   = 4,
    parameter int IW   = 2,
    parameter bit FREE_ISSUE = 1'b0,
    parameter int BKW  = 1,
    parameter int PTRW = 2,
    parameter int LW   = 8,           // shipping width: $clog2(REC_MAX_BURSTS 255 + 1) (MC-043 width ruling)
    // MC-049: the head-record formation stages as mc_axi4_rec_plane builds
    // them (HR_ISS_OH / HR_GS_REG / HR_INS_TOT): registered head / lane
    // flags for the issuing entry (core issues only), the gate-soon guard on
    // a registered hit, the read CAM's total as ahead + left; the CAM then
    // takes the issuing entry from the head records' one-hot (ISS_OH)
    parameter bit HR   = 1'b0
) (
    input  logic                aclk,
    input  logic                aresetn,
    // record insert
    input  logic                ins_valid_i,
    input  logic [BKW-1:0]      ins_bank_i,
    input  logic [RW-1:0]       ins_row_i,
    input  logic [IW-1:0]       ins_id_i,
    input  logic [LW-1:0]       ins_left_i,
    output logic                ins_ready_o,
    // free issue (FREE_ISSUE) and the return-ring room
    input  logic                fiss_valid_i,
    input  logic [PTRW-1:0]     fiss_slot_i,
    input  logic                iss_ready_i,
    // DRAM side (free)
    input  logic [1:0]          page_policy_i,
    input  logic                ap_mode_en_i,
    input  logic [NB-1:0]       ap_close_i,
    input  logic [NB-1:0]       drain_close_ok_i,
    input  logic                ap_conflict_only_i,
    input  logic [NB-1:0]       ract_i,
    input  logic [NB*RW-1:0]    orow_i,
    input  logic [NB-1:0]       act_rdy_i, rdwr_rdy_i, pre_rdy_i, act_la_i, rdwr_la_i, pre_la_i,
    input  logic                tfaw_ok_i, trrd_ok_i, twtr_ok_i, trtw_ok_i, cmd_ready_i,
    input  logic [7:0]          t_ccd_i, t_rcd_i, t_rp_i, t_wr_i, t_rtp_i, dir_batch_max_i,
    input  logic [7:0]          age_thresh_i,
    input  logic                refresh_req_i, refresh_drain_i, maint_req_i, brk_i,
    // observation
    output logic [NE-1:0]       valid_o,
    output logic [NE-1:0]       colok_o,
    output logic [NE*BKW-1:0]   bank_o,
    output logic [NE*RW-1:0]    row_o,
    output logic [NE*NE-1:0]    older_o,
    output logic [NE*LW-1:0]    left_o,
    output logic [NB-1:0]       h_vld_o,
    output logic [NB*PTRW-1:0]  h_slot_o,
    output logic [NB-1:0]       h_bsr_o,
    // the head's RECORD fields (MC-043 timing round 1) and the CAM's gate-soon
    output logic [NB-1:0]       h_gated_o,
    output logic [NB-1:0]       h_more_o,
    output logic [NB-1:0]       h_more2_o,
    output logic [NB-1:0]       h_gsoon_o,
    output logic [NE-1:0]       gsoon_o,
    output logic                rd_fire_o,
    output logic [PTRW-1:0]     rd_slot_o,
    output logic                cmd_valid_o,
    output logic [4:0]          cmd_op_o,
    output logic                cmd_ap_o,
    output logic [NE-1:0]       iss_oh_o      // the head records' derived issuing entry
);
    mc_rec_rd_t w_rec;
    always_comb begin
        w_rec       = '0;
        w_rec.bank  = MC_REC_BANK_W'(ins_bank_i);
        w_rec.row   = MC_REC_ROW_W'(ins_row_i);
        w_rec.id    = MC_REC_ID_W'(ins_id_i);
        w_rec.left  = ins_left_i;
        w_rec.keep  = '1;
        w_rec.rlast = 1'b1;
    end
    mc_rec_ev_t w_ev;
    logic [NE*CW-1:0] w_col;
    logic [NE-1:0]    w_agex;
    logic             w_a_iv;
    logic [PTRW-1:0]  w_a_is;
    logic             w_iv;
    logic [PTRW-1:0]  w_is;
    assign w_iv = FREE_ISSUE ? (fiss_valid_i && valid_o[fiss_slot_i] && colok_o[fiss_slot_i]) : w_a_iv;
    assign w_is = FREE_ISSUE ? fiss_slot_i : w_a_is;

    logic [NE-1:0]              w_gsoon, w_colok_nx, w_gsoon_nx;
    logic                       w_ins_gated, w_cam_iss_ready, w_ins_gated_iss;
    logic [NE-1:0]              w_colok_iss, w_gsoon_iss, w_iss_oh;
    logic [NE-1:0]              w_gp1_nx, w_gp2_nx, w_gp1_iss, w_gp2_iss;   // early request
    logic [NE-1:0][NE-1:0]      w_pred_oh, w_pred2_oh;
    logic [BKW-1:0]             w_cand_bank;   // the core's winner bank (round 4)
    assign gsoon_o = w_gsoon;
    mc_rec_rd_cam #(
        .NUM_ENTRIES(NE), .NUM_BANKS(NB), .ROW_WIDTH(RW), .COL_WIDTH(CW), .AXI_ID_WIDTH(IW),
        .AGE_WIDTH(8), .AXI_BEATS_PER_BURST(2), .COL_STRIDE(1), .LW(LW),
        .ISS_OH(HR && !FREE_ISSUE), .TOT_SPLIT(HR)
    ) u_cam (
        .aclk(aclk), .aresetn(aresetn),
        .ins_valid_i(ins_valid_i), .ins_ready_o(ins_ready_o), .ins_rec_i(w_rec),
        .sch_valid_o(valid_o), .sch_col_ok_o(colok_o), .sch_sid_o(), .sch_gsoon_o(w_gsoon), .sch_more_o(),
        .sch_bank_o(bank_o), .sch_row_o(row_o), .sch_col_o(w_col), .sch_id_o(),
        .sch_left_o(left_o), .sch_older_o(older_o), .age_thresh_i(age_thresh_i),
        .sch_age_exceed_o(w_agex), .sch_qos_o(),
        .issue_valid_i(w_iv), .issue_ready_o(w_cam_iss_ready), .issue_slot_i(w_is),
        .iss_valid_o(), .iss_ready_i(iss_ready_i), .iss_id_o(), .iss_skip_o(), .iss_keep_o(),
        .iss_last_o(), .iss_mlast_o(), .ev_o(w_ev), .busy_o(),
        .sch_colok_nx_o(w_colok_nx), .sch_gsoon_nx_o(w_gsoon_nx), .ins_gated_o(w_ins_gated),
        .sch_colok_iss_o(w_colok_iss), .sch_gsoon_iss_o(w_gsoon_iss), .ins_gated_iss_o(w_ins_gated_iss),
        .sch_gp1_nx_o(w_gp1_nx), .sch_gp2_nx_o(w_gp2_nx), .sch_gp1_iss_o(w_gp1_iss), .sch_gp2_iss_o(w_gp2_iss),
        .sch_pred_oh_o(w_pred_oh), .sch_pred2_oh_o(w_pred2_oh),
        .iss_oh_i(iss_oh_o)
    );

    mc_head_rec_t [NB-1:0] w_h, w_h2;
    mc_head_rec_t [MC_LU_N-1:0][NB-1:0] w_lu;
    // the CAM's per-slot facts for the core (MC_HX_*), from its flops
    logic [NE-1:0][MC_HX_W-1:0] w_sx;
    always_comb
        for (int i = 0; i < NE; i++) begin
            w_sx[i] = '0;
            w_sx[i][MC_HX_MORE]  = left_o[i*LW +: LW] > LW'(1);
            w_sx[i][MC_HX_MORE2] = left_o[i*LW +: LW] > LW'(2);
            w_sx[i][MC_HX_COLOK] = colok_o[i];
            w_sx[i][MC_HX_GSOON] = w_gsoon[i];
        end
    mc_bank_head_records #(
        .NUM_ENTRIES(NE), .NUM_BANKS(NB), .ROW_WIDTH(RW), .HEAD_EXACT(1'b1),
        .CAM_LOOKUP(MC_LU_N'(1) << MC_LU_ROW_HIT), .RECORD(1'b1), .LEFT_W(LW),
        .ISS_FROM_BANK(!FREE_ISSUE),
        .ISS_OH_REG(HR && !FREE_ISSUE), .GS_HIT_REG(HR)
    ) u_hr (
        .clk(aclk), .rst_n(aresetn),
        .sch_valid_i(valid_o), .sch_pend_i('0), .sch_bank_i(bank_o), .sch_row_i(row_o),
        .sch_older_i(older_o), .sch_age_exceed_i(w_agex),
        .bank_row_active_i(ract_i), .bank_open_row_i(orow_i),
        .ev_i(w_ev.base), .blk_i('0), .blk_act_i(1'b0), .blk_chg_i(1'b0),
        .step_i(w_ev.step), .step_slot_i(w_ev.step_slot),
        .sch_col_ok_i(colok_o), .sch_left_i(left_o),
        .ins_left_i(ins_left_i),
        .iss_i(w_iv && w_cam_iss_ready), .sch_drop_i('0),
        .sch_colok_nx_i(w_colok_nx), .sch_gsoon_nx_i('0), .ins_gated_i(w_ins_gated),
        .sch_colok_iss_i(w_colok_iss), .sch_gsoon_iss_i('0), .ins_gated_iss_i(w_ins_gated_iss),
        .sch_gp1_nx_i(w_gp1_nx), .sch_gp2_nx_i(w_gp2_nx), .sch_gp1_iss_i(w_gp1_iss), .sch_gp2_iss_i(w_gp2_iss),
        .sch_pred_oh_i(w_pred_oh), .sch_pred2_oh_i(w_pred2_oh),
        .iss_bank_i(w_cand_bank),
        .head_o(w_h), .head2_o(w_h2), .lu_o(w_lu), .cnt_o(), .iss_oh_o(iss_oh_o)
    );

    dram_op_e w_op;
    mc_cmd_arb_bank #(
        .NUM_RANKS(1), .NUM_BANKS(NB), .ROW_WIDTH(RW), .COL_WIDTH(CW), .NUM_ENTRIES(NE),
        .CLOSE_ON_DRAIN(1'b1), .LA(2), .DUAL_ISSUE(1'b0), .EXACT_REC(1'b1),
        .CAM_LOOKUP(MC_LU_N'(1) << MC_LU_ROW_HIT), .REC_LOCK(1'b1), .HAS_STALL_STATS(1'b0)
    ) u_arb (
        .rd_opening_o       (),   // MC-043: the record lock's rows-being-opened (unused here)
        .aclk(aclk), .aresetn(aresetn),
        .page_policy_i(page_policy_e'(page_policy_i)), .dual_issue_en_i(1'b0),
        .ap_mode_en_i(ap_mode_en_i), .ap_close_i(ap_close_i), .ap_conflict_only_i(ap_conflict_only_i),
        .drain_close_ok_i(drain_close_ok_i), .timeout_pre_req_i(1'b0), .timeout_pre_bank_i('0),
        .wr_head_i('0), .wr_head2_i('0), .rd_head_i(w_h), .rd_head2_i(w_h2),
        .wr_lu_i('0), .rd_lu_i(w_lu),
        .rd_slot_x_i(w_sx), .wr_slot_x_i('0),
        .rec_lock_brk_i(brk_i),
        .wr_slot_row_i('0), .wr_slot_col_i('0), .rd_slot_row_i(row_o), .rd_slot_col_i(w_col),
        .wr_commit_ready_now_i(1'b0), .wr_commit_valid_o(), .wr_commit_slot_o(),
        .rd_issue_ready_i(iss_ready_i), .rd_issue_valid_o(w_a_iv), .rd_issue_slot_o(w_a_is),
        .wr_commit_cand_o(), .rd_issue_cand_o(), .cand_bank_o(w_cand_bank), .cand_second_o(),
        .init_done_i(1'b1), .init_cmd_valid_i(1'b0), .init_cmd_op_i(OP_NOP),
        .init_cmd_bank_i('0), .init_cmd_row_i('0),
        .refresh_req_i(refresh_req_i), .refresh_drain_i(refresh_drain_i), .refresh_kind_i(1'b0),
        .refresh_bank_i('0), .refresh_grant_o(), .t_rfc_i(16'd2), .t_rfc_pb_i('0),
        .rd_ret_busy_i(1'b0), .zq_req_i(1'b0), .zq_grant_o(), .t_zqcs_i('0),
        .maint_req_i(maint_req_i), .maint_grant_o(), .maint_op_i(OP_NOP), .maint_bank_i('0),
        .maint_row_i('0), .maint_col_i('0), .maint_extra_i('0), .maint_busy_i(1'b0), .maint_hold_i(1'b0),
        .bank_act_ready_i(act_rdy_i), .bank_rdwr_ready_i(rdwr_rdy_i), .bank_pre_ready_i(pre_rdy_i),
        .bank_act_ready_la_i(act_la_i), .bank_rdwr_ready_la_i(rdwr_la_i), .bank_pre_ready_la_i(pre_la_i),
        .bank_row_active_i(ract_i),
        .tfaw_ok_i(tfaw_ok_i), .trrd_ok_i(trrd_ok_i), .twtr_ok_i(twtr_ok_i), .trtw_ok_i(trtw_ok_i),
        .t_ccd_i(t_ccd_i), .t_rcd_i(t_rcd_i), .t_rp_i(t_rp_i), .t_wr_i(t_wr_i), .t_rtp_i(t_rtp_i),
        .dir_batch_max_i(dir_batch_max_i), .rd_prio_en_i(1'b0), .wr_starve_i('0), .wr_burst_i('0),
        .evt_act_o(), .evt_rd_o(), .evt_wr_o(), .evt_pre_o(), .evt_ap_o(), .evt_rank_o(),
        .evt_bank_o(), .evt_row_o(),
        .cmd_valid_o(cmd_valid_o), .cmd_timeout_pre_o(),
        // FREE_ISSUE: the core never fires (the CAM's issues are free)
        .cmd_ready_i(cmd_ready_i && !FREE_ISSUE),
        .cmd_op_o(w_op), .cmd_rank_o(), .cmd_bank_o(), .cmd_row_o(), .cmd_col_o(),
        .cmd_ap_o(cmd_ap_o), .cmd_extra_o(),
        .row2_act_o(), .row2_pre_o(), .row2_bank_o(), .row2_row_o(),
        .stall_bp_o(), .stall_refresh_o(), .stall_turnaround_o(), .stall_tccd_o(),
        .stall_actlimit_o(), .stall_banktimer_o(), .stall_noreq_o(), .stall_zq_o(),
        .dbg_dir_flip_o(), .dbg_dir_o(), .dbg_dir_cause_o(), .dbg_dir_batch_o()
    );
    assign cmd_op_o  = 5'(w_op);
    assign rd_fire_o = w_iv && iss_ready_i;
    assign rd_slot_o = w_is;
    always_comb
        for (int b = 0; b < NB; b++) begin
            h_vld_o[b]                 = w_h[b].vld;
            h_slot_o[b*PTRW +: PTRW]   = PTRW'(w_h[b].slot);
            h_bsr_o[b]                 = w_h[b].behind_same_row;
            h_gated_o[b]               = w_h[b].gated;
            h_more_o[b]                = w_h[b].more;
            h_more2_o[b]               = w_h[b].more2;
            h_gsoon_o[b]               = w_h[b].gsoon;
        end
endmodule

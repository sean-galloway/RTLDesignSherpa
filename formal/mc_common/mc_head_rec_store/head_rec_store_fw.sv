// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal-only wrapper: mc_rd_cmd_cam + mc_bank_head_records with HEAD_EXACT,
// CAM_LOOKUP (MC_LU_ROW_HIT) and BANK_CNT on (the read half of the head-record CAM store,
// scoria TASK-013), with the records flattened to plain vectors so the yosys
// harness needs no struct. Flattened by sv2v together with the RTL.
`timescale 1ns / 1ps

module head_rec_store_fw
    import mc_common_pkg::*;
#(
    parameter int NE   = 4,
    parameter int NB   = 2,
    parameter int RW   = 3,
    parameter int CW   = 2,
    parameter int BKW  = 1,
    parameter int PTRW = 2,
    parameter int CNTW = 3
) (
    input  logic                aclk,
    input  logic                aresetn,
    input  logic                ins_valid_i,
    input  logic [BKW-1:0]      ins_bank_i,
    input  logic [RW-1:0]       ins_row_i,
    input  logic [CW-1:0]       ins_col_i,
    input  logic                issue_valid_i,
    input  logic [PTRW-1:0]     issue_slot_i,
    input  logic [NB-1:0]       ract_i,
    input  logic [NB*RW-1:0]    orow_i,
    output logic                ins_ready_o,
    output logic [NE-1:0]       valid_o,
    output logic [NE*BKW-1:0]   bank_o,
    output logic [NE*RW-1:0]    row_o,
    output logic [NE*NE-1:0]    older_o,
    output logic [NB-1:0]       h_vld_o,  h2_vld_o,  hr_vld_o,
    output logic [NB*PTRW-1:0]  h_slot_o, h2_slot_o, hr_slot_o,
    output logic [NB-1:0]       h_be_o,   h2_be_o,
    output logic [NB*CNTW-1:0]  cnt_o
);
    mc_store_ev_t                 w_ev;
    logic [NE*CW-1:0]             w_col;
    mc_head_rec_t [NB-1:0]        w_h, w_h2;
    mc_head_rec_t [MC_LU_N-1:0][NB-1:0] w_lu;
    logic [NB-1:0][CNTW-1:0]      w_cnt;

    mc_rd_cmd_cam #(
        .NUM_ENTRIES(NE), .N_SCHED_LU(1), .NUM_BANKS(NB), .ROW_WIDTH(RW),
        .COL_WIDTH(CW), .AXI_ID_WIDTH(2), .AGE_WIDTH(4), .RD_RET_DEPTH(4)
    ) u_cam (
        .aclk(aclk), .aresetn(aresetn),
        .ins_valid_i(ins_valid_i), .ins_ready_o(ins_ready_o),
        .ins_bank_i(ins_bank_i), .ins_row_i(ins_row_i), .ins_col_i(ins_col_i),
        .ins_id_i('0), .ins_qos_i('0), .ins_ticket_i('0),
        .ins_merge_o(), .ins_merge_ticket_o(),
        .sched_lu_valid_i('0), .sched_lu_bank_i('0), .sched_lu_row_i('0),
        .sched_lu_hit_o(), .sched_lu_slot_o(), .sched_lu_col_o(),
        .sched_lu_id_o(), .sched_lu_age_o(),
        .sch_valid_o(valid_o), .sch_bank_o(bank_o), .sch_row_o(row_o),
        .sch_col_o(w_col), .sch_older_o(older_o),
        .age_thresh_i(8'd0), .sch_age_exceed_o(), .sch_qos_o(), .sch_head_rel_o(),
        .oldest_valid_o(), .oldest_bank_o(), .oldest_row_o(), .oldest_col_o(),
        .oldest_id_o(), .oldest_slot_o(),
        .issue_valid_i(issue_valid_i), .issue_ready_o(), .issue_slot_i(issue_slot_i),
        .iss_valid_o(), .iss_ready_i(1'b1), .iss_ticket_o(),
        .stat_merge_o(), .ev_o(w_ev), .busy_o()
    );

    mc_bank_head_records #(
        .NUM_ENTRIES(NE), .NUM_BANKS(NB), .ROW_WIDTH(RW), .HEAD_EXACT(1'b1), .CAM_LOOKUP(MC_LU_N'(1) << MC_LU_ROW_HIT), .BANK_CNT(1'b1)
    ) u_rec (
        .clk(aclk), .rst_n(aresetn),
        .sch_valid_i(valid_o), .sch_pend_i('0), .sch_bank_i(bank_o),
        .sch_row_i(row_o), .sch_older_i(older_o),
        .sch_age_exceed_i('0),
        .bank_row_active_i(ract_i), .bank_open_row_i(orow_i),
        .ev_i(w_ev), .blk_i('0), .blk_act_i(1'b0), .blk_chg_i(1'b0),
        .head_o(w_h), .head2_o(w_h2), .lu_o(w_lu), .cnt_o(w_cnt), .iss_oh_o()
    );

    always_comb
        for (int b = 0; b < NB; b++) begin
            h_vld_o[b]  = w_h[b].vld;
            h2_vld_o[b] = w_h2[b].vld;
            hr_vld_o[b] = w_lu[MC_LU_ROW_HIT][b].vld;
            h_be_o[b]   = w_h[b].behind_empty;
            h2_be_o[b]  = w_h2[b].behind_empty;
            h_slot_o [b*PTRW +: PTRW] = PTRW'(w_h[b].slot);
            h2_slot_o[b*PTRW +: PTRW] = PTRW'(w_h2[b].slot);
            hr_slot_o[b*PTRW +: PTRW] = PTRW'(w_lu[MC_LU_ROW_HIT][b].slot);
            cnt_o[b*CNTW +: CNTW]     = w_cnt[b];
        end
endmodule : head_rec_store_fw

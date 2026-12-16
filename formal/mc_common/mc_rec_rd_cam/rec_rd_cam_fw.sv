// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Flat-port wrapper of mc_rec_rd_cam for its formal harness: the record struct
// in and the event struct out become plain ports, so the harness (read by
// yosys after sv2v has flattened the packages away) needs no package type.
// sv2v'd together with the RTL (filelists/fw.f).
`timescale 1ns / 1ps
module rec_rd_cam_fw
    import mc_common_pkg::*;
    import mc_rec_pkg::*;
#(
    parameter int N      = 4,
    parameter int NB     = 2,
    parameter int RW     = 2,
    parameter int CW     = 4,
    parameter int IW     = 1,
    parameter int BPB    = 2,
    parameter int STRIDE = 2,
    parameter int PTRW   = $clog2(N),
    parameter int BKW    = $clog2(NB),
    parameter int BCW    = (BPB > 1) ? $clog2(BPB) : 1,
    parameter int LW     = 8,         // shipping width: $clog2(REC_MAX_BURSTS 255 + 1) (MC-043 width ruling)
    parameter bit TOT_SPLIT = 1'b0    // MC-049: the same-id total as r_ahead + r_left
) (
    input  logic            aclk,
    input  logic            aresetn,
    input  logic            ins_valid,
    output logic            ins_ready,
    input  logic [BKW-1:0]  ins_bank,
    input  logic [RW-1:0]   ins_row,
    input  logic [CW-1:0]   ins_col,
    input  logic [IW-1:0]   ins_id,
    input  logic [LW-1:0]   ins_left,
    input  logic [BCW-1:0]  ins_skip,
    input  logic [BCW-1:0]  ins_keep,
    input  logic            ins_rlast,
    output logic [N-1:0]    sch_valid,
    output logic [N-1:0]    sch_col_ok,
    output logic [N*BKW-1:0] sch_bank,
    output logic [N*RW-1:0] sch_row,
    output logic [N*CW-1:0] sch_col,
    input  logic            issue_valid,
    output logic            issue_ready,
    input  logic [PTRW-1:0] issue_slot,
    output logic            iss_valid,
    input  logic            iss_ready,
    output logic [IW-1:0]   iss_id,
    output logic [BCW-1:0]  iss_skip,
    output logic [BCW-1:0]  iss_keep,
    output logic            iss_last,
    output logic            ev_ins,
    output logic [PTRW-1:0] ev_ins_slot,
    output logic            ev_pop,
    output logic            ev_step
);
    mc_rec_rd_t rec;
    mc_rec_ev_t ev;
    always_comb begin
        rec       = '0;
        rec.bank  = MC_REC_BANK_W'(ins_bank);
        rec.row   = MC_REC_ROW_W'(ins_row);
        rec.col   = MC_REC_COL_W'(ins_col);
        rec.id    = MC_REC_ID_W'(ins_id);
        rec.left  = ins_left;
        rec.skip  = MC_REC_BEAT_W'(ins_skip);
        rec.keep  = MC_REC_BEAT_W'(ins_keep);
        rec.rlast = ins_rlast;
    end

    mc_rec_rd_cam #(
        .NUM_ENTRIES(N), .NUM_BANKS(NB), .ROW_WIDTH(RW), .COL_WIDTH(CW),
        .AXI_ID_WIDTH(IW), .AGE_WIDTH(4), .AXI_BEATS_PER_BURST(BPB), .COL_STRIDE(STRIDE),
        .LW(LW), .TOT_SPLIT(TOT_SPLIT)
    ) u_cam (
        .aclk(aclk), .aresetn(aresetn),
        .ins_valid_i(ins_valid), .ins_ready_o(ins_ready), .ins_rec_i(rec),
        .sch_valid_o(sch_valid), .sch_col_ok_o(sch_col_ok), .sch_sid_o(), .sch_more_o(),
        .sch_bank_o(sch_bank), .sch_row_o(sch_row), .sch_col_o(sch_col), .sch_id_o(),
        .sch_left_o(), .sch_older_o(), .age_thresh_i(8'd0), .sch_age_exceed_o(),
        .sch_qos_o(),
        .issue_valid_i(issue_valid), .issue_ready_o(issue_ready), .issue_slot_i(issue_slot),
        .iss_valid_o(iss_valid), .iss_ready_i(iss_ready), .iss_id_o(iss_id),
        .iss_skip_o(iss_skip), .iss_keep_o(iss_keep), .iss_last_o(iss_last), .iss_mlast_o(),
        .ev_o(ev), .busy_o(),
        .sch_gsoon_o()
    );

    assign ev_ins      = ev.base.ins;
    assign ev_ins_slot = PTRW'(ev.base.ins_slot);
    assign ev_pop      = ev.base.pop;
    assign ev_step     = ev.step;
endmodule

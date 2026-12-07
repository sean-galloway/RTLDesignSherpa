// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Macro testbench top for the head-record CAM store (scoria TASK-013):
// mc_storage_plane with HEAD_EXACT / CAM_LOOKUP (MC_LU_ROW_HIT) / BANK_CNT on. cocotb drives
// the plane's push / fill / commit / issue ports and the streak-block inputs,
// and reads back the per-entry vectors, the records (flattened per field so
// the Python model needs no struct packing) and the per-bank counts. Two
// internal views are brought out for the reference model: each CAM's
// allocated-entry vector (the count's ground truth) and the rsync strobe of
// the write CAM's event struct (the one cycle a record may legally read 0).
`timescale 1ns / 1ps
`include "reset_defs.svh"

module mc_head_rec_store_tb_top
    import mc_common_pkg::*;
#(
    parameter int NUM_ENTRIES = 16,
    parameter int NUM_BANKS   = 8,
    parameter int ROW_WIDTH   = 14,
    parameter int COL_WIDTH   = 10,
    parameter int BEATS       = 2,
    parameter bit WR_MERGE_EN = 1'b0,
    parameter bit RD_MERGE_EN = 1'b0,
    parameter int IW   = 4,
    parameter int DW   = 32,
    parameter int SW   = DW / 8,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int PTRW = $clog2(NUM_ENTRIES),
    parameter int TW   = 5,
    parameter int CNTW = $clog2(NUM_ENTRIES + 1),
    parameter int NR   = 3     // records per bank and direction: head, head2, hit
) (
    input  logic                         clk,
    input  logic                         rst_n,
    // write admission + data
    input  logic                         aw_valid,
    output logic                         aw_ready,
    input  logic [BKW-1:0]               aw_bank,
    input  logic [ROW_WIDTH-1:0]         aw_row,
    input  logic [COL_WIDTH-1:0]         aw_col,
    input  logic [IW-1:0]                aw_id,
    input  logic                         wd_valid,
    output logic                         wd_ready,
    input  logic                         wd_last,
    // read admission
    input  logic                         ar_valid,
    output logic                         ar_ready,
    input  logic [BKW-1:0]               ar_bank,
    input  logic [ROW_WIDTH-1:0]         ar_row,
    input  logic [COL_WIDTH-1:0]         ar_col,
    input  logic [IW-1:0]                ar_id,
    input  logic [TW-1:0]                ar_ticket,
    // scheduler side
    input  logic [7:0]                   age_thresh,
    input  logic                         commit_valid,
    output logic                         commit_ready,
    input  logic [PTRW-1:0]              commit_slot,
    input  logic                         issue_valid,
    output logic                         issue_ready,
    input  logic [PTRW-1:0]              issue_slot,
    input  logic                         iss_ready,
    input  logic                         cm_ready,
    input  logic [NUM_BANKS-1:0]         row_active,
    input  logic [NUM_BANKS*ROW_WIDTH-1:0] open_row,
    input  logic [NUM_ENTRIES-1:0]       wr_blk,
    input  logic [NUM_ENTRIES-1:0]       rd_blk,
    input  logic                         blk_act,
    input  logic                         blk_chg,
    // per-entry vectors
    output logic [NUM_ENTRIES-1:0]              wr_valid,
    output logic [NUM_ENTRIES-1:0]              wr_pend,
    output logic [NUM_ENTRIES*BKW-1:0]          wr_bank,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0]    wr_row,
    output logic [NUM_ENTRIES*COL_WIDTH-1:0]    wr_col,
    output logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  wr_older,
    output logic [NUM_ENTRIES-1:0]              wr_agex,
    output logic [NUM_ENTRIES-1:0]              wr_alloc,
    output logic [NUM_ENTRIES-1:0]              rd_valid,
    output logic [NUM_ENTRIES*BKW-1:0]          rd_bank,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0]    rd_row,
    output logic [NUM_ENTRIES*COL_WIDTH-1:0]    rd_col,
    output logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  rd_older,
    output logic [NUM_ENTRIES-1:0]              rd_agex,
    output logic                                wr_rsync,
    output logic [3:0]                          wr_rsync_bank,
    // records: index (dir*NR + rec)*NUM_BANKS + bank; dir 0 = rd, 1 = wr;
    // rec 0 = head, 1 = head2, 2 = hit
    output logic [2*NR*NUM_BANKS-1:0]                rec_vld,
    output logic [2*NR*NUM_BANKS*MC_HEAD_SLOT_W-1:0] rec_slot,
    output logic [2*NR*NUM_BANKS-1:0]                rec_bempty,
    output logic [2*NR*NUM_BANKS-1:0]                rec_bsr,
    output logic [2*NR*NUM_BANKS-1:0]                rec_age,
    output logic [2*NR*NUM_BANKS-1:0]                rec_hit,
    output logic [NUM_BANKS*CNTW-1:0]                wr_cnt,
    output logic [NUM_BANKS*CNTW-1:0]                rd_cnt
);

    mc_head_rec_t [NUM_BANKS-1:0] w_wh, w_wh2, w_rh, w_rh2;
    mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] w_wlu, w_rlu;
    logic [NUM_BANKS-1:0][CNTW-1:0] w_wcnt, w_rcnt;
    logic w_iss_valid, w_wd_dummy;

    mc_storage_plane #(
        .AXI_ID_WIDTH       (IW),
        .AXI_DATA_WIDTH     (DW),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .AXI_BEATS_PER_BURST(BEATS),
        .NUM_ENTRIES        (NUM_ENTRIES),
        .N_SCHED_LU         (NUM_BANKS),
        .RD_RET_DEPTH       (1 << TW),
        .WR_MERGE_EN        (WR_MERGE_EN),
        .RD_MERGE_EN        (RD_MERGE_EN),
        .HEAD_EXACT         (1'b1),
        .CAM_LOOKUP         (MC_LU_N'(1) << MC_LU_ROW_HIT),
        .BANK_CNT           (1'b1)
    ) u_dut (
        .aclk               (clk),
        .aresetn            (rst_n),
        .aw_push_valid_i    (aw_valid),
        .aw_push_ready_o    (aw_ready),
        .aw_push_bank_i     (aw_bank),
        .aw_push_row_i      (aw_row),
        .aw_push_col_i      (aw_col),
        .aw_push_id_i       (aw_id),
        .aw_push_qos_i      (4'd0),
        .aw_push_agg_i      (1'b0),
        .aw_push_last_i     (1'b1),
        .wd_valid_i         (wd_valid),
        .wd_ready_o         (wd_ready),
        .wd_data_i          ({DW{1'b1}}),
        .wd_strb_i          ({SW{1'b1}}),
        .wd_last_i          (wd_last),
        .wr_done_valid_o    (),
        .wr_done_ready_i    (1'b1),
        .wr_done_id_o       (),
        .stat_merge_o       (),
        .stat_rd_merge_o    (),
        .snarf_probe_valid_i(1'b0),
        .snarf_probe_bank_i ('0),
        .snarf_probe_row_i  ('0),
        .snarf_probe_col_i  ('0),
        .snarf_probe_id_i   ('0),
        .snarf_probe_len_i  ('0),
        .snarf_hit_o        (),
        .snarf_accept_i     (1'b0),
        .snarf_rd_valid_o   (),
        .snarf_rd_ready_i   (1'b1),
        .snarf_rd_data_o    (),
        .snarf_rd_last_o    (),
        .ar_push_valid_i    (ar_valid),
        .ar_push_ready_o    (ar_ready),
        .ar_push_bank_i     (ar_bank),
        .ar_push_row_i      (ar_row),
        .ar_push_col_i      (ar_col),
        .ar_push_id_i       (ar_id),
        .ar_push_qos_i      (4'd0),
        .rt_alloc_ready_i   (1'b1),
        .rt_alloc_ticket_i  (ar_ticket),
        .rd_iss_ready_i     (iss_ready),
        .rd_iss_valid_o     (w_iss_valid),
        .rd_iss_ticket_o    (),
        .rd_cam_ins_ready_o (),
        .rd_ins_merge_o     (),
        .rd_ins_merge_ticket_o(),
        .sched_age_thresh_i (age_thresh),
        .wr_commit_valid_i  (commit_valid),
        .wr_commit_ready_o  (commit_ready),
        .wr_commit_ready_now_o(),
        .wr_commit_slot_i   (commit_slot),
        .rd_issue_valid_i   (issue_valid),
        .rd_issue_ready_o   (issue_ready),
        .rd_issue_slot_i    (issue_slot),
        .wr_sch_valid_o     (wr_valid),
        .wr_sch_bank_o      (wr_bank),
        .wr_sch_row_o       (wr_row),
        .wr_sch_col_o       (wr_col),
        .wr_sch_older_o     (wr_older),
        .wr_sch_pend_o      (wr_pend),
        .wr_sch_age_exceed_o(wr_agex),
        .wr_sch_qos_o       (),
        .wr_sch_head_rel_o  (),
        .rd_sch_valid_o     (rd_valid),
        .rd_sch_bank_o      (rd_bank),
        .rd_sch_row_o       (rd_row),
        .rd_sch_col_o       (rd_col),
        .rd_sch_older_o     (rd_older),
        .rd_sch_age_exceed_o(rd_agex),
        .rd_sch_qos_o       (),
        .rd_sch_head_rel_o  (),
        .wr_cm_rd_valid_o   (),
        .wr_cm_rd_ready_i   (cm_ready),
        .wr_cm_rd_data_o    (),
        .wr_cm_rd_strb_o    (),
        .wr_cm_rd_last_o    (),
        .bank_row_active_i  (row_active),
        .bank_open_row_i    (open_row),
        .wr_head_o          (w_wh),
        .wr_head2_o         (w_wh2),
        .rd_head_o          (w_rh),
        .rd_head2_o         (w_rh2),
        .wr_lu_o            (w_wlu),
        .rd_lu_o            (w_rlu),
        .wr_bank_cnt_o      (w_wcnt),
        .rd_bank_cnt_o      (w_rcnt),
        .wr_sch_blk_i       (wr_blk),
        .rd_sch_blk_i       (rd_blk),
        .sch_blk_act_i      (blk_act),
        .sch_blk_chg_i      (blk_chg),
        .busy_o             ()
    );

    // internal views for the reference model
    always_comb begin
        for (int i = 0; i < NUM_ENTRIES; i++)
            wr_alloc[i] = u_dut.u_wr_cam.r_valid[i];
        wr_rsync      = u_dut.w_wr_ev.rsync;
        wr_rsync_bank = u_dut.w_wr_ev.rsync_bank;
    end

    function automatic mc_head_rec_t f_rec(input int dir, input int rec, input int b);
        if (dir == 0) return (rec == 0) ? w_rh[b] : (rec == 1) ? w_rh2[b] : w_rlu[MC_LU_ROW_HIT][b];
        else          return (rec == 0) ? w_wh[b] : (rec == 1) ? w_wh2[b] : w_wlu[MC_LU_ROW_HIT][b];
    endfunction

    always_comb begin
        for (int d = 0; d < 2; d++)
            for (int r = 0; r < NR; r++)
                for (int b = 0; b < NUM_BANKS; b++) begin
                    automatic int k = (d * NR + r) * NUM_BANKS + b;
                    automatic mc_head_rec_t x = f_rec(d, r, b);
                    rec_vld[k]                                  = x.vld;
                    rec_slot[k*MC_HEAD_SLOT_W +: MC_HEAD_SLOT_W] = x.slot;
                    rec_bempty[k]                               = x.behind_empty;
                    rec_bsr[k]                                  = x.behind_same_row;
                    rec_age[k]                                  = x.age_exceed;
                    rec_hit[k]                                  = x.hit;
                end
        for (int b = 0; b < NUM_BANKS; b++) begin
            wr_cnt[b*CNTW +: CNTW] = w_wcnt[b];
            rd_cnt[b*CNTW +: CNTW] = w_rcnt[b];
        end
    end

    wire _unused = &{1'b0, w_iss_valid, w_wd_dummy};
    assign w_wd_dummy = 1'b0;

endmodule : mc_head_rec_store_tb_top

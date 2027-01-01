// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_store_bank_fifo
// Description: The per-bank FIFO storage-plane (granite, gabbro; the budget
//          build with NUM_QUEUES above 0). One of the two approved
//          storage-planes; the other is mc_store_cam. It takes the single
//          axi4-plane's record interface and keeps ONE QUEUE ENTRY PER DRAM
//          BURST (Micro Architect rulings 2026-12-27): each record is
//          expanded into its bursts here, at the store's intake, and
//          mc_bank_fifo_store (the queues, the pool age, the head records)
//          is unchanged behind it.
//
//   write record -> expander -> one aw push per DRAM burst -> mc_bank_fifo_store
//   read record  -> expander -> one ar push per DRAM burst -> mc_bank_fifo_store
//                            -> one return ticket per burst (rd_alloc_*),
//                               taken in AR order with the burst's window
//   W beats (whole bursts, padded by the axi4-plane) -> mc_bank_fifo_store
//
//          Each expander holds one record and pushes its bursts one per
//          cycle, column COL_STRIDE apart; the next record is taken the cycle
//          the last burst leaves. The per-bank cap, the pool bound on reads
//          in flight and the age rule all count bursts, as before.
//
// Parameters: as mc_bank_fifo_store, plus
//   - COL_STRIDE: column step per DRAM burst, in mapper column units
// Notes:
//   - Needs RD_RETURN_RING = 1 on the axi4-plane: the queues issue reads of
//     one id out of AR order across banks. With NUM_QUEUES above 1 the plane
//     may build RD_LANES = NUM_QUEUES (mc_rd_return_lanes) on rd_alloc_lane_o.
//   - The store never pads. No snarf and no combining (MERGE_EN is 0).
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_store_bank_fifo
    import mc_common_pkg::*;
    import mc_rec_pkg::*;
#(
    parameter int NUM_QUEUES         = 0,   // 0 = one queue per bank; N > 0 = N tag-bound queues per direction
    parameter int NUM_ENTRIES        = 8,
    parameter int BANK_FIFO_DEPTH    = 0,
    parameter int BANK_CAP_MIXED     = 0,
    parameter bit HAS_AGE            = 1'b1,
    parameter bit HEAD2_EN           = 1'b1,
    parameter int AXI_ID_WIDTH       = 8,
    parameter int AXI_DATA_WIDTH     = 64,
    parameter int NUM_RANKS          = 1,
    parameter int NUM_BANKS          = 8,
    parameter int ROW_WIDTH          = 14,
    parameter int COL_WIDTH          = 10,
    parameter int AXI_BEATS_PER_BURST = 4,
    parameter int COL_STRIDE         = 8,
    parameter int RD_RET_DEPTH       = 32,
    parameter int WR_DATA_BUF_WORDS  = 16,
    parameter bit HEAD_BYPASS        = 1'b0,
    parameter bit AR_DIRECT          = 1'b0,
    parameter bit POP_REG            = 1'b0,
    parameter logic [MC_LU_N-1:0] CAM_LOOKUP = '0,
    // Derived
    parameter int IW   = AXI_ID_WIDTH,
    parameter int DW   = AXI_DATA_WIDTH,
    parameter int SW   = AXI_DATA_WIDTH / 8,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int PTRW = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1,
    parameter int RTW  = $clog2(RD_RET_DEPTH),
    parameter int LNW  = (NUM_QUEUES > 1) ? $clog2(NUM_QUEUES) : 1,
    parameter int BCW  = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1
) (
    input  logic                     aclk,
    input  logic                     aresetn,

    //=========================================================================
    // Record interface from mc_axi4_plane (the same for every storage-plane)
    //=========================================================================
    input  logic                     aw_rec_valid_i,
    output logic                     aw_rec_ready_o,
    input  mc_rec_wr_t               aw_rec_i,
    input  logic                     wd_valid_i,      // whole DRAM bursts, padded
    output logic                     wd_ready_o,
    input  logic [DW-1:0]            wd_data_i,
    input  logic [SW-1:0]            wd_strb_i,
    input  logic                     wd_last_i,
    output logic                     wr_done_valid_o, // one per AW
    input  logic                     wr_done_ready_i,
    output logic [IW-1:0]            wr_done_id_o,
    input  logic                     ar_rec_valid_i,
    output logic                     ar_rec_ready_o,
    input  mc_rec_rd_t               ar_rec_i,
    // return ticket, one per DRAM burst, at the burst's admission (AR order)
    output logic                     rd_alloc_valid_o,
    input  logic                     rd_alloc_ready_i,
    output logic [IW-1:0]            rd_alloc_id_o,
    output logic [BCW-1:0]           rd_alloc_skip_o,
    output logic [BCW-1:0]           rd_alloc_keep_o,
    output logic                     rd_alloc_last_o,
    output logic [LNW-1:0]           rd_alloc_lane_o,   // the burst's read queue (NUM_QUEUES > 1; else 0)
    input  logic [RTW-1:0]           rd_alloc_ticket_i,
    // the burst's read command issued
    output logic                     rd_iss_valid_o,
    input  logic                     rd_iss_ready_i,
    output logic [RTW-1:0]           rd_iss_ticket_o,

    //=========================================================================
    // Scheduler contract (mc_bank_fifo_store's, unchanged)
    //=========================================================================
    input  logic [7:0]               sched_age_thresh_i,
    input  logic                     wr_commit_valid_i,
    output logic                     wr_commit_ready_o,
    output logic                     wr_commit_ready_now_o,
    input  logic [PTRW-1:0]          wr_commit_slot_i,
    input  logic                     rd_issue_valid_i,
    output logic                     rd_issue_ready_o,
    input  logic [PTRW-1:0]          rd_issue_slot_i,
    input  logic                     wr_commit_cand_i,
    input  logic                     rd_issue_cand_i,
    input  logic [BKW-1:0]           cand_bank_i,
    input  logic                     cand_second_i,
    input  logic [NUM_BANKS-1:0]           bank_row_active_i,
    input  logic [NUM_BANKS*ROW_WIDTH-1:0] bank_open_row_i,
    output mc_head_rec_t [NUM_BANKS-1:0]   wr_head_o,
    output mc_head_rec_t [NUM_BANKS-1:0]   wr_head2_o,
    output mc_head_rec_t [NUM_BANKS-1:0]   rd_head_o,
    output mc_head_rec_t [NUM_BANKS-1:0]   rd_head2_o,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0] wr_sch_row_o,
    output logic [NUM_ENTRIES*COL_WIDTH-1:0] wr_sch_col_o,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0] rd_sch_row_o,
    output logic [NUM_ENTRIES*COL_WIDTH-1:0] rd_sch_col_o,

    //=========================================================================
    // Write data drain -> DFI
    //=========================================================================
    output logic                     wr_cm_rd_valid_o,
    input  logic                     wr_cm_rd_ready_i,
    output logic [DW-1:0]            wr_cm_rd_data_o,
    output logic [SW-1:0]            wr_cm_rd_strb_o,
    output logic                     wr_cm_rd_last_o,

    //=========================================================================
    // Observability
    //=========================================================================
    output logic                     ev_aw_stall_o,   // a write burst waits for the store
    output logic                     ev_ar_stall_o,   // a read burst waits for the store
    output mc_age_evt_t              age_evt_o,
    output logic                     busy_o
);

    localparam int LW = MC_REC_LEFT_W;

    // ======================================================================
    // Write expander: one record -> its DRAM bursts, one push per cycle
    // ======================================================================
    logic                 r_w_vld;
    logic [BKW-1:0]       r_w_bank;
    logic [ROW_WIDTH-1:0] r_w_row;
    logic [COL_WIDTH-1:0] r_w_col;
    logic [IW-1:0]        r_w_id;
    logic [3:0]           r_w_qos;
    logic [LW-1:0]        r_w_left;
    logic                 r_w_last;
    logic                 w_aw_ready, w_aw_fire, w_w_lastb, w_w_take;

    assign w_w_lastb      = (r_w_left == LW'(1));
    assign w_aw_fire      = r_w_vld && w_aw_ready;
    assign aw_rec_ready_o = !r_w_vld || (w_aw_fire && w_w_lastb);
    assign w_w_take       = aw_rec_valid_i && aw_rec_ready_o;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_w_vld <= 1'b0;
        else if (w_w_take)          r_w_vld <= 1'b1;
        else if (w_aw_fire && w_w_lastb) r_w_vld <= 1'b0;
    )
    always_ff @(posedge aclk) begin
        if (w_w_take) begin
            r_w_bank <= BKW'(aw_rec_i.bank);
            r_w_row  <= ROW_WIDTH'(aw_rec_i.row);
            r_w_col  <= COL_WIDTH'(aw_rec_i.col);
            r_w_id   <= IW'(aw_rec_i.id);
            r_w_qos  <= aw_rec_i.qos;
            r_w_left <= aw_rec_i.left;
            r_w_last <= aw_rec_i.last;
        end else if (w_aw_fire) begin
            r_w_col  <= r_w_col + COL_WIDTH'(COL_STRIDE);
            r_w_left <= r_w_left - LW'(1);
        end
    end

    // ======================================================================
    // Read expander: one record -> its DRAM bursts, a return ticket each
    // ======================================================================
    logic                 r_r_vld, r_r_first;
    logic [BKW-1:0]       r_r_bank;
    logic [ROW_WIDTH-1:0] r_r_row;
    logic [COL_WIDTH-1:0] r_r_col;
    logic [IW-1:0]        r_r_id;
    logic [3:0]           r_r_qos;
    logic [LW-1:0]        r_r_left;
    logic [BCW-1:0]       r_r_skip, r_r_keep;
    logic                 r_r_rlast;
    logic                 w_ar_ready, w_ar_fire, w_r_lastb, w_r_take, w_cam_ins_ready;

    assign w_r_lastb      = (r_r_left == LW'(1));
    assign w_ar_fire      = r_r_vld && w_ar_ready;
    assign ar_rec_ready_o = !r_r_vld || (w_ar_fire && w_r_lastb);
    assign w_r_take       = ar_rec_valid_i && ar_rec_ready_o;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_r_vld <= 1'b0;
        else if (w_r_take)          r_r_vld <= 1'b1;
        else if (w_ar_fire && w_r_lastb) r_r_vld <= 1'b0;
    )
    always_ff @(posedge aclk) begin
        if (w_r_take) begin
            r_r_bank  <= BKW'(ar_rec_i.bank);
            r_r_row   <= ROW_WIDTH'(ar_rec_i.row);
            r_r_col   <= COL_WIDTH'(ar_rec_i.col);
            r_r_id    <= IW'(ar_rec_i.id);
            r_r_qos   <= ar_rec_i.qos;
            r_r_left  <= ar_rec_i.left;
            r_r_skip  <= BCW'(ar_rec_i.skip);
            r_r_keep  <= BCW'(ar_rec_i.keep);
            r_r_rlast <= ar_rec_i.rlast;
            r_r_first <= 1'b1;
        end else if (w_ar_fire) begin
            r_r_col   <= r_r_col + COL_WIDTH'(COL_STRIDE);
            r_r_left  <= r_r_left - LW'(1);
            r_r_first <= 1'b0;
        end
    end

    // the ticket is taken with the burst's admission: the store takes the
    // push exactly when the ring grants (its ready is cam-insert AND ring)
    assign rd_alloc_valid_o = r_r_vld && w_cam_ins_ready;
    assign rd_alloc_id_o    = r_r_id;
    assign rd_alloc_skip_o  = r_r_first ? r_r_skip : '0;
    assign rd_alloc_keep_o  = w_r_lastb ? r_r_keep : BCW'(AXI_BEATS_PER_BURST - 1);
    assign rd_alloc_last_o  = r_r_rlast && w_r_lastb;

    logic w_store_busy;

    // ======================================================================
    // The per-bank FIFO store, one entry per DRAM burst
    // ======================================================================
    mc_bank_fifo_store #(
        .NUM_QUEUES         (NUM_QUEUES),
        .NUM_ENTRIES        (NUM_ENTRIES),
        .BANK_FIFO_DEPTH    (BANK_FIFO_DEPTH),
        .BANK_CAP_MIXED     (BANK_CAP_MIXED),
        .HAS_AGE            (HAS_AGE),
        .MERGE_EN           (1'b0),
        .HEAD2_EN           (HEAD2_EN),
        .AXI_ID_WIDTH       (IW),
        .AXI_DATA_WIDTH     (DW),
        .NUM_RANKS          (NUM_RANKS),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
        .RD_RET_DEPTH       (RD_RET_DEPTH),
        .WR_DATA_BUF_WORDS  (WR_DATA_BUF_WORDS),
        .HEAD_BYPASS        (HEAD_BYPASS),
        .AR_DIRECT          (AR_DIRECT),
        .POP_REG            (POP_REG),
        .CAM_LOOKUP         (CAM_LOOKUP)
    ) u_store (
        .aclk               (aclk),
        .aresetn            (aresetn),
        .aw_push_valid_i    (r_w_vld),
        .aw_push_ready_o    (w_aw_ready),
        .aw_push_bank_i     (r_w_bank),
        .aw_push_row_i      (r_w_row),
        .aw_push_col_i      (r_w_col),
        .aw_push_id_i       (r_w_id),
        .aw_push_qos_i      (r_w_qos),
        .aw_push_agg_i      (1'b0),
        .aw_push_last_i     (r_w_last && w_w_lastb),
        .wd_valid_i         (wd_valid_i),
        .wd_ready_o         (wd_ready_o),
        .wd_data_i          (wd_data_i),
        .wd_strb_i          (wd_strb_i),
        .wd_last_i          (wd_last_i),
        .wr_done_valid_o    (wr_done_valid_o),
        .wr_done_ready_i    (wr_done_ready_i),
        .wr_done_id_o       (wr_done_id_o),
        .snarf_probe_valid_i(1'b0),
        .snarf_probe_bank_i ('0),
        .snarf_probe_row_i  ('0),
        .snarf_probe_col_i  ('0),
        .snarf_probe_id_i   ('0),
        .snarf_probe_len_i  ('0),
        .snarf_hit_o        (),
        .snarf_accept_i     (1'b0),
        .snarf_rd_valid_o   (),
        .snarf_rd_ready_i   (1'b0),
        .snarf_rd_data_o    (),
        .snarf_rd_last_o    (),
        .ar_push_valid_i    (r_r_vld),
        .ar_push_ready_o    (w_ar_ready),
        .ar_push_bank_i     (r_r_bank),
        .ar_push_row_i      (r_r_row),
        .ar_push_col_i      (r_r_col),
        .ar_push_id_i       (r_r_id),
        .ar_push_qos_i      (r_r_qos),
        .rt_alloc_ready_i   (rd_alloc_ready_i),
        .rt_alloc_ticket_i  (rd_alloc_ticket_i),
        .rd_iss_ready_i     (rd_iss_ready_i),
        .rd_iss_valid_o     (rd_iss_valid_o),
        .rd_iss_ticket_o    (rd_iss_ticket_o),
        .rd_cam_ins_ready_o (w_cam_ins_ready),
        .rd_alloc_lane_o    (rd_alloc_lane_o),
        .sched_age_thresh_i (sched_age_thresh_i),
        .wr_commit_valid_i  (wr_commit_valid_i),
        .wr_commit_ready_o  (wr_commit_ready_o),
        .wr_commit_ready_now_o(wr_commit_ready_now_o),
        .wr_commit_slot_i   (wr_commit_slot_i),
        .rd_issue_valid_i   (rd_issue_valid_i),
        .rd_issue_ready_o   (rd_issue_ready_o),
        .rd_issue_slot_i    (rd_issue_slot_i),
        .wr_commit_cand_i   (wr_commit_cand_i),
        .rd_issue_cand_i    (rd_issue_cand_i),
        .cand_bank_i        (cand_bank_i),
        .cand_second_i      (cand_second_i),
        .bank_row_active_i  (bank_row_active_i),
        .bank_open_row_i    (bank_open_row_i),
        .wr_head_o          (wr_head_o),
        .wr_head2_o         (wr_head2_o),
        .rd_head_o          (rd_head_o),
        .rd_head2_o         (rd_head2_o),
        .wr_sch_row_o       (wr_sch_row_o),
        .wr_sch_col_o       (wr_sch_col_o),
        .rd_sch_row_o       (rd_sch_row_o),
        .rd_sch_col_o       (rd_sch_col_o),
        .wr_cm_rd_valid_o   (wr_cm_rd_valid_o),
        .wr_cm_rd_ready_i   (wr_cm_rd_ready_i),
        .wr_cm_rd_data_o    (wr_cm_rd_data_o),
        .wr_cm_rd_strb_o    (wr_cm_rd_strb_o),
        .wr_cm_rd_last_o    (wr_cm_rd_last_o),
        .busy_o             (w_store_busy),
        .ar_merge_o         (),
        .ar_merge_ticket_o  (),
        .stat_wr_merge_o    (),
        .stat_rd_merge_o    (),
        .age_evt_o          (age_evt_o)
    );

    assign ev_aw_stall_o = r_w_vld && !w_aw_ready;
    assign ev_ar_stall_o = r_r_vld && !w_ar_ready;
    assign busy_o        = w_store_busy || r_w_vld || r_r_vld;

    wire _unused = &{1'b0, aw_rec_i.skip, aw_rec_i.keep, aw_rec_i.first};

endmodule : mc_store_bank_fifo

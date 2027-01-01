// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_tagq_fifo_store
// Purpose: aplite's storage backend (memory-controllers MC-051, the Micro
//          Architect's 2026-12-24 redirect): granite's per-bank FIFO store
//          with NUM_QUEUES tag-bound queues per direction in place of one
//          queue per bank. "For the traffic I expect for aplite, only 1-2
//          banks will be used at a time."
//
//          The store IS mc_bank_fifo_store, unmodified, instantiated with
//          2 x NUM_QUEUES "banks": inner bank q (q < NUM_QUEUES) is write
//          queue q, inner bank NUM_QUEUES + q is read queue q. Each inner
//          bank therefore carries one live direction, which gives each queue
//          its own open-row image (the inner store reads one image per bank
//          for both of its directions). The inner store's other queue per
//          inner bank never takes a push and folds away.
//
//          What this wrapper adds:
//          - A BANK TAG per queue. A push for a bank whose tag a queue holds
//            joins that queue (even an empty one: a bank never sits in two
//            queues). Otherwise it binds the lowest EMPTY queue, retagged at
//            the take. With no such queue the push waits (ready low) until a
//            queue empties; the beats behind it wait in order, as the intake
//            is in order. A queue is empty when the wrapper's own count of
//            its entries is zero: +1 at the push take (the inner store's
//            admission hold counts), -1 at the commit / issue that names one
//            of the queue's records.
//          - The row image per queue, muxed by its tag; the records decoded
//            back onto the NUM_BANKS-wide arrays the pick reads (tags are
//            unique, so the OR is a select).
//          - The read column gate (the AR-order gate): every read column
//            issues in AR order across the queues. A FIFO of queue numbers in
//            AR order is pushed at the AR take and popped at the issue; the
//            read records of a queue other than its head are HIDDEN (vld 0:
//            no column, and no ACT / PRE either). Not shown `gated`: the
//            pick's GATED_ROW needs post-edge records (EXACT_REC), and on this
//            lagged store its speculation re-fired the column just fired (the
//            char harness's every / defaults cells, 2026-12-24). R then
//            leaves the DFI in AR order, so the AR-order intake FIFO, the
//            plain read return FIFO (mc_rd_return_fifo) and the narrow pack
//            all stand unchanged. Priced in the model (MC-051, ar_hide).
//            head2 takes the head's gate: the pick reads head2 only in the
//            pop shadow, the cycle after its queue's head issued, when the
//            order FIFO has popped that head and head2 is the new front.
//          Writes commit in any order across queues: the inner store's B
//          release queue returns B in AW order (granite BUG-001).
//
// Parameters:
//   - NUM_QUEUES: queues per direction, 1 .. NUM_BANKS-1 (aplite: 2, a build
//     parameter; the PRD range is 2 to 3)
//   - the rest: mc_bank_fifo_store's, passed through (MERGE_EN must be 0)
// Notes:
//   - Pairs with SCHED_CORE = BANK_PICK, GATED_ROW 0, EXACT_REC 0 (granite_core),
//     the pick exactly as granite's own store runs it.
//   - The pick's cand_bank_i (merge search only) is translated to the queue.
//
// Documentation: vault/tracking/.../memory-controllers/task/active/MC-051.md

`timescale 1ns / 1ps
`include "reset_defs.svh"

module mc_tagq_fifo_store
    import mc_common_pkg::*;
#(
    parameter int NUM_QUEUES         = 2,
    parameter int NUM_ENTRIES        = 8,
    parameter int BANK_FIFO_DEPTH    = 0,
    parameter int BANK_CAP_MIXED     = 0,
    parameter bit HAS_AGE            = 1'b1,
    parameter bit MERGE_EN           = 1'b0,
    parameter bit HEAD2_EN           = 1'b1,
    parameter int AXI_ID_WIDTH       = 8,
    parameter int AXI_DATA_WIDTH     = 64,
    parameter int NUM_RANKS          = 1,
    parameter int NUM_BANKS          = 8,
    parameter int ROW_WIDTH          = 14,
    parameter int COL_WIDTH          = 10,
    parameter int AXI_BEATS_PER_BURST = 4,
    parameter int RD_RET_DEPTH       = 32,
    parameter int WR_DATA_BUF_WORDS  = 16,
    parameter bit HEAD_BYPASS        = 1'b0,
    parameter bit AR_DIRECT          = 1'b0,
    parameter bit POP_REG            = 1'b0,

    // Derived
    parameter int IW   = AXI_ID_WIDTH,
    parameter int DW   = AXI_DATA_WIDTH,
    parameter int SW   = AXI_DATA_WIDTH / 8,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int PTRW = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1,
    parameter int RTW  = $clog2(RD_RET_DEPTH)
) (
    input  logic                aclk,
    input  logic                aresetn,

    input  logic                aw_push_valid_i,
    output logic                aw_push_ready_o,
    input  logic [BKW-1:0]      aw_push_bank_i,
    input  logic [ROW_WIDTH-1:0]aw_push_row_i,
    input  logic [COL_WIDTH-1:0]aw_push_col_i,
    input  logic [IW-1:0]       aw_push_id_i,
    input  logic [3:0]          aw_push_qos_i,
    input  logic                aw_push_agg_i,
    input  logic                aw_push_last_i,

    input  logic                wd_valid_i,
    output logic                wd_ready_o,
    input  logic [DW-1:0]       wd_data_i,
    input  logic [SW-1:0]       wd_strb_i,
    input  logic                wd_last_i,

    output logic                wr_done_valid_o,
    input  logic                wr_done_ready_i,
    output logic [IW-1:0]       wr_done_id_o,

    input  logic                snarf_probe_valid_i,
    input  logic [BKW-1:0]      snarf_probe_bank_i,
    input  logic [ROW_WIDTH-1:0]snarf_probe_row_i,
    input  logic [COL_WIDTH-1:0]snarf_probe_col_i,
    input  logic [IW-1:0]       snarf_probe_id_i,
    input  logic [7:0]          snarf_probe_len_i,
    output logic                snarf_hit_o,
    input  logic                snarf_accept_i,
    output logic                snarf_rd_valid_o,
    input  logic                snarf_rd_ready_i,
    output logic [DW-1:0]       snarf_rd_data_o,
    output logic                snarf_rd_last_o,

    input  logic                ar_push_valid_i,
    output logic                ar_push_ready_o,
    input  logic [BKW-1:0]      ar_push_bank_i,
    input  logic [ROW_WIDTH-1:0]ar_push_row_i,
    input  logic [COL_WIDTH-1:0]ar_push_col_i,
    input  logic [IW-1:0]       ar_push_id_i,
    input  logic [3:0]          ar_push_qos_i,

    input  logic                rt_alloc_ready_i,
    input  logic [RTW-1:0]      rt_alloc_ticket_i,
    input  logic                rd_iss_ready_i,
    output logic                rd_iss_valid_o,
    output logic [RTW-1:0]      rd_iss_ticket_o,
    output logic                rd_cam_ins_ready_o,

    input  logic [7:0]          sched_age_thresh_i,
    input  logic                wr_commit_valid_i,
    output logic                wr_commit_ready_o,
    output logic                wr_commit_ready_now_o,
    input  logic [PTRW-1:0]     wr_commit_slot_i,
    input  logic                rd_issue_valid_i,
    output logic                rd_issue_ready_o,
    input  logic [PTRW-1:0]     rd_issue_slot_i,
    input  logic                wr_commit_cand_i,
    input  logic                rd_issue_cand_i,
    input  logic [BKW-1:0]      cand_bank_i,
    input  logic                cand_second_i,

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

    output logic                wr_cm_rd_valid_o,
    input  logic                wr_cm_rd_ready_i,
    output logic [DW-1:0]       wr_cm_rd_data_o,
    output logic [SW-1:0]       wr_cm_rd_strb_o,
    output logic                wr_cm_rd_last_o,

    output logic                busy_o,

    output logic                ar_merge_o,
    output logic [RTW-1:0]      ar_merge_ticket_o,
    output logic [31:0]         stat_wr_merge_o,
    output logic [31:0]         stat_rd_merge_o
);

    localparam int NQ   = NUM_QUEUES;
    localparam int NIB  = 2 * NQ;                      // inner banks: write queues, then read queues
    localparam int IBKW = $clog2(NIB);
    localparam int QW   = (NQ > 1) ? $clog2(NQ) : 1;
    localparam int QCW  = $clog2(NUM_ENTRIES + 3);     // entries per queue: pool + the admission hold
    localparam int OD   = NUM_ENTRIES + 2;             // reads in AR order: pool + hold + AR_DIRECT's
    localparam int ODPW = $clog2(OD);
    localparam int ODCW = $clog2(OD + 1);

    generate
        if (NQ < 1 || NQ >= NUM_BANKS) begin : g_bad_nq
            $error("mc_tagq_fifo_store: NUM_QUEUES must be 1 .. NUM_BANKS-1 (NUM_BANKS queues is mc_bank_fifo_store itself)");
        end
        if (MERGE_EN) begin : g_bad_merge
            $error("mc_tagq_fifo_store: MERGE_EN must be 0 (the read gate's order FIFO counts one entry per AR)");
        end
    endgenerate

    // ======================================================================
    // Tags and per-queue counts
    // ======================================================================
    logic [BKW-1:0] r_wtag [NQ];
    logic [BKW-1:0] r_rtag [NQ];
    logic [QCW-1:0] r_wcnt [NQ];
    logic [QCW-1:0] r_rcnt [NQ];

    // the queue a push for `bank` goes to: the one tagged with it, else the
    // lowest empty one; ok = 0 when neither exists
    function automatic logic [QW:0] pick_q(input logic [BKW-1:0] bank,
                                            input logic [BKW-1:0] tag [NQ],
                                            input logic [QCW-1:0] cnt [NQ]);
        logic hit, fre;
        logic [QW-1:0] qh, qf;
        hit = 1'b0; fre = 1'b0; qh = '0; qf = '0;
        for (int q = NQ - 1; q >= 0; q--) begin
            if (tag[q] == bank)    begin hit = 1'b1; qh = QW'(q); end
            if (cnt[q] == '0)      begin fre = 1'b1; qf = QW'(q); end
        end
        return hit ? {1'b1, qh} : {fre, qf};
    endfunction

    logic [QW:0]   w_awq, w_arq;
    logic          w_aw_ok, w_ar_ok;
    logic [QW-1:0] w_aw_q, w_ar_q;
    assign w_awq   = pick_q(aw_push_bank_i, r_wtag, r_wcnt);
    assign w_arq   = pick_q(ar_push_bank_i, r_rtag, r_rcnt);
    assign w_aw_ok = w_awq[QW];
    assign w_ar_ok = w_arq[QW];
    assign w_aw_q  = w_awq[QW-1:0];
    assign w_ar_q  = w_arq[QW-1:0];

    logic w_in_aw_ready, w_in_ar_ready;
    logic w_aw_take, w_ar_take;
    assign aw_push_ready_o = w_in_aw_ready && w_aw_ok;
    assign ar_push_ready_o = w_in_ar_ready && w_ar_ok;
    assign w_aw_take = aw_push_valid_i && aw_push_ready_o;
    assign w_ar_take = ar_push_valid_i && ar_push_ready_o;

    // the inner store's records, per inner bank
    mc_head_rec_t [NIB-1:0] w_iwh, w_iwh2, w_irh, w_irh2;
    logic w_in_wr_commit_ready, w_in_rd_issue_ready;
    logic w_wr_fire, w_rd_fire;
    assign w_wr_fire = wr_commit_valid_i && w_in_wr_commit_ready;
    assign w_rd_fire = rd_issue_valid_i  && w_in_rd_issue_ready;

    // the queue a commit / issue retires from: the one whose record (head, or
    // head2 in the pick's pop shadow) carries the fired slot; a slot sits in
    // exactly one queue
    logic [NQ-1:0] w_wpop, w_rpop;
    always_comb begin
        for (int q = 0; q < NQ; q++) begin
            w_wpop[q] = w_wr_fire
                && ((w_iwh[q].vld  && (PTRW'(w_iwh[q].slot)  == wr_commit_slot_i))
                 || (w_iwh2[q].vld && (PTRW'(w_iwh2[q].slot) == wr_commit_slot_i)));
            w_rpop[q] = w_rd_fire
                && ((w_irh[NQ+q].vld  && (PTRW'(w_irh[NQ+q].slot)  == rd_issue_slot_i))
                 || (w_irh2[NQ+q].vld && (PTRW'(w_irh2[NQ+q].slot) == rd_issue_slot_i)));
        end
    end

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            for (int q = 0; q < NQ; q++) begin
                r_wtag[q] <= BKW'(q);
                r_rtag[q] <= BKW'(q);
                r_wcnt[q] <= '0;
                r_rcnt[q] <= '0;
            end
        end else begin
            for (int q = 0; q < NQ; q++) begin
                if (w_aw_take && (w_aw_q == QW'(q))) r_wtag[q] <= aw_push_bank_i;
                if (w_ar_take && (w_ar_q == QW'(q))) r_rtag[q] <= ar_push_bank_i;
                r_wcnt[q] <= r_wcnt[q] + ((w_aw_take && (w_aw_q == QW'(q))) ? QCW'(1) : QCW'(0))
                                       - (w_wpop[q] ? QCW'(1) : QCW'(0));
                r_rcnt[q] <= r_rcnt[q] + ((w_ar_take && (w_ar_q == QW'(q))) ? QCW'(1) : QCW'(0))
                                       - (w_rpop[q] ? QCW'(1) : QCW'(0));
            end
        end
    )

    // ======================================================================
    // The AR-order read gate: queue numbers in AR order
    // ======================================================================
    logic [QW-1:0]   r_ord [OD];
    logic [ODPW-1:0] r_ord_rd, r_ord_wr;
    logic [ODCW-1:0] r_ord_cnt;
    logic [QW-1:0]   w_front;
    assign w_front = r_ord[r_ord_rd];
    function automatic logic [ODPW-1:0] odnext(input logic [ODPW-1:0] p);
        return (int'(p) == OD - 1) ? '0 : p + ODPW'(1);
    endfunction
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_ord_rd  <= '0;
            r_ord_wr  <= '0;
            r_ord_cnt <= '0;
        end else begin
            if (w_ar_take) r_ord_wr <= odnext(r_ord_wr);
            if (w_rd_fire) r_ord_rd <= odnext(r_ord_rd);
            r_ord_cnt <= r_ord_cnt + (w_ar_take ? ODCW'(1) : ODCW'(0)) - (w_rd_fire ? ODCW'(1) : ODCW'(0));
        end
    )
    // reset-free payload, written at the AR take only, read only while counted
    always_ff @(posedge aclk) if (w_ar_take) r_ord[r_ord_wr] <= w_ar_q;

    // ======================================================================
    // The inner store: write queue q = inner bank q, read queue q = inner
    // bank NQ + q, each with its own tag's row image
    // ======================================================================
    logic [NIB-1:0]           w_i_ract;
    logic [NIB*ROW_WIDTH-1:0] w_i_orow;
    always_comb begin
        for (int q = 0; q < NQ; q++) begin
            w_i_ract[q]      = bank_row_active_i[r_wtag[q]];
            w_i_ract[NQ + q] = bank_row_active_i[r_rtag[q]];
            w_i_orow[q*ROW_WIDTH +: ROW_WIDTH]        = bank_open_row_i[r_wtag[q]*ROW_WIDTH +: ROW_WIDTH];
            w_i_orow[(NQ + q)*ROW_WIDTH +: ROW_WIDTH] = bank_open_row_i[r_rtag[q]*ROW_WIDTH +: ROW_WIDTH];
        end
    end

    // the pick's candidate bank, as the inner bank of its direction
    logic [IBKW-1:0] w_i_cand_bank;
    always_comb begin
        w_i_cand_bank = '0;
        for (int q = 0; q < NQ; q++) begin
            if (wr_commit_cand_i && (r_wtag[q] == cand_bank_i)) w_i_cand_bank = IBKW'(q);
            if (rd_issue_cand_i  && (r_rtag[q] == cand_bank_i)) w_i_cand_bank = IBKW'(NQ + q);
        end
    end

    logic [IBKW-1:0] w_i_aw_bank, w_i_ar_bank;
    assign w_i_aw_bank = IBKW'(w_aw_q);
    assign w_i_ar_bank = IBKW'(NQ) + IBKW'(w_ar_q);

    mc_bank_fifo_store #(
        .NUM_ENTRIES        (NUM_ENTRIES),
        .BANK_FIFO_DEPTH    (BANK_FIFO_DEPTH),
        .BANK_CAP_MIXED     (BANK_CAP_MIXED),
        .HAS_AGE            (HAS_AGE),
        .MERGE_EN           (1'b0),
        .HEAD2_EN           (HEAD2_EN),
        .AXI_ID_WIDTH       (AXI_ID_WIDTH),
        .AXI_DATA_WIDTH     (AXI_DATA_WIDTH),
        .NUM_RANKS          (NUM_RANKS),
        .NUM_BANKS          (NIB),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
        .RD_RET_DEPTH       (RD_RET_DEPTH),
        .WR_DATA_BUF_WORDS  (WR_DATA_BUF_WORDS),
        .HEAD_BYPASS        (HEAD_BYPASS),
        .AR_DIRECT          (AR_DIRECT),
        .POP_REG            (POP_REG)
    ) u_store (
        .aclk               (aclk),
        .aresetn            (aresetn),
        .aw_push_valid_i    (aw_push_valid_i && w_aw_ok),
        .aw_push_ready_o    (w_in_aw_ready),
        .aw_push_bank_i     (w_i_aw_bank),
        .aw_push_row_i      (aw_push_row_i),
        .aw_push_col_i      (aw_push_col_i),
        .aw_push_id_i       (aw_push_id_i),
        .aw_push_qos_i      (aw_push_qos_i),
        .aw_push_agg_i      (aw_push_agg_i),
        .aw_push_last_i     (aw_push_last_i),
        .wd_valid_i         (wd_valid_i),
        .wd_ready_o         (wd_ready_o),
        .wd_data_i          (wd_data_i),
        .wd_strb_i          (wd_strb_i),
        .wd_last_i          (wd_last_i),
        .wr_done_valid_o    (wr_done_valid_o),
        .wr_done_ready_i    (wr_done_ready_i),
        .wr_done_id_o       (wr_done_id_o),
        .snarf_probe_valid_i(snarf_probe_valid_i),
        .snarf_probe_bank_i (IBKW'(0)),
        .snarf_probe_row_i  (snarf_probe_row_i),
        .snarf_probe_col_i  (snarf_probe_col_i),
        .snarf_probe_id_i   (snarf_probe_id_i),
        .snarf_probe_len_i  (snarf_probe_len_i),
        .snarf_hit_o        (snarf_hit_o),
        .snarf_accept_i     (snarf_accept_i),
        .snarf_rd_valid_o   (snarf_rd_valid_o),
        .snarf_rd_ready_i   (snarf_rd_ready_i),
        .snarf_rd_data_o    (snarf_rd_data_o),
        .snarf_rd_last_o    (snarf_rd_last_o),
        .ar_push_valid_i    (ar_push_valid_i && w_ar_ok),
        .ar_push_ready_o    (w_in_ar_ready),
        .ar_push_bank_i     (w_i_ar_bank),
        .ar_push_row_i      (ar_push_row_i),
        .ar_push_col_i      (ar_push_col_i),
        .ar_push_id_i       (ar_push_id_i),
        .ar_push_qos_i      (ar_push_qos_i),
        .rt_alloc_ready_i   (rt_alloc_ready_i),
        .rt_alloc_ticket_i  (rt_alloc_ticket_i),
        .rd_iss_ready_i     (rd_iss_ready_i),
        .rd_iss_valid_o     (rd_iss_valid_o),
        .rd_iss_ticket_o    (rd_iss_ticket_o),
        .rd_cam_ins_ready_o (rd_cam_ins_ready_o),
        .sched_age_thresh_i (sched_age_thresh_i),
        .wr_commit_valid_i  (wr_commit_valid_i),
        .wr_commit_ready_o  (w_in_wr_commit_ready),
        .wr_commit_ready_now_o (wr_commit_ready_now_o),
        .wr_commit_slot_i   (wr_commit_slot_i),
        .rd_issue_valid_i   (rd_issue_valid_i),
        .rd_issue_ready_o   (w_in_rd_issue_ready),
        .rd_issue_slot_i    (rd_issue_slot_i),
        .wr_commit_cand_i   (wr_commit_cand_i),
        .rd_issue_cand_i    (rd_issue_cand_i),
        .cand_bank_i        (w_i_cand_bank),
        .cand_second_i      (cand_second_i),
        .bank_row_active_i  (w_i_ract),
        .bank_open_row_i    (w_i_orow),
        .rd_alloc_lane_o    (),
        .wr_head_o          (w_iwh),
        .wr_head2_o         (w_iwh2),
        .rd_head_o          (w_irh),
        .rd_head2_o         (w_irh2),
        .wr_sch_row_o       (wr_sch_row_o),
        .wr_sch_col_o       (wr_sch_col_o),
        .rd_sch_row_o       (rd_sch_row_o),
        .rd_sch_col_o       (rd_sch_col_o),
        .wr_cm_rd_valid_o   (wr_cm_rd_valid_o),
        .wr_cm_rd_ready_i   (wr_cm_rd_ready_i),
        .wr_cm_rd_data_o    (wr_cm_rd_data_o),
        .wr_cm_rd_strb_o    (wr_cm_rd_strb_o),
        .wr_cm_rd_last_o    (wr_cm_rd_last_o),
        .busy_o             (busy_o),
        .ar_merge_o         (ar_merge_o),
        .ar_merge_ticket_o  (ar_merge_ticket_o),
        .stat_wr_merge_o    (stat_wr_merge_o),
        .stat_rd_merge_o    (stat_rd_merge_o),
        .age_evt_o          ()
    );
    assign wr_commit_ready_o = w_in_wr_commit_ready;
    assign rd_issue_ready_o  = w_in_rd_issue_ready;

    // ======================================================================
    // Records back onto the bank arrays; out-of-turn read records hidden
    // ======================================================================
    always_comb begin
        wr_head_o  = '0;
        wr_head2_o = '0;
        rd_head_o  = '0;
        rd_head2_o = '0;
        for (int q = 0; q < NQ; q++) begin
            automatic mc_head_rec_t rh, rh2;
            automatic logic gate;
            gate = (r_ord_cnt == '0) || (w_front != QW'(q));
            rh  = gate ? '0 : w_irh [NQ + q];
            rh2 = gate ? '0 : w_irh2[NQ + q];
            for (int b = 0; b < NUM_BANKS; b++) begin
                if (r_wtag[q] == BKW'(b)) begin
                    wr_head_o [b] = wr_head_o [b] | w_iwh [q];
                    wr_head2_o[b] = wr_head2_o[b] | w_iwh2[q];
                end
                if (r_rtag[q] == BKW'(b)) begin
                    rd_head_o [b] = rd_head_o [b] | rh;
                    rd_head2_o[b] = rd_head2_o[b] | rh2;
                end
            end
        end
    end

    wire _unused = &{1'b0, snarf_probe_bank_i, w_iwh[NIB-1:NQ], w_iwh2[NIB-1:NQ],
                     w_irh[NQ-1:0], w_irh2[NQ-1:0]};

endmodule : mc_tagq_fifo_store

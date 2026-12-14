// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_rec_rd_return
// Purpose: The record store's read return (memory-controllers MC-043,
//          common-ip/docs/mc_record_store.md section 6): a plain FIFO.
//
//          Ruling 2026-12-10 (Micro Architect): tickets are taken AT ISSUE and
//          the DRAM returns bursts in issue order, so a per-id ring never
//          reorders anything; the record uarch returns R through a FIFO in
//          issue order. Same-id order is the CAM's same-id issue gate's job
//          (a read issues only after every older same-id record finished
//          issuing), so issue order is already AR order within an id. There is
//          no per-id release and no forced-shadow merge path here.
//
//          What the return still does:
//            * ISSUE-TIME CREDIT: alloc_ready_o is "the burst FIFO has a free
//              entry". One entry per DRAM burst is taken at issue (the CAM's
//              iss_* handshake, which the scheduler's fire-time re-check
//              mirrors) and freed when the burst's last beat leaves on R (or
//              is dropped by the window). The beat FIFO holds DEPTH bursts of
//              beats, so a reserved burst always has room: dfi_ret_ready_o is
//              never low on a legal return.
//            * THE BEAT WINDOW (spec section 2.3, BUG-010): every beat of a
//              DRAM burst comes back; beats before `skip` and after `keep` are
//              consumed here without an R beat (skip only on a record's first
//              burst, keep only on its last), and RLAST rides beat `keep` of a
//              burst whose `last` is set (the AR's last burst). A burst keeps
//              at least one beat, so R ends on RLAST exactly once per AR.
//            * id from the burst entry, resp per beat from the DFI return.
//
//          Structure (repo FIFOs, rtl/amba/gaxi/gaxi_fifo_sync):
//            u_meta  DEPTH x {last, keep, skip, id}, pushed at issue, popped
//                    when the burst's last beat leaves. Its fullness IS the
//                    credit (alloc_ready_o = its wr_ready).
//            u_data  DEPTH x AXI_BEATS_PER_BURST beats {dfi_last, resp, data},
//                    block RAM, pushed by the DFI return. Registered read: the
//                    beat popped in cycle t is on rd_data in t+1.
//            u_skid  SKID_DEPTH beats after u_data, credited (r_cred) so a
//                    beat popped from block RAM always has a place to land;
//                    four credits cover the two-cycle pop-to-visible loop, so
//                    R streams one beat a cycle with no combinational path
//                    from r_ready_i back into the block RAM read.
//          FSM-free: one beat counter, reset by a burst's last beat.
//
// Parameters:
//   - DEPTH: DRAM bursts in flight from issue to R (power of 2)
//   - AXI_DATA_WIDTH / AXI_ID_WIDTH: R port widths
//   - AXI_BEATS_PER_BURST: R beats per DRAM burst (power of 2)
// Notes:
//   - err_orphan_o (registered): a DFI return beat arrived with no issued
//     burst owing beats (a read that went to DRAM without a ticket).
//   - occ_o: bursts holding an entry (issued, not yet drained), registered.
//
// Documentation: common-ip/docs/mc_record_store.md
`timescale 1ns / 1ps

`include "reset_defs.svh"
`include "fifo_defs.svh"

module mc_rec_rd_return #(
    parameter int DEPTH               = 32,   // bursts in flight (power of 2)
    parameter int AXI_DATA_WIDTH      = 64,
    parameter int AXI_BEATS_PER_BURST = 4,
    parameter int AXI_ID_WIDTH        = 8,
    // HAS_MLAST (memory-controllers MC-044, the aggregation CAM): a burst
    // entry also carries a member-boundary mask, a bit per beat; RLAST rides
    // every marked beat, so a burst gathered from several ARs answers each AR
    // with its own beats and its own RLAST. 0 = the mask is not built.
    parameter bit HAS_MLAST           = 1'b0,

    parameter int IW     = AXI_ID_WIDTH,
    parameter int DW     = AXI_DATA_WIDTH,
    parameter int BCW    = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1,
    parameter int MLW    = HAS_MLAST ? AXI_BEATS_PER_BURST : 0,
    parameter int META_W = 1 + 2 * BCW + IW + MLW,
    parameter int TW     = $clog2(DEPTH),
    parameter int OCW    = $clog2(DEPTH + 1)
) (
    input  logic                aclk,
    input  logic                aresetn,

    // ---- allocation at issue (mc_rec_rd_cam iss_*) ----
    input  logic                alloc_valid_i,
    output logic                alloc_ready_o,    // a free burst entry: the CAM's issue ready
    input  logic [IW-1:0]       alloc_id_i,
    input  logic [BCW-1:0]      alloc_skip_i,     // leading beats to drop
    input  logic [BCW-1:0]      alloc_keep_i,     // index of the last beat kept
    input  logic                alloc_last_i,     // RLAST rides beat keep
    input  wire logic [AXI_BEATS_PER_BURST-1:0] alloc_mlast_i = '0,  // HAS_MLAST: RLAST on each set beat

    // ---- DFI read return (issue order) ----
    input  logic                dfi_ret_valid_i,
    output logic                dfi_ret_ready_o,
    input  logic [DW-1:0]       dfi_ret_data_i,
    input  logic [1:0]          dfi_ret_resp_i,
    input  logic                dfi_ret_last_i,

    // ---- R ----
    output logic                r_valid_o,
    input  logic                r_ready_i,
    output logic [DW-1:0]       r_data_o,
    output logic [1:0]          r_resp_o,
    output logic [IW-1:0]       r_id_o,
    output logic                r_last_o,

    output logic [OCW-1:0]      occ_o,
    output logic                busy_o,
    output logic                err_orphan_o
);

    localparam int BEATS      = DEPTH * AXI_BEATS_PER_BURST;
    localparam int BW         = DW + 3;          // {dfi_last, resp, data}
    localparam int SKID_DEPTH = 4;
    localparam int CW         = 3;               // r_cred: 0..SKID_DEPTH

    // ---- burst entries: the credit ---------------------------------------------
    logic              w_alloc, w_meta_vld, w_meta_pop;
    logic [META_W-1:0] w_meta;
    assign w_alloc = alloc_valid_i && alloc_ready_o;
    logic [META_W-1:0] w_meta_in;
    generate if (HAS_MLAST) begin : g_mlast_in
        assign w_meta_in = {alloc_mlast_i, alloc_last_i, alloc_keep_i, alloc_skip_i, alloc_id_i};
    end else begin : g_meta_in
        assign w_meta_in = {alloc_last_i, alloc_keep_i, alloc_skip_i, alloc_id_i};
    end endgenerate

    gaxi_fifo_sync #(
        .MEM_STYLE  (FIFO_AUTO),
        .REGISTERED (0),
        .DATA_WIDTH (META_W),
        .DEPTH      (DEPTH)
    ) u_meta (
        .axi_aclk    (aclk),
        .axi_aresetn (aresetn),
        .wr_valid    (alloc_valid_i),
        .wr_ready    (alloc_ready_o),
        .wr_data     (w_meta_in),
        .rd_ready    (w_meta_pop),
        .count       (),
        .rd_valid    (w_meta_vld),
        .rd_data     (w_meta)
    );

    // ---- beats: block RAM, registered read --------------------------------------
    logic          w_d_vld, w_d_pop;
    logic [BW-1:0] w_d_data;

    gaxi_fifo_sync #(
        .MEM_STYLE  (FIFO_BRAM),
        .REGISTERED (1),
        .DATA_WIDTH (BW),
        .DEPTH      (BEATS)
    ) u_data (
        .axi_aclk    (aclk),
        .axi_aresetn (aresetn),
        .wr_valid    (dfi_ret_valid_i),
        .wr_ready    (dfi_ret_ready_o),
        .wr_data     ({dfi_ret_last_i, dfi_ret_resp_i, dfi_ret_data_i}),
        .rd_ready    (w_d_pop),
        .count       (),
        .rd_valid    (w_d_vld),
        .rd_data     (w_d_data)
    );

    // ---- the block RAM's latency skid ------------------------------------------
    logic          r_pend;                    // a beat popped last cycle: on w_d_data now
    logic [CW-1:0] r_cred;                    // skid places not yet claimed
    logic          w_sk_vld, w_sk_rdy, w_dr_fire;
    logic [BW-1:0] w_sk_data;

    assign w_d_pop = w_d_vld && (r_cred != '0);

    gaxi_fifo_sync #(
        .MEM_STYLE  (FIFO_AUTO),
        .REGISTERED (0),
        .DATA_WIDTH (BW),
        .DEPTH      (SKID_DEPTH)
    ) u_skid (
        .axi_aclk    (aclk),
        .axi_aresetn (aresetn),
        .wr_valid    (r_pend),
        .wr_ready    (),                      // r_cred bounds the skid's fill
        .wr_data     (w_d_data),
        .rd_ready    (w_sk_rdy),
        .count       (),
        .rd_valid    (w_sk_vld),
        .rd_data     (w_sk_data)
    );

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_pend <= 1'b0;
            r_cred <= CW'(SKID_DEPTH);
        end else begin
            r_pend <= w_d_pop;
            r_cred <= r_cred - (w_d_pop ? CW'(1) : CW'(0)) + (w_dr_fire ? CW'(1) : CW'(0));
        end
    )

    // ---- the beat window ---------------------------------------------------------
    logic           w_dr_last;
    logic [IW-1:0]  w_m_id;
    logic [BCW-1:0] w_m_skip, w_m_keep;
    logic           w_m_last;
    assign {w_m_last, w_m_keep, w_m_skip, w_m_id} = w_meta[META_W-MLW-1:0];

    assign w_dr_last = w_sk_data[BW-1];

    logic [BCW-1:0] r_beat;                   // index of the skid head's beat in its burst
    logic           w_m_mark;                 // HAS_MLAST: a member ends at this beat
    generate if (HAS_MLAST) begin : g_mlast
        logic [AXI_BEATS_PER_BURST-1:0] w_m_mlast;
        assign w_m_mlast = w_meta[META_W-1 -: AXI_BEATS_PER_BURST];
        assign w_m_mark  = w_m_mlast[r_beat];
    end else begin : g_nomlast
        assign w_m_mark  = 1'b0;
    end endgenerate
    logic           w_in_win;
    assign w_in_win  = (r_beat >= w_m_skip) && (r_beat <= w_m_keep);
    assign w_sk_rdy  = w_in_win ? r_ready_i : 1'b1;
    assign w_dr_fire = w_sk_vld && w_sk_rdy;
    assign w_meta_pop = w_dr_fire && w_dr_last;

    assign r_valid_o = w_sk_vld && w_in_win;
    assign r_data_o  = w_sk_data[DW-1:0];
    assign r_resp_o  = w_sk_data[DW +: 2];
    assign r_id_o    = w_m_id;
    assign r_last_o  = (w_m_last && (r_beat == w_m_keep)) || w_m_mark;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn))  r_beat <= '0;
        else if (w_dr_fire)          r_beat <= w_dr_last ? '0 : r_beat + 1'b1;
    )

    // ---- occupancy, and the orphan check -----------------------------------------
    logic [OCW-1:0] r_occ;                    // bursts holding an entry
    logic [OCW-1:0] r_owe;                    // issued bursts whose DFI return is not complete
    logic           r_orphan;
    logic           w_ret_done;
    assign w_ret_done = dfi_ret_valid_i && dfi_ret_ready_o && dfi_ret_last_i;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_occ    <= '0;
            r_owe    <= '0;
            r_orphan <= 1'b0;
        end else begin
            r_occ    <= r_occ + (w_alloc ? OCW'(1) : OCW'(0)) - (w_meta_pop ? OCW'(1) : OCW'(0));
            r_owe    <= r_owe + (w_alloc ? OCW'(1) : OCW'(0)) - (w_ret_done ? OCW'(1) : OCW'(0));
            r_orphan <= dfi_ret_valid_i && (r_owe == '0);
        end
    )

    assign occ_o        = r_occ;
    assign busy_o       = (r_occ != '0);
    assign err_orphan_o = r_orphan;

    // w_meta_vld is implied by w_sk_vld (a beat in the skid belongs to a burst
    // whose entry is still held); formal/mc_common/mc_rec_rd_return proves it.
    logic w_unused;
    assign w_unused = w_meta_vld;

endmodule : mc_rec_rd_return

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_rec_wr_intake
// Purpose: The write intake of the record store (memory-controllers MC-043,
//          common-ip/docs/mc_record_store.md sections 1, 2 and 3). It takes the
//          WHOLE host AW -- no splitter in front; mc_axi4_plane may build its
//          narrow pack ahead of it -- and emits one RECORD per page chunk the AW touches,
//          the host's W beats (unpadded, AW order), and one B per AW.
//
// Structure:
//   1. axi4_slave_wr     AXI protocol / skid buffering (AW, W, B)
//   2. split stage       (section 2.4) first record from the skid head, the
//                        latched remainder for each further chunk, skid ready
//                        low until the last record is pushed; one record per
//                        cycle (mc_rec_page_split does the math)
//   3. addr_mapper       the record's burst-aligned address -> {rank,bank,row,col}
//   4. W-info FIFO       {err, len} per AW in AW order, pushed with the AW's
//                        first record (or by an error AW)
//   5. W path            a good AW's len+1 beats pass straight to wd_* (no
//                        wlast: mc_rec_wr_pad, behind this intake in
//                        mc_axi4_plane, counts beats by each record's window
//                        and inserts the zero-strobe padding; the plane pads
//                        for every store, Micro Architect 2026-12-27); an
//                        error AW's beats are drained
//                        and dropped
//   6. B                 one completion per AW from the store (done_*, AW
//                        order, after its last record drained) goes straight
//                        to B; an error AW is answered SLVERR once its W is
//                        drained and every earlier AW has had its B
//
// The record (rec_o, mc_rec_pkg::mc_rec_wr_t, padded; plus rec_rank_o): as
// mc_rec_rd_intake (bank / row / burst-aligned col, left, skip, keep, id,
// qos), plus first / last record of the AW. The records of an AW are pushed
// back to back, AWs in order. The store keeps the W-stream position and the
// AW's record count itself (mc_rec_wr_cam).
//
// Kept from the per-burst path (section 2.2): every legal AxLEN works, AxLEN 0
// included (skip / keep tell the store which beats of the first / last burst
// to pad with zero strobes); sub-beat starts align down to the beat with WSTRB
// carrying the bytes. AxSIZE is ignored: a narrow INCR is treated as full
// width; with NARROW_EN the plane's narrow pack in front has already packed
// it to full width. SLVERR only for FIXED / WRAP
// (Q9).
//
// FSM-free: a remainder-valid bit, a W beat counter, two error flags.
// Area note: the W path is a wire plus an 8-bit counter; no padding here.
//
// Parameters:
//   - as mc_rec_rd_intake, plus
//   - WINFO_DEPTH: AWs whose W may still be passing
//   - SKID_DEPTH_AW / _W / _B: axi4_slave_wr skids
// Notes:
//   - W beats are taken only once their AW has pushed its first record (or,
//     for an error AW, its W-info entry): AXI lets a slave wait for AW.
//   - Documentation: common-ip/docs/mc_record_store.md

`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_rec_wr_intake #(
    parameter int AXI_ID_WIDTH        = 8,
    parameter int AXI_ADDR_WIDTH      = 32,
    parameter int AXI_DATA_WIDTH      = 64,
    parameter int AXI_USER_WIDTH      = 1,
    parameter int NUM_RANKS           = 1,
    parameter int NUM_BANKS           = 8,
    parameter int ROW_WIDTH           = 14,
    parameter int COL_WIDTH           = 10,
    parameter int BYTE_OFFSET_WIDTH   = 3,
    parameter int BG_WIDTH            = 1,
    parameter bit HAS_BG              = 0,
    parameter int AXI_BEATS_PER_BURST = 4,
    parameter int WINFO_DEPTH         = 4,
    parameter int SKID_DEPTH_AW       = 2,
    parameter int SKID_DEPTH_W        = 4,
    parameter int SKID_DEPTH_B        = 2,
    parameter bit HAS_ADDR_MAP        = 1'b1,
    parameter int OUTST_W             = 8,

    // Derived
    parameter int IW     = AXI_ID_WIDTH,
    parameter int AW     = AXI_ADDR_WIDTH,
    parameter int DW     = AXI_DATA_WIDTH,
    parameter int UW     = AXI_USER_WIDTH,
    parameter int SW     = AXI_DATA_WIDTH / 8,
    parameter int RKW    = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1,
    parameter int BKW    = $clog2(NUM_BANKS),
    parameter int ABW    = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1,
    // MAX_BURSTS: the record length cap in DRAM bursts (mc_rec_page_split;
    // MC-043 width ruling): a longer transfer is cut into more records.
    // 0 = no cap.
    parameter int MAX_BURSTS = 0,
    parameter int MAXB0  = (2 * AXI_BEATS_PER_BURST - 2 + 256) / AXI_BEATS_PER_BURST,
    parameter int MAXB   = ((MAX_BURSTS > 0) && (MAX_BURSTS < MAXB0)) ? MAX_BURSTS : MAXB0,
    parameter int LEFT_W = $clog2(MAXB + 1)
) (
    input  logic                  aclk,
    input  logic                  aresetn,

    input  logic [4:0]            bank_lsb_i,
    input  logic                  hash_en_i,
    input  logic [7:0]            hash_seed_i,

    //=========================================================================
    // AXI4 write slave: whole host AWs
    //=========================================================================
    input  logic [IW-1:0]         s_axi_awid,
    input  logic [AW-1:0]         s_axi_awaddr,
    input  logic [7:0]            s_axi_awlen,
    input  logic [2:0]            s_axi_awsize,
    input  logic [1:0]            s_axi_awburst,
    input  logic                  s_axi_awlock,
    input  logic [3:0]            s_axi_awcache,
    input  logic [2:0]            s_axi_awprot,
    input  logic [3:0]            s_axi_awqos,
    input  logic [3:0]            s_axi_awregion,
    input  logic [UW-1:0]         s_axi_awuser,
    input  logic                  s_axi_awvalid,
    output logic                  s_axi_awready,

    input  logic [DW-1:0]         s_axi_wdata,
    input  logic [SW-1:0]         s_axi_wstrb,
    input  logic                  s_axi_wlast,
    input  logic [UW-1:0]         s_axi_wuser,
    input  logic                  s_axi_wvalid,
    output logic                  s_axi_wready,

    output logic [IW-1:0]         s_axi_bid,
    output logic [1:0]            s_axi_bresp,
    output logic [UW-1:0]         s_axi_buser,
    output logic                  s_axi_bvalid,
    input  logic                  s_axi_bready,

    //=========================================================================
    // Records out (to the record store)
    //=========================================================================
    output logic                  rec_valid_o,
    input  logic                  rec_ready_i,
    output mc_rec_pkg::mc_rec_wr_t rec_o,      // padded: low bits per the parameters
    output logic [RKW-1:0]        rec_rank_o,  // not in mc_rec_wr_t (one rank today)

    //=========================================================================
    // W beats out: the host's, unpadded, AW order, error AWs' beats removed
    //=========================================================================
    output logic                  wd_valid_o,
    input  logic                  wd_ready_i,
    output logic [DW-1:0]         wd_data_o,
    output logic [SW-1:0]         wd_strb_o,

    //=========================================================================
    // Per-AW completion in (the store's B release queue, AW order) -> B
    //=========================================================================
    input  logic                  done_valid_i,
    output logic                  done_ready_o,
    input  logic [IW-1:0]         done_id_i,
    input  logic [1:0]            done_resp_i,

    output logic                  dbg_aw_slverr_o,  // pulse: an AW answered SLVERR
    output logic                  busy_o,

    //=========================================================================
    // Shared address mapper (HAS_ADDR_MAP = 0): request / grant / decode
    //=========================================================================
    output logic                  map_req_o,
    output logic [AW-1:0]         map_addr_o,
    input  logic                  map_grant_i,
    input  logic [RKW-1:0]        map_rank_i,
    input  logic [BKW-1:0]        map_bank_i,
    input  logic [ROW_WIDTH-1:0]  map_row_i,
    input  logic [COL_WIDTH-1:0]  map_col_i
);

    localparam int         BEAT_BO     = $clog2(DW / 8);
    localparam logic [1:0] BURST_INCR  = 2'b01;
    localparam logic [1:0] RESP_SLVERR = 2'b10;

    // ---- post-skid AXI (from axi4_slave_wr) --------------------------------
    logic [IW-1:0] fub_awid;    logic [AW-1:0] fub_awaddr;  logic [7:0] fub_awlen;
    logic [2:0]    fub_awsize;  logic [1:0]    fub_awburst; logic       fub_awlock;
    logic [3:0]    fub_awcache; logic [2:0]    fub_awprot;  logic [3:0] fub_awqos;
    logic [3:0]    fub_awregion;logic [UW-1:0] fub_awuser;
    logic          fub_awvalid; logic          fub_awready;

    logic [DW-1:0] fub_wdata;   logic [SW-1:0] fub_wstrb;   logic fub_wlast;
    logic [UW-1:0] fub_wuser;   logic          fub_wvalid;  logic fub_wready;

    logic [IW-1:0] fub_bid;     logic [1:0]    fub_bresp;   logic [UW-1:0] fub_buser;
    logic          fub_bvalid;  logic          fub_bready;
    logic          w_slave_busy;

    axi4_slave_wr #(
        .SKID_DEPTH_AW (SKID_DEPTH_AW),
        .SKID_DEPTH_W  (SKID_DEPTH_W),
        .SKID_DEPTH_B  (SKID_DEPTH_B),
        .AXI_ID_WIDTH  (IW),
        .AXI_ADDR_WIDTH(AW),
        .AXI_DATA_WIDTH(DW),
        .AXI_USER_WIDTH(UW)
    ) u_slave_wr (
        .aclk            (aclk),
        .aresetn         (aresetn),
        .s_axi_awid      (s_axi_awid),
        .s_axi_awaddr    (s_axi_awaddr),
        .s_axi_awlen     (s_axi_awlen),
        .s_axi_awsize    (s_axi_awsize),
        .s_axi_awburst   (s_axi_awburst),
        .s_axi_awlock    (s_axi_awlock),
        .s_axi_awcache   (s_axi_awcache),
        .s_axi_awprot    (s_axi_awprot),
        .s_axi_awqos     (s_axi_awqos),
        .s_axi_awregion  (s_axi_awregion),
        .s_axi_awuser    (s_axi_awuser),
        .s_axi_awvalid   (s_axi_awvalid),
        .s_axi_awready   (s_axi_awready),
        .s_axi_wdata     (s_axi_wdata),
        .s_axi_wstrb     (s_axi_wstrb),
        .s_axi_wlast     (s_axi_wlast),
        .s_axi_wuser     (s_axi_wuser),
        .s_axi_wvalid    (s_axi_wvalid),
        .s_axi_wready    (s_axi_wready),
        .s_axi_bid       (s_axi_bid),
        .s_axi_bresp     (s_axi_bresp),
        .s_axi_buser     (s_axi_buser),
        .s_axi_bvalid    (s_axi_bvalid),
        .s_axi_bready    (s_axi_bready),
        .fub_axi_awid    (fub_awid),
        .fub_axi_awaddr  (fub_awaddr),
        .fub_axi_awlen   (fub_awlen),
        .fub_axi_awsize  (fub_awsize),
        .fub_axi_awburst (fub_awburst),
        .fub_axi_awlock  (fub_awlock),
        .fub_axi_awcache (fub_awcache),
        .fub_axi_awprot  (fub_awprot),
        .fub_axi_awqos   (fub_awqos),
        .fub_axi_awregion(fub_awregion),
        .fub_axi_awuser  (fub_awuser),
        .fub_axi_awvalid (fub_awvalid),
        .fub_axi_awready (fub_awready),
        .fub_axi_wdata   (fub_wdata),
        .fub_axi_wstrb   (fub_wstrb),
        .fub_axi_wlast   (fub_wlast),
        .fub_axi_wuser   (fub_wuser),
        .fub_axi_wvalid  (fub_wvalid),
        .fub_axi_wready  (fub_wready),
        .fub_axi_bid     (fub_bid),
        .fub_axi_bresp   (fub_bresp),
        .fub_axi_buser   (fub_buser),
        .fub_axi_bvalid  (fub_bvalid),
        .fub_axi_bready  (fub_bready),
        .busy            (w_slave_busy)
    );

    // ========================================================================
    // W-info FIFO: {err, len} per AW, AW order
    // ========================================================================
    localparam int WI_W = 1 + 8;
    logic            w_wi_wr_valid, w_wi_wr_ready, w_wi_rd_valid, w_wi_rd_ready;
    logic [WI_W-1:0] w_wi_wr_data,  w_wi_rd_data;

    gaxi_fifo_sync #(.DATA_WIDTH(WI_W), .DEPTH(WINFO_DEPTH)) u_winfo_fifo (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (w_wi_wr_valid),
        .wr_ready   (w_wi_wr_ready),
        .wr_data    (w_wi_wr_data),
        .rd_ready   (w_wi_rd_ready),
        .count      (),
        .rd_valid   (w_wi_rd_valid),
        .rd_data    (w_wi_rd_data)
    );

    // ========================================================================
    // Split stage: the record being presented
    // ========================================================================
    logic           r_rm_valid;
    logic [AW-1:0]  r_rm_addr;
    logic [8:0]     r_rm_rem;
    logic [IW-1:0]  r_rm_id;
    logic [3:0]     r_rm_qos;

    logic           w_head_incr, w_err_head;
    logic           w_cur_valid;
    logic [AW-1:0]  w_cur_addr;
    logic [8:0]     w_cur_rem;

    assign w_head_incr = (fub_awburst == BURST_INCR);
    assign w_err_head  = !r_rm_valid && fub_awvalid && !w_head_incr;
    assign w_cur_valid = r_rm_valid || (fub_awvalid && w_head_incr);
    assign w_cur_addr  = r_rm_valid ? r_rm_addr : {fub_awaddr[AW-1:BEAT_BO], {BEAT_BO{1'b0}}};
    assign w_cur_rem   = r_rm_valid ? r_rm_rem  : ({1'b0, fub_awlen} + 9'd1);

    logic [AW-1:0]     w_burst_addr;
    logic [ABW-1:0]    w_skip, w_keep;
    logic [LEFT_W-1:0] w_left;
    logic [8:0]        w_beats, w_nrec;
    logic              w_last;

    mc_rec_page_split #(
        .AXI_ADDR_WIDTH     (AW),
        .COL_WIDTH          (COL_WIDTH),
        .BYTE_OFFSET_WIDTH  (BYTE_OFFSET_WIDTH),
        .BEAT_BO            (BEAT_BO),
        .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
        .MAX_BURSTS         (MAX_BURSTS)
    ) u_split (
        .bank_lsb_i  (bank_lsb_i),
        .addr_i      (w_cur_addr),
        .rem_i       (w_cur_rem),
        .burst_addr_o(w_burst_addr),
        .skip_o      (w_skip),
        .keep_o      (w_keep),
        .left_o      (w_left),
        .beats_o     (w_beats),
        .last_o      (w_last),
        .nrec_o      (w_nrec)
    );

    // ---- decode the record's burst-aligned address --------------------------
    logic [RKW-1:0]       w_rank;
    logic [BKW-1:0]       w_bank;
    logic [ROW_WIDTH-1:0] w_row;
    logic [COL_WIDTH-1:0] w_col;
    logic                 w_map_ok;

    assign map_addr_o = w_burst_addr;
    generate if (HAS_ADDR_MAP) begin : g_map
        mc_addr_mapper #(
            .AXI_ADDR_WIDTH   (AW),
            .NUM_RANKS        (NUM_RANKS),
            .NUM_BANKS        (NUM_BANKS),
            .ROW_WIDTH        (ROW_WIDTH),
            .COL_WIDTH        (COL_WIDTH),
            .BYTE_OFFSET_WIDTH(BYTE_OFFSET_WIDTH),
            .BG_WIDTH         (BG_WIDTH),
            .HAS_BG           (HAS_BG)
        ) u_addr_mapper (
            .axi_addr_i (w_burst_addr),
            .bank_lsb_i (bank_lsb_i),
            .hash_en_i  (hash_en_i),
            .hash_seed_i(hash_seed_i),
            .rank_o     (w_rank),
            .bg_o       (),
            .bank_o     (w_bank),
            .row_o      (w_row),
            .col_o      (w_col)
        );
        assign w_map_ok  = 1'b1;
        assign map_req_o = 1'b0;
        wire _unused_map = &{1'b0, map_grant_i, map_rank_i, map_bank_i, map_row_i, map_col_i};
    end else begin : g_shared_map
        assign w_rank    = map_rank_i;
        assign w_bank    = map_bank_i;
        assign w_row     = map_row_i;
        assign w_col     = map_col_i;
        assign w_map_ok  = map_grant_i;
        assign map_req_o = w_cur_valid;
        wire _unused_map = &{1'b0, hash_en_i, hash_seed_i};
    end endgenerate

    // ---- record handshake ---------------------------------------------------
    // The first record of an AW also pushes its W-info entry, so it waits for
    // a free entry (the FIFO's own occupancy, not the consumer's ready).
    logic              w_rec_fire;

    assign rec_valid_o = w_cur_valid && w_map_ok && (r_rm_valid || w_wi_wr_ready);
    assign w_rec_fire  = rec_valid_o && rec_ready_i;

    assign rec_rank_o  = w_rank;
    always_comb begin
        rec_o       = '0;
        rec_o.bank  = mc_rec_pkg::MC_REC_BANK_W'(w_bank);
        rec_o.row   = mc_rec_pkg::MC_REC_ROW_W'(w_row);
        rec_o.col   = mc_rec_pkg::MC_REC_COL_W'(w_col);
        rec_o.id    = mc_rec_pkg::MC_REC_ID_W'(r_rm_valid ? r_rm_id : fub_awid);
        rec_o.qos   = r_rm_valid ? r_rm_qos : fub_awqos;
        rec_o.left  = mc_rec_pkg::MC_REC_LEFT_W'(w_left);
        rec_o.skip  = mc_rec_pkg::MC_REC_BEAT_W'(w_skip);
        rec_o.keep  = mc_rec_pkg::MC_REC_BEAT_W'(w_keep);
        rec_o.first = !r_rm_valid;
        rec_o.last  = w_last;
    end

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_rm_valid <= 1'b0;
            r_rm_addr  <= '0;
            r_rm_rem   <= '0;
            r_rm_id    <= '0;
            r_rm_qos   <= '0;
        end else if (w_rec_fire) begin
            r_rm_valid <= !w_last;
            r_rm_addr  <= w_cur_addr + (AW'(w_beats) << BEAT_BO);
            r_rm_rem   <= w_cur_rem - w_beats;
            if (!r_rm_valid) begin
                r_rm_id   <= fub_awid;
                r_rm_qos  <= fub_awqos;
            end
        end
    )

    // ========================================================================
    // Error AW (Q9): W-info entry, W drained, then SLVERR once nothing is owed
    // ========================================================================
    logic               r_err_pushed;   // the error AW's W-info entry is in
    logic               r_err_wdone;    // ... and its W has been drained
    logic [OUTST_W-1:0] r_out;          // AWs pushed whose B has not left
    logic               w_err_push, w_err_go, w_err_fire, w_err_wpop, w_done_fire;

    assign w_err_push = w_err_head && !r_err_pushed && w_wi_wr_ready;
    assign w_err_go   = w_err_head && r_err_pushed && r_err_wdone && (r_out == '0);
    assign w_err_fire = w_err_go && fub_bready;

    assign w_wi_wr_valid = (w_rec_fire && !r_rm_valid) || w_err_push;
    assign w_wi_wr_data  = {w_err_push, fub_awlen};

    assign fub_awready     = (!r_rm_valid && w_rec_fire) || w_err_fire;
    assign dbg_aw_slverr_o = w_err_fire;

    // ---- B: the store's completion, or the error -----------------------------
    assign fub_bvalid   = w_err_go || done_valid_i;
    assign fub_bid      = w_err_go ? fub_awid    : done_id_i;
    assign fub_bresp    = w_err_go ? RESP_SLVERR : done_resp_i;
    assign fub_buser    = '0;
    assign done_ready_o = fub_bready && !w_err_go;
    assign w_done_fire  = done_valid_i && done_ready_o;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_err_pushed <= 1'b0;
            r_err_wdone  <= 1'b0;
            r_out        <= '0;
        end else begin
            r_out <= r_out + OUTST_W'(w_rec_fire && !r_rm_valid) - OUTST_W'(w_done_fire);
            if (w_err_fire)      r_err_pushed <= 1'b0;
            else if (w_err_push) r_err_pushed <= 1'b1;
            if (w_err_fire)      r_err_wdone  <= 1'b0;
            else if (w_err_wpop) r_err_wdone  <= 1'b1;
        end
    )

    // ========================================================================
    // W path: a good AW's beats pass through, an error AW's are dropped
    // ========================================================================
    // A beat moves only once its AW's W-info entry is in (AXI lets a slave
    // wait for AW). The store pads from each record's skip / keep window.
    logic       w_wi_err;
    logic [7:0] w_wi_len;
    assign {w_wi_err, w_wi_len} = w_wi_rd_data;

    logic [7:0] r_wcnt;     // beats of the head AW taken
    logic       w_w_fire, w_w_last;

    assign wd_valid_o = w_wi_rd_valid && !w_wi_err && fub_wvalid;
    assign wd_data_o  = fub_wdata;
    assign wd_strb_o  = fub_wstrb;
    assign fub_wready = w_wi_rd_valid && (w_wi_err || wd_ready_i);

    assign w_w_fire      = fub_wvalid && fub_wready;
    assign w_w_last      = (r_wcnt == w_wi_len);
    assign w_wi_rd_ready = w_w_fire && w_w_last;
    assign w_err_wpop    = w_wi_err && w_wi_rd_ready;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_wcnt <= '0;
        else if (w_w_fire)          r_wcnt <= w_w_last ? 8'd0 : (r_wcnt + 8'd1);
    )

    assign busy_o = fub_awvalid || r_rm_valid || (r_out != '0) || w_wi_rd_valid || w_slave_busy;

    wire _unused = &{1'b0, fub_awsize, fub_awlock, fub_awcache, fub_awprot, fub_awregion,
                     fub_awuser, fub_wlast, fub_wuser, fub_awaddr[BEAT_BO-1:0], w_nrec};

endmodule : mc_rec_wr_intake

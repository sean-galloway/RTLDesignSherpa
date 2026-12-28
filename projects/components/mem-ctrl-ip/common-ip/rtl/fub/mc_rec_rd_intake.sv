// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_rec_rd_intake
// Purpose: The read intake of the record store (memory-controllers MC-043,
//          common-ip/docs/mc_record_store.md sections 1, 2 and 6). It takes the
//          WHOLE host AR -- no chopper in front; mc_axi4_plane may build its
//          narrow pack ahead of it -- and emits one RECORD per page chunk the AR touches (a
//          span of constant (bank, row) under the runtime bank_lsb). On the R
//          side it frames the store's returned DRAM bursts by the beat window
//          the store wrote with each burst's ticket at issue.
//
// Structure:
//   1. axi4_slave_rd     AXI protocol / skid buffering (AR and R)
//   2. split stage       (section 2.4) the first record of an AR is presented
//                        straight from the skid head; if the AR crosses a
//                        chunk end, the remainder {addr, beats} is latched and
//                        presents the next record the next cycle, with the
//                        skid's ready held low until the last record is pushed.
//                        One record per cycle; mc_rec_page_split does the math.
//   3. addr_mapper       the record's burst-aligned address -> {rank,bank,row,col}
//                        (internal, or the plane's shared mapper)
//   4. R framer          a returned burst is AXI_BEATS_PER_BURST beats; beats
//                        outside [ret_lo_i, ret_hi_i] are dropped, RLAST rides
//                        beat ret_hi_i of a burst with ret_rlast_i
//   5. error R           FIXED / WRAP (unsupported, as before) get no record;
//                        once every earlier read has returned its RLAST the
//                        intake answers len+1 SLVERR beats under the AR's id
//
// The record (rec_o, mc_rec_pkg::mc_rec_rd_t, padded; plus rec_rank_o and
// rec_first_o, which the struct does not carry):
//   bank / row / col  the first DRAM burst, burst-ALIGNED (BUG-010)
//   left              DRAM bursts covered
//   skip              index of the first requested beat in the first burst
//   keep              index of the last requested beat in the last burst
//   rlast             last record of the AR (RLAST rides its last burst; the
//                     store sets ret_rlast_i from it)
//   id / qos          from the AR
// The store derives each burst's window at issue: lo = skip on the record's
// first burst, else 0; hi = keep on its last burst, else BEATS-1.
//
// Kept from the per-burst path (section 2.2): short reads return only the
// asked beats (the trailing drop, now with a leading drop for burst-unaligned
// starts); a sub-beat start aligns down to the beat (the byte lanes ride the
// data, as before). AxSIZE is ignored: a narrow INCR is treated as full
// width; with NARROW_EN (ring builds only) the plane's narrow pack in front
// has already packed it to full width.
//
// FSM-free: a remainder-valid bit, a beat counter on R and an error-beat
// counter, all qualifiers.
//
// Parameters:
//   - AXI_*: host port widths (full-width INCR assumed; AxSIZE unread)
//   - NUM_RANKS / NUM_BANKS / ROW_WIDTH / COL_WIDTH / BYTE_OFFSET_WIDTH /
//     BG_WIDTH / HAS_BG: the address map, as mc_addr_mapper
//   - AXI_BEATS_PER_BURST: AXI beats per DRAM burst, power of 2
//   - HAS_ADDR_MAP: 1 = own mapper; 0 = the plane's shared mapper (map_*)
//   - OUTST_W: width of the in-flight AR count that orders the error R
//   - RET_FRAMED: 1 = the return is pre-framed (mc_rec_rd_return's R)
// Notes:
//   - An INCR AR with AxSIZE below the bus width is treated as full width;
//     mc_axi4_plane's narrow pack, when built, packs it first (see Purpose).
//   - Documentation: common-ip/docs/mc_record_store.md

`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_rec_rd_intake #(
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
    parameter int SKID_DEPTH_AR       = 2,
    parameter int SKID_DEPTH_R        = 4,
    parameter bit HAS_ADDR_MAP        = 1'b1,
    parameter int OUTST_W             = 8,
    // RET_FRAMED (MC-043 package 5, the record plane): the return arrives
    // already framed by mc_rec_rd_return (only the requested beats, RLAST on
    // ret_rlast_i), so every beat is forwarded and ret_lo_i / ret_hi_i are
    // unread. 0 = the burst-beat stream with its window, as before.
    parameter bit RET_FRAMED          = 1'b0,
    // HAS_MLAST (memory-controllers MC-044): an AR may come from the
    // aggregation CAM with a member-boundary mask (s_axi_ar_mlast, a bit per
    // beat of its one burst). The mask rides the AR skid beside AxUSER and
    // leaves on rec_mlast_o; the AR then owes one RLAST per set bit, which
    // the in-flight count below follows. 0 = not built.
    parameter bit HAS_MLAST           = 1'b0,

    // Derived
    parameter int IW     = AXI_ID_WIDTH,
    parameter int AW     = AXI_ADDR_WIDTH,
    parameter int DW     = AXI_DATA_WIDTH,
    parameter int UW     = AXI_USER_WIDTH,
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
    // AXI4 read slave: whole host ARs
    //=========================================================================
    input  logic [IW-1:0]         s_axi_arid,
    input  logic [AW-1:0]         s_axi_araddr,
    input  logic [7:0]            s_axi_arlen,
    input  logic [2:0]            s_axi_arsize,
    input  logic [1:0]            s_axi_arburst,
    input  logic                  s_axi_arlock,
    input  logic [3:0]            s_axi_arcache,
    input  logic [2:0]            s_axi_arprot,
    input  logic [3:0]            s_axi_arqos,
    input  logic [3:0]            s_axi_arregion,
    input  logic [UW-1:0]         s_axi_aruser,
    input  logic                  s_axi_arvalid,
    output logic                  s_axi_arready,
    input  wire logic [AXI_BEATS_PER_BURST-1:0] s_axi_ar_mlast = '0,   // HAS_MLAST

    output logic [IW-1:0]         s_axi_rid,
    output logic [DW-1:0]         s_axi_rdata,
    output logic [1:0]            s_axi_rresp,
    output logic                  s_axi_rlast,
    output logic [UW-1:0]         s_axi_ruser,
    output logic                  s_axi_rvalid,
    input  logic                  s_axi_rready,

    //=========================================================================
    // Records out (to the record store)
    //=========================================================================
    output logic                  rec_valid_o,
    input  logic                  rec_ready_i,
    output mc_rec_pkg::mc_rec_rd_t rec_o,      // padded: low bits per the parameters
    output logic [RKW-1:0]        rec_rank_o,  // not in mc_rec_rd_t (one rank today)
    output logic                  rec_first_o, // first record of the AR (not in mc_rec_rd_t)
    output logic [AXI_BEATS_PER_BURST-1:0] rec_mlast_o,  // HAS_MLAST: the AR's member mask (first record)

    //=========================================================================
    // Read return in: one beat per DRAM-burst beat, with the burst's
    // issue-time window (from the return FIFO's per-burst entry)
    //=========================================================================
    input  logic                  ret_valid_i,
    output logic                  ret_ready_o,
    input  logic [DW-1:0]         ret_data_i,
    input  logic [1:0]            ret_resp_i,
    input  logic [IW-1:0]         ret_id_i,
    input  logic [ABW-1:0]        ret_lo_i,     // first beat to forward
    input  logic [ABW-1:0]        ret_hi_i,     // last beat to forward
    input  logic                  ret_rlast_i,  // RLAST rides beat ret_hi_i

    output logic                  dbg_ar_slverr_o,  // pulse: an AR answered SLVERR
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

    // ---- post-skid AXI (from axi4_slave_rd) --------------------------------
    logic [IW-1:0] fub_arid;    logic [AW-1:0] fub_araddr;  logic [7:0] fub_arlen;
    logic [2:0]    fub_arsize;  logic [1:0]    fub_arburst; logic       fub_arlock;
    logic [3:0]    fub_arcache; logic [2:0]    fub_arprot;  logic [3:0] fub_arqos;
    logic [3:0]    fub_arregion;logic [UW-1:0] fub_aruser;
    // HAS_MLAST: the skid's user field is {mask, AxUSER}
    localparam int MLB = HAS_MLAST ? AXI_BEATS_PER_BURST : 0;
    localparam int SUW = UW + MLB;
    logic [SUW-1:0] w_s_aruser_x, w_fub_aruser_x, w_s_ruser_x;
    logic [AXI_BEATS_PER_BURST-1:0] w_fub_mlast;
    generate if (HAS_MLAST) begin : g_mlast_skid
        assign w_s_aruser_x = {s_axi_ar_mlast, s_axi_aruser};
        assign w_fub_mlast  = w_fub_aruser_x[SUW-1 -: AXI_BEATS_PER_BURST];
    end else begin : g_skid
        assign w_s_aruser_x = s_axi_aruser;
        assign w_fub_mlast  = '0;
        wire _unused_mlast = &{1'b0, s_axi_ar_mlast};
    end endgenerate
    assign fub_aruser  = w_fub_aruser_x[UW-1:0];
    assign s_axi_ruser = w_s_ruser_x[UW-1:0];
    logic          fub_arvalid; logic          fub_arready;

    logic [IW-1:0] fub_rid;     logic [DW-1:0] fub_rdata;   logic [1:0] fub_rresp;
    logic          fub_rlast;   logic [SUW-1:0] fub_ruser;    logic       fub_rvalid;
    logic          fub_rready;
    logic          w_slave_busy;

    axi4_slave_rd #(
        .SKID_DEPTH_AR (SKID_DEPTH_AR),
        .SKID_DEPTH_R  (SKID_DEPTH_R),
        .AXI_ID_WIDTH  (IW),
        .AXI_ADDR_WIDTH(AW),
        .AXI_DATA_WIDTH(DW),
        .AXI_USER_WIDTH(SUW)
    ) u_slave_rd (
        .aclk            (aclk),
        .aresetn         (aresetn),
        .s_axi_arid      (s_axi_arid),
        .s_axi_araddr    (s_axi_araddr),
        .s_axi_arlen     (s_axi_arlen),
        .s_axi_arsize    (s_axi_arsize),
        .s_axi_arburst   (s_axi_arburst),
        .s_axi_arlock    (s_axi_arlock),
        .s_axi_arcache   (s_axi_arcache),
        .s_axi_arprot    (s_axi_arprot),
        .s_axi_arqos     (s_axi_arqos),
        .s_axi_arregion  (s_axi_arregion),
        .s_axi_aruser    (w_s_aruser_x),
        .s_axi_arvalid   (s_axi_arvalid),
        .s_axi_arready   (s_axi_arready),
        .s_axi_rid       (s_axi_rid),
        .s_axi_rdata     (s_axi_rdata),
        .s_axi_rresp     (s_axi_rresp),
        .s_axi_rlast     (s_axi_rlast),
        .s_axi_ruser     (w_s_ruser_x),
        .s_axi_rvalid    (s_axi_rvalid),
        .s_axi_rready    (s_axi_rready),
        .fub_axi_arid    (fub_arid),
        .fub_axi_araddr  (fub_araddr),
        .fub_axi_arlen   (fub_arlen),
        .fub_axi_arsize  (fub_arsize),
        .fub_axi_arburst (fub_arburst),
        .fub_axi_arlock  (fub_arlock),
        .fub_axi_arcache (fub_arcache),
        .fub_axi_arprot  (fub_arprot),
        .fub_axi_arqos   (fub_arqos),
        .fub_axi_arregion(fub_arregion),
        .fub_axi_aruser  (w_fub_aruser_x),
        .fub_axi_arvalid (fub_arvalid),
        .fub_axi_arready (fub_arready),
        .fub_axi_rid     (fub_rid),
        .fub_axi_rdata   (fub_rdata),
        .fub_axi_rresp   (fub_rresp),
        .fub_axi_rlast   (fub_rlast),
        .fub_axi_ruser   (fub_ruser),
        .fub_axi_rvalid  (fub_rvalid),
        .fub_axi_rready  (fub_rready),
        .busy            (w_slave_busy)
    );

    // ========================================================================
    // Split stage: the record being presented
    // ========================================================================
    // r_rm_* is the latched remainder of an AR that crosses a chunk end. While
    // it is valid it presents the next record and the skid is not popped.
    logic           r_rm_valid;
    logic [AW-1:0]  r_rm_addr;
    logic [8:0]     r_rm_rem;
    logic [IW-1:0]  r_rm_id;
    logic [3:0]     r_rm_qos;

    logic           w_head_incr, w_err_head;
    logic           w_cur_valid;
    logic [AW-1:0]  w_cur_addr;
    logic [8:0]     w_cur_rem;

    assign w_head_incr = (fub_arburst == BURST_INCR);
    assign w_err_head  = !r_rm_valid && fub_arvalid && !w_head_incr;
    assign w_cur_valid = r_rm_valid || (fub_arvalid && w_head_incr);
    // a sub-beat start aligns down to the beat; the byte lanes ride the data
    assign w_cur_addr  = r_rm_valid ? r_rm_addr : {fub_araddr[AW-1:BEAT_BO], {BEAT_BO{1'b0}}};
    assign w_cur_rem   = r_rm_valid ? r_rm_rem  : ({1'b0, fub_arlen} + 9'd1);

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
        // no READY term: the request must not wait on the consumer
        assign map_req_o = w_cur_valid;
        wire _unused_map = &{1'b0, hash_en_i, hash_seed_i};
    end endgenerate

    // ---- record handshake ---------------------------------------------------
    logic w_rec_fire;
    assign rec_valid_o = w_cur_valid && w_map_ok;
    assign w_rec_fire  = rec_valid_o && rec_ready_i;

    assign rec_rank_o  = w_rank;
    assign rec_first_o = !r_rm_valid;
    assign rec_mlast_o = r_rm_valid ? '0 : w_fub_mlast;
    always_comb begin
        rec_o       = '0;
        rec_o.bank  = mc_rec_pkg::MC_REC_BANK_W'(w_bank);
        rec_o.row   = mc_rec_pkg::MC_REC_ROW_W'(w_row);
        rec_o.col   = mc_rec_pkg::MC_REC_COL_W'(w_col);
        rec_o.id    = mc_rec_pkg::MC_REC_ID_W'(r_rm_valid ? r_rm_id : fub_arid);
        rec_o.qos   = r_rm_valid ? r_rm_qos : fub_arqos;
        rec_o.left  = mc_rec_pkg::MC_REC_LEFT_W'(w_left);
        rec_o.skip  = mc_rec_pkg::MC_REC_BEAT_W'(w_skip);
        rec_o.keep  = mc_rec_pkg::MC_REC_BEAT_W'(w_keep);
        rec_o.rlast = w_last;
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
                r_rm_id  <= fub_arid;
                r_rm_qos <= fub_arqos;
            end
        end
    )

    // ========================================================================
    // In-flight count and the error R (Q9 / Q10)
    // ========================================================================
    // r_out = ARs whose first record has been pushed and whose RLAST has not
    // left. An error AR waits at the skid head until it is 0, so its SLVERR
    // beats cannot overtake an earlier read of the same id.
    logic [OUTST_W-1:0] r_out;
    // RLASTs the AR at the skid head owes: one, or one per member (HAS_MLAST)
    logic [OUTST_W-1:0] w_ar_nrl;
    always_comb begin
        w_ar_nrl = '0;
        for (int b = 0; b < AXI_BEATS_PER_BURST; b++)
            w_ar_nrl = w_ar_nrl + OUTST_W'(w_fub_mlast[b]);
        if (w_ar_nrl == '0) w_ar_nrl = OUTST_W'(1);
    end
    logic [7:0]         r_ecnt;
    logic               w_err_go, w_err_last, w_err_fire, w_rlast_fire;

    assign w_err_go    = w_err_head && (r_out == '0);
    assign w_err_last  = (r_ecnt == fub_arlen);
    assign w_err_fire  = w_err_go && fub_rready;

    assign fub_arready = (!r_rm_valid && w_rec_fire) || (w_err_fire && w_err_last);
    assign dbg_ar_slverr_o = w_err_fire && w_err_last;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_out  <= '0;
            r_ecnt <= '0;
        end else begin
            r_out <= r_out + ((w_rec_fire && !r_rm_valid) ? w_ar_nrl : OUTST_W'(0))
                           - OUTST_W'(w_rlast_fire);
            if (w_err_fire) r_ecnt <= w_err_last ? 8'd0 : (r_ecnt + 8'd1);
        end
    )

    // ========================================================================
    // R framer: drop the beats outside the issue-time window
    // ========================================================================
    logic [ABW-1:0] r_rbeat;
    logic           w_fwd, w_rbeat_last, w_ret_fire;

    assign w_fwd        = RET_FRAMED || ((r_rbeat >= ret_lo_i) && (r_rbeat <= ret_hi_i));
    assign w_rbeat_last = (AXI_BEATS_PER_BURST == 1) ||
                          (r_rbeat == ABW'(AXI_BEATS_PER_BURST - 1));
    // no read is in flight while the error R runs, so the return is idle
    assign ret_ready_o  = !w_err_go && (!w_fwd || fub_rready);
    assign w_ret_fire   = ret_valid_i && ret_ready_o;

    assign fub_rvalid = w_err_go ? 1'b1        : (ret_valid_i && w_fwd);
    assign fub_rdata  = w_err_go ? '0          : ret_data_i;
    assign fub_rresp  = w_err_go ? RESP_SLVERR : ret_resp_i;
    assign fub_rid    = w_err_go ? fub_arid    : ret_id_i;
    assign fub_rlast  = w_err_go ? w_err_last  : (ret_rlast_i && (RET_FRAMED || (r_rbeat == ret_hi_i)));
    assign fub_ruser  = '0;

    assign w_rlast_fire = !w_err_go && fub_rvalid && fub_rready && fub_rlast;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn))  r_rbeat <= '0;
        else if (w_ret_fire)         r_rbeat <= w_rbeat_last ? '0 : (r_rbeat + ABW'(1));
    )

    assign busy_o = fub_arvalid || r_rm_valid || (r_out != '0) || w_slave_busy;

    wire _unused = &{1'b0, fub_arsize, fub_arlock, fub_arcache, fub_arprot, fub_arregion,
                     fub_aruser, w_nrec, fub_araddr[BEAT_BO-1:0]};

endmodule : mc_rec_rd_intake

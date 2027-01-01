// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_axi4_plane
// Description: THE axi4-plane: one AXI4 front end for every memory
//          controller and every storage-plane (Micro Architect rulings
//          2026-12-27). Host AXI4 in; records, whole-burst W beats and the
//          read return out. It has no per-store mode: a storage-plane
//          (mc_store_cam, mc_store_bank_fifo) sees the same interface.
//
//   host -> [mc_axi4_narrow_pack] -> [mc_agg_wr / mc_agg_rd] ->
//     AW/W -> mc_rec_wr_intake -> write records             -> storage-plane
//                              -> W beats -> mc_rec_wr_pad  -> storage-plane
//                              <- B (one per AW)            <- wr_done_*
//     AR   -> mc_rec_rd_intake -> read records              -> storage-plane
//     R    <- mc_rec_rd_intake <- read return               <- DFI
//
//          One record per page chunk of an AW / AR (mc_rec_page_split in the
//          intakes). A partial DRAM burst is padded HERE for every store: the
//          write padder adds the zero-strobe beats, the read return drops the
//          beats outside each burst's window.
//
//          The read return is the one parameter that follows the store:
//          RD_RETURN_RING = 1  mc_rd_return_ring: a ticket per DRAM burst,
//                              allocated in AR order (rd_alloc_*), filled in
//                              issue order (rd_iss_*), drained in AR order.
//                              For a store that issues reads of one id out of
//                              AR order (mc_store_bank_fifo).
//          RD_RETURN_RING = 0  mc_rec_rd_return: a plain FIFO, the entry
//                              taken at issue (rd_alloc_*). For a store whose
//                              issue order is already AR order per id
//                              (mc_store_cam). rd_iss_* is unused.
//
// Parameters:
//   - AXI_*: host port widths (INCR; FIXED / WRAP answer SLVERR)
//   - NUM_RANKS / NUM_BANKS / ROW_WIDTH / COL_WIDTH / BYTE_OFFSET_WIDTH /
//     BG_WIDTH / HAS_BG: the address map, as mc_addr_mapper
//   - AXI_BEATS_PER_BURST: AXI beats per DRAM burst (power of 2)
//   - NUM_ENTRIES: the storage-plane's records per direction (sizes the
//     padder's window queue and the aggregation backlog compare)
//   - REC_MAX_BURSTS: the longest record, in DRAM bursts
//   - RD_RET_DEPTH: read bursts in flight (ring tickets / FIFO entries)
//   - RD_RETURN_RING, RD_RET_BYPASS, RD_RET_FALLTHRU: the read return
//   - AGG_DEPTH: aggregation CAM entries per direction (0 = not built)
//   - NARROW_EN: mc_axi4_narrow_pack behind the host edge (needs the ring)
// Notes:
//   - Not built: snarf, read / write combining, the shared address mapper.
//   - The former per-burst plane (splitter, chopper, per-burst intakes) is
//     in macro/archive/; no controller builds it (MC-060, 2026-12-27).
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_axi4_plane
    import mc_common_pkg::*;
    import mc_rec_pkg::*;
#(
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
    parameter int NUM_ENTRIES         = 16,
    parameter int REC_MAX_BURSTS      = 255,
    parameter int RD_RET_DEPTH        = 32,
    parameter bit RD_RETURN_RING      = 1'b1,
    // RD_LANES (MC-051): 0 = mc_rd_return_ring. N of 2 or more, a store with N
    // read queues = mc_rd_return_lanes, a FIFO per read queue, same AR order;
    // rd_alloc_lane_i names the queue and the ticket is the lane number.
    parameter int RD_LANES            = 0,
    parameter bit RD_RET_BYPASS       = 1'b0,   // mc_rd_return_ring RET_BYPASS
    parameter bit RD_RET_FALLTHRU     = 1'b0,   // mc_rd_return_ring RET_FALLTHRU
    parameter int AGG_DEPTH           = 0,
    parameter bit NARROW_EN           = 1'b0,
    parameter int NARROW_DEPTH        = RD_RET_DEPTH + 8,
    parameter int NARROW_AWQ_DEPTH    = 8,
    parameter int SKID_DEPTH_R        = 4,
    parameter int SKID_DEPTH_W        = 4,
    // Derived
    parameter int IW   = AXI_ID_WIDTH,
    parameter int AW   = AXI_ADDR_WIDTH,
    parameter int DW   = AXI_DATA_WIDTH,
    parameter int UW   = AXI_USER_WIDTH,
    parameter int SW   = AXI_DATA_WIDTH / 8,
    parameter int CNTW = $clog2(NUM_ENTRIES + 1),
    parameter int RTW  = $clog2(RD_RET_DEPTH),
    parameter int BCW  = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1
) (
    input  logic                     aclk,
    input  logic                     aresetn,

    input  logic [4:0]               bank_lsb_i,
    input  logic                     hash_en_i,
    input  logic [7:0]               hash_seed_i,

    //=========================================================================
    // Host AXI4 (whole bursts)
    //=========================================================================
    input  logic [IW-1:0]  s_axi_awid,   input logic [AW-1:0] s_axi_awaddr,
    input  logic [7:0]     s_axi_awlen,  input logic [2:0]    s_axi_awsize,
    input  logic [1:0]     s_axi_awburst,input logic          s_axi_awlock,
    input  logic [3:0]     s_axi_awcache,input logic [2:0]    s_axi_awprot,
    input  logic [3:0]     s_axi_awqos,  input logic [3:0]    s_axi_awregion,
    input  logic [UW-1:0]  s_axi_awuser, input logic          s_axi_awvalid,
    output logic           s_axi_awready,
    input  logic [DW-1:0]  s_axi_wdata,  input logic [SW-1:0] s_axi_wstrb,
    input  logic           s_axi_wlast,  input logic [UW-1:0] s_axi_wuser,
    input  logic           s_axi_wvalid, output logic         s_axi_wready,
    output logic [IW-1:0]  s_axi_bid,    output logic [1:0]   s_axi_bresp,
    output logic [UW-1:0]  s_axi_buser,  output logic         s_axi_bvalid,
    input  logic           s_axi_bready,
    input  logic [IW-1:0]  s_axi_arid,   input logic [AW-1:0] s_axi_araddr,
    input  logic [7:0]     s_axi_arlen,  input logic [2:0]    s_axi_arsize,
    input  logic [1:0]     s_axi_arburst,input logic          s_axi_arlock,
    input  logic [3:0]     s_axi_arcache,input logic [2:0]    s_axi_arprot,
    input  logic [3:0]     s_axi_arqos,  input logic [3:0]    s_axi_arregion,
    input  logic [UW-1:0]  s_axi_aruser, input logic          s_axi_arvalid,
    output logic           s_axi_arready,
    output logic [IW-1:0]  s_axi_rid,    output logic [DW-1:0] s_axi_rdata,
    output logic [1:0]     s_axi_rresp,  output logic          s_axi_rlast,
    output logic [UW-1:0]  s_axi_ruser,  output logic          s_axi_rvalid,
    input  logic           s_axi_rready,


    //=========================================================================
    // Record interface to the storage-plane (the same for every store)
    //=========================================================================
    output logic                     aw_rec_valid_o,
    input  logic                     aw_rec_ready_i,
    output mc_rec_wr_t               aw_rec_o,
    output logic                     wd_valid_o,      // whole DRAM bursts, padded here
    input  logic                     wd_ready_i,
    output logic [DW-1:0]            wd_data_o,
    output logic [SW-1:0]            wd_strb_o,
    output logic                     wd_last_o,       // last beat of a DRAM burst
    input  logic                     wr_done_valid_i, // one per AW, AW order
    output logic                     wr_done_ready_o,
    input  logic [IW-1:0]            wr_done_id_i,
    output logic                     ar_rec_valid_o,
    input  logic                     ar_rec_ready_i,
    output mc_rec_rd_t               ar_rec_o,
    output logic [AXI_BEATS_PER_BURST-1:0] ar_rec_mlast_o,   // AGG_DEPTH > 0: member mask
    // read return entry, one per DRAM burst: ring = at the burst's admission
    // (AR order); FIFO = at its issue
    input  logic                     rd_alloc_valid_i,
    output logic                     rd_alloc_ready_o,
    input  logic [IW-1:0]            rd_alloc_id_i,
    input  logic [BCW-1:0]           rd_alloc_skip_i,   // leading beats dropped
    input  logic [BCW-1:0]           rd_alloc_keep_i,   // index of the last beat kept
    input  logic                     rd_alloc_last_i,   // RLAST rides beat keep
    input  wire logic [AXI_BEATS_PER_BURST-1:0] rd_alloc_mlast_i = '0,
    output logic [RTW-1:0]           rd_alloc_ticket_o, // ring only (RD_LANES: the lane number)
    input  wire logic [((RD_LANES > 1) ? $clog2(RD_LANES) : 1)-1:0] rd_alloc_lane_i = '0, // RD_LANES only: the burst's read queue
    // ring only: the burst's read command issued
    input  wire logic                rd_iss_valid_i  = 1'b0,
    output logic                     rd_iss_ready_o,
    input  wire logic [RTW-1:0]      rd_iss_ticket_i = '0,
    // live records per direction, from the store (aggregation backlog)
    input  wire logic [CNTW-1:0]     agg_wr_live_i = '0,
    input  wire logic [CNTW-1:0]     agg_rd_live_i = '0,

    //=========================================================================
    // Read return <- DFI
    //=========================================================================
    input  logic                     rd_dfi_ret_valid_i,
    output logic                     rd_dfi_ret_ready_o,
    input  logic [DW-1:0]            rd_dfi_ret_data_i,
    input  logic [1:0]               rd_dfi_ret_resp_i,
    input  logic                     rd_dfi_ret_last_i,

    //=========================================================================
    // Observability
    //=========================================================================
    output logic                     ev_ring_full_o,    // no free return entry
    output logic                     dbg_aw_slverr_o,   // an AW answered SLVERR (FIXED / WRAP)
    output logic                     dbg_ar_slverr_o,   // an AR answered SLVERR (FIXED / WRAP)
    output logic                     dbg_ret_orphan_o,  // a DFI return with no burst issued
    output logic                     busy_o,

    //=========================================================================
    // MC-044 aggregation CAM (AGG_DEPTH > 0): the AGG CSR fields, and a pulse
    // per member that joins an entry (perf counters)
    //=========================================================================
    input  wire logic                           agg_enable_i        = 1'b0,
    input  wire logic [5:0]                     agg_age_i           = '0,
    input  wire logic [4:0]                     agg_bypass_thresh_i = '0,
    input  wire logic [3:0]                     agg_idle_i          = '0,
    output logic                                agg_wr_merge_o,
    output logic                                agg_rd_merge_o
);

    generate if (NARROW_EN && !RD_RETURN_RING) begin : g_bad_narrow
        $error("mc_axi4_plane: NARROW_EN = 1 needs RD_RETURN_RING = 1 -- mc_axi4_narrow_pack replays R in AR order and the return FIFO interleaves ids in issue order");
    end endgenerate
    generate if ((REC_MAX_BURSTS < 1) || (REC_MAX_BURSTS > 256)) begin : g_bad_cap
        $error("mc_axi4_plane: REC_MAX_BURSTS must be 1..256");
    end endgenerate
    generate if ((AGG_DEPTH > 0) && RD_RETURN_RING) begin : g_bad_agg
        $error("mc_axi4_plane: AGG_DEPTH > 0 needs RD_RETURN_RING = 0 -- the ring's window carries no member mask");
    end endgenerate

    // ======================================================================
    // The narrow pack behind the host edge (NARROW_EN)
    // ======================================================================
    logic [IW-1:0] na_awid;   logic [AW-1:0] na_awaddr;  logic [7:0] na_awlen;  logic [2:0] na_awsize;
    logic [1:0]    na_awburst; logic na_awlock; logic [3:0] na_awcache; logic [2:0] na_awprot;
    logic [3:0]    na_awqos;  logic [3:0] na_awregion; logic [UW-1:0] na_awuser; logic na_awvalid, na_awready;
    logic [DW-1:0] na_wdata;  logic [SW-1:0] na_wstrb; logic na_wlast; logic [UW-1:0] na_wuser; logic na_wvalid, na_wready;
    logic [IW-1:0] na_bid;    logic [1:0] na_bresp; logic [UW-1:0] na_buser; logic na_bvalid, na_bready;
    logic [IW-1:0] na_arid;   logic [AW-1:0] na_araddr;  logic [7:0] na_arlen;  logic [2:0] na_arsize;
    logic [1:0]    na_arburst; logic na_arlock; logic [3:0] na_arcache; logic [2:0] na_arprot;
    logic [3:0]    na_arqos;  logic [3:0] na_arregion; logic [UW-1:0] na_aruser; logic na_arvalid, na_arready;
    logic [IW-1:0] na_rid;    logic [DW-1:0] na_rdata; logic [1:0] na_rresp; logic na_rlast; logic [UW-1:0] na_ruser; logic na_rvalid, na_rready;

    generate
    if (NARROW_EN) begin : g_narrow
        mc_axi4_narrow_pack #(
            .AXI_ID_WIDTH   (IW),
            .AXI_ADDR_WIDTH (AW),
            .AXI_DATA_WIDTH (DW),
            .AXI_USER_WIDTH (UW),
            .REC_DEPTH      (NARROW_DEPTH),
            .AWQ_DEPTH      (NARROW_AWQ_DEPTH)
        ) u_narrow (
            .aclk        (aclk),
            .aresetn     (aresetn),
            .fub_awid    (s_axi_awid),       .fub_awaddr  (s_axi_awaddr),     .fub_awlen   (s_axi_awlen),
            .fub_awsize  (s_axi_awsize),     .fub_awburst (s_axi_awburst),    .fub_awlock  (s_axi_awlock),
            .fub_awcache (s_axi_awcache),    .fub_awprot  (s_axi_awprot),     .fub_awqos   (s_axi_awqos),
            .fub_awregion(s_axi_awregion),   .fub_awuser  (s_axi_awuser),     .fub_awvalid (s_axi_awvalid),
            .fub_awready (s_axi_awready),
            .fub_wdata   (s_axi_wdata),      .fub_wstrb   (s_axi_wstrb),      .fub_wlast   (s_axi_wlast),
            .fub_wuser   (s_axi_wuser),      .fub_wvalid  (s_axi_wvalid),     .fub_wready  (s_axi_wready),
            .fub_bid     (s_axi_bid),        .fub_bresp   (s_axi_bresp),      .fub_buser   (s_axi_buser),
            .fub_bvalid  (s_axi_bvalid),     .fub_bready  (s_axi_bready),
            .fub_arid    (s_axi_arid),       .fub_araddr  (s_axi_araddr),     .fub_arlen   (s_axi_arlen),
            .fub_arsize  (s_axi_arsize),     .fub_arburst (s_axi_arburst),    .fub_arlock  (s_axi_arlock),
            .fub_arcache (s_axi_arcache),    .fub_arprot  (s_axi_arprot),     .fub_arqos   (s_axi_arqos),
            .fub_arregion(s_axi_arregion),   .fub_aruser  (s_axi_aruser),     .fub_arvalid (s_axi_arvalid),
            .fub_arready (s_axi_arready),
            .fub_rid     (s_axi_rid),        .fub_rdata   (s_axi_rdata),      .fub_rresp   (s_axi_rresp),
            .fub_rlast   (s_axi_rlast),      .fub_ruser   (s_axi_ruser),      .fub_rvalid  (s_axi_rvalid),
            .fub_rready  (s_axi_rready),
            .m_awid      (na_awid),       .m_awaddr    (na_awaddr),     .m_awlen     (na_awlen),
            .m_awsize    (na_awsize),     .m_awburst   (na_awburst),    .m_awlock    (na_awlock),
            .m_awcache   (na_awcache),    .m_awprot    (na_awprot),     .m_awqos     (na_awqos),
            .m_awregion  (na_awregion),   .m_awuser    (na_awuser),     .m_awvalid   (na_awvalid),
            .m_awready   (na_awready),
            .m_wdata     (na_wdata),      .m_wstrb     (na_wstrb),      .m_wlast     (na_wlast),
            .m_wuser     (na_wuser),      .m_wvalid    (na_wvalid),     .m_wready    (na_wready),
            .m_bid       (na_bid),        .m_bresp     (na_bresp),      .m_buser     (na_buser),
            .m_bvalid    (na_bvalid),     .m_bready    (na_bready),
            .m_arid      (na_arid),       .m_araddr    (na_araddr),     .m_arlen     (na_arlen),
            .m_arsize    (na_arsize),     .m_arburst   (na_arburst),    .m_arlock    (na_arlock),
            .m_arcache   (na_arcache),    .m_arprot    (na_arprot),     .m_arqos     (na_arqos),
            .m_arregion  (na_arregion),   .m_aruser    (na_aruser),     .m_arvalid   (na_arvalid),
            .m_arready   (na_arready),
            .m_rid       (na_rid),        .m_rdata     (na_rdata),      .m_rresp     (na_rresp),
            .m_rlast     (na_rlast),      .m_ruser     (na_ruser),      .m_rvalid    (na_rvalid),
            .m_rready    (na_rready)
        );
    end else begin : g_no_narrow
        assign na_awid = s_axi_awid;   assign na_awaddr = s_axi_awaddr;   assign na_awlen = s_axi_awlen;
        assign na_awsize = s_axi_awsize; assign na_awburst = s_axi_awburst; assign na_awlock = s_axi_awlock;
        assign na_awcache = s_axi_awcache; assign na_awprot = s_axi_awprot; assign na_awqos = s_axi_awqos;
        assign na_awregion = s_axi_awregion; assign na_awuser = s_axi_awuser; assign na_awvalid = s_axi_awvalid;
        assign s_axi_awready = na_awready;
        assign na_wdata = s_axi_wdata; assign na_wstrb = s_axi_wstrb; assign na_wlast = s_axi_wlast;
        assign na_wuser = s_axi_wuser; assign na_wvalid = s_axi_wvalid; assign s_axi_wready = na_wready;
        assign s_axi_bid = na_bid; assign s_axi_bresp = na_bresp; assign s_axi_buser = na_buser;
        assign s_axi_bvalid = na_bvalid; assign na_bready = s_axi_bready;
        assign na_arid = s_axi_arid;   assign na_araddr = s_axi_araddr;   assign na_arlen = s_axi_arlen;
        assign na_arsize = s_axi_arsize; assign na_arburst = s_axi_arburst; assign na_arlock = s_axi_arlock;
        assign na_arcache = s_axi_arcache; assign na_arprot = s_axi_arprot; assign na_arqos = s_axi_arqos;
        assign na_arregion = s_axi_arregion; assign na_aruser = s_axi_aruser; assign na_arvalid = s_axi_arvalid;
        assign s_axi_arready = na_arready;
        assign s_axi_rid = na_rid; assign s_axi_rdata = na_rdata; assign s_axi_rresp = na_rresp;
        assign s_axi_rlast = na_rlast; assign s_axi_ruser = na_ruser; assign s_axi_rvalid = na_rvalid;
        assign na_rready = s_axi_rready;
    end
    endgenerate

    // ======================================================================
    // MC-044: the aggregation CAM between the host port and the intakes
    // ======================================================================
    // h_axi_* is what the intakes see: the host port itself (AGG_DEPTH 0), or
    // the aggregation CAM's downstream port.
    logic [IW-1:0] h_axi_awid;    logic [AW-1:0] h_axi_awaddr;  logic [7:0] h_axi_awlen;
    logic [2:0]    h_axi_awsize;  logic [1:0]    h_axi_awburst; logic       h_axi_awlock;
    logic [3:0]    h_axi_awcache; logic [2:0]    h_axi_awprot;  logic [3:0] h_axi_awqos;
    logic [3:0]    h_axi_awregion;logic [UW-1:0] h_axi_awuser;  logic       h_axi_awvalid;
    logic          h_axi_awready;
    logic [DW-1:0] h_axi_wdata;   logic [SW-1:0] h_axi_wstrb;   logic       h_axi_wlast;
    logic [UW-1:0] h_axi_wuser;   logic          h_axi_wvalid;  logic       h_axi_wready;
    logic [IW-1:0] h_axi_bid;     logic [1:0]    h_axi_bresp;   logic [UW-1:0] h_axi_buser;
    logic          h_axi_bvalid;  logic          h_axi_bready;
    logic [IW-1:0] h_axi_arid;    logic [AW-1:0] h_axi_araddr;  logic [7:0] h_axi_arlen;
    logic [2:0]    h_axi_arsize;  logic [1:0]    h_axi_arburst; logic       h_axi_arlock;
    logic [3:0]    h_axi_arcache; logic [2:0]    h_axi_arprot;  logic [3:0] h_axi_arqos;
    logic [3:0]    h_axi_arregion;logic [UW-1:0] h_axi_aruser;  logic       h_axi_arvalid;
    logic          h_axi_arready;
    logic [AXI_BEATS_PER_BURST-1:0] h_ar_mlast;
    logic          w_agg_busy;

    generate if (AGG_DEPTH > 0) begin : g_agg
        // backlog (ruled Q5): records of the direction queued, registered,
        // against AGG.bypass_thresh -- an entry waits only behind older work
        localparam int BLW = (CNTW > 5) ? CNTW : 5;   // backlog compare width (agg_bypass_thresh_i is 5 bits)
        logic [CNTW-1:0] r_wr_live, r_rd_live;
        logic            r_wr_backlog, r_rd_backlog;
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                r_wr_live    <= '0;
                r_rd_live    <= '0;
                r_wr_backlog <= 1'b0;
                r_rd_backlog <= 1'b0;
            end else begin
                r_wr_live    <= agg_wr_live_i;
                r_rd_live    <= agg_rd_live_i;
                // compared at the wider of the two widths: the old 6-bit cast
                // truncated a 64-record count (CNTW 7) to 0, so a full pool
                // read as no backlog (pumice ISSUE-030 follow-up, 2026-12-16)
                r_wr_backlog <= (BLW'(r_wr_live) > BLW'(agg_bypass_thresh_i));
                r_rd_backlog <= (BLW'(r_rd_live) > BLW'(agg_bypass_thresh_i));
            end
        )
        logic w_wr_busy, w_rd_busy;
        mc_agg_wr #(
            .NUM_ENTRIES        (AGG_DEPTH),
            .AXI_ID_WIDTH       (IW),
            .AXI_ADDR_WIDTH     (AW),
            .AXI_DATA_WIDTH     (DW),
            .AXI_USER_WIDTH     (UW),
            .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST)
        ) u_agg_wr (
            .aclk(aclk), .aresetn(aresetn),
            .cfg_enable_i(agg_enable_i), .cfg_age_i(agg_age_i), .backlog_i(r_wr_backlog),
            .cfg_idle_i(agg_idle_i),
            .s_axi_awid(na_awid), .s_axi_awaddr(na_awaddr), .s_axi_awlen(na_awlen),
            .s_axi_awsize(na_awsize), .s_axi_awburst(na_awburst), .s_axi_awlock(na_awlock),
            .s_axi_awcache(na_awcache), .s_axi_awprot(na_awprot), .s_axi_awqos(na_awqos),
            .s_axi_awregion(na_awregion), .s_axi_awuser(na_awuser), .s_axi_awvalid(na_awvalid),
            .s_axi_awready(na_awready),
            .s_axi_wdata(na_wdata), .s_axi_wstrb(na_wstrb), .s_axi_wlast(na_wlast),
            .s_axi_wuser(na_wuser), .s_axi_wvalid(na_wvalid), .s_axi_wready(na_wready),
            .s_axi_bid(na_bid), .s_axi_bresp(na_bresp), .s_axi_buser(na_buser),
            .s_axi_bvalid(na_bvalid), .s_axi_bready(na_bready),
            .m_axi_awid(h_axi_awid), .m_axi_awaddr(h_axi_awaddr), .m_axi_awlen(h_axi_awlen),
            .m_axi_awsize(h_axi_awsize), .m_axi_awburst(h_axi_awburst), .m_axi_awlock(h_axi_awlock),
            .m_axi_awcache(h_axi_awcache), .m_axi_awprot(h_axi_awprot), .m_axi_awqos(h_axi_awqos),
            .m_axi_awregion(h_axi_awregion), .m_axi_awuser(h_axi_awuser), .m_axi_awvalid(h_axi_awvalid),
            .m_axi_awready(h_axi_awready),
            .m_axi_wdata(h_axi_wdata), .m_axi_wstrb(h_axi_wstrb), .m_axi_wlast(h_axi_wlast),
            .m_axi_wuser(h_axi_wuser), .m_axi_wvalid(h_axi_wvalid), .m_axi_wready(h_axi_wready),
            .m_axi_bid(h_axi_bid), .m_axi_bresp(h_axi_bresp), .m_axi_buser(h_axi_buser),
            .m_axi_bvalid(h_axi_bvalid), .m_axi_bready(h_axi_bready),
            .dbg_merge_o(agg_wr_merge_o), .busy_o(w_wr_busy)
        );
        mc_agg_rd #(
            .NUM_ENTRIES        (AGG_DEPTH),
            .AXI_ID_WIDTH       (IW),
            .AXI_ADDR_WIDTH     (AW),
            .AXI_DATA_WIDTH     (DW),
            .AXI_USER_WIDTH     (UW),
            .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST)
        ) u_agg_rd (
            .aclk(aclk), .aresetn(aresetn),
            .cfg_enable_i(agg_enable_i), .cfg_age_i(agg_age_i), .backlog_i(r_rd_backlog),
            .cfg_idle_i(agg_idle_i),
            .s_axi_arid(na_arid), .s_axi_araddr(na_araddr), .s_axi_arlen(na_arlen),
            .s_axi_arsize(na_arsize), .s_axi_arburst(na_arburst), .s_axi_arlock(na_arlock),
            .s_axi_arcache(na_arcache), .s_axi_arprot(na_arprot), .s_axi_arqos(na_arqos),
            .s_axi_arregion(na_arregion), .s_axi_aruser(na_aruser), .s_axi_arvalid(na_arvalid),
            .s_axi_arready(na_arready),
            .m_axi_arid(h_axi_arid), .m_axi_araddr(h_axi_araddr), .m_axi_arlen(h_axi_arlen),
            .m_axi_arsize(h_axi_arsize), .m_axi_arburst(h_axi_arburst), .m_axi_arlock(h_axi_arlock),
            .m_axi_arcache(h_axi_arcache), .m_axi_arprot(h_axi_arprot), .m_axi_arqos(h_axi_arqos),
            .m_axi_arregion(h_axi_arregion), .m_axi_aruser(h_axi_aruser), .m_axi_arvalid(h_axi_arvalid),
            .m_axi_arready(h_axi_arready), .m_ar_mlast_o(h_ar_mlast),
            .dbg_merge_o(agg_rd_merge_o), .busy_o(w_rd_busy)
        );
        assign w_agg_busy = w_wr_busy || w_rd_busy;
    end else begin : g_noagg
        assign h_axi_awid = na_awid;       assign h_axi_awaddr = na_awaddr;
        assign h_axi_awlen = na_awlen;     assign h_axi_awsize = na_awsize;
        assign h_axi_awburst = na_awburst; assign h_axi_awlock = na_awlock;
        assign h_axi_awcache = na_awcache; assign h_axi_awprot = na_awprot;
        assign h_axi_awqos = na_awqos;     assign h_axi_awregion = na_awregion;
        assign h_axi_awuser = na_awuser;   assign h_axi_awvalid = na_awvalid;
        assign na_awready = h_axi_awready;
        assign h_axi_wdata = na_wdata;     assign h_axi_wstrb = na_wstrb;
        assign h_axi_wlast = na_wlast;     assign h_axi_wuser = na_wuser;
        assign h_axi_wvalid = na_wvalid;   assign na_wready = h_axi_wready;
        assign na_bid = h_axi_bid;         assign na_bresp = h_axi_bresp;
        assign na_buser = h_axi_buser;     assign na_bvalid = h_axi_bvalid;
        assign h_axi_bready = na_bready;
        assign h_axi_arid = na_arid;       assign h_axi_araddr = na_araddr;
        assign h_axi_arlen = na_arlen;     assign h_axi_arsize = na_arsize;
        assign h_axi_arburst = na_arburst; assign h_axi_arlock = na_arlock;
        assign h_axi_arcache = na_arcache; assign h_axi_arprot = na_arprot;
        assign h_axi_arqos = na_arqos;     assign h_axi_arregion = na_arregion;
        assign h_axi_aruser = na_aruser;   assign h_axi_arvalid = na_arvalid;
        assign na_arready = h_axi_arready;
        assign h_ar_mlast = '0;
        assign w_agg_busy = 1'b0;
        assign agg_wr_merge_o = 1'b0;
        assign agg_rd_merge_o = 1'b0;
        wire _unused_agg = &{1'b0, agg_enable_i, agg_age_i, agg_bypass_thresh_i, agg_idle_i, agg_wr_live_i, agg_rd_live_i};
    end endgenerate

    // ======================================================================
    // Write side: intake -> records, W beats -> padder, B back
    // ======================================================================
    logic          w_wi_rec_valid, w_wi_rec_ready;
    logic          w_wi_wd_valid, w_wi_wd_ready;
    logic [DW-1:0] w_wi_wd_data;
    logic [SW-1:0] w_wi_wd_strb;
    logic          w_wri_busy, w_pad_busy, w_pad_room;

    mc_rec_wr_intake #(
        .AXI_ID_WIDTH       (IW),
        .AXI_ADDR_WIDTH     (AW),
        .AXI_DATA_WIDTH     (DW),
        .AXI_USER_WIDTH     (UW),
        .NUM_RANKS          (NUM_RANKS),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .BYTE_OFFSET_WIDTH  (BYTE_OFFSET_WIDTH),
        .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
        .MAX_BURSTS         (REC_MAX_BURSTS),
        .SKID_DEPTH_W       (SKID_DEPTH_W),
        .BG_WIDTH           (BG_WIDTH),
        .HAS_BG             (HAS_BG),
        .HAS_ADDR_MAP       (1'b1)
    ) u_wr_intake (
        .aclk           (aclk),
        .aresetn        (aresetn),
        .bank_lsb_i     (bank_lsb_i),
        .hash_en_i      (hash_en_i),
        .hash_seed_i    (hash_seed_i),
        .s_axi_awid     (h_axi_awid),
        .s_axi_awaddr   (h_axi_awaddr),
        .s_axi_awlen    (h_axi_awlen),
        .s_axi_awsize   (h_axi_awsize),
        .s_axi_awburst  (h_axi_awburst),
        .s_axi_awlock   (h_axi_awlock),
        .s_axi_awcache  (h_axi_awcache),
        .s_axi_awprot   (h_axi_awprot),
        .s_axi_awqos    (h_axi_awqos),
        .s_axi_awregion (h_axi_awregion),
        .s_axi_awuser   (h_axi_awuser),
        .s_axi_awvalid  (h_axi_awvalid),
        .s_axi_awready  (h_axi_awready),
        .s_axi_wdata    (h_axi_wdata),
        .s_axi_wstrb    (h_axi_wstrb),
        .s_axi_wlast    (h_axi_wlast),
        .s_axi_wuser    (h_axi_wuser),
        .s_axi_wvalid   (h_axi_wvalid),
        .s_axi_wready   (h_axi_wready),
        .s_axi_bid      (h_axi_bid),
        .s_axi_bresp    (h_axi_bresp),
        .s_axi_buser    (h_axi_buser),
        .s_axi_bvalid   (h_axi_bvalid),
        .s_axi_bready   (h_axi_bready),
        .rec_valid_o    (w_wi_rec_valid),
        .rec_ready_i    (w_wi_rec_ready),
        .rec_o          (aw_rec_o),
        .rec_rank_o     (),
        .wd_valid_o     (w_wi_wd_valid),
        .wd_ready_i     (w_wi_wd_ready),
        .wd_data_o      (w_wi_wd_data),
        .wd_strb_o      (w_wi_wd_strb),
        .done_valid_i   (wr_done_valid_i),
        .done_ready_o   (wr_done_ready_o),
        .done_id_i      (wr_done_id_i),
        .done_resp_i    (2'b00),
        .dbg_aw_slverr_o(dbg_aw_slverr_o),
        .busy_o         (w_wri_busy),
        .map_req_o      (),
        .map_addr_o     (),
        .map_grant_i    (1'b0),
        .map_rank_i     ('0),
        .map_bank_i     ('0),
        .map_row_i      ('0),
        .map_col_i      ('0)
    );

    // The record leaves for the store only while the padder has room for its
    // beat window (sized so the store's own limits bind first).
    assign aw_rec_valid_o = w_wi_rec_valid && w_pad_room;
    assign w_wi_rec_ready = aw_rec_ready_i && w_pad_room;

    localparam int PAD_Q = 2 * (1 << $clog2(NUM_ENTRIES));
    mc_rec_wr_pad #(
        .AXI_DATA_WIDTH     (DW),
        .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
        .Q_DEPTH            (PAD_Q)
    ) u_wr_pad (
        .aclk       (aclk),
        .aresetn    (aresetn),
        .rec_push_i (aw_rec_valid_o && aw_rec_ready_i),
        .rec_room_o (w_pad_room),
        .rec_left_i (aw_rec_o.left),
        .rec_skip_i (BCW'(aw_rec_o.skip)),
        .rec_keep_i (BCW'(aw_rec_o.keep)),
        .wd_valid_i (w_wi_wd_valid),
        .wd_ready_o (w_wi_wd_ready),
        .wd_data_i  (w_wi_wd_data),
        .wd_strb_i  (w_wi_wd_strb),
        .wd_valid_o (wd_valid_o),
        .wd_ready_i (wd_ready_i),
        .wd_data_o  (wd_data_o),
        .wd_strb_o  (wd_strb_o),
        .wd_last_o  (wd_last_o),
        .busy_o     (w_pad_busy)
    );

    // ======================================================================
    // Read side: intake -> records; the return -> intake R
    // ======================================================================
    logic          w_r_valid, w_r_ready, w_r_last;
    logic [DW-1:0] w_r_data;
    logic [1:0]    w_r_resp;
    logic [IW-1:0] w_r_id;
    logic [BCW-1:0] w_r_lo, w_r_hi;
    logic          w_rdi_busy, w_rdr_busy;

    mc_rec_rd_intake #(
        .AXI_ID_WIDTH       (IW),
        .AXI_ADDR_WIDTH     (AW),
        .AXI_DATA_WIDTH     (DW),
        .AXI_USER_WIDTH     (UW),
        .NUM_RANKS          (NUM_RANKS),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .BYTE_OFFSET_WIDTH  (BYTE_OFFSET_WIDTH),
        .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
        .MAX_BURSTS         (REC_MAX_BURSTS),
        .SKID_DEPTH_R       (SKID_DEPTH_R),
        .BG_WIDTH           (BG_WIDTH),
        .HAS_BG             (HAS_BG),
        .HAS_ADDR_MAP       (1'b1),
        .RET_FRAMED         (!RD_RETURN_RING),
        .HAS_MLAST          (AGG_DEPTH > 0)
    ) u_rd_intake (
        .aclk           (aclk),
        .aresetn        (aresetn),
        .bank_lsb_i     (bank_lsb_i),
        .hash_en_i      (hash_en_i),
        .hash_seed_i    (hash_seed_i),
        .s_axi_arid     (h_axi_arid),
        .s_axi_araddr   (h_axi_araddr),
        .s_axi_arlen    (h_axi_arlen),
        .s_axi_arsize   (h_axi_arsize),
        .s_axi_arburst  (h_axi_arburst),
        .s_axi_arlock   (h_axi_arlock),
        .s_axi_arcache  (h_axi_arcache),
        .s_axi_arprot   (h_axi_arprot),
        .s_axi_arqos    (h_axi_arqos),
        .s_axi_arregion (h_axi_arregion),
        .s_axi_aruser   (h_axi_aruser),
        .s_axi_arvalid  (h_axi_arvalid),
        .s_axi_arready  (h_axi_arready),
        .s_axi_ar_mlast (h_ar_mlast),
        .s_axi_rid      (na_rid),
        .s_axi_rdata    (na_rdata),
        .s_axi_rresp    (na_rresp),
        .s_axi_rlast    (na_rlast),
        .s_axi_ruser    (na_ruser),
        .s_axi_rvalid   (na_rvalid),
        .s_axi_rready   (na_rready),
        .rec_valid_o    (ar_rec_valid_o),
        .rec_ready_i    (ar_rec_ready_i),
        .rec_o          (ar_rec_o),
        .rec_rank_o     (),
        .rec_first_o    (),
        .rec_mlast_o    (ar_rec_mlast_o),
        .ret_valid_i    (w_r_valid),
        .ret_ready_o    (w_r_ready),
        .ret_data_i     (w_r_data),
        .ret_resp_i     (w_r_resp),
        .ret_id_i       (w_r_id),
        .ret_lo_i       (w_r_lo),
        .ret_hi_i       (w_r_hi),
        .ret_rlast_i    (w_r_last),
        .dbg_ar_slverr_o(dbg_ar_slverr_o),
        .busy_o         (w_rdi_busy),
        .map_req_o      (),
        .map_addr_o     (),
        .map_grant_i    (1'b0),
        .map_rank_i     ('0),
        .map_bank_i     ('0),
        .map_row_i      ('0),
        .map_col_i      ('0)
    );

    generate if (RD_RETURN_RING) begin : g_ring
        // AR-order ring. Each ticket's window (id, first / last kept beat,
        // RLAST) is queued at the allocation and read at the drain: both run
        // in ticket order.
        localparam int WQW = IW + 2 * BCW + 1;
        logic            w_dr_valid, w_dr_ready, w_dr_last;
        logic            w_wq_valid, w_wq_room, w_ring_room;
        logic [WQW-1:0]  w_wq_data;
        logic            w_wq_last;

        assign rd_alloc_ready_o = w_ring_room && w_wq_room;

        if (RD_LANES > 0) begin : g_lanes
            localparam int LNW = (RD_LANES > 1) ? $clog2(RD_LANES) : 1;
            assign rd_alloc_ticket_o = RTW'(rd_alloc_lane_i);
            mc_rd_return_lanes #(
                .NUM_LANES          (RD_LANES),
                .DEPTH              (RD_RET_DEPTH),
                .AXI_DATA_WIDTH     (DW),
                .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST)
            ) u_rd_lanes (
                .aclk            (aclk),
                .aresetn         (aresetn),
                .alloc_valid_i   (rd_alloc_valid_i && w_wq_room),
                .alloc_ready_o   (w_ring_room),
                .alloc_lane_i    (rd_alloc_lane_i),
                .issue_valid_i   (rd_iss_valid_i),
                .issue_ready_o   (rd_iss_ready_o),
                .issue_lane_i    (LNW'(rd_iss_ticket_i)),
                .dfi_ret_valid_i (rd_dfi_ret_valid_i),
                .dfi_ret_ready_o (rd_dfi_ret_ready_o),
                .dfi_ret_data_i  (rd_dfi_ret_data_i),
                .dfi_ret_resp_i  (rd_dfi_ret_resp_i),
                .dfi_ret_last_i  (rd_dfi_ret_last_i),
                .drain_valid_o   (w_dr_valid),
                .drain_ready_i   (w_dr_ready),
                .drain_data_o    (w_r_data),
                .drain_resp_o    (w_r_resp),
                .drain_last_o    (w_dr_last),
                .occ_o           (),
                .busy_o          (w_rdr_busy),
                .err_orphan_o    (dbg_ret_orphan_o)
            );
        end else begin : g_slots
        wire _unused_lane = &{1'b0, rd_alloc_lane_i};
        mc_rd_return_ring #(
            .DEPTH              (RD_RET_DEPTH),
            .AXI_DATA_WIDTH     (DW),
            .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
            .MERGE_MARK_REG     (1'b0),
            .RET_BYPASS         (RD_RET_BYPASS),
            .RET_FALLTHRU       (RD_RET_FALLTHRU),
            .PER_ID             (1'b0),
            .RET_FIFO           (1'b0),
            .AXI_ID_WIDTH       (IW)
        ) u_rd_ring (
            .aclk            (aclk),
            .aresetn         (aresetn),
            .alloc_valid_i   (rd_alloc_valid_i && w_wq_room),
            .alloc_ready_o   (w_ring_room),
            .alloc_ticket_o  (rd_alloc_ticket_o),
            .alloc_merge_i   (1'b0),
            .alloc_src_i     ('0),
            .alloc_meta_i    ('0),
            .issue_valid_i   (rd_iss_valid_i),
            .issue_ready_o   (rd_iss_ready_o),
            .issue_ticket_i  (rd_iss_ticket_i),
            .dfi_ret_valid_i (rd_dfi_ret_valid_i),
            .dfi_ret_ready_o (rd_dfi_ret_ready_o),
            .dfi_ret_data_i  (rd_dfi_ret_data_i),
            .dfi_ret_resp_i  (rd_dfi_ret_resp_i),
            .dfi_ret_last_i  (rd_dfi_ret_last_i),
            .drain_valid_o   (w_dr_valid),
            .drain_ready_i   (w_dr_ready),
            .drain_data_o    (w_r_data),
            .drain_resp_o    (w_r_resp),
            .drain_last_o    (w_dr_last),
            .drain_meta_o    (),
            .occ_o           (),
            .busy_o          (w_rdr_busy),
            .err_orphan_o    (dbg_ret_orphan_o)
        );
        end

        gaxi_fifo_sync #(.DATA_WIDTH(WQW), .DEPTH(RD_RET_DEPTH)) u_win_q (
            .axi_aclk   (aclk),
            .axi_aresetn(aresetn),
            .wr_valid   (rd_alloc_valid_i && w_ring_room),
            .wr_ready   (w_wq_room),
            .wr_data    ({rd_alloc_id_i, rd_alloc_skip_i, rd_alloc_keep_i, rd_alloc_last_i}),
            .rd_ready   (w_dr_valid && w_dr_ready && w_dr_last),
            .count      (),
            .rd_valid   (w_wq_valid),
            .rd_data    (w_wq_data)
        );
        assign {w_r_id, w_r_lo, w_r_hi, w_wq_last} = w_wq_data;
        assign w_r_last   = w_wq_last;
        assign w_r_valid  = w_dr_valid && w_wq_valid;
        assign w_dr_ready = w_r_ready && w_wq_valid;
        wire _unused_ring = &{1'b0, rd_alloc_mlast_i};
    end else begin : g_fifo
        // Issue-order FIFO: the store takes the entry at issue; the R beats
        // come out already framed.
        mc_rec_rd_return #(
            .DEPTH              (RD_RET_DEPTH),
            .AXI_DATA_WIDTH     (DW),
            .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
            .AXI_ID_WIDTH       (IW),
            .HAS_MLAST          (AGG_DEPTH > 0)
        ) u_rd_ret (
            .aclk           (aclk),
            .aresetn        (aresetn),
            .alloc_valid_i  (rd_alloc_valid_i),
            .alloc_ready_o  (rd_alloc_ready_o),
            .alloc_id_i     (rd_alloc_id_i),
            .alloc_skip_i   (rd_alloc_skip_i),
            .alloc_keep_i   (rd_alloc_keep_i),
            .alloc_last_i   (rd_alloc_last_i),
            .alloc_mlast_i  (rd_alloc_mlast_i),
            .dfi_ret_valid_i(rd_dfi_ret_valid_i),
            .dfi_ret_ready_o(rd_dfi_ret_ready_o),
            .dfi_ret_data_i (rd_dfi_ret_data_i),
            .dfi_ret_resp_i (rd_dfi_ret_resp_i),
            .dfi_ret_last_i (rd_dfi_ret_last_i),
            .r_valid_o      (w_r_valid),
            .r_ready_i      (w_r_ready),
            .r_data_o       (w_r_data),
            .r_resp_o       (w_r_resp),
            .r_id_o         (w_r_id),
            .r_last_o       (w_r_last),
            .occ_o          (),
            .busy_o         (w_rdr_busy),
            .err_orphan_o   (dbg_ret_orphan_o)
        );
        assign w_r_lo            = '0;
        assign w_r_hi            = '0;
        assign rd_alloc_ticket_o = '0;
        assign rd_iss_ready_o    = 1'b1;
        wire _unused_fifo = &{1'b0, rd_iss_valid_i, rd_iss_ticket_i};
    end endgenerate

    assign ev_ring_full_o = !rd_alloc_ready_o;
    assign busy_o = w_wri_busy || w_pad_busy || w_rdi_busy || w_rdr_busy || w_agg_busy;

endmodule : mc_axi4_plane

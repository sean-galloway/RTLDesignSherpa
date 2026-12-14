// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: mc_rec_intake_tb_top
// Purpose: cocotb wrapper for the record-intake fub tests (memory-controllers
//          MC-043, package 1). The host AXI4 port (s_axi_*) enters through
//          mc_axi4_narrow_pack, exactly as in mc_axi4_plane, and then the two
//          record intakes. Every intake-side interface is a valid / ready /
//          payload set the RDS-DV GAXI BFMs bind by prefix:
//            rrec_*  read records out   (mc_rec_rd_intake rec_*)
//            ret_*   read-return beats in, with the issue-time beat window
//            wrec_*  write records out  (mc_rec_wr_intake rec_*)
//            wd_*    the host's W beats out, unpadded, AW order
//          rrec_* / wrec_* are the mc_rec_pkg structs (rec_o) unpacked to
//          their used bits; rec_pad_nz flags a non-zero padding bit.
//            bd_*    one completion per AW in (the store's B release queue)
//          bank_lsb / hash_en / hash_seed are driven directly.
// Parameters: as the intakes; REC_DEPTH sizes the narrow pack's side queues.

`timescale 1ns / 1ps

module mc_rec_intake_tb_top #(
    parameter int AXI_ID_WIDTH        = 4,
    parameter int AXI_ADDR_WIDTH      = 32,
    parameter int AXI_DATA_WIDTH      = 32,
    parameter int AXI_BEATS_PER_BURST = 4,
    parameter int BYTE_OFFSET_WIDTH   = 1,
    parameter int NUM_BANKS           = 8,
    parameter int ROW_WIDTH           = 14,
    parameter int COL_WIDTH           = 10,
    parameter int REC_DEPTH           = 32,
    parameter int IW   = AXI_ID_WIDTH,
    parameter int AW   = AXI_ADDR_WIDTH,
    parameter int DW   = AXI_DATA_WIDTH,
    parameter int SW   = DW / 8,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int ABW  = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1,
    parameter int MAXB = (2 * AXI_BEATS_PER_BURST - 2 + 256) / AXI_BEATS_PER_BURST,
    parameter int LW   = $clog2(MAXB + 1)
) (
    input  logic                  aclk,
    input  logic                  aresetn,
    input  logic [4:0]            bank_lsb,
    input  logic                  hash_en,
    input  logic [7:0]            hash_seed,

    // ---- host AXI4 ----
    input  logic [IW-1:0]  s_axi_awid,    input  logic [AW-1:0] s_axi_awaddr,
    input  logic [7:0]     s_axi_awlen,   input  logic [2:0]    s_axi_awsize,
    input  logic [1:0]     s_axi_awburst, input  logic          s_axi_awlock,
    input  logic [3:0]     s_axi_awcache, input  logic [2:0]    s_axi_awprot,
    input  logic [3:0]     s_axi_awqos,   input  logic [3:0]    s_axi_awregion,
    input  logic           s_axi_awuser,  input  logic          s_axi_awvalid,
    output logic           s_axi_awready,
    input  logic [DW-1:0]  s_axi_wdata,   input  logic [SW-1:0] s_axi_wstrb,
    input  logic           s_axi_wlast,   input  logic          s_axi_wuser,
    input  logic           s_axi_wvalid,  output logic          s_axi_wready,
    output logic [IW-1:0]  s_axi_bid,     output logic [1:0]    s_axi_bresp,
    output logic           s_axi_buser,   output logic          s_axi_bvalid,
    input  logic           s_axi_bready,
    input  logic [IW-1:0]  s_axi_arid,    input  logic [AW-1:0] s_axi_araddr,
    input  logic [7:0]     s_axi_arlen,   input  logic [2:0]    s_axi_arsize,
    input  logic [1:0]     s_axi_arburst, input  logic          s_axi_arlock,
    input  logic [3:0]     s_axi_arcache, input  logic [2:0]    s_axi_arprot,
    input  logic [3:0]     s_axi_arqos,   input  logic [3:0]    s_axi_arregion,
    input  logic           s_axi_aruser,  input  logic          s_axi_arvalid,
    output logic           s_axi_arready,
    output logic [IW-1:0]  s_axi_rid,     output logic [DW-1:0] s_axi_rdata,
    output logic [1:0]     s_axi_rresp,   output logic          s_axi_rlast,
    output logic           s_axi_ruser,   output logic          s_axi_rvalid,
    input  logic           s_axi_rready,

    // ---- read records ----
    output logic                  rrec_valid,
    input  logic                  rrec_ready,
    output logic [BKW-1:0]        rrec_bank,
    output logic [ROW_WIDTH-1:0]  rrec_row,
    output logic [COL_WIDTH-1:0]  rrec_col,
    output logic [LW-1:0]         rrec_left,
    output logic [ABW-1:0]        rrec_skip,
    output logic [ABW-1:0]        rrec_keep,
    output logic                  rrec_first,
    output logic                  rrec_last,
    output logic [IW-1:0]         rrec_id,
    output logic [3:0]            rrec_qos,

    // ---- read return ----
    input  logic                  ret_valid,
    output logic                  ret_ready,
    input  logic [DW-1:0]         ret_data,
    input  logic [1:0]            ret_resp,
    input  logic [IW-1:0]         ret_id,
    input  logic [ABW-1:0]        ret_lo,
    input  logic [ABW-1:0]        ret_hi,
    input  logic                  ret_rlast,

    // ---- write records ----
    output logic                  wrec_valid,
    input  logic                  wrec_ready,
    output logic [BKW-1:0]        wrec_bank,
    output logic [ROW_WIDTH-1:0]  wrec_row,
    output logic [COL_WIDTH-1:0]  wrec_col,
    output logic [LW-1:0]         wrec_left,
    output logic [ABW-1:0]        wrec_skip,
    output logic [ABW-1:0]        wrec_keep,
    output logic                  wrec_first,
    output logic                  wrec_last,
    output logic [IW-1:0]         wrec_id,
    output logic [3:0]            wrec_qos,

    // ---- W beats (unpadded, AW order) ----
    output logic                  wd_valid,
    input  logic                  wd_ready,
    output logic [DW-1:0]         wd_data,
    output logic [SW-1:0]         wd_strb,

    // ---- B completion ----
    input  logic                  bd_valid,
    output logic                  bd_ready,
    input  logic [IW-1:0]         bd_id,
    input  logic [1:0]            bd_resp,

    output logic                  rec_pad_nz,   // a record's struct padding is non-zero
    output logic                  ar_slverr,
    output logic                  aw_slverr,
    output logic                  rd_busy,
    output logic                  wr_busy
);

    // ---- narrow pack -> intakes ----
    logic [IW-1:0] m_awid;    logic [AW-1:0] m_awaddr;  logic [7:0] m_awlen;
    logic [2:0]    m_awsize;  logic [1:0]    m_awburst; logic       m_awlock;
    logic [3:0]    m_awcache; logic [2:0]    m_awprot;  logic [3:0] m_awqos;
    logic [3:0]    m_awregion;logic          m_awuser;  logic       m_awvalid, m_awready;
    logic [DW-1:0] m_wdata;   logic [SW-1:0] m_wstrb;   logic       m_wlast, m_wuser;
    logic          m_wvalid,  m_wready;
    logic [IW-1:0] m_bid;     logic [1:0]    m_bresp;   logic       m_buser, m_bvalid, m_bready;
    logic [IW-1:0] m_arid;    logic [AW-1:0] m_araddr;  logic [7:0] m_arlen;
    logic [2:0]    m_arsize;  logic [1:0]    m_arburst; logic       m_arlock;
    logic [3:0]    m_arcache; logic [2:0]    m_arprot;  logic [3:0] m_arqos;
    logic [3:0]    m_arregion;logic          m_aruser;  logic       m_arvalid, m_arready;
    logic [IW-1:0] m_rid;     logic [DW-1:0] m_rdata;   logic [1:0] m_rresp;
    logic          m_rlast,   m_ruser,  m_rvalid, m_rready;

    mc_axi4_narrow_pack #(
        .AXI_ID_WIDTH(IW), .AXI_ADDR_WIDTH(AW), .AXI_DATA_WIDTH(DW),
        .AXI_USER_WIDTH(1), .REC_DEPTH(REC_DEPTH)
    ) u_pack (
        .aclk(aclk), .aresetn(aresetn),
        .fub_awid(s_axi_awid), .fub_awaddr(s_axi_awaddr), .fub_awlen(s_axi_awlen),
        .fub_awsize(s_axi_awsize), .fub_awburst(s_axi_awburst), .fub_awlock(s_axi_awlock),
        .fub_awcache(s_axi_awcache), .fub_awprot(s_axi_awprot), .fub_awqos(s_axi_awqos),
        .fub_awregion(s_axi_awregion), .fub_awuser(s_axi_awuser),
        .fub_awvalid(s_axi_awvalid), .fub_awready(s_axi_awready),
        .fub_wdata(s_axi_wdata), .fub_wstrb(s_axi_wstrb), .fub_wlast(s_axi_wlast),
        .fub_wuser(s_axi_wuser), .fub_wvalid(s_axi_wvalid), .fub_wready(s_axi_wready),
        .fub_bid(s_axi_bid), .fub_bresp(s_axi_bresp), .fub_buser(s_axi_buser),
        .fub_bvalid(s_axi_bvalid), .fub_bready(s_axi_bready),
        .fub_arid(s_axi_arid), .fub_araddr(s_axi_araddr), .fub_arlen(s_axi_arlen),
        .fub_arsize(s_axi_arsize), .fub_arburst(s_axi_arburst), .fub_arlock(s_axi_arlock),
        .fub_arcache(s_axi_arcache), .fub_arprot(s_axi_arprot), .fub_arqos(s_axi_arqos),
        .fub_arregion(s_axi_arregion), .fub_aruser(s_axi_aruser),
        .fub_arvalid(s_axi_arvalid), .fub_arready(s_axi_arready),
        .fub_rid(s_axi_rid), .fub_rdata(s_axi_rdata), .fub_rresp(s_axi_rresp),
        .fub_rlast(s_axi_rlast), .fub_ruser(s_axi_ruser),
        .fub_rvalid(s_axi_rvalid), .fub_rready(s_axi_rready),
        .m_awid(m_awid), .m_awaddr(m_awaddr), .m_awlen(m_awlen), .m_awsize(m_awsize),
        .m_awburst(m_awburst), .m_awlock(m_awlock), .m_awcache(m_awcache),
        .m_awprot(m_awprot), .m_awqos(m_awqos), .m_awregion(m_awregion),
        .m_awuser(m_awuser), .m_awvalid(m_awvalid), .m_awready(m_awready),
        .m_wdata(m_wdata), .m_wstrb(m_wstrb), .m_wlast(m_wlast), .m_wuser(m_wuser),
        .m_wvalid(m_wvalid), .m_wready(m_wready),
        .m_bid(m_bid), .m_bresp(m_bresp), .m_buser(m_buser), .m_bvalid(m_bvalid),
        .m_bready(m_bready),
        .m_arid(m_arid), .m_araddr(m_araddr), .m_arlen(m_arlen), .m_arsize(m_arsize),
        .m_arburst(m_arburst), .m_arlock(m_arlock), .m_arcache(m_arcache),
        .m_arprot(m_arprot), .m_arqos(m_arqos), .m_arregion(m_arregion),
        .m_aruser(m_aruser), .m_arvalid(m_arvalid), .m_arready(m_arready),
        .m_rid(m_rid), .m_rdata(m_rdata), .m_rresp(m_rresp), .m_rlast(m_rlast),
        .m_ruser(m_ruser), .m_rvalid(m_rvalid), .m_rready(m_rready)
    );

    // ---- the record structs, unpacked onto the GAXI-facing ports ----
    // The struct fields are padded (mc_rec_pkg); the low bits are the record,
    // and the padding must be zero.
    mc_rec_pkg::mc_rec_rd_t w_rrec;
    mc_rec_pkg::mc_rec_wr_t w_wrec;
    assign rrec_bank  = w_rrec.bank[BKW-1:0];
    assign rrec_row   = w_rrec.row[ROW_WIDTH-1:0];
    assign rrec_col   = w_rrec.col[COL_WIDTH-1:0];
    assign rrec_left  = w_rrec.left[LW-1:0];
    assign rrec_skip  = w_rrec.skip[ABW-1:0];
    assign rrec_keep  = w_rrec.keep[ABW-1:0];
    assign rrec_last  = w_rrec.rlast;
    assign rrec_id    = w_rrec.id[IW-1:0];
    assign rrec_qos   = w_rrec.qos;
    assign wrec_bank  = w_wrec.bank[BKW-1:0];
    assign wrec_row   = w_wrec.row[ROW_WIDTH-1:0];
    assign wrec_col   = w_wrec.col[COL_WIDTH-1:0];
    assign wrec_left  = w_wrec.left[LW-1:0];
    assign wrec_skip  = w_wrec.skip[ABW-1:0];
    assign wrec_keep  = w_wrec.keep[ABW-1:0];
    assign wrec_first = w_wrec.first;
    assign wrec_last  = w_wrec.last;
    assign wrec_id    = w_wrec.id[IW-1:0];
    assign wrec_qos   = w_wrec.qos;
    // the padding above the used bits must be zero
    assign rec_pad_nz =
        (|(w_rrec.bank >> BKW)) || (|(w_rrec.row >> ROW_WIDTH)) || (|(w_rrec.col >> COL_WIDTH)) ||
        (|(w_rrec.left >> LW))  || (|(w_rrec.skip >> ABW))      || (|(w_rrec.keep >> ABW))      ||
        (|(w_rrec.id >> IW))    ||
        (|(w_wrec.bank >> BKW)) || (|(w_wrec.row >> ROW_WIDTH)) || (|(w_wrec.col >> COL_WIDTH)) ||
        (|(w_wrec.left >> LW))  || (|(w_wrec.skip >> ABW))      || (|(w_wrec.keep >> ABW))      ||
        (|(w_wrec.id >> IW));

    mc_rec_rd_intake #(
        .AXI_ID_WIDTH(IW), .AXI_ADDR_WIDTH(AW), .AXI_DATA_WIDTH(DW), .AXI_USER_WIDTH(1),
        .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH), .COL_WIDTH(COL_WIDTH),
        .BYTE_OFFSET_WIDTH(BYTE_OFFSET_WIDTH), .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST)
    ) u_rd (
        .aclk(aclk), .aresetn(aresetn),
        .bank_lsb_i(bank_lsb), .hash_en_i(hash_en), .hash_seed_i(hash_seed),
        .s_axi_arid(m_arid), .s_axi_araddr(m_araddr), .s_axi_arlen(m_arlen),
        .s_axi_arsize(m_arsize), .s_axi_arburst(m_arburst), .s_axi_arlock(m_arlock),
        .s_axi_arcache(m_arcache), .s_axi_arprot(m_arprot), .s_axi_arqos(m_arqos),
        .s_axi_arregion(m_arregion), .s_axi_aruser(m_aruser),
        .s_axi_arvalid(m_arvalid), .s_axi_arready(m_arready),
        .s_axi_rid(m_rid), .s_axi_rdata(m_rdata), .s_axi_rresp(m_rresp),
        .s_axi_rlast(m_rlast), .s_axi_ruser(m_ruser), .s_axi_rvalid(m_rvalid),
        .s_axi_rready(m_rready),
        .rec_valid_o(rrec_valid), .rec_ready_i(rrec_ready),
        .rec_o(w_rrec), .rec_rank_o(), .rec_first_o(rrec_first), .rec_mlast_o(),
        .ret_valid_i(ret_valid), .ret_ready_o(ret_ready), .ret_data_i(ret_data),
        .ret_resp_i(ret_resp), .ret_id_i(ret_id), .ret_lo_i(ret_lo), .ret_hi_i(ret_hi),
        .ret_rlast_i(ret_rlast),
        .dbg_ar_slverr_o(ar_slverr), .busy_o(rd_busy),
        .map_req_o(), .map_addr_o(), .map_grant_i(1'b0), .map_rank_i('0),
        .map_bank_i('0), .map_row_i('0), .map_col_i('0)
    );

    mc_rec_wr_intake #(
        .AXI_ID_WIDTH(IW), .AXI_ADDR_WIDTH(AW), .AXI_DATA_WIDTH(DW), .AXI_USER_WIDTH(1),
        .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH), .COL_WIDTH(COL_WIDTH),
        .BYTE_OFFSET_WIDTH(BYTE_OFFSET_WIDTH), .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
        .WINFO_DEPTH(4)
    ) u_wr (
        .aclk(aclk), .aresetn(aresetn),
        .bank_lsb_i(bank_lsb), .hash_en_i(hash_en), .hash_seed_i(hash_seed),
        .s_axi_awid(m_awid), .s_axi_awaddr(m_awaddr), .s_axi_awlen(m_awlen),
        .s_axi_awsize(m_awsize), .s_axi_awburst(m_awburst), .s_axi_awlock(m_awlock),
        .s_axi_awcache(m_awcache), .s_axi_awprot(m_awprot), .s_axi_awqos(m_awqos),
        .s_axi_awregion(m_awregion), .s_axi_awuser(m_awuser),
        .s_axi_awvalid(m_awvalid), .s_axi_awready(m_awready),
        .s_axi_wdata(m_wdata), .s_axi_wstrb(m_wstrb), .s_axi_wlast(m_wlast),
        .s_axi_wuser(m_wuser), .s_axi_wvalid(m_wvalid), .s_axi_wready(m_wready),
        .s_axi_bid(m_bid), .s_axi_bresp(m_bresp), .s_axi_buser(m_buser),
        .s_axi_bvalid(m_bvalid), .s_axi_bready(m_bready),
        .rec_valid_o(wrec_valid), .rec_ready_i(wrec_ready),
        .rec_o(w_wrec), .rec_rank_o(),
        .wd_valid_o(wd_valid), .wd_ready_i(wd_ready), .wd_data_o(wd_data),
        .wd_strb_o(wd_strb),
        .done_valid_i(bd_valid), .done_ready_o(bd_ready), .done_id_i(bd_id),
        .done_resp_i(bd_resp),
        .dbg_aw_slverr_o(aw_slverr), .busy_o(wr_busy),
        .map_req_o(), .map_addr_o(), .map_grant_i(1'b0), .map_rank_i('0),
        .map_bank_i('0), .map_row_i('0), .map_col_i('0)
    );

endmodule : mc_rec_intake_tb_top

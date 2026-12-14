// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: mc_agg_tb_top
// Purpose: Bench top for the aggregation CAM fub test (memory-controllers
//          MC-044, common-ip/dv/tests/fub/test_mc_agg.py). Host AXI4 (s_axi_*)
//          -> mc_agg_wr / mc_agg_rd -> memory AXI4 (m_axi_*, the slave BFMs).
//
//          The read side's member boundaries (m_ar_mlast) are the record
//          store's job downstream: mc_rec_rd_return puts RLAST on every marked
//          beat. This top models exactly that contract between the memory
//          slave's R and the host: a FIFO of {mask, first beat} per downstream
//          AR (the slave BFM answers in AR order), and RLAST on each marked
//          beat. The model is bench code, not the controller's.
//
//          backlog_i is driven by the test (the plane derives it from the
//          store's occupancy).
`timescale 1ns / 1ps

module mc_agg_tb_top #(
    parameter int NUM_ENTRIES         = 4,
    parameter int AXI_ID_WIDTH        = 4,
    parameter int AXI_ADDR_WIDTH      = 32,
    parameter int AXI_DATA_WIDTH      = 64,
    parameter int AXI_USER_WIDTH      = 1,
    parameter int AXI_BEATS_PER_BURST = 2,
    parameter int BQ_DEPTH            = 64,

    parameter int IW    = AXI_ID_WIDTH,
    parameter int AW    = AXI_ADDR_WIDTH,
    parameter int DW    = AXI_DATA_WIDTH,
    parameter int SW    = AXI_DATA_WIDTH / 8,
    parameter int UW    = AXI_USER_WIDTH,
    parameter int BEATS = AXI_BEATS_PER_BURST
) (
    input  logic            aclk,
    input  logic            aresetn,
    input  logic            cfg_enable,
    input  logic [5:0]      cfg_age,
    input  logic [3:0]      cfg_idle,
    input  logic            wr_backlog,
    input  logic            rd_backlog,

    input  logic [IW-1:0]   s_axi_awid,     input  logic [AW-1:0] s_axi_awaddr,
    input  logic [7:0]      s_axi_awlen,    input  logic [2:0]    s_axi_awsize,
    input  logic [1:0]      s_axi_awburst,  input  logic          s_axi_awlock,
    input  logic [3:0]      s_axi_awcache,  input  logic [2:0]    s_axi_awprot,
    input  logic [3:0]      s_axi_awqos,    input  logic [3:0]    s_axi_awregion,
    input  logic [UW-1:0]   s_axi_awuser,   input  logic          s_axi_awvalid,
    output logic            s_axi_awready,
    input  logic [DW-1:0]   s_axi_wdata,    input  logic [SW-1:0] s_axi_wstrb,
    input  logic            s_axi_wlast,    input  logic [UW-1:0] s_axi_wuser,
    input  logic            s_axi_wvalid,   output logic          s_axi_wready,
    output logic [IW-1:0]   s_axi_bid,      output logic [1:0]    s_axi_bresp,
    output logic [UW-1:0]   s_axi_buser,    output logic          s_axi_bvalid,
    input  logic            s_axi_bready,
    input  logic [IW-1:0]   s_axi_arid,     input  logic [AW-1:0] s_axi_araddr,
    input  logic [7:0]      s_axi_arlen,    input  logic [2:0]    s_axi_arsize,
    input  logic [1:0]      s_axi_arburst,  input  logic          s_axi_arlock,
    input  logic [3:0]      s_axi_arcache,  input  logic [2:0]    s_axi_arprot,
    input  logic [3:0]      s_axi_arqos,    input  logic [3:0]    s_axi_arregion,
    input  logic [UW-1:0]   s_axi_aruser,   input  logic          s_axi_arvalid,
    output logic            s_axi_arready,
    output logic [IW-1:0]   s_axi_rid,      output logic [DW-1:0] s_axi_rdata,
    output logic [1:0]      s_axi_rresp,    output logic          s_axi_rlast,
    output logic [UW-1:0]   s_axi_ruser,    output logic          s_axi_rvalid,
    input  logic            s_axi_rready,

    output logic [IW-1:0]   m_axi_awid,     output logic [AW-1:0] m_axi_awaddr,
    output logic [7:0]      m_axi_awlen,    output logic [2:0]    m_axi_awsize,
    output logic [1:0]      m_axi_awburst,  output logic          m_axi_awlock,
    output logic [3:0]      m_axi_awcache,  output logic [2:0]    m_axi_awprot,
    output logic [3:0]      m_axi_awqos,    output logic [3:0]    m_axi_awregion,
    output logic [UW-1:0]   m_axi_awuser,   output logic          m_axi_awvalid,
    input  logic            m_axi_awready,
    output logic [DW-1:0]   m_axi_wdata,    output logic [SW-1:0] m_axi_wstrb,
    output logic            m_axi_wlast,    output logic [UW-1:0] m_axi_wuser,
    output logic            m_axi_wvalid,   input  logic          m_axi_wready,
    input  logic [IW-1:0]   m_axi_bid,      input  logic [1:0]    m_axi_bresp,
    input  logic [UW-1:0]   m_axi_buser,    input  logic          m_axi_bvalid,
    output logic            m_axi_bready,
    output logic [IW-1:0]   m_axi_arid,     output logic [AW-1:0] m_axi_araddr,
    output logic [7:0]      m_axi_arlen,    output logic [2:0]    m_axi_arsize,
    output logic [1:0]      m_axi_arburst,  output logic          m_axi_arlock,
    output logic [3:0]      m_axi_arcache,  output logic [2:0]    m_axi_arprot,
    output logic [3:0]      m_axi_arqos,    output logic [3:0]    m_axi_arregion,
    output logic [UW-1:0]   m_axi_aruser,   output logic          m_axi_arvalid,
    input  logic            m_axi_arready,
    input  logic [IW-1:0]   m_axi_rid,      input  logic [DW-1:0] m_axi_rdata,
    input  logic [1:0]      m_axi_rresp,    input  logic          m_axi_rlast,
    input  logic [UW-1:0]   m_axi_ruser,    input  logic          m_axi_rvalid,
    output logic            m_axi_rready,

    output logic            dbg_wr_merge,
    output logic            dbg_rd_merge,
    output logic [BEATS-1:0] dbg_ar_mlast
);

    mc_agg_wr #(
        .NUM_ENTRIES(NUM_ENTRIES), .AXI_ID_WIDTH(IW), .AXI_ADDR_WIDTH(AW),
        .AXI_DATA_WIDTH(DW), .AXI_USER_WIDTH(UW), .AXI_BEATS_PER_BURST(BEATS),
        .BQ_DEPTH(BQ_DEPTH)
    ) u_wr (
        .aclk(aclk), .aresetn(aresetn),
        .cfg_enable_i(cfg_enable), .cfg_age_i(cfg_age), .backlog_i(wr_backlog), .cfg_idle_i(cfg_idle),
        .s_axi_awid, .s_axi_awaddr, .s_axi_awlen, .s_axi_awsize, .s_axi_awburst,
        .s_axi_awlock, .s_axi_awcache, .s_axi_awprot, .s_axi_awqos, .s_axi_awregion,
        .s_axi_awuser, .s_axi_awvalid, .s_axi_awready,
        .s_axi_wdata, .s_axi_wstrb, .s_axi_wlast, .s_axi_wuser, .s_axi_wvalid, .s_axi_wready,
        .s_axi_bid, .s_axi_bresp, .s_axi_buser, .s_axi_bvalid, .s_axi_bready,
        .m_axi_awid, .m_axi_awaddr, .m_axi_awlen, .m_axi_awsize, .m_axi_awburst,
        .m_axi_awlock, .m_axi_awcache, .m_axi_awprot, .m_axi_awqos, .m_axi_awregion,
        .m_axi_awuser, .m_axi_awvalid, .m_axi_awready,
        .m_axi_wdata, .m_axi_wstrb, .m_axi_wlast, .m_axi_wuser, .m_axi_wvalid, .m_axi_wready,
        .m_axi_bid, .m_axi_bresp, .m_axi_buser, .m_axi_bvalid, .m_axi_bready,
        .dbg_merge_o(dbg_wr_merge), .busy_o()
    );

    logic [BEATS-1:0] w_mlast;
    mc_agg_rd #(
        .NUM_ENTRIES(NUM_ENTRIES), .AXI_ID_WIDTH(IW), .AXI_ADDR_WIDTH(AW),
        .AXI_DATA_WIDTH(DW), .AXI_USER_WIDTH(UW), .AXI_BEATS_PER_BURST(BEATS)
    ) u_rd (
        .aclk(aclk), .aresetn(aresetn),
        .cfg_enable_i(cfg_enable), .cfg_age_i(cfg_age), .backlog_i(rd_backlog), .cfg_idle_i(cfg_idle),
        .s_axi_arid, .s_axi_araddr, .s_axi_arlen, .s_axi_arsize, .s_axi_arburst,
        .s_axi_arlock, .s_axi_arcache, .s_axi_arprot, .s_axi_arqos, .s_axi_arregion,
        .s_axi_aruser, .s_axi_arvalid, .s_axi_arready,
        .m_axi_arid, .m_axi_araddr, .m_axi_arlen, .m_axi_arsize, .m_axi_arburst,
        .m_axi_arlock, .m_axi_arcache, .m_axi_arprot, .m_axi_arqos, .m_axi_arregion,
        .m_axi_aruser, .m_axi_arvalid, .m_axi_arready,
        .m_ar_mlast_o(w_mlast),
        .dbg_merge_o(dbg_rd_merge), .busy_o()
    );
    assign dbg_ar_mlast = w_mlast;

    // ---- the record store's RLAST-per-member contract (bench model) ----------
    localparam int BEAT_BO = $clog2(DW / 8);
    localparam int BW      = (BEATS > 1) ? $clog2(BEATS) : 1;
    logic [BEATS-1:0] q_mask [$];
    logic [BW-1:0]    q_sb   [$];
    logic [BW-1:0]    r_i;            // beat within the current downstream R burst
    logic [BW-1:0]    w_sb_in;
    generate if (BEATS > 1) begin : g_sb
        assign w_sb_in = m_axi_araddr[BEAT_BO +: BW];
    end else begin : g_sb1
        assign w_sb_in = '0;
    end endgenerate

    logic             w_mark;
    always_comb begin
        w_mark = 1'b0;
        if (q_mask.size() != 0 && q_mask[0] != '0)
            w_mark = q_mask[0][BW'(q_sb[0] + r_i)];
    end
    assign s_axi_rid    = m_axi_rid;
    assign s_axi_rdata  = m_axi_rdata;
    assign s_axi_rresp  = m_axi_rresp;
    assign s_axi_ruser  = m_axi_ruser;
    assign s_axi_rvalid = m_axi_rvalid;
    assign s_axi_rlast  = m_axi_rlast || w_mark;
    assign m_axi_rready = s_axi_rready;

    always_ff @(posedge aclk) begin
        if (!aresetn) begin
            q_mask.delete();
            q_sb.delete();
            r_i <= '0;
        end else begin
            if (m_axi_rvalid && m_axi_rready) begin
                r_i <= m_axi_rlast ? '0 : r_i + 1'b1;
                if (m_axi_rlast) begin
                    void'(q_mask.pop_front());
                    void'(q_sb.pop_front());
                end
            end
            if (m_axi_arvalid && m_axi_arready) begin
                q_mask.push_back(w_mlast);
                q_sb.push_back(w_sb_in);
            end
        end
    end

endmodule : mc_agg_tb_top

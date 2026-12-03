// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: granite_ext_client
// Purpose: basalt TASK-001 rig (b). basalt between granite's characterization
//          engines and its controller on the Nexys A7 (DDR2, 75 MHz), with a
//          bypass, so one bitstream measures the engines on granite with and
//          without the L2. granite_char_top builds this module when
//          GRANITE_EXT_CLIENT is defined, at the harness's EXT_AXI insertion
//          point, with granite's spare obs_apb window for its registers.
//
// Documentation: projects/fpga-systems/NexysA7/cache-ip/basalt/README.md
// Subsystem: fpga-systems / cache-ip
//
// Created: 2026-12-03
//
// Parameters:
//   - AXI_DATA_WIDTH / AXI_ID_WIDTH / AXI_USER_WIDTH: granite's host AXI port
//     (64 / 8 / 8 on the 75 MHz build); basalt is built at the same widths.
//   - basalt's geometry is basalt_top's own defaults (the PRD default, 128 KiB
//     / 8 ways / MSHR 8 / victim 2, as rig (a) builds it); nothing here restates
//     it. USE_MONITOR is 0: the exact counters are kept, the MonBus observer is
//     not built (Ocelus only if needed, in its own build).
//
// Registers (APB, PADDR[11:0]; reads of an unlisted offset return 0):
//   0x00 ID       RO  0x4241_5331 ("BAS1")
//   0x04 CTRL     RW  [0] l2_en: the REQUEST: 1 = the engines go through
//                     basalt, 0 = bypass (reset; granite's bring-up and
//                     leveling use it). The selection changes only when both
//                     sides are quiet (STATUS below), so a write-back basalt
//                     still has in flight after the engines finish -- a
//                     flush's victim drains outlive its reads -- is never cut
//                     off mid-transaction.
//                     [4] cache_ovr_en (reset 1), [11:8] cache_ovr (reset
//                     4'b1111): the AxCACHE basalt sees in place of the
//                     engines' own. 1111 (write-back, allocate) makes whole-line
//                     accesses allocate; 0000 (Device) makes every access evict
//                     the line basalt holds, a dirty one drained, which is how
//                     the host flushes basalt.
//                     Request a change with the engines idle and basalt
//                     flushed; STATUS shows when it took effect.
//   0x08 CNT_SEL  RW  [3:0] which basalt counter CNT reads (MAS 4.2 order:
//                     rd_hit, rd_miss, wr_alloc, wr_hit, wr_merge, pass_rd,
//                     pass_wr, evict_dev, mem_rd, mem_wr, mshr_full,
//                     vict_full, repl_fallback, vict_err, mshr_occ_sum,
//                     mshr_occ_max)
//   0x0C CNT      RO  that counter
//   0x10 MEM_RD   RO  AR handshakes at the controller port (either path)
//   0x14 MEM_WR   RO  AW handshakes at the controller port (either path)
//   0x18 CNT_CLEAR WO [0] write 1: clears basalt's counters and MEM_RD /
//                     MEM_WR (a one-cycle pulse; reads 0)
//   0x1C STATUS   RO  [0] l2_active: the selection in effect; [15:8] the
//                     engine port's transactions in flight (AW .. B, AR ..
//                     RLAST, saturating), [23:16] the controller port's
//                     (basalt's own victim drains included)
// The host's regmap: host/basalt_client_regmap.py (by name; keep it in step).

`timescale 1ns / 1ps

`include "reset_defs.svh"

module granite_ext_client #(
    parameter int AXI_DATA_WIDTH = 64,
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_USER_WIDTH = 8,
    parameter int IW             = AXI_ID_WIDTH,
    parameter int UW             = AXI_USER_WIDTH,
    parameter int DW             = AXI_DATA_WIDTH
) (
    input  logic           aclk,
    input  logic           aresetn,
    // the engines (granite_char_macro m_eng_axi_*)
    input  logic [IW-1:0]  s_eng_axi_awid,
    input  logic [32-1:0]  s_eng_axi_awaddr,
    input  logic [8-1:0]   s_eng_axi_awlen,
    input  logic [3-1:0]   s_eng_axi_awsize,
    input  logic [2-1:0]   s_eng_axi_awburst,
    input  logic           s_eng_axi_awlock,
    input  logic [4-1:0]   s_eng_axi_awcache,
    input  logic [3-1:0]   s_eng_axi_awprot,
    input  logic [4-1:0]   s_eng_axi_awqos,
    input  logic [4-1:0]   s_eng_axi_awregion,
    input  logic [UW-1:0]  s_eng_axi_awuser,
    input  logic           s_eng_axi_awvalid,
    output logic           s_eng_axi_awready,
    input  logic [DW-1:0]  s_eng_axi_wdata,
    input  logic [DW/8-1:0] s_eng_axi_wstrb,
    input  logic           s_eng_axi_wlast,
    input  logic [UW-1:0]  s_eng_axi_wuser,
    input  logic           s_eng_axi_wvalid,
    output logic           s_eng_axi_wready,
    output logic [IW-1:0]  s_eng_axi_bid,
    output logic [2-1:0]   s_eng_axi_bresp,
    output logic [UW-1:0]  s_eng_axi_buser,
    output logic           s_eng_axi_bvalid,
    input  logic           s_eng_axi_bready,
    input  logic [IW-1:0]  s_eng_axi_arid,
    input  logic [32-1:0]  s_eng_axi_araddr,
    input  logic [8-1:0]   s_eng_axi_arlen,
    input  logic [3-1:0]   s_eng_axi_arsize,
    input  logic [2-1:0]   s_eng_axi_arburst,
    input  logic           s_eng_axi_arlock,
    input  logic [4-1:0]   s_eng_axi_arcache,
    input  logic [3-1:0]   s_eng_axi_arprot,
    input  logic [4-1:0]   s_eng_axi_arqos,
    input  logic [4-1:0]   s_eng_axi_arregion,
    input  logic [UW-1:0]  s_eng_axi_aruser,
    input  logic           s_eng_axi_arvalid,
    output logic           s_eng_axi_arready,
    output logic [IW-1:0]  s_eng_axi_rid,
    output logic [DW-1:0]  s_eng_axi_rdata,
    output logic [2-1:0]   s_eng_axi_rresp,
    output logic           s_eng_axi_rlast,
    output logic [UW-1:0]  s_eng_axi_ruser,
    output logic           s_eng_axi_rvalid,
    input  logic           s_eng_axi_rready,
    // the controller (granite_char_macro s_ext_axi_*)
    output logic [IW-1:0]  m_ctl_axi_awid,
    output logic [32-1:0]  m_ctl_axi_awaddr,
    output logic [8-1:0]   m_ctl_axi_awlen,
    output logic [3-1:0]   m_ctl_axi_awsize,
    output logic [2-1:0]   m_ctl_axi_awburst,
    output logic           m_ctl_axi_awlock,
    output logic [4-1:0]   m_ctl_axi_awcache,
    output logic [3-1:0]   m_ctl_axi_awprot,
    output logic [4-1:0]   m_ctl_axi_awqos,
    output logic [4-1:0]   m_ctl_axi_awregion,
    output logic [UW-1:0]  m_ctl_axi_awuser,
    output logic           m_ctl_axi_awvalid,
    input  logic           m_ctl_axi_awready,
    output logic [DW-1:0]  m_ctl_axi_wdata,
    output logic [DW/8-1:0] m_ctl_axi_wstrb,
    output logic           m_ctl_axi_wlast,
    output logic [UW-1:0]  m_ctl_axi_wuser,
    output logic           m_ctl_axi_wvalid,
    input  logic           m_ctl_axi_wready,
    input  logic [IW-1:0]  m_ctl_axi_bid,
    input  logic [2-1:0]   m_ctl_axi_bresp,
    input  logic [UW-1:0]  m_ctl_axi_buser,
    input  logic           m_ctl_axi_bvalid,
    output logic           m_ctl_axi_bready,
    output logic [IW-1:0]  m_ctl_axi_arid,
    output logic [32-1:0]  m_ctl_axi_araddr,
    output logic [8-1:0]   m_ctl_axi_arlen,
    output logic [3-1:0]   m_ctl_axi_arsize,
    output logic [2-1:0]   m_ctl_axi_arburst,
    output logic           m_ctl_axi_arlock,
    output logic [4-1:0]   m_ctl_axi_arcache,
    output logic [3-1:0]   m_ctl_axi_arprot,
    output logic [4-1:0]   m_ctl_axi_arqos,
    output logic [4-1:0]   m_ctl_axi_arregion,
    output logic [UW-1:0]  m_ctl_axi_aruser,
    output logic           m_ctl_axi_arvalid,
    input  logic           m_ctl_axi_arready,
    input  logic [IW-1:0]  m_ctl_axi_rid,
    input  logic [DW-1:0]  m_ctl_axi_rdata,
    input  logic [2-1:0]   m_ctl_axi_rresp,
    input  logic           m_ctl_axi_rlast,
    input  logic [UW-1:0]  m_ctl_axi_ruser,
    input  logic           m_ctl_axi_rvalid,
    output logic           m_ctl_axi_rready,
    // registers: granite's obs_apb window (0x0009_0000, 4 KB)
    input  logic           s_apb_psel,
    input  logic           s_apb_penable,
    input  logic [31:0]    s_apb_paddr,
    input  logic           s_apb_pwrite,
    input  logic [31:0]    s_apb_pwdata,
    input  logic [3:0]     s_apb_pstrb,
    input  logic [2:0]     s_apb_pprot,
    output logic [31:0]    s_apb_prdata,
    output logic           s_apb_pready,
    output logic           s_apb_pslverr
);

    localparam logic [31:0] ID_VALUE = 32'h4241_5331;

    // ---------------------------------------------------------------------
    // Registers
    // ---------------------------------------------------------------------
    logic        r_l2_req, r_l2_en, r_cache_ovr_en, r_cnt_clear;
    logic [7:0]  w_eng_out_q, w_ctl_out_q;     // STATUS: transactions in flight
    logic [3:0]  r_cache_ovr, r_cnt_sel;
    logic [31:0] r_mem_rd, r_mem_wr;
    logic [31:0] w_cnt [16];
    logic        w_wr;
    logic [11:0] w_off;

    assign w_off   = s_apb_paddr[11:0];
    assign w_wr    = s_apb_psel && s_apb_penable && s_apb_pwrite;
    assign s_apb_pready  = 1'b1;
    assign s_apb_pslverr = 1'b0;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_l2_req       <= 1'b0;
            r_cache_ovr_en <= 1'b1;
            r_cache_ovr    <= 4'b1111;
            r_cnt_sel      <= '0;
            r_cnt_clear    <= 1'b0;
        end else begin
            r_cnt_clear <= 1'b0;
            if (w_wr && (w_off == 12'h004)) begin
                if (s_apb_pstrb[0]) begin
                    r_l2_req       <= s_apb_pwdata[0];
                    r_cache_ovr_en <= s_apb_pwdata[4];
                end
                if (s_apb_pstrb[1]) r_cache_ovr <= s_apb_pwdata[11:8];
            end
            if (w_wr && (w_off == 12'h018) && s_apb_pstrb[0])
                r_cnt_clear <= s_apb_pwdata[0];
            if (w_wr && (w_off == 12'h008) && s_apb_pstrb[0])
                r_cnt_sel <= s_apb_pwdata[3:0];
        end
    )

    always_comb begin
        case (w_off)
            12'h000: s_apb_prdata = ID_VALUE;
            12'h004: s_apb_prdata = {20'b0, r_cache_ovr, 3'b0, r_cache_ovr_en, 3'b0, r_l2_req};
            12'h01C: s_apb_prdata = {8'b0, w_ctl_out_q, w_eng_out_q, 7'b0, r_l2_en};
            12'h008: s_apb_prdata = {28'b0, r_cnt_sel};
            12'h00C: s_apb_prdata = w_cnt[r_cnt_sel];
            12'h010: s_apb_prdata = r_mem_rd;
            12'h014: s_apb_prdata = r_mem_wr;
            default: s_apb_prdata = 32'h0;
        endcase
    end

    // ------------------------------------------------------------------
    // The selection takes effect only when both ports are quiet: nothing
    // in flight (AW without its B, AR without its last R) on the engine
    // port or the controller port, and no request waiting there. A flush's
    // Device reads return before the victim drains they started have their
    // BRESP, so the host's switch after the flush would otherwise cut a
    // drain off and hand its response to the engines.
    // ------------------------------------------------------------------
    logic [8:0] r_eng_wr, r_eng_rd, r_ctl_wr, r_ctl_rd;
    wire w_quiet = (r_eng_wr == '0) && (r_eng_rd == '0) && (r_ctl_wr == '0) && (r_ctl_rd == '0)
                && !s_eng_axi_awvalid && !s_eng_axi_wvalid && !s_eng_axi_arvalid
                && !m_ctl_axi_awvalid && !m_ctl_axi_wvalid && !m_ctl_axi_arvalid;
    wire [9:0] w_eng_out = 10'(r_eng_wr) + 10'(r_eng_rd);
    wire [9:0] w_ctl_out = 10'(r_ctl_wr) + 10'(r_ctl_rd);
    assign w_eng_out_q = (w_eng_out > 10'd255) ? 8'd255 : w_eng_out[7:0];
    assign w_ctl_out_q = (w_ctl_out > 10'd255) ? 8'd255 : w_ctl_out[7:0];
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_l2_en  <= 1'b0;
            r_eng_wr <= '0;
            r_eng_rd <= '0;
            r_ctl_wr <= '0;
            r_ctl_rd <= '0;
        end else begin
            if (w_quiet) r_l2_en <= r_l2_req;
            r_eng_wr <= r_eng_wr + 9'(s_eng_axi_awvalid && s_eng_axi_awready)
                                 - 9'(s_eng_axi_bvalid && s_eng_axi_bready);
            r_eng_rd <= r_eng_rd + 9'(s_eng_axi_arvalid && s_eng_axi_arready)
                                 - 9'(s_eng_axi_rvalid && s_eng_axi_rready && s_eng_axi_rlast);
            r_ctl_wr <= r_ctl_wr + 9'(m_ctl_axi_awvalid && m_ctl_axi_awready)
                                 - 9'(m_ctl_axi_bvalid && m_ctl_axi_bready);
            r_ctl_rd <= r_ctl_rd + 9'(m_ctl_axi_arvalid && m_ctl_axi_arready)
                                 - 9'(m_ctl_axi_rvalid && m_ctl_axi_rready && m_ctl_axi_rlast);
        end
    )

    // controller-port traffic, either path
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_mem_rd <= '0;
            r_mem_wr <= '0;
        end else if (r_cnt_clear) begin
            r_mem_rd <= '0;
            r_mem_wr <= '0;
        end else begin
            r_mem_rd <= r_mem_rd + 32'(m_ctl_axi_arvalid && m_ctl_axi_arready);
            r_mem_wr <= r_mem_wr + 32'(m_ctl_axi_awvalid && m_ctl_axi_awready);
        end
    )

    // ---------------------------------------------------------------------
    // Steering: a static select. l2_en = 1 puts basalt between the engines
    // (bs_*) and the controller (bm_*); 0 connects them directly and holds
    // basalt's valids and readies low.
    // ---------------------------------------------------------------------
    logic [IW-1:0] bs_awid, bm_awid;
    logic [32-1:0] bs_awaddr, bm_awaddr;
    logic [8-1:0] bs_awlen, bm_awlen;
    logic [3-1:0] bs_awsize, bm_awsize;
    logic [2-1:0] bs_awburst, bm_awburst;
    logic bs_awlock, bm_awlock;
    logic [4-1:0] bs_awcache, bm_awcache;
    logic [3-1:0] bs_awprot, bm_awprot;
    logic [4-1:0] bs_awqos, bm_awqos;
    logic [4-1:0] bs_awregion, bm_awregion;
    logic [UW-1:0] bs_awuser, bm_awuser;
    logic bs_awvalid, bm_awvalid;
    logic bs_awready, bm_awready;
    logic [DW-1:0] bs_wdata, bm_wdata;
    logic [DW/8-1:0] bs_wstrb, bm_wstrb;
    logic bs_wlast, bm_wlast;
    logic [UW-1:0] bs_wuser, bm_wuser;
    logic bs_wvalid, bm_wvalid;
    logic bs_wready, bm_wready;
    logic [IW-1:0] bs_bid, bm_bid;
    logic [2-1:0] bs_bresp, bm_bresp;
    logic [UW-1:0] bs_buser, bm_buser;
    logic bs_bvalid, bm_bvalid;
    logic bs_bready, bm_bready;
    logic [IW-1:0] bs_arid, bm_arid;
    logic [32-1:0] bs_araddr, bm_araddr;
    logic [8-1:0] bs_arlen, bm_arlen;
    logic [3-1:0] bs_arsize, bm_arsize;
    logic [2-1:0] bs_arburst, bm_arburst;
    logic bs_arlock, bm_arlock;
    logic [4-1:0] bs_arcache, bm_arcache;
    logic [3-1:0] bs_arprot, bm_arprot;
    logic [4-1:0] bs_arqos, bm_arqos;
    logic [4-1:0] bs_arregion, bm_arregion;
    logic [UW-1:0] bs_aruser, bm_aruser;
    logic bs_arvalid, bm_arvalid;
    logic bs_arready, bm_arready;
    logic [IW-1:0] bs_rid, bm_rid;
    logic [DW-1:0] bs_rdata, bm_rdata;
    logic [2-1:0] bs_rresp, bm_rresp;
    logic bs_rlast, bm_rlast;
    logic [UW-1:0] bs_ruser, bm_ruser;
    logic bs_rvalid, bm_rvalid;
    logic bs_rready, bm_rready;

    assign bs_awid = s_eng_axi_awid;
    assign m_ctl_axi_awid = r_l2_en ? bm_awid : s_eng_axi_awid;
    assign bs_awaddr = s_eng_axi_awaddr;
    assign m_ctl_axi_awaddr = r_l2_en ? bm_awaddr : s_eng_axi_awaddr;
    assign bs_awlen = s_eng_axi_awlen;
    assign m_ctl_axi_awlen = r_l2_en ? bm_awlen : s_eng_axi_awlen;
    assign bs_awsize = s_eng_axi_awsize;
    assign m_ctl_axi_awsize = r_l2_en ? bm_awsize : s_eng_axi_awsize;
    assign bs_awburst = s_eng_axi_awburst;
    assign m_ctl_axi_awburst = r_l2_en ? bm_awburst : s_eng_axi_awburst;
    assign bs_awlock = s_eng_axi_awlock;
    assign m_ctl_axi_awlock = r_l2_en ? bm_awlock : s_eng_axi_awlock;
    assign bs_awcache = r_cache_ovr_en ? r_cache_ovr : s_eng_axi_awcache;
    assign m_ctl_axi_awcache = r_l2_en ? bm_awcache : s_eng_axi_awcache;
    assign bs_awprot = s_eng_axi_awprot;
    assign m_ctl_axi_awprot = r_l2_en ? bm_awprot : s_eng_axi_awprot;
    assign bs_awqos = s_eng_axi_awqos;
    assign m_ctl_axi_awqos = r_l2_en ? bm_awqos : s_eng_axi_awqos;
    assign bs_awregion = s_eng_axi_awregion;
    assign m_ctl_axi_awregion = r_l2_en ? bm_awregion : s_eng_axi_awregion;
    assign bs_awuser = s_eng_axi_awuser;
    assign m_ctl_axi_awuser = r_l2_en ? bm_awuser : s_eng_axi_awuser;
    assign bs_awvalid = r_l2_en && s_eng_axi_awvalid;
    assign m_ctl_axi_awvalid = r_l2_en ? bm_awvalid : s_eng_axi_awvalid;
    assign s_eng_axi_awready = r_l2_en ? bs_awready : m_ctl_axi_awready;
    assign bm_awready = r_l2_en && m_ctl_axi_awready;
    assign bs_wdata = s_eng_axi_wdata;
    assign m_ctl_axi_wdata = r_l2_en ? bm_wdata : s_eng_axi_wdata;
    assign bs_wstrb = s_eng_axi_wstrb;
    assign m_ctl_axi_wstrb = r_l2_en ? bm_wstrb : s_eng_axi_wstrb;
    assign bs_wlast = s_eng_axi_wlast;
    assign m_ctl_axi_wlast = r_l2_en ? bm_wlast : s_eng_axi_wlast;
    assign bs_wuser = s_eng_axi_wuser;
    assign m_ctl_axi_wuser = r_l2_en ? bm_wuser : s_eng_axi_wuser;
    assign bs_wvalid = r_l2_en && s_eng_axi_wvalid;
    assign m_ctl_axi_wvalid = r_l2_en ? bm_wvalid : s_eng_axi_wvalid;
    assign s_eng_axi_wready = r_l2_en ? bs_wready : m_ctl_axi_wready;
    assign bm_wready = r_l2_en && m_ctl_axi_wready;
    assign s_eng_axi_bid = r_l2_en ? bs_bid : m_ctl_axi_bid;
    assign bm_bid = m_ctl_axi_bid;
    assign s_eng_axi_bresp = r_l2_en ? bs_bresp : m_ctl_axi_bresp;
    assign bm_bresp = m_ctl_axi_bresp;
    assign s_eng_axi_buser = r_l2_en ? bs_buser : m_ctl_axi_buser;
    assign bm_buser = m_ctl_axi_buser;
    assign s_eng_axi_bvalid = r_l2_en ? bs_bvalid : m_ctl_axi_bvalid;
    assign bm_bvalid = r_l2_en && m_ctl_axi_bvalid;
    assign bs_bready = r_l2_en && s_eng_axi_bready;
    assign m_ctl_axi_bready = r_l2_en ? bm_bready : s_eng_axi_bready;
    assign bs_arid = s_eng_axi_arid;
    assign m_ctl_axi_arid = r_l2_en ? bm_arid : s_eng_axi_arid;
    assign bs_araddr = s_eng_axi_araddr;
    assign m_ctl_axi_araddr = r_l2_en ? bm_araddr : s_eng_axi_araddr;
    assign bs_arlen = s_eng_axi_arlen;
    assign m_ctl_axi_arlen = r_l2_en ? bm_arlen : s_eng_axi_arlen;
    assign bs_arsize = s_eng_axi_arsize;
    assign m_ctl_axi_arsize = r_l2_en ? bm_arsize : s_eng_axi_arsize;
    assign bs_arburst = s_eng_axi_arburst;
    assign m_ctl_axi_arburst = r_l2_en ? bm_arburst : s_eng_axi_arburst;
    assign bs_arlock = s_eng_axi_arlock;
    assign m_ctl_axi_arlock = r_l2_en ? bm_arlock : s_eng_axi_arlock;
    assign bs_arcache = r_cache_ovr_en ? r_cache_ovr : s_eng_axi_arcache;
    assign m_ctl_axi_arcache = r_l2_en ? bm_arcache : s_eng_axi_arcache;
    assign bs_arprot = s_eng_axi_arprot;
    assign m_ctl_axi_arprot = r_l2_en ? bm_arprot : s_eng_axi_arprot;
    assign bs_arqos = s_eng_axi_arqos;
    assign m_ctl_axi_arqos = r_l2_en ? bm_arqos : s_eng_axi_arqos;
    assign bs_arregion = s_eng_axi_arregion;
    assign m_ctl_axi_arregion = r_l2_en ? bm_arregion : s_eng_axi_arregion;
    assign bs_aruser = s_eng_axi_aruser;
    assign m_ctl_axi_aruser = r_l2_en ? bm_aruser : s_eng_axi_aruser;
    assign bs_arvalid = r_l2_en && s_eng_axi_arvalid;
    assign m_ctl_axi_arvalid = r_l2_en ? bm_arvalid : s_eng_axi_arvalid;
    assign s_eng_axi_arready = r_l2_en ? bs_arready : m_ctl_axi_arready;
    assign bm_arready = r_l2_en && m_ctl_axi_arready;
    assign s_eng_axi_rid = r_l2_en ? bs_rid : m_ctl_axi_rid;
    assign bm_rid = m_ctl_axi_rid;
    assign s_eng_axi_rdata = r_l2_en ? bs_rdata : m_ctl_axi_rdata;
    assign bm_rdata = m_ctl_axi_rdata;
    assign s_eng_axi_rresp = r_l2_en ? bs_rresp : m_ctl_axi_rresp;
    assign bm_rresp = m_ctl_axi_rresp;
    assign s_eng_axi_rlast = r_l2_en ? bs_rlast : m_ctl_axi_rlast;
    assign bm_rlast = m_ctl_axi_rlast;
    assign s_eng_axi_ruser = r_l2_en ? bs_ruser : m_ctl_axi_ruser;
    assign bm_ruser = m_ctl_axi_ruser;
    assign s_eng_axi_rvalid = r_l2_en ? bs_rvalid : m_ctl_axi_rvalid;
    assign bm_rvalid = r_l2_en && m_ctl_axi_rvalid;
    assign bs_rready = r_l2_en && s_eng_axi_rready;
    assign m_ctl_axi_rready = r_l2_en ? bm_rready : s_eng_axi_rready;

    basalt_top #(
        .ADDR_WIDTH     (32),
        .BUS_WIDTH      (DW),
        .LINE_BYTES     (64),
        .AXI_ID_WIDTH   (IW),
        .AXI_USER_WIDTH (UW),
        .USE_MONITOR    (0)
    ) u_l2 (
        .aclk(aclk), .aresetn(aresetn),
        .s_axi_awid(bs_awid), .s_axi_awaddr(bs_awaddr), .s_axi_awlen(bs_awlen), .s_axi_awsize(bs_awsize),
        .s_axi_awburst(bs_awburst), .s_axi_awlock(bs_awlock), .s_axi_awcache(bs_awcache), .s_axi_awprot(bs_awprot),
        .s_axi_awqos(bs_awqos), .s_axi_awregion(bs_awregion), .s_axi_awuser(bs_awuser), .s_axi_awvalid(bs_awvalid),
        .s_axi_awready(bs_awready), .s_axi_wdata(bs_wdata), .s_axi_wstrb(bs_wstrb), .s_axi_wlast(bs_wlast),
        .s_axi_wuser(bs_wuser), .s_axi_wvalid(bs_wvalid), .s_axi_wready(bs_wready), .s_axi_bid(bs_bid),
        .s_axi_bresp(bs_bresp), .s_axi_buser(bs_buser), .s_axi_bvalid(bs_bvalid), .s_axi_bready(bs_bready),
        .s_axi_arid(bs_arid), .s_axi_araddr(bs_araddr), .s_axi_arlen(bs_arlen), .s_axi_arsize(bs_arsize),
        .s_axi_arburst(bs_arburst), .s_axi_arlock(bs_arlock), .s_axi_arcache(bs_arcache), .s_axi_arprot(bs_arprot),
        .s_axi_arqos(bs_arqos), .s_axi_arregion(bs_arregion), .s_axi_aruser(bs_aruser), .s_axi_arvalid(bs_arvalid),
        .s_axi_arready(bs_arready), .s_axi_rid(bs_rid), .s_axi_rdata(bs_rdata), .s_axi_rresp(bs_rresp),
        .s_axi_rlast(bs_rlast), .s_axi_ruser(bs_ruser), .s_axi_rvalid(bs_rvalid), .s_axi_rready(bs_rready),
        .m_axi_awid(bm_awid), .m_axi_awaddr(bm_awaddr), .m_axi_awlen(bm_awlen), .m_axi_awsize(bm_awsize),
        .m_axi_awburst(bm_awburst), .m_axi_awlock(bm_awlock), .m_axi_awcache(bm_awcache), .m_axi_awprot(bm_awprot),
        .m_axi_awqos(bm_awqos), .m_axi_awregion(bm_awregion), .m_axi_awuser(bm_awuser), .m_axi_awvalid(bm_awvalid),
        .m_axi_awready(bm_awready), .m_axi_wdata(bm_wdata), .m_axi_wstrb(bm_wstrb), .m_axi_wlast(bm_wlast),
        .m_axi_wuser(bm_wuser), .m_axi_wvalid(bm_wvalid), .m_axi_wready(bm_wready), .m_axi_bid(bm_bid),
        .m_axi_bresp(bm_bresp), .m_axi_buser(bm_buser), .m_axi_bvalid(bm_bvalid), .m_axi_bready(bm_bready),
        .m_axi_arid(bm_arid), .m_axi_araddr(bm_araddr), .m_axi_arlen(bm_arlen), .m_axi_arsize(bm_arsize),
        .m_axi_arburst(bm_arburst), .m_axi_arlock(bm_arlock), .m_axi_arcache(bm_arcache), .m_axi_arprot(bm_arprot),
        .m_axi_arqos(bm_arqos), .m_axi_arregion(bm_arregion), .m_axi_aruser(bm_aruser), .m_axi_arvalid(bm_arvalid),
        .m_axi_arready(bm_arready), .m_axi_rid(bm_rid), .m_axi_rdata(bm_rdata), .m_axi_rresp(bm_rresp),
        .m_axi_rlast(bm_rlast), .m_axi_ruser(bm_ruser), .m_axi_rvalid(bm_rvalid), .m_axi_rready(bm_rready),
        .i_mon_time('0), .mon_valid(), .mon_ready(1'b1), .mon_packet(),
        .mon_timestamp(), .mon_dropped(),
        .mon_cfg_enable(1'b0), .mon_cfg_perf_enable(1'b0), .mon_cfg_error_enable(1'b0),
        .mon_cfg_pkt_mask(16'h0), .mon_cfg_perf_mask(16'h0), .mon_cfg_error_mask(16'h0),
        .mon_cfg_addr_win_enable(1'b0), .mon_cfg_addr_win_low('0), .mon_cfg_addr_win_high('0),
        .cnt_clear(r_cnt_clear),
        .cnt_rd_hit(w_cnt[0]), .cnt_rd_miss(w_cnt[1]), .cnt_wr_alloc(w_cnt[2]), .cnt_wr_hit(w_cnt[3]),
        .cnt_wr_merge(w_cnt[4]), .cnt_pass_rd(w_cnt[5]), .cnt_pass_wr(w_cnt[6]), .cnt_evict_dev(w_cnt[7]),
        .cnt_mem_rd(w_cnt[8]), .cnt_mem_wr(w_cnt[9]), .cnt_mshr_full(w_cnt[10]), .cnt_vict_full(w_cnt[11]),
        .cnt_repl_fallback(w_cnt[12]), .cnt_vict_err(w_cnt[13]), .cnt_mshr_occ_sum(w_cnt[14]),
        .cnt_mshr_occ_max(w_cnt[15])
    );

endmodule : granite_ext_client

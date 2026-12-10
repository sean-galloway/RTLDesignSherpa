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
//   - BASALT_CACHE_KB / BASALT_WAYS / BASALT_MSHR_COUNT / BASALT_VICTIM_DEPTH /
//     BASALT_WR_SLOTS: basalt's geometry, passed to basalt_top's CACHE_KB /
//     WAYS / MSHR_COUNT / VICTIM_DEPTH / WR_SLOTS. The defaults are what rig
//     (b) builds (128 KiB / 8 ways / MSHR 8 / victim 2 / 2 write slots); the
//     Genesys2 rig sets them per build (basalt TASK-002, TASK-003). GEOM
//     (0x40) and GEOM2 (0x44) report them. USE_MONITOR is 1: block observers stay on in board builds (only the
//     ocelus AXI bus monitors are left out). basalt's observer is
//     drop-and-count -- it never backpressures basalt -- so it does not change
//     the measured path. Its stream goes monbus_axil4_group_1wr ->
//     monbus_tally_axil (the ref rig's chain, one source so no arbiter), and
//     the host reads the bins through the tally apertures below.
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
//                     [13:12] spec_mode (reset 1): basalt's cfg_spec_mode,
//                     the speculative memory AR at the lookup's pick (basalt
//                     TASK-006): 0 off, 1 predicted (a miss among the last
//                     four read verdicts, none of them a miss whose victim
//                     needed a job), 2 always, 3 predicted on misses
//                     alone. Acts only in a
//                     BASALT_SPEC_EN build (GEOM2.spec_en); change it with
//                     basalt idle.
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
//   0x20 MON_CTRL RW  basalt's observer: [0] enable (reset 1), [1] perf_enable
//                     (1), [2] error_enable (1), [3] addr_win_enable (0)
//   0x24 MON_PERF_MASK RW [15:0] bit set = class (code[3:0]) dropped; reset
//                     0x00FF: the per-transaction classes 0-7 (RD_HIT ..
//                     VICTIM) masked, 8-10 (VICT_ERR, MSHR_FULL, VICT_FULL)
//                     open. The host opens what it wants per run.
//   0x28 MON_PKT_MASK RW  [15:0] by packet type (reset 0)
//   0x2C MON_ERR_MASK RW  [15:0] error codes (reset 0)
//   0x30 MON_WIN_LO RW / 0x34 MON_WIN_HI RW  the inclusive line-base window
//                     (reset 0 / 0; used only with addr_win_enable)
//   0x38 MON_STATUS RO [7:0] the observer's saturating drop count
//   0x3C TALLY_CTRL RW [0] clear: write 1, a one-cycle pulse (reads 0);
//                     [1] freeze, a level (reset 0)
//   0x40 GEOM     RO  basalt's build geometry: [31:20] CACHE_KB, [19:12]
//                     WAYS, [11:6] MSHR_COUNT, [5:0] VICTIM_DEPTH
//   0x44 GEOM2    RO  [3:0] WR_SLOTS, [4] SPEC_EN (the speculative AR is built)
//   0x400-0x7FF TALLY_CNT  RO  monbus_tally_axil count port: bin n at
//                     0x400 + 8n (N_PROFILE 16), UNEXPECTED at 0x480
//   0x800-0xBFF TALLY_CFG  writes -> the tally's cfgw port, reads -> its cfgr
//                     port, at the tally's own offsets (tally_regs_top regmap:
//                     CAM_CLEAR 0x100, CAM_KEY 0x108, CAM_LOAD 0x110, ...)
//   The tally accesses hold PREADY low until the tally's R / B returns.
// The host's regmaps: host/basalt_client_regmap.py (the client),
// host/basalt_tally_cnt_regmap.py (the bins) and the tally's generated
// tally_regs_top_regmap.py (by name; keep them in step).

`timescale 1ns / 1ps

`include "reset_defs.svh"

module granite_ext_client #(
    parameter int AXI_DATA_WIDTH = 64,
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_USER_WIDTH = 8,
    parameter int IW             = AXI_ID_WIDTH,
    parameter int UW             = AXI_USER_WIDTH,
    parameter int DW             = AXI_DATA_WIDTH,
    parameter int BASALT_CACHE_KB     = 128,
    parameter int BASALT_WAYS         = 8,
    parameter int BASALT_MSHR_COUNT   = 8,
    parameter int BASALT_VICTIM_DEPTH = 2,
    parameter int BASALT_WR_SLOTS     = 2,
    parameter int BASALT_SPEC_EN      = 1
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

    // basalt observer config reset values (the host opens what it wants)
    localparam logic [15:0] MON_PERF_MASK_RST = 16'h00FF;  // classes 0-7 masked, 8-10 open
    // the tally: one bin per basalt key (11 perf classes + the drop report),
    // room to spare; UNEXPECTED is bin N_PROFILE
    localparam int MON_N_PROFILE       = 16;
    localparam int MON_TALLY_ADDR_BITS = $clog2(MON_N_PROFILE + 1);

    // ---------------------------------------------------------------------
    // Registers
    // ---------------------------------------------------------------------
    logic        r_l2_req, r_l2_en, r_cache_ovr_en, r_cnt_clear;
    logic [7:0]  w_eng_out_q, w_ctl_out_q;     // STATUS: transactions in flight
    logic [3:0]  r_cache_ovr, r_cnt_sel;
    logic [1:0]  r_spec_mode;
    logic [31:0] r_mem_rd, r_mem_wr;
    logic [31:0] w_cnt [16];
    logic        w_wr;
    logic        w_acc;
    logic [11:0] w_off;
    logic [31:0] w_reg_rdata;
    // basalt observer config and the tally window control
    logic        r_mon_enable, r_mon_perf_enable, r_mon_error_enable, r_mon_win_enable;
    logic [15:0] r_mon_perf_mask, r_mon_pkt_mask, r_mon_error_mask;
    logic [31:0] r_mon_win_lo, r_mon_win_hi;
    logic        r_tally_clear, r_tally_freeze;
    logic [7:0]  w_mon_dropped;
    // the tally apertures (APB access phase -> the tally's AXIL ports)
    logic        w_tal_cnt, w_tal_cfg, w_cnt_rd, w_cfgr_rd, w_cfgw_wr, w_tal_done;
    logic        r_tal_ar_done, r_tal_aw_done, r_tal_w_done;
    logic        w_reg_pready;

    assign w_off   = s_apb_paddr[11:0];
    assign w_acc   = s_apb_psel && s_apb_penable;
    // register writes: the client's own window (0x000-0x3FF) only
    assign w_wr    = w_acc && s_apb_pwrite && (w_off[11:10] == 2'b00);
    assign s_apb_pslverr = 1'b0;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_l2_req       <= 1'b0;
            r_cache_ovr_en <= 1'b1;
            r_cache_ovr    <= 4'b1111;
            r_spec_mode    <= 2'd1;
            r_cnt_sel      <= '0;
            r_cnt_clear    <= 1'b0;
        end else begin
            r_cnt_clear <= 1'b0;
            if (w_wr && (w_off == 12'h004)) begin
                if (s_apb_pstrb[0]) begin
                    r_l2_req       <= s_apb_pwdata[0];
                    r_cache_ovr_en <= s_apb_pwdata[4];
                end
                if (s_apb_pstrb[1]) begin
                    r_cache_ovr <= s_apb_pwdata[11:8];
                    r_spec_mode <= s_apb_pwdata[13:12];
                end
            end
            if (w_wr && (w_off == 12'h018) && s_apb_pstrb[0])
                r_cnt_clear <= s_apb_pwdata[0];
            if (w_wr && (w_off == 12'h008) && s_apb_pstrb[0])
                r_cnt_sel <= s_apb_pwdata[3:0];
        end
    )

    // basalt's observer configuration and the tally's clear / freeze
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_mon_enable       <= 1'b1;
            r_mon_perf_enable  <= 1'b1;
            r_mon_error_enable <= 1'b1;
            r_mon_win_enable   <= 1'b0;
            r_mon_perf_mask    <= MON_PERF_MASK_RST;
            r_mon_pkt_mask     <= '0;
            r_mon_error_mask   <= '0;
            r_mon_win_lo       <= '0;
            r_mon_win_hi       <= '0;
            r_tally_clear      <= 1'b0;
            r_tally_freeze     <= 1'b0;
        end else begin
            r_tally_clear <= 1'b0;
            if (w_wr && (w_off == 12'h020) && s_apb_pstrb[0]) begin
                r_mon_enable       <= s_apb_pwdata[0];
                r_mon_perf_enable  <= s_apb_pwdata[1];
                r_mon_error_enable <= s_apb_pwdata[2];
                r_mon_win_enable   <= s_apb_pwdata[3];
            end
            if (w_wr && (w_off == 12'h024)) r_mon_perf_mask  <= s_apb_pwdata[15:0];
            if (w_wr && (w_off == 12'h028)) r_mon_pkt_mask   <= s_apb_pwdata[15:0];
            if (w_wr && (w_off == 12'h02C)) r_mon_error_mask <= s_apb_pwdata[15:0];
            if (w_wr && (w_off == 12'h030)) r_mon_win_lo     <= s_apb_pwdata;
            if (w_wr && (w_off == 12'h034)) r_mon_win_hi     <= s_apb_pwdata;
            if (w_wr && (w_off == 12'h03C) && s_apb_pstrb[0]) begin
                r_tally_clear  <= s_apb_pwdata[0];
                r_tally_freeze <= s_apb_pwdata[1];
            end
        end
    )

    always_comb begin
        case (w_off)
            12'h000: w_reg_rdata = ID_VALUE;
            12'h004: w_reg_rdata = {18'b0, r_spec_mode, r_cache_ovr, 3'b0, r_cache_ovr_en,
                                    3'b0, r_l2_req};
            12'h01C: w_reg_rdata = {8'b0, w_ctl_out_q, w_eng_out_q, 7'b0, r_l2_en};
            12'h008: w_reg_rdata = {28'b0, r_cnt_sel};
            12'h00C: w_reg_rdata = w_cnt[r_cnt_sel];
            12'h010: w_reg_rdata = r_mem_rd;
            12'h014: w_reg_rdata = r_mem_wr;
            12'h020: w_reg_rdata = {28'b0, r_mon_win_enable, r_mon_error_enable,
                                    r_mon_perf_enable, r_mon_enable};
            12'h024: w_reg_rdata = {16'b0, r_mon_perf_mask};
            12'h028: w_reg_rdata = {16'b0, r_mon_pkt_mask};
            12'h02C: w_reg_rdata = {16'b0, r_mon_error_mask};
            12'h030: w_reg_rdata = r_mon_win_lo;
            12'h034: w_reg_rdata = r_mon_win_hi;
            12'h038: w_reg_rdata = {24'b0, w_mon_dropped};
            12'h03C: w_reg_rdata = {30'b0, r_tally_freeze, 1'b0};
            12'h040: w_reg_rdata = {12'(BASALT_CACHE_KB), 8'(BASALT_WAYS),
                                    6'(BASALT_MSHR_COUNT), 6'(BASALT_VICTIM_DEPTH)};
            12'h044: w_reg_rdata = {27'b0, (BASALT_SPEC_EN != 0), 4'(BASALT_WR_SLOTS)};
            default: w_reg_rdata = 32'h0;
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

    // ---------------------------------------------------------------------
    // basalt's MonBus observer: its stream and a free-running timestamp
    // ---------------------------------------------------------------------
    logic                                 w_mon_valid, w_mon_ready;
    ocelus_common_pkg::monitor_packet_t   w_mon_packet;
    ocelus_common_pkg::monbus_timestamp_t w_mon_timestamp;
    ocelus_common_pkg::monbus_timestamp_t r_mon_time;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_mon_time <= '0;
        else                        r_mon_time <= r_mon_time + 1'b1;
    )

    basalt_top #(
        .ADDR_WIDTH     (32),
        .BUS_WIDTH      (DW),
        .LINE_BYTES     (64),
        .AXI_ID_WIDTH   (IW),
        .AXI_USER_WIDTH (UW),
        .CACHE_KB       (BASALT_CACHE_KB),
        .WAYS           (BASALT_WAYS),
        .MSHR_COUNT     (BASALT_MSHR_COUNT),
        .VICTIM_DEPTH   (BASALT_VICTIM_DEPTH),
        .WR_SLOTS       (BASALT_WR_SLOTS),
        .SPEC_EN        (BASALT_SPEC_EN),
        .USE_MONITOR    (1)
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
        .i_mon_time(r_mon_time), .mon_valid(w_mon_valid), .mon_ready(w_mon_ready),
        .mon_packet(w_mon_packet), .mon_timestamp(w_mon_timestamp), .mon_dropped(w_mon_dropped),
        .mon_cfg_enable(r_mon_enable), .mon_cfg_perf_enable(r_mon_perf_enable),
        .mon_cfg_error_enable(r_mon_error_enable),
        .mon_cfg_pkt_mask(r_mon_pkt_mask), .mon_cfg_perf_mask(r_mon_perf_mask),
        .mon_cfg_error_mask(r_mon_error_mask),
        .mon_cfg_addr_win_enable(r_mon_win_enable), .mon_cfg_addr_win_low(r_mon_win_lo),
        .mon_cfg_addr_win_high(r_mon_win_hi),
        .cfg_spec_mode(r_spec_mode),
        .cnt_clear(r_cnt_clear),
        .cnt_rd_hit(w_cnt[0]), .cnt_rd_miss(w_cnt[1]), .cnt_wr_alloc(w_cnt[2]), .cnt_wr_hit(w_cnt[3]),
        .cnt_wr_merge(w_cnt[4]), .cnt_pass_rd(w_cnt[5]), .cnt_pass_wr(w_cnt[6]), .cnt_evict_dev(w_cnt[7]),
        .cnt_mem_rd(w_cnt[8]), .cnt_mem_wr(w_cnt[9]), .cnt_mshr_full(w_cnt[10]), .cnt_vict_full(w_cnt[11]),
        .cnt_repl_fallback(w_cnt[12]), .cnt_vict_err(w_cnt[13]), .cnt_mshr_occ_sum(w_cnt[14]),
        .cnt_mshr_occ_max(w_cnt[15])
    );

    // ---------------------------------------------------------------------
    // MonBus: basalt -> group -> tally, the ref rig's chain with one source
    // (no arbiter). The group's AXIL writes are the tally's record ingest;
    // the host reads the bins through the tally apertures of this window,
    // with TALLY_CTRL's clear and freeze.
    // ---------------------------------------------------------------------
    logic [31:0] w_grp_awaddr;
    logic [2:0]  w_grp_awprot;
    logic        w_grp_awvalid, w_grp_awready;
    logic [63:0] w_grp_wdata;
    logic [7:0]  w_grp_wstrb;
    logic        w_grp_wvalid, w_grp_wready;
    logic [1:0]  w_grp_bresp;
    logic        w_grp_bvalid, w_grp_bready;
    monbus_axil4_group_1wr #(
        .ADDR_WIDTH        (32),
        .USE_COMPRESSION   (0),
        .HALF_BEAT_EN      (0)
    ) u_mon_group (
        .axi_aclk     (aclk),
        .axi_aresetn  (aresetn),
        .cam_clear    (1'b0),
        .monbus_valid (w_mon_valid),
        .monbus_ready (w_mon_ready),
        .monbus_packet(w_mon_packet),
        .monbus_timestamp(w_mon_timestamp),
        .mon_time_out (),
        .m_axil_awvalid(w_grp_awvalid),
        .m_axil_awready(w_grp_awready),
        .m_axil_awaddr (w_grp_awaddr),
        .m_axil_awprot (w_grp_awprot),
        .m_axil_wvalid (w_grp_wvalid),
        .m_axil_wready (w_grp_wready),
        .m_axil_wdata  (w_grp_wdata),
        .m_axil_wstrb  (w_grp_wstrb),
        .m_axil_bvalid (w_grp_bvalid),
        .m_axil_bready (w_grp_bready),
        .m_axil_bresp  (w_grp_bresp),
        .irq_out       (),
        .err_rec_count (),
        .cfg_base_addr (32'h0000_0000),
        .cfg_limit_addr(32'hFFFF_FFFF),
        // flush early and often (the jet rig's BUG-004 finding)
        .cfg_flush_watermark(16'd48),
        .cfg_err_base_addr (32'h0000_0000),
        .cfg_err_limit_addr(32'h0000_0000),
        .cfg_err_flush_watermark(16'd3),
        .cfg_compress_en(1'b0),
        .cfg_axi_pkt_mask   (16'h0000),
        .cfg_axi_err_select (16'h0000),
        .cfg_axi_error_mask (16'h0000),
        .cfg_axi_timeout_mask(16'h0000),
        .cfg_axi_compl_mask (16'h0000),
        .cfg_axi_thresh_mask(16'h0000),
        .cfg_axi_perf_mask  (16'h0000),
        .cfg_axi_addr_mask  (16'h0000),
        .cfg_axi_debug_mask (16'h0000),
        .cfg_axis_pkt_mask   (16'h0000),
        .cfg_axis_err_select (16'h0000),
        .cfg_axis_error_mask (16'h0000),
        .cfg_axis_timeout_mask(16'h0000),
        .cfg_axis_compl_mask (16'h0000),
        .cfg_axis_credit_mask(16'h0000),
        .cfg_axis_channel_mask(16'h0000),
        .cfg_axis_stream_mask(16'h0000),
        .cfg_core_pkt_mask   (16'h0000),
        .cfg_core_err_select (16'h0000),
        .cfg_core_error_mask (16'h0000),
        .cfg_core_timeout_mask(16'h0000),
        .cfg_core_compl_mask (16'h0000),
        .cfg_core_thresh_mask(16'h0000),
        .cfg_core_perf_mask  (16'h0000),
        .cfg_core_debug_mask (16'h0000),
        .err_fifo_full  (),
        .write_fifo_full(),
        .err_fifo_count (),
        .write_fifo_count(),
        .mon_compressor_stat_tier1_a(),
        .mon_compressor_stat_tier1_b(),
        .mon_compressor_stat_tier1_c(),
        .mon_compressor_stat_tier0(),
        .mon_compressor_stat_cam_miss(),
        .mon_compressor_stat_delta_ts_ovf(),
        .mon_compressor_stat_event_data_ovf(),
        .mon_compressor_stat_ed_delta_ovf()
    );

    // ---------------------------------------------------------------------
    // The tally apertures. An APB access in 0x400-0x7FF reads a bin (the
    // count port); in 0x800-0xBFF a write goes to the config-write port and
    // a read to the config-read port, at the tally's own offsets. Each
    // request is issued once in the access phase (r_tal_*_done) and PREADY
    // follows the tally's R / B. Writes to the count aperture and anything
    // in 0xC00-0xFFF complete at once and do nothing (reads return 0).
    // ---------------------------------------------------------------------
    logic [31:0] w_cnt_araddr, w_cfg_addr;
    logic        w_cnt_arvalid, w_cnt_arready, w_cnt_rvalid;
    logic [63:0] w_cnt_rdata, w_cfgr_rdata;
    logic [1:0]  w_cnt_rresp, w_cfgr_rresp, w_cfgw_bresp;
    logic        w_cfgr_arvalid, w_cfgr_arready, w_cfgr_rvalid;
    logic        w_cfgw_awvalid, w_cfgw_awready, w_cfgw_wvalid, w_cfgw_wready, w_cfgw_bvalid;

    assign w_tal_cnt  = w_acc && (w_off[11:10] == 2'b01);
    assign w_tal_cfg  = w_acc && (w_off[11:10] == 2'b10);
    assign w_cnt_rd   = w_tal_cnt && !s_apb_pwrite;
    assign w_cfgr_rd  = w_tal_cfg && !s_apb_pwrite;
    assign w_cfgw_wr  = w_tal_cfg && s_apb_pwrite;
    assign w_cnt_araddr = {22'b0, w_off[9:0]};
    assign w_cfg_addr   = {22'b0, w_off[9:0]};

    assign w_cnt_arvalid  = w_cnt_rd  && !r_tal_ar_done;
    assign w_cfgr_arvalid = w_cfgr_rd && !r_tal_ar_done;
    assign w_cfgw_awvalid = w_cfgw_wr && !r_tal_aw_done;
    assign w_cfgw_wvalid  = w_cfgw_wr && !r_tal_w_done;

    always_comb begin
        if (w_cnt_rd)       w_reg_pready = w_cnt_rvalid;
        else if (w_cfgr_rd) w_reg_pready = w_cfgr_rvalid;
        else if (w_cfgw_wr) w_reg_pready = w_cfgw_bvalid;
        else                w_reg_pready = 1'b1;
    end
    assign s_apb_pready = w_reg_pready;
    assign w_tal_done   = (w_tal_cnt || w_tal_cfg) && w_reg_pready;

    always_comb begin
        if (w_off[11:10] == 2'b01)      s_apb_prdata = w_cnt_rdata[31:0];
        else if (w_off[11:10] == 2'b10) s_apb_prdata = w_cfgr_rdata[31:0];
        else if (w_off[11:10] == 2'b00) s_apb_prdata = w_reg_rdata;
        else                            s_apb_prdata = 32'h0;
    end

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_tal_ar_done <= 1'b0;
            r_tal_aw_done <= 1'b0;
            r_tal_w_done  <= 1'b0;
        end else if (w_tal_done) begin
            r_tal_ar_done <= 1'b0;
            r_tal_aw_done <= 1'b0;
            r_tal_w_done  <= 1'b0;
        end else begin
            if ((w_cnt_arvalid && w_cnt_arready) || (w_cfgr_arvalid && w_cfgr_arready))
                r_tal_ar_done <= 1'b1;
            if (w_cfgw_awvalid && w_cfgw_awready) r_tal_aw_done <= 1'b1;
            if (w_cfgw_wvalid && w_cfgw_wready)   r_tal_w_done  <= 1'b1;
        end
    )

    monbus_tally_axil #(
        .ADDR_WIDTH      (32),
        .DATA_WIDTH      (64),
        .TALLY_ADDR_BITS (MON_TALLY_ADDR_BITS),
        .N_PROFILE       (MON_N_PROFILE)
    ) u_tally (
        .aclk        (aclk),
        .aresetn     (aresetn),
        .rec_awaddr  (w_grp_awaddr),
        .rec_awprot  (w_grp_awprot),
        .rec_awvalid (w_grp_awvalid),
        .rec_awready (w_grp_awready),
        .rec_wdata   (w_grp_wdata),
        .rec_wstrb   (w_grp_wstrb),
        .rec_wvalid  (w_grp_wvalid),
        .rec_wready  (w_grp_wready),
        .rec_bresp   (w_grp_bresp),
        .rec_bvalid  (w_grp_bvalid),
        .rec_bready  (w_grp_bready),
        .cnt_araddr  (w_cnt_araddr),
        .cnt_arprot  (3'b000),
        .cnt_arvalid (w_cnt_arvalid),
        .cnt_arready (w_cnt_arready),
        .cnt_rdata   (w_cnt_rdata),
        .cnt_rresp   (w_cnt_rresp),
        .cnt_rvalid  (w_cnt_rvalid),
        .cnt_rready  (1'b1),
        .cfgw_awaddr (w_cfg_addr),
        .cfgw_awprot (3'b000),
        .cfgw_awvalid(w_cfgw_awvalid),
        .cfgw_awready(w_cfgw_awready),
        .cfgw_wdata  ({32'b0, s_apb_pwdata}),
        .cfgw_wstrb  (8'h0F),
        .cfgw_wvalid (w_cfgw_wvalid),
        .cfgw_wready (w_cfgw_wready),
        .cfgw_bresp  (w_cfgw_bresp),
        .cfgw_bvalid (w_cfgw_bvalid),
        .cfgw_bready (1'b1),
        .cfgr_araddr (w_cfg_addr),
        .cfgr_arprot (3'b000),
        .cfgr_arvalid(w_cfgr_arvalid),
        .cfgr_arready(w_cfgr_arready),
        .cfgr_rdata  (w_cfgr_rdata),
        .cfgr_rresp  (w_cfgr_rresp),
        .cfgr_rvalid (w_cfgr_rvalid),
        .cfgr_rready (1'b1),
        .tally_freeze(r_tally_freeze),
        .tally_flush (1'b0),
        .tally_flush_busy(),
        .tally_clear (r_tally_clear)
    );

endmodule : granite_ext_client

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: andesite_top
// Purpose: andesite_core + the PeakRDL-generated andesite_csr register block,
//          at the core's natural AXI width (one AXI beat = one DFI word).
//          scoria_top's shape: config is driven BY NAME from the CSR
//          (hwif_out.*); every status and telemetry output goes back as a
//          read-only field. andesite_top_geared puts the AXI width converters
//          in front of it.
// Parameters:
//   - geometry / build knobs: as andesite_core (the sim defaults; andesite has
//     no board point)
//   - AXI_USER_WIDTH: AXI user width carried to the core (andesite_core UW)
//   - CSR_ADDR_W: the CSR block's address width (12, a 4 KB map)
// Notes:
//   - Resets: one reset_sync on aclk for the register block. andesite_core
//     synchronizes aresetn and dfi_rstn itself (its own N=3 reset_sync per
//     domain), so the core takes the raw resets; the register block and the
//     core leave reset on the same aclk edge (two N=3 synchronizers of the
//     same input on the same clock).
//   - PHY_TIMING.memtype keeps scoria's 1-bit encoding, 0 = DDR4 /
//     1 = LPDDR4, mapped explicitly to the family memtype_e here. The DDR4
//     init sequencer builds the DDR4 branch only: LPDDR4 reads back as
//     STATUS.init_error.
//   - The DDR4 init sequence starts out of reset; it does NOT wait for the
//     PHY's dfi_init_complete (mc_dfi_4p0_plane synchronizes and drops it,
//     memory-controllers MC-066). Software that programs INIT_* / MRx pulses
//     CTRL.init_force_restart afterwards.
//   - tRTW is floored at the PHY read window (pumice BUG-014), with gabbro's
//     one-bit-wider, both-ends-clamped arithmetic, using andesite_core's
//     read-window length (RD_EN_CYC_CORE).
//   - DFI_PHASE.gear_ratio is read-only and is this build's DFI_RATE; the core
//     runs at the same constant (the 2026-12-28 convergence, as every top).
//   - No Ocelus (andesite_core builds no mc_ocelus_plane) and no row lane
//     (mc_dfi_4p0_plane, CFG_DUAL_ISSUE 0): no MON_* ports, no row_phase.
//
// Documentation: regs/andesite_csr.rdl ; regs/generated/docs/andesite_csr.md
`timescale 1ns / 1ps

module andesite_top
    import andesite_pkg::*;
    // Vivado: pkg export of the family symbols is not honored; import explicitly
    import mc_common_pkg::*;
#(
    // the scheduler settings (CFG_*): one file per controller, see its header
`include "andesite_sched_cfg.svh"
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int AXI_USER_WIDTH = 1,
    parameter int NUM_RANKS      = 1,
    parameter int NUM_CS         = NUM_RANKS,
    parameter int NUM_BANKS      = 16,   // flat {BG, BA}: 4 bank groups x 4 banks (andesite_core header)
    parameter int NUM_BG         = 4,
    parameter int ROW_WIDTH      = 14,
    parameter int COL_WIDTH      = 10,
    parameter int ADDR_WIDTH     = 18,
    parameter int DFI_RATE       = 2,
    parameter int DRAM_BEAT_WIDTH = 64,
    parameter int DRAM_DEVICE_WIDTH = DRAM_BEAT_WIDTH,
    parameter int DRAM_BL        = 8,
    parameter int NUM_ENTRIES    = CFG_NUM_ENTRIES,
    parameter int N_SRAM_SLOTS   = NUM_ENTRIES,
    parameter int RD_RET_DEPTH   = 32,
    parameter int CMD_DELAY      = 0,
    parameter int AGE_WIDTH      = 16,
    parameter int CMD_HISTORY_EN  = 0,     // DV: arm the command-history scoreboards
    parameter int HIST_T_RFC_CORE = 0,
    parameter int HIST_T_RTW_CORE = 0,
    parameter int HIST_T_WTR_CORE = 0,

    parameter int DW  = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int SW  = DW / 8,
    parameter int IW  = AXI_ID_WIDTH,
    parameter int AW  = AXI_ADDR_WIDTH,
    parameter int UW  = AXI_USER_WIDTH,
    parameter int PHW = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 1,
    parameter int BKW = $clog2(NUM_BANKS),
    parameter int BGW = (NUM_BG > 1) ? $clog2(NUM_BG) : 1,
    parameter int DFI_DATA_WIDTH  = DW,
    parameter int DFI_STRB_WIDTH  = DW / 8,
    parameter int DFI_EN_WIDTH    = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int CSR_ADDR_W      = 12
) (
    input  logic aclk, aresetn, dfi_clk, dfi_rstn,

    // ---- register cpuif (PeakRDL passthrough) ----
    input  logic                    s_cpuif_req,
    input  logic                    s_cpuif_req_is_wr,
    input  logic [CSR_ADDR_W-1:0]   s_cpuif_addr,
    input  logic [31:0]             s_cpuif_wr_data,
    input  logic [31:0]             s_cpuif_wr_biten,
    output logic                    s_cpuif_req_stall_wr,
    output logic                    s_cpuif_req_stall_rd,
    output logic                    s_cpuif_rd_ack,
    output logic                    s_cpuif_rd_err,
    output logic [31:0]             s_cpuif_rd_data,
    output logic                    s_cpuif_wr_ack,
    output logic                    s_cpuif_wr_err,

    output logic                    init_done_o,

    // ---- test: refresh alignment (MC-025); tie 0 in a product ----
    input  logic                    refi_reload_i,

    // ---- host AXI4 (DW) ----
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

    // ---- DFI 4.0 pin bus (andesite_core's: one command per DFI cycle) ----
    output logic [ADDR_WIDTH-1:0]      dfi_address_o,
    output logic [BKW-1:0]             dfi_bank_o,
    output logic [BGW-1:0]             dfi_bg_o,
    output logic                       dfi_act_n_o,
    output logic                       dfi_ras_n_o,
    output logic                       dfi_cas_n_o,
    output logic                       dfi_we_n_o,
    output logic [NUM_RANKS-1:0]       dfi_cs_o,
    output logic                       dfi_cke_o,
    output logic                       dfi_parity_in_o,
    output logic                       dfi_reset_n_o,     // DDR4 RESET# (aclk-domain level)
    output logic [NUM_RANKS-1:0]       dfi_odt_o,         // PHY_TIMING.odt_static (BUG-031)
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    output logic [NUM_RANKS-1:0]       dfi_wrdata_cs_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    input  logic [DFI_STRB_WIDTH-1:0]  dfi_rddata_dbi_i,
    output logic [NUM_RANKS-1:0]       dfi_rddata_cs_o,
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i,

    // ---- DFI leveling / training handshakes (per CS) ----
    output logic [NUM_CS-1:0]          dfi_phylvl_req_cs_n_o,   // write leveling
    input  logic [NUM_CS-1:0]          dfi_phylvl_ack_cs_n_i,
    output logic [NUM_CS-1:0]          dfi_phy_wrlvl_cs_n_o,
    output logic                       dfi_wrlvl_strobe_o,
    input  logic                       dfi_prime_dq_i,          // dfi_clk domain
    input  logic [NUM_CS-1:0]          dfi_phylvl_req_cs_n_i,   // read leveling
    output logic [NUM_CS-1:0]          dfi_phylvl_ack_cs_n_o,
    output logic [NUM_CS-1:0]          dfi_phy_rdlvl_cs_n_o,
    input  logic                       mpr_pattern_i,
    input  logic                       ca_sample_i,             // LPDDR4 CA / WDQ training
    input  logic                       wdq_sample_i
);

    // The only geometry this controller builds: a real DDR4 x8 part, 4 bank
    // groups x 4 banks, as the flat bank index {BG, BA} (see the header of
    // andesite_core). memory-controllers BUG-026.
    generate if ((NUM_BANKS != 16) || (NUM_BG != 4) || (BKW != 4) || (BGW != 2)) begin : g_bad_geo
        $error("andesite_top: the bank-group fold needs NUM_BANKS 16 (flat {BG, BA}) and NUM_BG 4");
    end endgenerate

    // ---- tRTW floor geometry: one read's DQ occupancy in DFI cycles, the
    // same derivation as andesite_core's RD_EN_CYC_CORE ----
    localparam int RD_EN_CYC_TOP = (DRAM_BL + DFI_RATE - 1) / DFI_RATE;
    // the build's DFI gear: DFI_PHASE.gear_ratio reports it (read-only) and
    // the DFI plane runs at it (pumice_top's form; converged 2026-12-28)
    localparam int GEAR_RATIO = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 0;

    // ---- synchronized reset (the register block's) ----
    logic w_aresetn;

    // ---- CSR block ----
    andesite_csr_pkg::andesite_csr__in_t  hwif_in;
    andesite_csr_pkg::andesite_csr__out_t hwif_out;

    // ---- core status / telemetry, back to the CSR read-only fields ----
    logic [31:0] w_stall_bp, w_stall_refresh, w_stall_turnaround, w_stall_tccd;
    logic [31:0] w_stall_actlimit, w_stall_banktimer, w_stall_noreq, w_stall_zq;
    logic [31:0] w_stat_page_hit, w_stat_page_miss, w_stat_page_empty;
    logic [31:0] w_stat_row_hit [NUM_BANKS];
    logic [31:0] w_stat_act, w_stat_pre, w_stat_ref, w_stat_ref_busy;
    logic [15:0] w_ref_postpone_events, w_ref_pullin_events;
    logic        w_init_err;
    logic        w_zq_busy, w_zq_overdue;
    logic [15:0] w_zq_total;
    logic [31:0] w_zq_interval_cnt;
    logic        w_wrlvl_en;
    logic        w_wl_result_valid, w_wl_result, w_wl_timeout, w_wl_ever_done;
    logic [15:0] w_wl_attempts, w_wl_flips;
    logic [2:0]  w_wl_state;
    logic              w_rl_result_valid;
    logic [NUM_CS-1:0] w_rl_result;
    logic [1:0]        w_rl_status;
    logic [15:0]       w_rl_attempts, w_rl_results, w_rl_timeouts;
    logic [2:0]        w_rl_state;
    logic        w_ca_result_valid;
    logic [1:0]  w_ca_result, w_ca_status;
    logic [15:0] w_ca_attempts, w_ca_results, w_ca_timeouts;
    logic [2:0]  w_ca_state;
    logic [2:0]  w_rtt_nom, w_rtt_wr, w_rtt_park;
    logic        w_rd_dbi_en, w_wr_dbi_en, w_parity_enable;

    // ---- config decoded from the CSR ----
    memtype_e     w_memtype;
    page_policy_e w_page_policy;
    logic [8:0]   w_t_rtw_floor_raw;
    logic [7:0]   w_t_rtw_floor, w_t_rtw_eff;

    // ===================================================================
    // Boundary reset synchronization for the register block (the core
    // synchronizes its own; see the header).
    // ===================================================================
    reset_sync #(
        .N             (3),
        .KEEP_ATTRS    (1'b1),
        .IN_ACTIVE_LOW (1'b1),
        .OUT_ACTIVE_LOW(1'b1),
        .ASYNC_ASSERT  (1'b1),
        .REPLICATED_OUT(1'b1)
    ) u_reset_sync_aclk (
        .clk        (aclk),
        .rst_n      (aresetn),
        .sync_rst_n (w_aresetn)
    );

    // ===================================================================
    // CSR block and its hardware interface
    // ===================================================================
    always_comb begin
        hwif_in = '{default: '0};
        // STATUS: the only way software can tell bring-up finished or failed
        hwif_in.STATUS.init_done.next                  = init_done_o;
        hwif_in.STATUS.init_error.next                 = w_init_err;
        // the build's DFI gear, read-only
        hwif_in.DFI_PHASE.gear_ratio.next              = 2'(GEAR_RATIO);
        // ZQ calibration
        hwif_in.ZQ_STATUS.zqcs_total.next              = w_zq_total;
        hwif_in.ZQ_STATUS.zq_busy.next                 = w_zq_busy;
        hwif_in.ZQ_STATUS.zq_overdue.next              = w_zq_overdue;
        hwif_in.ZQ_OBS_INTERVAL.zq_interval_cnt.next   = w_zq_interval_cnt;
        // write leveling
        hwif_in.WRLVL_STATUS0.wrlvl_attempts.next      = w_wl_attempts;
        hwif_in.WRLVL_STATUS0.wrlvl_flips.next         = w_wl_flips;
        hwif_in.WRLVL_STATUS1.wrlvl_result.next        = w_wl_result;
        hwif_in.WRLVL_STATUS1.wrlvl_result_valid.next  = w_wl_result_valid;
        hwif_in.WRLVL_STATUS1.wrlvl_timeout.next       = w_wl_timeout;
        hwif_in.WRLVL_STATUS1.wrlvl_ever_done.next     = w_wl_ever_done;
        hwif_in.WRLVL_STATUS1.wrlvl_state.next         = w_wl_state;
        hwif_in.WRLVL_STATUS1.wrlvl_en.next            = w_wrlvl_en;
        // read leveling (CS 0..3 of the per-CS result)
        hwif_in.RDLVL_STATUS0.rdlvl_attempts.next      = w_rl_attempts;
        hwif_in.RDLVL_STATUS0.rdlvl_results.next       = w_rl_results;
        hwif_in.RDLVL_STATUS1.rdlvl_result_valid.next  = w_rl_result_valid;
        hwif_in.RDLVL_STATUS1.rdlvl_result.next        = 4'(w_rl_result);
        hwif_in.RDLVL_STATUS1.rdlvl_status.next        = w_rl_status;
        hwif_in.RDLVL_STATUS1.rdlvl_state.next         = w_rl_state;
        hwif_in.RDLVL_STATUS1.rdlvl_timeouts.next      = w_rl_timeouts;
        // CA / WDQ training
        hwif_in.CATRN_STATUS0.ca_train_attempts.next   = w_ca_attempts;
        hwif_in.CATRN_STATUS0.ca_train_results.next    = w_ca_results;
        hwif_in.CATRN_STATUS1.ca_train_result_valid.next = w_ca_result_valid;
        hwif_in.CATRN_STATUS1.ca_train_result.next     = w_ca_result;
        hwif_in.CATRN_STATUS1.ca_train_status.next     = w_ca_status;
        hwif_in.CATRN_STATUS1.ca_train_state.next      = w_ca_state;
        hwif_in.CATRN_STATUS1.ca_train_timeouts.next   = w_ca_timeouts;
        // mode-register policy decode
        hwif_in.MR_DECODE.rtt_nom.next                 = w_rtt_nom;
        hwif_in.MR_DECODE.rtt_wr.next                  = w_rtt_wr;
        hwif_in.MR_DECODE.rtt_park.next                = w_rtt_park;
        hwif_in.MR_DECODE.rd_dbi_en.next               = w_rd_dbi_en;
        hwif_in.MR_DECODE.wr_dbi_en.next               = w_wr_dbi_en;
        hwif_in.MR_DECODE.parity_enable.next           = w_parity_enable;
        // stall attribution
        hwif_in.STALL_BP.VAL.next                      = w_stall_bp;
        hwif_in.STALL_REFRESH.VAL.next                 = w_stall_refresh;
        hwif_in.STALL_TURNAROUND.VAL.next              = w_stall_turnaround;
        hwif_in.STALL_TCCD.VAL.next                    = w_stall_tccd;
        hwif_in.STALL_ACTLIMIT.VAL.next                = w_stall_actlimit;
        hwif_in.STALL_BANKTIMER.VAL.next               = w_stall_banktimer;
        hwif_in.STALL_NOREQ.VAL.next                   = w_stall_noreq;
        hwif_in.STALL_ZQ.VAL.next                      = w_stall_zq;
        // page / command telemetry. OBS_ROW_HIT is the only SOUND row-hit
        // count (pumice ISSUE-014).
        hwif_in.PAGE_STATS_HIT.VAL.next                = w_stat_page_hit;
        // 16 flat banks {BG, BA} over two 8-entry arrays: OBS_ROW_HIT is
        // bank groups 0 and 1 (flat banks 0..7), OBS_ROW_HIT_HI groups 2 and
        // 3 (flat banks 8..15). g_bad_geo holds NUM_BANKS at 16.
        for (int b = 0; b < 8; b++) begin
            hwif_in.OBS_ROW_HIT[b].ROW_HIT.VAL.next    = w_stat_row_hit[b];
            hwif_in.OBS_ROW_HIT_HI[b].ROW_HIT.VAL.next = w_stat_row_hit[b + 8];
        end
        hwif_in.PAGE_STATS_MISS.VAL.next               = w_stat_page_miss;
        hwif_in.PAGE_STATS_EMPTY.VAL.next              = w_stat_page_empty;
        hwif_in.SCHED_STATS_ACT.VAL.next               = w_stat_act;
        hwif_in.SCHED_STATS_PRE.VAL.next               = w_stat_pre;
        hwif_in.REF_STATS_REF.VAL.next                 = w_stat_ref;
        hwif_in.REF_STATS_REF_BUSY.VAL.next            = w_stat_ref_busy;
        // refresh
        hwif_in.REF_STATS_POSTPONE.VAL.next            = 32'(w_ref_postpone_events);
        hwif_in.REF_STATS_PULLIN.VAL.next              = 32'(w_ref_pullin_events);
        // Capability strap: per-bank refresh exists on LPDDR4 only.
        hwif_in.REF_CTRL.perbank_supported.next        = (w_memtype == MEMTYPE_LPDDR4);
    end

    andesite_csr u_csr (
        .clk                 (aclk),
        .rst                 (~w_aresetn),
        .s_cpuif_req         (s_cpuif_req),
        .s_cpuif_req_is_wr   (s_cpuif_req_is_wr),
        .s_cpuif_addr        (s_cpuif_addr),
        .s_cpuif_wr_data     (s_cpuif_wr_data),
        .s_cpuif_wr_biten    (s_cpuif_wr_biten),
        .s_cpuif_req_stall_wr(s_cpuif_req_stall_wr),
        .s_cpuif_req_stall_rd(s_cpuif_req_stall_rd),
        .s_cpuif_rd_ack      (s_cpuif_rd_ack),
        .s_cpuif_rd_err      (s_cpuif_rd_err),
        .s_cpuif_rd_data     (s_cpuif_rd_data),
        .s_cpuif_wr_ack      (s_cpuif_wr_ack),
        .s_cpuif_wr_err      (s_cpuif_wr_err),
        .hwif_in             (hwif_in),
        .hwif_out            (hwif_out)
    );

    // ---- memtype: 1-bit CSR encoding (0 = DDR4, 1 = LPDDR4) -> family enum ----
    assign w_memtype = (hwif_out.PHY_TIMING.memtype.value == 1'b0) ? MEMTYPE_DDR4 : MEMTYPE_LPDDR4;

    // ---- page-policy override (REFRESH_TUNING.page_policy_or: software
    // encoding 0 = build default, 1 = OPEN, 2 = CLOSE; issue #42) ----
    localparam page_policy_e PAGE_POLICY_BUILD_DEFAULT = PAGE_POLICY_OPEN;
    always_comb begin
        unique case (hwif_out.REFRESH_TUNING.page_policy_or.value)
            2'd1:    w_page_policy = PAGE_POLICY_OPEN;
            2'd2:    w_page_policy = PAGE_POLICY_CLOSE;
            default: w_page_policy = PAGE_POLICY_BUILD_DEFAULT;
        endcase
    end

    // ---- tRTW FLOOR (pumice BUG-014): a read owns DQ until its capture window
    // closes, so tRTW is never below t_rddata_en + RD_EN_CYC_TOP - t_phy_wrlat,
    // computed one bit wider and clamped to [0, 255] at both ends (gabbro). ----
    always_comb begin
        w_t_rtw_floor_raw = 9'(hwif_out.PHY_TIMING.t_rddata_en.value) + 9'(RD_EN_CYC_TOP);
        if (w_t_rtw_floor_raw <= 9'(hwif_out.PHY_TIMING.t_phy_wrlat.value))
            w_t_rtw_floor = 8'd0;
        else if ((w_t_rtw_floor_raw - 9'(hwif_out.PHY_TIMING.t_phy_wrlat.value)) > 9'd255)
            w_t_rtw_floor = 8'd255;
        else
            w_t_rtw_floor = 8'(w_t_rtw_floor_raw - 9'(hwif_out.PHY_TIMING.t_phy_wrlat.value));
        w_t_rtw_eff = (hwif_out.TIMINGS_RTP_RTW.tRTW.value > w_t_rtw_floor)
                    ? hwif_out.TIMINGS_RTP_RTW.tRTW.value
                    : w_t_rtw_floor;
    end

    // ---- DFI_PHASE.rd_phase / wr_phase -> the core's PHW-bit phase, CLAMPED
    // to the build's last phase (never wrapped). No row_phase: no row lane. ----
    localparam logic [2:0] PHMAX = 3'(DFI_RATE - 1);
    logic [2:0]     w_rd_phase_x, w_wr_phase_x;
    logic [PHW-1:0] w_rd_phase, w_wr_phase;
    always_comb begin
        w_rd_phase_x = 3'(hwif_out.DFI_PHASE.rd_phase.value);
        w_wr_phase_x = 3'(hwif_out.DFI_PHASE.wr_phase.value);
        w_rd_phase   = PHW'((w_rd_phase_x > PHMAX) ? PHMAX : w_rd_phase_x);
        w_wr_phase   = PHW'((w_wr_phase_x > PHMAX) ? PHMAX : w_wr_phase_x);
    end

    // ===================================================================
    // Controller core
    // ===================================================================
    andesite_core #(
        .AXI_ID_WIDTH      (IW),
        .AXI_ADDR_WIDTH    (AW),
        .UW                (UW),
        .NUM_RANKS         (NUM_RANKS),
        .NUM_CS            (NUM_CS),
        .NUM_BANKS         (NUM_BANKS),
        .NUM_BG            (NUM_BG),
        .ROW_WIDTH         (ROW_WIDTH),
        .COL_WIDTH         (COL_WIDTH),
        .ADDR_WIDTH        (ADDR_WIDTH),
        .DFI_RATE          (DFI_RATE),
        .DRAM_BEAT_WIDTH   (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH (DRAM_DEVICE_WIDTH),
        .DRAM_BL           (DRAM_BL),
        .NUM_ENTRIES       (NUM_ENTRIES),
        .N_SRAM_SLOTS      (N_SRAM_SLOTS),
        .RD_RET_DEPTH      (RD_RET_DEPTH),
        .CMD_DELAY         (CMD_DELAY),
        .AGE_WIDTH         (AGE_WIDTH),
        .CMD_HISTORY_EN    (CMD_HISTORY_EN),
        .HIST_T_RFC_CORE   (HIST_T_RFC_CORE),
        .HIST_T_RTW_CORE   (HIST_T_RTW_CORE),
        .HIST_T_WTR_CORE   (HIST_T_WTR_CORE)
    ) u_core (
        .aclk                        (aclk),
        .aresetn                     (aresetn),    // andesite_core synchronizes its own
        .dfi_clk                     (dfi_clk),
        .dfi_rstn                    (dfi_rstn),
        .memtype_i                   (w_memtype),
        .page_policy_i               (w_page_policy),
        .page_mode_i                 (hwif_out.PAGE_POLICY_CFG.policy_mode.value),
        .page_tr_init_i              (hwif_out.PAGE_TIMEOUT_CFG.tr_init.value),
        .sched_order_mode_i          (hwif_out.SCHED_POLICY.order_mode.value),
        .sched_row_sel_i             (hwif_out.SCHED_POLICY.row_sel.value),
        .sched_col_sel_i             (hwif_out.SCHED_POLICY.col_sel.value),
        .sched_access_pref_i         (hwif_out.SCHED_POLICY.access_pref.value),
        .sched_wr_high_wm_i          (hwif_out.SCHED_WR_WM.wr_high_wm.value),
        .sched_wr_batch_max_i        (hwif_out.SCHED_WR_WM.wr_batch_max.value),
        .sched_wr_low_wm_i           (hwif_out.SCHED_WR_WM.wr_low_wm.value),
        .sched_prio_sub_i            (hwif_out.SCHED_POLICY.prio_sub.value),
        .sched_qos_en_i              (hwif_out.SCHED_POLICY.qos_en.value),
        .sched_age_thresh_i          (hwif_out.SCHED_POLICY.age_thresh.value),
        .dual_issue_en_i             (hwif_out.SCHED_POLICY.dual_issue.value),
        .fast_rd_en_i                (hwif_out.SCHED_POLICY.fast_rd_release.value),
        .fast_rearm_span_i           (hwif_out.SCHED_POLICY.fast_rearm_span.value),
        // run-time pick-core knobs (scoria TASK-012's set)
        .close_on_drain_i            (hwif_out.SCHED_KNOBS.close_on_drain.value),
        .fr_prepick_ap_last_i        (hwif_out.SCHED_KNOBS.fr_prepick_ap_last.value),
        .fr_ap_next_row_early_i      (hwif_out.SCHED_KNOBS.fr_ap_next_row_early.value),
        .fr_ap_guard_same_row_i      (hwif_out.SCHED_KNOBS.fr_ap_guard_same_row.value),
        .fr_pre_early_i              (hwif_out.SCHED_KNOBS.fr_pre_early.value),
        .fr_ap_on_conflict_i         (hwif_out.SCHED_KNOBS.fr_ap_on_conflict.value),
        .fr_ap_drain_open_i          (hwif_out.SCHED_KNOBS.fr_ap_drain_open.value),
        .fr_anre_lane_i              (hwif_out.SCHED_KNOBS.fr_anre_lane.value),
        .fr_ref_early_i              (hwif_out.SCHED_KNOBS.fr_ref_early.value),
        .fr_pre_hold_hit_i           (hwif_out.SCHED_KNOBS.fr_pre_hold_hit.value),
        .fr_rd_prio_i                (hwif_out.SCHED_KNOBS.fr_rd_prio.value),
        .fr_wr_starve_i              (hwif_out.SCHED_FR_DIR.wr_starve.value),
        .fr_wr_burst_i               (hwif_out.SCHED_FR_DIR.wr_burst.value),
        .fr_dir_idle_i               (hwif_out.SCHED_FR_DIR.dir_idle.value),
        .pp_open_drain_arm_i         (hwif_out.SCHED_KNOBS.pp_open_drain_arm.value),
        .bank_ap_drain_armed_i       (hwif_out.SCHED_KNOBS.bank_ap_drain_armed.value),
        .bank_ap_sibling_hold_i      (hwif_out.SCHED_KNOBS.bank_ap_sibling_hold.value),
        .bank_row_fire_stale_i       (hwif_out.SCHED_KNOBS.bank_row_fire_stale.value),
        .bank_dir_owns_rows_i        (hwif_out.SCHED_KNOBS.bank_dir_owns_rows.value),
        .bank_dir_hold_idle_i        (hwif_out.SCHED_KNOBS.bank_dir_hold_idle.value),
        .sched_rd_prio_en_i          (hwif_out.SCHED_POLICY.dir_mode.value),
        .sched_wr_starve_i           (hwif_out.SCHED_DIR_RP.wr_starve.value),
        .sched_wr_burst_i            (hwif_out.SCHED_DIR_RP.wr_burst.value),
        .dir_adapt_en_i              (hwif_out.SCHED_DIR_ADAPT.en.value),
        .dir_wr_hi_i                 (hwif_out.SCHED_DIR_ADAPT.wr_hi.value),
        .dir_wr_lo_i                 (hwif_out.SCHED_DIR_ADAPT.wr_lo.value),
        .dir_idle_i                  (hwif_out.SCHED_DIR_ADAPT.idle.value),
        .dir_close_i                 (hwif_out.SCHED_DIR_ADAPT.close.value),
        .dir_close_excl_i            (hwif_out.SCHED_DIR_ADAPT.close_excl.value),
        .dir_starve_i                (hwif_out.SCHED_DIR_STARVE.starve.value),
        .fair_en_i                   (hwif_out.SCHED_FAIR_CFG.streak_en.value),
        .fair_cap_i                  (hwif_out.SCHED_FAIR_CFG.streak_cap.value),
        .t_rp_ap_rd_i                (hwif_out.TIMINGS_RP_AP.tRP_AP_RD.value),
        .t_rp_ap_wr_i                (hwif_out.TIMINGS_RP_AP.tRP_AP_WR.value),
        .stall_bp_o                  (w_stall_bp),
        .stall_refresh_o             (w_stall_refresh),
        .stall_turnaround_o          (w_stall_turnaround),
        .stall_tccd_o                (w_stall_tccd),
        .stall_actlimit_o            (w_stall_actlimit),
        .stall_banktimer_o           (w_stall_banktimer),
        .stall_noreq_o               (w_stall_noreq),
        .stall_zq_o                  (w_stall_zq),
        .stat_page_hit_o             (w_stat_page_hit),
        .stat_row_hit_o              (w_stat_row_hit),
        .stat_page_miss_o            (w_stat_page_miss),
        .stat_page_empty_o           (w_stat_page_empty),
        .stat_act_o                  (w_stat_act),
        .stat_pre_o                  (w_stat_pre),
        .stat_ref_o                  (w_stat_ref),
        .stat_ref_busy_o             (w_stat_ref_busy),
        .bank_lsb_i                  (hwif_out.ADDR_MAP.bank_lsb.value),
        .hash_en_i                   (hwif_out.ADDR_MAP.hash_en.value),
        .hash_seed_i                 (hwif_out.ADDR_MAP.hash_seed.value),
        .t_rcd_i                     (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRCD.value),
        .t_rp_i                      (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRP.value),
        .t_ras_i                     (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRAS.value),
        .t_rc_i                      (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRC.value),
        .t_wr_i                      (hwif_out.TIMINGS_CL_CWL_WR.tWR.value),
        .t_rtp_i                     (hwif_out.TIMINGS_RTP_RTW.tRTP.value),
        .t_faw_i                     (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tFAW.value),
        .t_rrd_i                     (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tRRD.value),
        .t_wtr_i                     (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tWTR.value),
        .t_rtw_i                     (w_t_rtw_eff),
        .t_ccd_i                     (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tCCD.value),
        .t_ccd_l_i                   (hwif_out.TIMINGS_BG_LS.tCCD_L.value),
        .t_ccd_s_i                   (hwif_out.TIMINGS_BG_LS.tCCD_S.value),
        .t_rrd_l_i                   (hwif_out.TIMINGS_BG_LS.tRRD_L.value),
        .t_rrd_s_i                   (hwif_out.TIMINGS_BG_LS.tRRD_S.value),
        .t_refi_i                    (hwif_out.TIMINGS_RFC_REFI.tREFI.value),
        .refi_reload_i               (refi_reload_i),
        .t_rfc_i                     (hwif_out.TIMINGS_RFC_REFI.tRFC.value),
        .fgr_factor_i                (hwif_out.REF_FGR_CFG.fgr_factor.value),
        .t_rfc_2x_i                  (hwif_out.TIMINGS_RFC_FGR.tRFC_2x.value),
        .t_rfc_4x_i                  (hwif_out.TIMINGS_RFC_FGR.tRFC_4x.value),
        .refresh_burst_i             (hwif_out.PHY_TIMING.refresh_burst.value),
        .ref_postpone_i              (hwif_out.REF_CTRL.postpone_limit.value),
        .ref_pullin_i                (hwif_out.REF_CTRL.pullin_limit.value),
        .ref_mode_i                  (hwif_out.REF_CTRL.mode.value),
        .ref_trefi_pb_i              (hwif_out.REF_TIMING_PB.trefi_pb.value),
        .ref_trfc_pb_i               (hwif_out.REF_TIMING_PB.trfc_pb.value),
        .t_init_wait_i               (hwif_out.INIT_TIMING0.t_init_wait.value),
        .t_dll_wait_i                (hwif_out.INIT_TIMING0.t_dll_wait.value),
        .t_mrd_wait_i                (hwif_out.INIT_TIMING1.t_mrd_wait.value),
        .t_rfc_wait_i                (hwif_out.INIT_TIMING1.t_rfc_wait.value),
        .t_cke_wait_i                (hwif_out.INIT_TIMING3.t_cke_wait.value),
        .t_mod_wait_i                (hwif_out.INIT_TIMING3.t_mod_wait.value),
        .t_zqinit_wait_i             (hwif_out.INIT_TIMING2.t_zqinit_wait.value),
        .dfi_reset_n_o               (dfi_reset_n_o),
        .zq_enable_i                 (hwif_out.ZQ_CFG.zq_enable.value),
        .zq_interval_i               (hwif_out.ZQ_INTERVAL.zq_interval.value),
        .t_zqcs_i                    (hwif_out.ZQ_CFG.t_zqcs.value),
        .t_zq_i                      (hwif_out.ZQ_LP4_CFG.t_zq.value),
        .zq_mpc_opcode_i             (hwif_out.ZQ_LP4_CFG.zq_mpc_opcode.value),
        .zq_busy_o                   (w_zq_busy),
        .zq_total_o                  (w_zq_total),
        .zq_interval_cnt_o           (w_zq_interval_cnt),
        .zq_overdue_o                (w_zq_overdue),
        .ref_elastic_en_i            (hwif_out.REF_CTRL.elastic_en.value),
        .ref_pullin_idle_streak_i    (hwif_out.REF_CTRL.pullin_idle_streak.value),
        .ref_postpone_demand_streak_i(hwif_out.REF_CTRL.postpone_demand_streak.value),
        .ref_tcr_en_i                (hwif_out.REF_CTRL.tcr_en.value),
        .ref_trefi_derate_i          (hwif_out.REF_CTRL.trefi_derate.value),
        .zq_placement_i              (hwif_out.ZQ_CFG.placement.value),
        .zq_overdue_max_i            (hwif_out.ZQ_CFG.overdue_max.value),
        .obs_ref_postpone_events_o   (w_ref_postpone_events),
        .obs_ref_pullin_events_o     (w_ref_pullin_events),
        // wrlvl_strobe is a singlepulse field: .value IS the one-cycle pulse
        .wrlvl_strobe_i              (hwif_out.WRLVL_CFG.wrlvl_strobe.value),
        .wrlvl_cs_sel_i              (hwif_out.WRLVL_CFG.wrlvl_cs_sel.value),
        .t_wldqsen_i                 (hwif_out.WRLVL_TIMING0.t_wldqsen.value),
        .t_wlmrd_i                   (hwif_out.WRLVL_TIMING0.t_wlmrd.value),
        .t_wlmrd_max_i               (hwif_out.WRLVL_TIMING1.t_wlmrd_max.value),
        .t_wlo_i                     (hwif_out.WRLVL_TIMING1.t_wlo.value),
        .t_wloe_i                    (hwif_out.WRLVL_TIMING2.t_wloe.value),
        .dfi_prime_dq_i              (dfi_prime_dq_i),
        .dfi_phylvl_ack_cs_n_i       (dfi_phylvl_ack_cs_n_i),
        .dfi_phylvl_req_cs_n_o       (dfi_phylvl_req_cs_n_o),
        .dfi_phy_wrlvl_cs_n_o        (dfi_phy_wrlvl_cs_n_o),
        .dfi_wrlvl_strobe_o          (dfi_wrlvl_strobe_o),
        .wrlvl_en_o                  (w_wrlvl_en),
        .wrlvl_result_valid_o        (w_wl_result_valid),
        .wrlvl_result_o              (w_wl_result),
        .wrlvl_attempts_o            (w_wl_attempts),
        .wrlvl_flips_o               (w_wl_flips),
        .wrlvl_timeout_o             (w_wl_timeout),
        .wrlvl_ever_done_o           (w_wl_ever_done),
        .wrlvl_state_o               (w_wl_state),
        .rdlvl_en_i                  (hwif_out.RDLVL_CFG.rdlvl_en.value),
        .rdlvl_cs_sel_i              (hwif_out.RDLVL_CFG.rdlvl_cs_sel.value),
        .csr_mr3_mpr_enter_i         (hwif_out.RDLVL_MR3.mr3_mpr_enter.value),
        .csr_mr3_mpr_exit_i          (hwif_out.RDLVL_MR3.mr3_mpr_exit.value),
        .t_mpr_enter_i               (hwif_out.RDLVL_TIMING0.t_mpr_enter.value),
        .t_mpr_exit_i                (hwif_out.RDLVL_TIMING0.t_mpr_exit.value),
        .t_mpr_readout_i             (hwif_out.RDLVL_TIMING1.t_mpr_readout.value),
        .tmod_i                      (hwif_out.RDLVL_TIMING1.tmod.value),
        .t_rdlvl_timeout_i           (hwif_out.RDLVL_TIMING2.t_rdlvl_timeout.value),
        .mpr_pattern_i               (mpr_pattern_i),
        .dfi_phylvl_req_cs_n_i       (dfi_phylvl_req_cs_n_i),
        .dfi_phylvl_ack_cs_n_o       (dfi_phylvl_ack_cs_n_o),
        .dfi_phy_rdlvl_cs_n_o        (dfi_phy_rdlvl_cs_n_o),
        .rdlvl_result_valid_o        (w_rl_result_valid),
        .rdlvl_result_o              (w_rl_result),
        .rdlvl_status_o              (w_rl_status),
        .rdlvl_attempts_o            (w_rl_attempts),
        .rdlvl_results_o             (w_rl_results),
        .rdlvl_timeouts_o            (w_rl_timeouts),
        .rdlvl_state_o               (w_rl_state),
        .ca_train_en_i               (hwif_out.CATRN_CFG.ca_train_en.value),
        .wdq_cal_en_i                (hwif_out.CATRN_CFG.wdq_cal_en.value),
        .chan_sel_i                  (hwif_out.CATRN_CFG.chan_sel.value),
        .csr_mpc_ca_enter_i          (hwif_out.CATRN_MPC_CA.mpc_ca_enter.value),
        .csr_mpc_ca_exit_i           (hwif_out.CATRN_MPC_CA.mpc_ca_exit.value),
        .csr_mpc_wdq_enter_i         (hwif_out.CATRN_MPC_WDQ.mpc_wdq_enter.value),
        .csr_mpc_wdq_exit_i          (hwif_out.CATRN_MPC_WDQ.mpc_wdq_exit.value),
        .t_ca_train_i                (hwif_out.CATRN_TIMING0.t_ca_train.value),
        .t_wdq_cal_i                 (hwif_out.CATRN_TIMING0.t_wdq_cal.value),
        .t_ca_timeout_i              (hwif_out.CATRN_TIMING1.t_ca_timeout.value),
        .ca_sample_i                 (ca_sample_i),
        .wdq_sample_i                (wdq_sample_i),
        .ca_train_result_valid_o     (w_ca_result_valid),
        .ca_train_result_o           (w_ca_result),
        .ca_train_status_o           (w_ca_status),
        .ca_train_attempts_o         (w_ca_attempts),
        .ca_train_results_o          (w_ca_results),
        .ca_train_timeouts_o         (w_ca_timeouts),
        .ca_train_state_o            (w_ca_state),
        .mr0_i                       (hwif_out.MR0.VAL.value),
        .mr1_i                       (hwif_out.MR1.VAL.value),
        .mr2_i                       (hwif_out.MR2.VAL.value),
        .mr3_i                       (hwif_out.MR3.VAL.value),
        .mr4_i                       (hwif_out.MR4.VAL.value),
        .mr5_i                       (hwif_out.MR5.VAL.value),
        .mr6_i                       (hwif_out.MR6.VAL.value),
        .init_restart_i              (hwif_out.CTRL.init_force_restart.value),
        .rd_phase_i                  (w_rd_phase),
        .wr_phase_i                  (w_wr_phase),
        .t_phy_wrlat_i               (hwif_out.PHY_TIMING.t_phy_wrlat.value),
        .t_rddata_en_i               (hwif_out.PHY_TIMING.t_rddata_en.value),
        .odt_static_i                (hwif_out.PHY_TIMING.odt_static.value),
        .gear_i                      (2'(GEAR_RATIO)),
        .bl_i                        (hwif_out.DFI_PHASE.bl.value),
        .init_done_o                 (init_done_o),
        .init_err_o                  (w_init_err),
        .rtt_nom_o                   (w_rtt_nom),
        .rtt_wr_o                    (w_rtt_wr),
        .rtt_park_o                  (w_rtt_park),
        .rd_dbi_en_o                 (w_rd_dbi_en),
        .wr_dbi_en_o                 (w_wr_dbi_en),
        .parity_enable_o             (w_parity_enable),
        .s_axi_awid                  (s_axi_awid),
        .s_axi_awaddr                (s_axi_awaddr),
        .s_axi_awlen                 (s_axi_awlen),
        .s_axi_awsize                (s_axi_awsize),
        .s_axi_awburst               (s_axi_awburst),
        .s_axi_awlock                (s_axi_awlock),
        .s_axi_awcache               (s_axi_awcache),
        .s_axi_awprot                (s_axi_awprot),
        .s_axi_awqos                 (s_axi_awqos),
        .s_axi_awregion              (s_axi_awregion),
        .s_axi_awuser                (s_axi_awuser),
        .s_axi_awvalid               (s_axi_awvalid),
        .s_axi_awready               (s_axi_awready),
        .s_axi_wdata                 (s_axi_wdata),
        .s_axi_wstrb                 (s_axi_wstrb),
        .s_axi_wlast                 (s_axi_wlast),
        .s_axi_wuser                 (s_axi_wuser),
        .s_axi_wvalid                (s_axi_wvalid),
        .s_axi_wready                (s_axi_wready),
        .s_axi_bid                   (s_axi_bid),
        .s_axi_bresp                 (s_axi_bresp),
        .s_axi_buser                 (s_axi_buser),
        .s_axi_bvalid                (s_axi_bvalid),
        .s_axi_bready                (s_axi_bready),
        .s_axi_arid                  (s_axi_arid),
        .s_axi_araddr                (s_axi_araddr),
        .s_axi_arlen                 (s_axi_arlen),
        .s_axi_arsize                (s_axi_arsize),
        .s_axi_arburst               (s_axi_arburst),
        .s_axi_arlock                (s_axi_arlock),
        .s_axi_arcache               (s_axi_arcache),
        .s_axi_arprot                (s_axi_arprot),
        .s_axi_arqos                 (s_axi_arqos),
        .s_axi_arregion              (s_axi_arregion),
        .s_axi_aruser                (s_axi_aruser),
        .s_axi_arvalid               (s_axi_arvalid),
        .s_axi_arready               (s_axi_arready),
        .s_axi_rid                   (s_axi_rid),
        .s_axi_rdata                 (s_axi_rdata),
        .s_axi_rresp                 (s_axi_rresp),
        .s_axi_rlast                 (s_axi_rlast),
        .s_axi_ruser                 (s_axi_ruser),
        .s_axi_rvalid                (s_axi_rvalid),
        .s_axi_rready                (s_axi_rready),
        .dfi_address_o               (dfi_address_o),
        .dfi_bank_o                  (dfi_bank_o),
        .dfi_bg_o                    (dfi_bg_o),
        .dfi_act_n_o                 (dfi_act_n_o),
        .dfi_ras_n_o                 (dfi_ras_n_o),
        .dfi_cas_n_o                 (dfi_cas_n_o),
        .dfi_we_n_o                  (dfi_we_n_o),
        .dfi_cs_o                    (dfi_cs_o),
        .dfi_cke_o                   (dfi_cke_o),
        .dfi_parity_in_o             (dfi_parity_in_o),
        .dfi_odt_o                   (dfi_odt_o),
        .dfi_wrdata_o                (dfi_wrdata_o),
        .dfi_wrdata_en_o             (dfi_wrdata_en_o),
        .dfi_wrdata_mask_o           (dfi_wrdata_mask_o),
        .dfi_wrdata_cs_o             (dfi_wrdata_cs_o),
        .dfi_rddata_en_o             (dfi_rddata_en_o),
        .dfi_rddata_i                (dfi_rddata_i),
        .dfi_rddata_valid_i          (dfi_rddata_valid_i),
        .dfi_rddata_dbi_i            (dfi_rddata_dbi_i),
        .dfi_rddata_cs_o             (dfi_rddata_cs_o),
        .dfi_init_start_o            (dfi_init_start_o),
        .dfi_init_complete_i         (dfi_init_complete_i)
    );

endmodule : andesite_top

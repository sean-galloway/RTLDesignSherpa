// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: pumice_core_tb_top
// Purpose: Verification wrapper for the new pumice_core. Exposes the DFI pin
//          bus on internal `phy_dfi_*` nets so the CocoTBFramework DFISlavePHY
//          BFM (+ MemoryModel golden) binds by prefix, and presents the host
//          AXI + config + the two clocks (aclk / dfi_clk) as ports the TB drives.
`timescale 1ns / 1ps

module pumice_core_tb_top
    import pumice_pkg::*;
#(
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int NUM_RANKS      = 1,
    parameter int NUM_BANKS      = 8,
    parameter int ROW_WIDTH      = 14,
    parameter int COL_WIDTH      = 10,
    parameter int DFI_RATE       = 2,
    parameter int DRAM_BEAT_WIDTH = 64,
    parameter int DRAM_BL             = 8,
    // Physical DRAM device x-width. Default == beat width (ratio 1, the
    // historical sim point). The board is x16 against a 32b beat, and that
    // ratio is what sets AXI beats per DRAM burst -- the quantity a per-
    // sub-command rate limit is measured against. -G from DV.
    parameter int DRAM_DEVICE_WIDTH   = DRAM_BEAT_WIDTH,
    parameter int NUM_ENTRIES    = 16,   // the RTL default (MC-031)
    parameter int N_SRAM_SLOTS   = 8,
    parameter int RD_RET_DEPTH   = 32,  // -G from DV: reads in flight (return ring)
    parameter int REC_MAX_BURSTS = 255, // -G from DV: the record length cap (MC-043 width ruling)
    parameter int REC_FAIR_AGE   = 2048, // -G from DV: the streak cap's age gate (MC-043, pumice_core default)
    parameter int CMD_HISTORY_EN = 0,  // -G from DV: arm the history scoreboard
    parameter int SCHED_CORE     = 1,  // mc_common_pkg MC_SCHED_*: 1 = BANK_PICK (default), 0 = FRFCFS research core
    parameter bit CLOSE_ON_DRAIN = 1'b1, // -G from DV: pumice close-on-drain A/B (TASK-044)
    parameter bit DUAL_ISSUE     = 1'b0, // -G from DV: build the row lane (TASK-047)
    parameter bit BANK_MC034     = 1'b0, // -G from DV: BANK_PICK with the memory-controllers MC-034 knobs on
    parameter int BANK_CAM_DEPTH = 0,
    parameter bit HEAD_REC_STORE = (SCHED_CORE == 1), // -G from DV: the head-record CAM store (pumice TASK-063; forces BANK_PICK)
    parameter bit RD_PER_ID      = 1'b1, // -G from DV: read return per AXI id (pumice's default since TASK-063 round 7; 0 = the AR-order ring)
    parameter int CAM_LOOKUP     = 1,    // -G from DV: its CAM lookup mask (mc_common_pkg MC_LU_*)
    parameter bit HAS_STREAK_CAP = 1'b0, // -G from DV: the MC-037 streak cap (memory-controllers BUG-009 follow-up)
    // -G from DV: 1 = the streak cap's enable / cap come from the fair_en_i /
    // fair_cap_i pins; 0 (default) = the core sees SCHED_FAIR_CFG's reset values
    // (on, 32: memory-controllers MC-043, the record store always builds the cap)
    parameter bit FAIR_PIN       = 1'b0,
    parameter bit HEAD_REC_EXACT = 1'b0, // -G from DV: exact (1) or lagged (0) records on the pooled store    // -G from DV: the per-bank CAM store, N slots per bank (memory-controllers MC-034); 0 = the pooled CAM store
    // -G from DV (PUMICE_FPGA_SKU=1): the board SKU's build knobs, all off there (memory-controllers MC-006)
    parameter bit WR_MERGE_EN    = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; PUMICE_RESEARCH_CFG=1 builds the research value (1)
    parameter bit RD_MERGE_EN    = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; PUMICE_RESEARCH_CFG=1 builds the research value (1)
    parameter bit HAS_SNARF      = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; PUMICE_RESEARCH_CFG=1 builds the research value (1)
    parameter bit NARROW_EN      = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; PUMICE_RESEARCH_CFG=1 builds the research value (1)
    parameter bit RUNTIME_PICK_MODES = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; PUMICE_RESEARCH_CFG=1 builds the research value (1)

    parameter int DW  = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int SW  = DW / 8,
    parameter int IW  = AXI_ID_WIDTH,
    parameter int AW  = AXI_ADDR_WIDTH,
    parameter int PHW = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 1,
    parameter int DFI_DATA_WIDTH = DW,
    parameter int DFI_STRB_WIDTH = DW / 8,
    parameter int DFI_EN_WIDTH   = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int DFI_ADDR_BUS_W = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W = $clog2(NUM_BANKS) * DFI_RATE,
    parameter int DFI_CTRL_BUS_W = 1 * DFI_RATE,
    parameter int DFI_CS_BUS_W   = NUM_RANKS * DFI_RATE
) (
    input  logic aclk, aresetn, dfi_clk, dfi_rstn,
    // config
    input  memtype_e         memtype_i,
    input  page_policy_e     page_policy_i,
    // Runtime page-policy pins (TASK-001); unconnected => 0 => legacy.
    input  logic [2:0]       page_mode_i,
    input  logic [7:0]       page_tr_init_i,
    input  logic [3:0]       ref_postpone_i,
    input  logic [3:0]       ref_pullin_i,
    input  logic [1:0]       ref_mode_i,
    input  logic [15:0]      ref_trefi_pb_i,
    input  logic [7:0]       ref_trfc_pb_i,
    input  logic [1:0]       sched_order_mode_i,
    input  logic [1:0]       sched_row_sel_i,
    input  logic [1:0]       sched_col_sel_i,
    input  logic [1:0]       sched_access_pref_i,
    input  logic [7:0]       sched_wr_high_wm_i,
    input  logic [7:0]       sched_wr_low_wm_i,
    // Max write columns per batch drain; 0 = unbounded (starves reads).
    // Defaulted to the CSR reset so a test that does not set it gets the
    // shipping behaviour rather than the unbounded one.
    input  logic [7:0]       sched_wr_batch_max_i = 8'd16,
    input  logic [1:0]       sched_prio_sub_i,
    input  logic             sched_qos_en_i,
    input  logic [7:0]       sched_age_thresh_i,
    input  logic [4:0]       bank_lsb_i,
    input  logic             hash_en_i,
    input  logic [7:0]       hash_seed_i,
    input  logic [7:0]       t_rcd_i, t_rp_i, t_ras_i, t_rc_i, t_wr_i, t_rtp_i,
    input  logic [7:0]       t_faw_i, t_rrd_i, t_wtr_i, t_rtw_i, t_ccd_i,
    input  logic [15:0]      t_refi_i,
    input  logic             refi_reload_i,   // DV: force tREFI reload
    input  logic [15:0]      t_rfc_i,
    input  logic [3:0]       refresh_burst_i,
    input  logic [15:0]      t_init_wait_i, t_dll_wait_i,
    input  logic [7:0]       t_mrd_wait_i, t_rp_wait_i, t_rfc_wait_i,
    input  logic [PHW-1:0]   rd_phase_i, wr_phase_i,
    input  logic [PHW-1:0]   row_phase_i,
    input  logic             dual_issue_en_i,
    input  logic             fast_rd_en_i,
    input  logic             fast_rearm_span_i,   // SCHED_POLICY.fast_rearm_span (BUG-009)
    input  logic             fair_en_i,           // HAS_STREAK_CAP (MC-037)
    input  logic [7:0]       fair_cap_i,
    input  logic [7:0]       t_phy_wrlat_i, t_rddata_en_i,
    output logic [3:0]       cl_o, cwl_o, bl_o,
    output logic             init_done_o,
    // host AXI
    input  logic [IW-1:0]  s_axi_awid,   input logic [AW-1:0] s_axi_awaddr,
    input  logic [7:0]     s_axi_awlen,  input logic [2:0]    s_axi_awsize,
    input  logic [1:0]     s_axi_awburst,input logic          s_axi_awlock,
    input  logic [3:0]     s_axi_awcache,input logic [2:0]    s_axi_awprot,
    input  logic [3:0]     s_axi_awqos,  input logic [3:0]    s_axi_awregion,
    input  logic           s_axi_awuser, input logic          s_axi_awvalid,
    output logic           s_axi_awready,
    input  logic [DW-1:0]  s_axi_wdata,  input logic [SW-1:0] s_axi_wstrb,
    input  logic           s_axi_wlast,  input logic          s_axi_wuser,
    input  logic           s_axi_wvalid, output logic         s_axi_wready,
    output logic [IW-1:0]  s_axi_bid,    output logic [1:0]   s_axi_bresp,
    output logic           s_axi_buser,  output logic         s_axi_bvalid,
    input  logic           s_axi_bready,
    input  logic [IW-1:0]  s_axi_arid,   input logic [AW-1:0] s_axi_araddr,
    input  logic [7:0]     s_axi_arlen,  input logic [2:0]    s_axi_arsize,
    input  logic [1:0]     s_axi_arburst,input logic          s_axi_arlock,
    input  logic [3:0]     s_axi_arcache,input logic [2:0]    s_axi_arprot,
    input  logic [3:0]     s_axi_arqos,  input logic [3:0]    s_axi_arregion,
    input  logic           s_axi_aruser, input logic          s_axi_arvalid,
    output logic           s_axi_arready,
    output logic [IW-1:0]  s_axi_rid,    output logic [DW-1:0] s_axi_rdata,
    output logic [1:0]     s_axi_rresp,  output logic          s_axi_rlast,
    output logic           s_axi_ruser,  output logic          s_axi_rvalid,
    input  logic           s_axi_rready
);

    // ---- phy_dfi_* nets the DFISlavePHY BFM binds to (prefix phy_dfi) ----
    // TASK-006 stall attribution, surfaced so the paging sweep can name the
    // cause of a below-ceiling mode instead of only reporting the shortfall.
    // Free-running since reset; a measurement window is (end - start).
    logic [31:0] stall_bp, stall_refresh, stall_turnaround, stall_tccd;
    logic [31:0] stall_actlimit, stall_banktimer, stall_noreq;
    logic [31:0] stat_page_hit, stat_page_miss, stat_page_empty;
    // Per-bank row hits (pumice BUG-020). Exposed rather than left
    // unconnected so a test can read the DUT's own hit count: an
    // unconnected output here is what let 35 OBS_* registers read zero
    // for months without a single test noticing.
    logic [31:0] stat_row_hit [NUM_BANKS];
    logic [31:0] stat_act, stat_pre, stat_ref;
    logic [31:0] stat_ref_busy;
    // TASK-060 combiner counters, read by the merge-id test (two ids never merge)
    logic [31:0] stat_merge, stat_rd_merge;
    logic [7:0]  stat_bank_cnt_wr [NUM_BANKS];   // pumice TASK-063 (cocotb reads them)
    logic [7:0]  stat_bank_cnt_rd [NUM_BANKS];

    logic [DFI_ADDR_BUS_W-1:0]  phy_dfi_address;
    logic [DFI_BANK_BUS_W-1:0]  phy_dfi_bank;
    logic [DFI_CTRL_BUS_W-1:0]  phy_dfi_cas_n, phy_dfi_ras_n, phy_dfi_we_n;
    logic [DFI_CS_BUS_W-1:0]    phy_dfi_cs_n, phy_dfi_odt;
    logic [DFI_DATA_WIDTH-1:0]  phy_dfi_wrdata;
    logic [DFI_EN_WIDTH-1:0]    phy_dfi_wrdata_en;
    logic [DFI_STRB_WIDTH-1:0]  phy_dfi_wrdata_mask;
    logic [DFI_EN_WIDTH-1:0]    phy_dfi_rddata_en;
    logic [DFI_DATA_WIDTH-1:0]  phy_dfi_rddata;         // BFM drives
    logic [DFI_VALID_WIDTH-1:0] phy_dfi_rddata_valid;   // BFM drives
    logic                       phy_dfi_init_start;
    logic                       phy_dfi_init_complete;  // BFM drives
    // signals the BFM's _signals list expects (tied / unused here)
    logic                       phy_dfi_error, phy_dfi_error_info, phy_dfi_crc_alert;
    logic                       phy_dfi_ctrlupd_req, phy_dfi_ctrlupd_ack;
    logic                       phy_dfi_phyupd_req, phy_dfi_phyupd_ack;
    logic [1:0]                 phy_dfi_phyupd_type;
    logic                       phy_dfi_disconnect_req;
    logic                       phy_dfi_freq_change_req, phy_dfi_freq_change_ack;
    logic                       phy_dfi_parity_check, phy_dfi_phymstr_req;
    logic                       phy_dfi_training_active, phy_dfi_training_phase;
    logic [DFI_CS_BUS_W-1:0]    phy_dfi_cke, phy_dfi_dram_clk_disable;

    assign phy_dfi_error           = 1'b0;
    assign phy_dfi_error_info      = 1'b0;
    assign phy_dfi_crc_alert       = 1'b0;
    assign phy_dfi_ctrlupd_req     = 1'b0;
    assign phy_dfi_ctrlupd_ack     = 1'b0;
    assign phy_dfi_phyupd_req      = 1'b0;
    assign phy_dfi_phyupd_ack      = 1'b0;
    assign phy_dfi_phyupd_type     = 2'b0;
    assign phy_dfi_disconnect_req  = 1'b0;
    assign phy_dfi_freq_change_req = 1'b0;
    assign phy_dfi_freq_change_ack = 1'b0;
    assign phy_dfi_parity_check    = 1'b0;
    assign phy_dfi_phymstr_req     = 1'b0;
    assign phy_dfi_training_active = 1'b0;
    assign phy_dfi_training_phase  = 1'b0;
    assign phy_dfi_cke             = '1;
    assign phy_dfi_dram_clk_disable = '0;

    pumice_core #(
        .AXI_ID_WIDTH(IW), .AXI_ADDR_WIDTH(AW), .NUM_RANKS(NUM_RANKS),
        .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH), .COL_WIDTH(COL_WIDTH),
        .DFI_RATE(DFI_RATE), .DRAM_BEAT_WIDTH(DRAM_BEAT_WIDTH), .DRAM_BL(DRAM_BL), .DRAM_DEVICE_WIDTH(DRAM_DEVICE_WIDTH),
        .NUM_ENTRIES(NUM_ENTRIES), .N_SRAM_SLOTS(N_SRAM_SLOTS), .RD_RET_DEPTH(RD_RET_DEPTH),
        .REC_MAX_BURSTS(REC_MAX_BURSTS),
        .REC_FAIR_AGE  (REC_FAIR_AGE),
        .CMD_HISTORY_EN(CMD_HISTORY_EN), .SCHED_CORE(SCHED_CORE), .CLOSE_ON_DRAIN(CLOSE_ON_DRAIN),
        .DUAL_ISSUE(DUAL_ISSUE),
        .HEAD_HIT_FIRST(BANK_MC034), .BANK_AP_DRAIN_ARMED(BANK_MC034),
        .BANK_AP_SIBLING_HOLD(BANK_MC034), .BANK_ROW_FIRE_STALE(BANK_MC034),
        .BANK_RD_PRIO(BANK_MC034),
        .BANK_CAM_DEPTH(BANK_CAM_DEPTH),
        .HEAD_REC_STORE(HEAD_REC_STORE),
        .RD_PER_ID(RD_PER_ID),
        .HEAD_REC_EXACT(HEAD_REC_EXACT),
        .HAS_STREAK_CAP(HAS_STREAK_CAP),
        .CAM_LOOKUP    (mc_common_pkg::MC_LU_N'(CAM_LOOKUP)),
        .WR_MERGE_EN   (WR_MERGE_EN),
        .RD_MERGE_EN   (RD_MERGE_EN),
        .HAS_SNARF     (HAS_SNARF),
        .NARROW_EN     (NARROW_EN),
        .RUNTIME_PICK_MODES(RUNTIME_PICK_MODES)
    ) u_core (
        .aclk(aclk), .aresetn(aresetn), .dfi_clk(dfi_clk), .dfi_rstn(dfi_rstn),
        .memtype_i(memtype_i), .page_policy_i(page_policy_i),
        .page_mode_i(page_mode_i),
        .page_tr_init_i(page_tr_init_i),
        .sched_order_mode_i(sched_order_mode_i),
        .sched_row_sel_i(sched_row_sel_i), .sched_col_sel_i(sched_col_sel_i),
        .sched_access_pref_i(sched_access_pref_i),
        .sched_wr_high_wm_i(sched_wr_high_wm_i), .sched_wr_low_wm_i(sched_wr_low_wm_i),
        .sched_wr_batch_max_i(sched_wr_batch_max_i),
        .sched_prio_sub_i(sched_prio_sub_i), .sched_qos_en_i(sched_qos_en_i),
        .sched_age_thresh_i(sched_age_thresh_i),
        // TASK-006 stall attribution. These used to be left open here on the
        // grounds that the core TB scores the datapath and the counters are
        // read over the CSR bus -- but the core TB is where the paging sweep
        // lives, and that is the test that asks WHY a mode is below its
        // command-bus ceiling. Dangling them meant the one place able to
        // answer that question was the one place that could not see it.
        .stall_bp_o(stall_bp), .stall_refresh_o(stall_refresh),
        .stall_turnaround_o(stall_turnaround),
        .stall_tccd_o(stall_tccd), .stall_actlimit_o(stall_actlimit),
        .stall_banktimer_o(stall_banktimer),
        .stall_noreq_o(stall_noreq),
        // Page/command stats, surfaced for the same reason as the stall
        // counters above: the sweep reports ACT/txn and hit-rate from the
        // DFI monitor, but these are the DUT's own view and disagreeing
        // with them is itself a finding.
        .stat_page_hit_o(stat_page_hit), .stat_page_miss_o(stat_page_miss),
        .stat_page_empty_o(stat_page_empty),
        .stat_act_o(stat_act), .stat_pre_o(stat_pre), .stat_ref_o(stat_ref),
        // TASK-012: REFs that issued with work pending. The free-running
        // stat_ref counts host idle time too, so this is the one a measured
        // refresh cost comes from.
        .stat_ref_busy_o(stat_ref_busy),
        .stat_merge_o       (stat_merge),      // write merges (pumice TASK-060)
        .stat_rd_merge_o    (stat_rd_merge),   // read merges (pumice TASK-060)
        .perf_snap_i        (1'b0),            // PUMICE_PERF_CNT = 0 here
        .perf_stat_o        (),
        .stat_bank_cnt_wr_o (stat_bank_cnt_wr),
        .stat_bank_cnt_rd_o (stat_bank_cnt_rd),
        .stat_row_hit_o(stat_row_hit),
        // CSR-backed MR values at their RDL resets (MR0 0x0433 = BL8/CL3/tWR3);
        // no runtime MR retune in this TB, init_restart tied off.
        .mr0_i(16'h0433), .mr1_i(16'h0000), .mr2_i(16'h0000), .mr3_i(16'h0000),
        // LPDDR2 MR OP data at the JEDEC defaults (CSR reset values); this TB
        // scores the datapath, no MR retune.
        .lp_mr1_op_i(8'h23), .lp_mr2_op_i(8'h01), .lp_mr3_op_i(8'h02),
        .init_restart_i(1'b0),
        // Training plane (ZQ + DQ cal) tied off: this TB scores the datapath
        // and paging sweep, not calibration. Enables 0 make both FUBs inert;
        // outputs left open by name on purpose.
        .zq_en_i(1'b0), .zq_defer_en_i(1'b0), .zq_interval_i(32'h0),
        .t_zqcs_i(16'h0), .t_zqcl_i(16'h0), .zq_overdue_max_i(13'h0),
        .cal_start_i(1'b0), .cal_abort_i(1'b0),
        .t_mrr_i(16'h0), .t_readout_i(16'h0),
        .mrr32_data_o(), .mrr40_data_o(),
        .cal_busy_o(), .cal_done_o(), .cal_err_o(),
        .zq_busy_o(), .zq_overdue_o(), .zqcs_total_o(),
        .bank_lsb_i(bank_lsb_i), .hash_en_i(hash_en_i), .hash_seed_i(hash_seed_i),
        .t_rcd_i(t_rcd_i), .t_rp_i(t_rp_i), .t_ras_i(t_ras_i), .t_rc_i(t_rc_i),
        // the self-close's tRP per path follows the shared tRP here, as the
        // core did before MC-031; the CSR field is exercised through pumice_top
        .t_rp_ap_rd_i(t_rp_i), .t_rp_ap_wr_i(t_rp_i),
        .t_wr_i(t_wr_i), .t_rtp_i(t_rtp_i), .t_faw_i(t_faw_i), .t_rrd_i(t_rrd_i),
        .t_wtr_i(t_wtr_i), .t_rtw_i(t_rtw_i), .t_ccd_i(t_ccd_i),
        .t_refi_i(t_refi_i), .refi_reload_i(refi_reload_i),
        .t_rfc_i(t_rfc_i), .refresh_burst_i(refresh_burst_i),
        .ref_postpone_i(ref_postpone_i), .ref_pullin_i(ref_pullin_i),
        .ref_mode_i(ref_mode_i), .ref_trefi_pb_i(ref_trefi_pb_i),
        .ref_trfc_pb_i(ref_trfc_pb_i),
        .t_init_wait_i(t_init_wait_i), .t_dll_wait_i(t_dll_wait_i),
        .t_mrd_wait_i(t_mrd_wait_i), .t_rp_wait_i(t_rp_wait_i), .t_rfc_wait_i(t_rfc_wait_i),
        .rd_phase_i(rd_phase_i), .wr_phase_i(wr_phase_i),
        .row_phase_i(row_phase_i), .dual_issue_en_i(dual_issue_en_i),
        .fast_rd_en_i(fast_rd_en_i),
        .fast_rearm_span_i(fast_rearm_span_i),
        .fair_en_i(FAIR_PIN ? fair_en_i : 1'b1),
        .fair_cap_i(FAIR_PIN ? fair_cap_i : 8'd32),
        .t_phy_wrlat_i(t_phy_wrlat_i), .t_rddata_en_i(t_rddata_en_i),
        // gear_i = log2(DFI_RATE) so the ACTIVE DFI rate == the build DFI_RATE
        // (full rate, all phases active) — bit-identical to the pre-gear
        // behavior. bl_i = build DRAM_BL so the runtime sub-DFI-word framing matches
        // the compile geometry.
        .gear_i(2'($clog2(DFI_RATE))),
        .bl_i(4'(DRAM_BL)),
        .cl_o(cl_o), .cwl_o(cwl_o), .bl_o(bl_o), .init_done_o(init_done_o),
        // Ocelus packet writer: not used here (HAS_MON = 0); handshakes tied idle
        .mon_cfg_i          ('0),
        .mon_stat_o         (),
        .mon_irq_o          (),
        .m_axil_mon_awvalid (),
        .m_axil_mon_awready (1'b1),
        .m_axil_mon_awaddr  (),
        .m_axil_mon_awprot  (),
        .m_axil_mon_wvalid  (),
        .m_axil_mon_wready  (1'b1),
        .m_axil_mon_wdata   (),
        .m_axil_mon_wstrb   (),
        .m_axil_mon_bvalid  (1'b0),
        .m_axil_mon_bready  (),
        .m_axil_mon_bresp   (2'b00),
        .s_axi_awid(s_axi_awid), .s_axi_awaddr(s_axi_awaddr), .s_axi_awlen(s_axi_awlen),
        .s_axi_awsize(s_axi_awsize), .s_axi_awburst(s_axi_awburst), .s_axi_awlock(s_axi_awlock),
        .s_axi_awcache(s_axi_awcache), .s_axi_awprot(s_axi_awprot), .s_axi_awqos(s_axi_awqos),
        .s_axi_awregion(s_axi_awregion), .s_axi_awuser(s_axi_awuser),
        .s_axi_awvalid(s_axi_awvalid), .s_axi_awready(s_axi_awready),
        .s_axi_wdata(s_axi_wdata), .s_axi_wstrb(s_axi_wstrb), .s_axi_wlast(s_axi_wlast),
        .s_axi_wuser(s_axi_wuser), .s_axi_wvalid(s_axi_wvalid), .s_axi_wready(s_axi_wready),
        .s_axi_bid(s_axi_bid), .s_axi_bresp(s_axi_bresp), .s_axi_buser(s_axi_buser),
        .s_axi_bvalid(s_axi_bvalid), .s_axi_bready(s_axi_bready),
        .s_axi_arid(s_axi_arid), .s_axi_araddr(s_axi_araddr), .s_axi_arlen(s_axi_arlen),
        .s_axi_arsize(s_axi_arsize), .s_axi_arburst(s_axi_arburst), .s_axi_arlock(s_axi_arlock),
        .s_axi_arcache(s_axi_arcache), .s_axi_arprot(s_axi_arprot), .s_axi_arqos(s_axi_arqos),
        .s_axi_arregion(s_axi_arregion), .s_axi_aruser(s_axi_aruser),
        .s_axi_arvalid(s_axi_arvalid), .s_axi_arready(s_axi_arready),
        .s_axi_rid(s_axi_rid), .s_axi_rdata(s_axi_rdata), .s_axi_rresp(s_axi_rresp),
        .s_axi_rlast(s_axi_rlast), .s_axi_ruser(s_axi_ruser),
        .s_axi_rvalid(s_axi_rvalid), .s_axi_rready(s_axi_rready),
        // DFI pin bus -> phy_dfi_* nets
        .dfi_address_o(phy_dfi_address), .dfi_bank_o(phy_dfi_bank),
        .dfi_cas_n_o(phy_dfi_cas_n), .dfi_ras_n_o(phy_dfi_ras_n), .dfi_we_n_o(phy_dfi_we_n),
        .dfi_cs_n_o(phy_dfi_cs_n), .dfi_odt_o(phy_dfi_odt),
        .dfi_wrdata_o(phy_dfi_wrdata), .dfi_wrdata_en_o(phy_dfi_wrdata_en),
        .dfi_wrdata_mask_o(phy_dfi_wrdata_mask),
        .dfi_rddata_en_o(phy_dfi_rddata_en), .dfi_rddata_i(phy_dfi_rddata),
        .dfi_rddata_valid_i(phy_dfi_rddata_valid),
        .dfi_init_start_o(phy_dfi_init_start), .dfi_init_complete_i(phy_dfi_init_complete)
    );

    // ---- fine-grained per-bank command-history scoreboard (standalone) ------
    // Taps the scheduler's issued abstract-command stream (aclk domain) and
    // audits JEDEC same-bank sequencing the COARSE bank-timer readiness misses —
    // e.g. a REFab granted while a bank row is still OPEN (ACT with no PRE), the
    // registered-feedback refresh-collision hazard. Sequencing checks only;
    // pair with the DFI-read data check for de-interleave/skew defects.
    mc_cmd_history_checker #(
        .NUM_RANKS(NUM_RANKS), .NUM_BANKS(NUM_BANKS), .DEPTH(32),
        // JEDEC same-bank windows (match the tb _cfg timings): catches a column
        // op issued too soon after ACT (tRCD) etc. — e.g. a refresh-disturbed
        // ACT->RDA spacing.
        .T_RCD(3), .T_RP(3), .T_RAS(4), .T_RFC(8),
        // global turnaround windows — must match the tb _cfg t_wtr/t_rtw
        .T_WTR(2), .T_RTW(2)
    ) u_cmd_history (
        .clk        (aclk),
        .rst_n      (aresetn),
        // READY-gated: model the ACCEPTED stream. Under cmd back-pressure (real since
        // the write-staged gate, 2026-09-08) a held command is presented for several
        // cycles; a valid-only sample records it every cycle and then reports the
        // next command as "1 cycle after" it (tRFC/tRP false fatals).
        .cmd_valid_i(u_core.w_cmd_v && u_core.w_cmd_rdy),
        .cmd_op_i   (u_core.w_cmd_op),
        .cmd_rank_i (u_core.w_cmd_rank),
        .cmd_bank_i (u_core.w_cmd_bank),
        // the DUAL_ISSUE row lane rides the accepted word (pumice ISSUE-029)
        .cmd2_valid_i(u_core.w_cmd2_act || u_core.w_cmd2_pre),
        .cmd2_op_i   (u_core.w_cmd2_act ? mc_common_pkg::OP_ACT : mc_common_pkg::OP_PRE),
        .cmd2_bank_i (u_core.w_cmd2_bank)
    );

    // ---- param-gated DFI read-return scoreboard (data-path debug tooling) ----
    // Reconciles reads ISSUED (scheduler OP_RD/OP_RDA) vs DATA RETURNED on the DFI
    // read path, correlated with refresh — catches the refresh-drain read-data
    // loss (drop / zero-return) the command scoreboard can't see. DEBUG_EN=0
    // synthesizes it away; the dbg_* counters are CSR-ready for on-silicon use.
    logic [15:0] w_dbg_rd_issued, w_dbg_rd_returned, w_dbg_rd_drops,
                 w_dbg_rd_zero,   w_dbg_rd_ref_inflight;
    logic        w_dbg_rd_error;
    pumice_dfi_rd_return_checker #(
        .DEBUG_EN(1), .DW(DW), .TIMEOUT(512), .REF_WINDOW(64)
    ) u_rd_return_chk (
        .clk        (aclk),
        .rst_n      (aresetn),
        .dbg_clear_i(1'b0),
        .cmd_valid_i(u_core.w_cmd_v),
        .cmd_op_i   (u_core.w_cmd_op),
        .ret_valid_i(u_core.w_ret_v),
        .ret_last_i (u_core.w_ret_last),
        .ret_data_i (u_core.w_ret_data),
        .dbg_reads_issued_o  (w_dbg_rd_issued),
        .dbg_reads_returned_o(w_dbg_rd_returned),
        .dbg_drops_o         (w_dbg_rd_drops),
        .dbg_zero_returns_o  (w_dbg_rd_zero),
        .dbg_ref_inflight_o  (w_dbg_rd_ref_inflight),
        .dbg_error_o         (w_dbg_rd_error)
    );

endmodule : pumice_core_tb_top

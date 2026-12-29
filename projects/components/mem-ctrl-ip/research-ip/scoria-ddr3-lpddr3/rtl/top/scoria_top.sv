// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: scoria_top
// Purpose: scoria_core + the PeakRDL-generated scoria_csr register block, at
//          the core's natural AXI width (one AXI beat = one DFI word).
//          Config is driven BY NAME from the CSR (hwif_out.*); every status and
//          telemetry output goes back as a read-only field. One reset_sync per
//          clock domain (scoria_core uses its resets as given).
// Parameters:
//   - geometry / build knobs: as scoria_core (sim defaults; the Genesys2
//     board point is scoria_pkg SCORIA_G2_*, set by the board harness)
//   - AXI_USER_WIDTH: AXI user width carried to the core
//   - CSR_ADDR_W: the CSR block's address width (12, a 4 KB map)
// Notes:
//   - PHY_TIMING.memtype keeps its 1-bit 0 = DDR3 / 1 = LPDDR3 encoding,
//     mapped explicitly to the family memtype_e here.
//   - init starts by itself when the PHY raises dfi_init_complete; software
//     programs INIT_* / MR0..MR3 first or pulses CTRL.init_force_restart.
//   - tRTW is floored at the PHY read window (pumice BUG-014), with gabbro's
//     one-bit-wider, both-ends-clamped arithmetic.
//
// Documentation: rtl/macro/scoria_csr.rdl ; regs/generated/docs/scoria_csr.md
`timescale 1ns / 1ps

module scoria_top
    import scoria_pkg::*;
    import mc_common_pkg::*;   // Vivado: pkg export of the family symbols is not honored; import explicitly
#(
    // the scheduler settings (CFG_*): one file per controller, see its header
`include "scoria_sched_cfg.svh"
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int AXI_USER_WIDTH = 1,
    parameter int NUM_RANKS      = 1,
    parameter int NUM_CS         = NUM_RANKS,
    parameter int NUM_BANKS      = 8,
    parameter int ROW_WIDTH      = 14,
    parameter int COL_WIDTH      = 10,
    parameter int DFI_RATE       = 2,
    parameter int DRAM_BEAT_WIDTH = 64,
    parameter int DRAM_DEVICE_WIDTH = DRAM_BEAT_WIDTH,
    parameter int DRAM_BL        = 8,
    parameter int NUM_ENTRIES    = CFG_NUM_ENTRIES,
    parameter int N_SRAM_SLOTS   = NUM_ENTRIES,
    parameter int RD_RET_DEPTH   = 32,
    parameter int CMD_DELAY      = 0,
    // ---- build knobs (scoria_core's defaults) ----
    parameter int SCHED_CORE     = mc_common_pkg::MC_SCHED_BANK_PICK,   // scoria TASK-013
    parameter bit DUAL_ISSUE     = CFG_DUAL_ISSUE,
    parameter bit FAST_RD_RELEASE = CFG_FAST_RD_RELEASE,
    parameter bit RUNTIME_PICK_MODES = CFG_RUNTIME_PICK_MODES,
    // ---- structural build knobs kept as parameters (scoria TASK-012) ----
    // The behavioural pick knobs are CSRs now (SCHED_KNOBS / SCHED_FR_DIR /
    // SCHED_DIR_RP / SCHED_FAIR_CFG, CTRL.restart_quiesce_en); these change
    // a structure, so a board build sets them here.
    parameter int AGE_WIDTH      = 16,
    parameter bit ROW_HIT_HELD   = CFG_ROW_HIT_HELD,
    parameter bit HEAD_HIT_FIRST = 1'b0,
    parameter bit HEAD_REC_STORE = 1'b1,     // scoria TASK-013: the head-record CAM store
    parameter int BANK_CAM_DEPTH = 0,
    parameter int BANK_CAM_WR_POOL = 0,
    parameter bit HAS_STREAK_CAP = 1'b1,
    parameter bit RESTART_QUIESCE = CFG_RESTART_QUIESCE,
    parameter bit WR_B_AW_ORDER  = 1'b1,
    parameter int DFI_CMD_FIFO_DEPTH = 32,
    parameter int DFI_WD_FIFO_DEPTH  = 32,
    parameter int DFI_RD_FIFO_DEPTH  = 4,
    parameter bit HAS_SNARF      = 1'b0,     // must be 0 (scoria_core: not built on the single axi4-plane, MC-060)
    parameter bit NARROW_EN      = 1'b0,     // must be 0 (scoria_core: no narrow pack with the return FIFO, MC-060)
    parameter bit WR_MERGE_EN    = 1'b0,
    parameter bit RD_MERGE_EN    = 1'b0,
    parameter bit DFI_CDC_EN     = 1'b1,
    parameter bit          HAS_MON        = 1'b0,
    parameter int          MON_ACLK_MHZ   = 100,
    parameter logic [7:0]  MON_UNIT_ID    = 8'h20,
    parameter logic [15:0] MON_AGENT_RD   = 16'h0010,
    parameter logic [15:0] MON_AGENT_WR   = 16'h0011,
    parameter logic [15:0] MON_AGENT_CORE = 16'h0012,
    parameter int CMD_HISTORY_EN  = 0,   // DV: arm the command-history scoreboards
    parameter int HIST_T_RFC_CORE = 0,
    parameter int HIST_T_RTW_CORE = 0,
    parameter int HIST_T_WTR_CORE = 0,

    parameter int DW  = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int SW  = DW / 8,
    parameter int IW  = AXI_ID_WIDTH,
    parameter int AW  = AXI_ADDR_WIDTH,
    parameter int UW  = AXI_USER_WIDTH,
    parameter int PHW = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 1,
    parameter int DFI_DATA_WIDTH = DW,
    parameter int DFI_STRB_WIDTH = DW / 8,
    parameter int DFI_EN_WIDTH   = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int DFI_ADDR_BUS_W = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W = $clog2(NUM_BANKS) * DFI_RATE,
    parameter int DFI_CTRL_BUS_W = 1 * DFI_RATE,
    parameter int DFI_CS_BUS_W   = NUM_RANKS * DFI_RATE,
    parameter int CSR_ADDR_W     = 12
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

    // ---- Ocelus packet writer (HAS_MON; idle when 0) ----
    output logic           mon_irq_o,
    output logic           m_axil_mon_awvalid,
    input  logic           m_axil_mon_awready,
    output logic [31:0]    m_axil_mon_awaddr,
    output logic [2:0]     m_axil_mon_awprot,
    output logic           m_axil_mon_wvalid,
    input  logic           m_axil_mon_wready,
    output logic [63:0]    m_axil_mon_wdata,
    output logic [7:0]     m_axil_mon_wstrb,
    input  logic           m_axil_mon_bvalid,
    output logic           m_axil_mon_bready,
    input  logic [1:0]     m_axil_mon_bresp,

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

    // ---- DFI 3.1 pin bus ----
    output logic [DFI_ADDR_BUS_W-1:0]  dfi_address_o,
    output logic [DFI_BANK_BUS_W-1:0]  dfi_bank_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_cas_n_o, dfi_ras_n_o, dfi_we_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cs_n_o, dfi_odt_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cke_o,        // init sequencer's CKE (aclk-domain level)
    output logic                       dfi_reset_n_o,    // DDR3 RESET# (aclk-domain level)
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_wrdata_cs_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_rddata_cs_n_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i,

    // ---- DFI v3.1 write-leveling handshake (per CS) ----
    output logic [NUM_CS-1:0]          dfi_phylvl_req_cs_n_o,
    input  logic [NUM_CS-1:0]          dfi_phylvl_ack_cs_n_i,
    output logic [NUM_CS-1:0]          dfi_phy_wrlvl_cs_n_o,
    output logic                       dfi_wrlvl_strobe_o,
    input  logic                       dfi_prime_dq_i      // dfi_clk domain
);

    // ---- tRTW floor geometry: one read's DQ occupancy in DFI cycles, the
    // same derivation as scoria_core's RD_EN_CYC_CORE ----
    localparam int BL_SHIFT_TOP  = (DRAM_BEAT_WIDTH > DRAM_DEVICE_WIDTH)
                                 ? $clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH) : 0;
    localparam int BL_PHASES_TOP = DRAM_BL >> BL_SHIFT_TOP;
    localparam int RD_EN_CYC_TOP = (BL_PHASES_TOP + DFI_RATE - 1) / DFI_RATE;
    // the build's DFI gear: DFI_PHASE.gear_ratio reports it (read-only) and
    // the DFI plane runs at it (pumice_top's form; converged 2026-12-28)
    localparam int GEAR_RATIO = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 0;

    // ---- synchronized resets ----
    logic w_aresetn;
    logic w_dfi_rstn;

    // ---- CSR block ----
    scoria_csr_pkg::scoria_csr__in_t  hwif_in;
    scoria_csr_pkg::scoria_csr__out_t hwif_out;

    // ---- core status / telemetry, back to the CSR read-only fields ----
    logic [31:0] w_stall_bp, w_stall_refresh, w_stall_turnaround, w_stall_tccd;
    logic [31:0] w_stall_actlimit, w_stall_banktimer, w_stall_noreq, w_stall_zq;
    logic [31:0] w_stat_page_hit, w_stat_page_miss, w_stat_page_empty;
    logic [31:0] w_stat_row_hit [NUM_BANKS];   // per-bank row hits (BUG-020)
    logic [31:0] w_stat_act, w_stat_pre, w_stat_ref, w_stat_ref_busy;
    logic [31:0] w_stat_merge, w_stat_rd_merge;
    logic [7:0]  w_bank_cnt_wr [NUM_BANKS];   // per-bank CAM entries (TASK-013)
    logic [7:0]  w_bank_cnt_rd [NUM_BANKS];
    logic [3:0]  w_ref_pending;
    logic [15:0] w_ref_refi_cnt;
    logic [3:0]  w_ref_drain_remaining;
    logic [3:0]  w_ref_pullin_credit;
    logic [15:0] w_ref_postpone_events, w_ref_pullin_events;
    logic [3:0]  w_cl, w_cwl, w_bl;
    logic [4:0]  w_mr_wr;
    logic        w_wrlvl_en;
    logic        w_zq_busy, w_zq_overdue;
    logic [15:0] w_zq_total;
    logic [31:0] w_zq_interval_cnt;
    logic        w_wl_result_valid, w_wl_result, w_wl_timeout, w_wl_ever_done;
    logic [15:0] w_wl_attempts, w_wl_flips;
    logic [2:0]  w_wl_state;

    // ---- Ocelus: MON_* CSRs -> the core's config struct, status back ----
    mc_mon_cfg_t  w_mon_cfg;
    mc_mon_stat_t w_mon_stat;

    // ---- config decoded from the CSR ----
    memtype_e     w_memtype;
    page_policy_e w_page_policy;
    logic [8:0]   w_t_rtw_floor_raw;
    logic [7:0]   w_t_rtw_floor, w_t_rtw_eff;

    // ===================================================================
    // Boundary reset synchronization: one N=3 reset_sync per clock domain.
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

    reset_sync #(
        .N             (3),
        .KEEP_ATTRS    (1'b1),
        .IN_ACTIVE_LOW (1'b1),
        .OUT_ACTIVE_LOW(1'b1),
        .ASYNC_ASSERT  (1'b1),
        .REPLICATED_OUT(1'b1)
    ) u_reset_sync_dfi_clk (
        .clk        (dfi_clk),
        .rst_n      (dfi_rstn),
        .sync_rst_n (w_dfi_rstn)
    );

    // ===================================================================
    // CSR block and its hardware interface
    // ===================================================================
    always_comb begin
        w_mon_cfg.rd_enable           = hwif_out.MON_CTRL.RD_EN.value;
        w_mon_cfg.wr_enable           = hwif_out.MON_CTRL.WR_EN.value;
        w_mon_cfg.core_enable         = hwif_out.MON_CTRL.CORE_EN.value;
        w_mon_cfg.error_enable        = hwif_out.MON_CTRL.ERROR_EN.value;
        w_mon_cfg.compl_enable        = hwif_out.MON_CTRL.COMPL_EN.value;
        w_mon_cfg.timeout_enable      = hwif_out.MON_CTRL.TIMEOUT_EN.value;
        w_mon_cfg.threshold_enable    = hwif_out.MON_CTRL.THRESH_EN.value;
        w_mon_cfg.timeout_us          = hwif_out.MON_CTRL.TIMEOUT_US.value;
        w_mon_cfg.freq_sel            = hwif_out.MON_CTRL.FREQ_SEL.value;
        w_mon_cfg.active_threshold    = hwif_out.MON_CORE_EV.ACTIVE_THRESH.value;
        w_mon_cfg.latency_threshold   = hwif_out.MON_LATENCY_THRESH.VAL.value;
        w_mon_cfg.axi_pkt_mask        = hwif_out.MON_ROUTE.PKT_MASK.value;
        w_mon_cfg.core_ev_en          = hwif_out.MON_CORE_EV.EV_EN.value;
        w_mon_cfg.err_select          = hwif_out.MON_ROUTE.ERR_SELECT.value;
        w_mon_cfg.base_addr           = hwif_out.MON_BASE_ADDR.VAL.value;
        w_mon_cfg.limit_addr          = hwif_out.MON_LIMIT_ADDR.VAL.value;
        w_mon_cfg.flush_watermark     = hwif_out.MON_WATERMARK.FLUSH.value;
        w_mon_cfg.err_base_addr       = hwif_out.MON_ERR_BASE_ADDR.VAL.value;
        w_mon_cfg.err_limit_addr      = hwif_out.MON_ERR_LIMIT_ADDR.VAL.value;
        w_mon_cfg.err_flush_watermark = hwif_out.MON_WATERMARK.ERR_FLUSH.value;
    end

    // a bank's count lane, 0 for a bank the build does not have
    function automatic logic [7:0] f_bcnt(input logic [7:0] cnt [NUM_BANKS], input int b);
        return (b < NUM_BANKS) ? cnt[(b < NUM_BANKS) ? b : 0] : 8'd0;
    endfunction

    always_comb begin
        hwif_in = '{default: '0};
        // STATUS.init_done is the only way software can tell bring-up finished
        hwif_in.STATUS.init_done.next                  = init_done_o;
        // the build's DFI gear, read-only
        hwif_in.DFI_PHASE.gear_ratio.next              = 2'(GEAR_RATIO);
        // mode-register shadow decode (cross-check of MR0..MR3.VAL)
        hwif_in.TIMINGS_CL_CWL_WR.CL.next              = 8'(w_cl);
        hwif_in.TIMINGS_CL_CWL_WR.CWL.next             = 8'(w_cwl);
        hwif_in.TIMINGS_CL_CWL_WR.bl_dec.next          = w_bl;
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
        hwif_in.WRLVL_STATUS1.mr_wr.next               = w_mr_wr;
        hwif_in.WRLVL_STATUS1.wrlvl_en.next            = w_wrlvl_en;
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
        // count (PAGE_STATS_HIT - SCHED_STATS_ACT goes negative under a
        // background-close mode, pumice ISSUE-014).
        hwif_in.PAGE_STATS_HIT.VAL.next                = w_stat_page_hit;
        for (int b = 0; b < NUM_BANKS; b++)
            hwif_in.OBS_ROW_HIT[b].ROW_HIT.VAL.next    = w_stat_row_hit[b];
        hwif_in.PAGE_STATS_MISS.VAL.next               = w_stat_page_miss;
        hwif_in.PAGE_STATS_EMPTY.VAL.next              = w_stat_page_empty;
        hwif_in.SCHED_STATS_ACT.VAL.next               = w_stat_act;
        hwif_in.SCHED_STATS_PRE.VAL.next               = w_stat_pre;
        hwif_in.REF_STATS_REF.VAL.next                 = w_stat_ref;
        hwif_in.REF_STATS_REF_BUSY.VAL.next            = w_stat_ref_busy;
        // refresh
        hwif_in.REF_STATS_POSTPONE.VAL.next            = 32'(w_ref_postpone_events);
        hwif_in.REF_STATS_PULLIN.VAL.next              = 32'(w_ref_pullin_events);
        hwif_in.REF_STATUS.ref_pending.next            = w_ref_pending;
        hwif_in.REF_STATUS.drain_remaining.next        = w_ref_drain_remaining;
        hwif_in.REF_STATUS.pullin_credit.next          = w_ref_pullin_credit;
        hwif_in.REF_STATUS.refi_cnt.next               = w_ref_refi_cnt;
        // Capability strap: per-bank refresh exists on LPDDR3 only.
        hwif_in.REF_CTRL.perbank_supported.next        = (w_memtype == MEMTYPE_LPDDR3);
        // store combining
        hwif_in.STORE_STATS_MERGE.VAL.next             = w_stat_merge;
        hwif_in.STORE_STATS_RD_MERGE.VAL.next          = w_stat_rd_merge;
        // per-bank CAM occupancy (scoria TASK-013): 8-bit lane per bank, four
        // banks per register; banks at or above NUM_BANKS read 0. Same clock
        // as the store (aclk), so no crossing; status, timed.
        hwif_in.SCHED_BANK_CNT_RD0.b0.next = f_bcnt(w_bank_cnt_rd, 0);
        hwif_in.SCHED_BANK_CNT_RD0.b1.next = f_bcnt(w_bank_cnt_rd, 1);
        hwif_in.SCHED_BANK_CNT_RD0.b2.next = f_bcnt(w_bank_cnt_rd, 2);
        hwif_in.SCHED_BANK_CNT_RD0.b3.next = f_bcnt(w_bank_cnt_rd, 3);
        hwif_in.SCHED_BANK_CNT_RD1.b0.next = f_bcnt(w_bank_cnt_rd, 4);
        hwif_in.SCHED_BANK_CNT_RD1.b1.next = f_bcnt(w_bank_cnt_rd, 5);
        hwif_in.SCHED_BANK_CNT_RD1.b2.next = f_bcnt(w_bank_cnt_rd, 6);
        hwif_in.SCHED_BANK_CNT_RD1.b3.next = f_bcnt(w_bank_cnt_rd, 7);
        hwif_in.SCHED_BANK_CNT_RD2.b0.next = f_bcnt(w_bank_cnt_rd, 8);
        hwif_in.SCHED_BANK_CNT_RD2.b1.next = f_bcnt(w_bank_cnt_rd, 9);
        hwif_in.SCHED_BANK_CNT_RD2.b2.next = f_bcnt(w_bank_cnt_rd, 10);
        hwif_in.SCHED_BANK_CNT_RD2.b3.next = f_bcnt(w_bank_cnt_rd, 11);
        hwif_in.SCHED_BANK_CNT_RD3.b0.next = f_bcnt(w_bank_cnt_rd, 12);
        hwif_in.SCHED_BANK_CNT_RD3.b1.next = f_bcnt(w_bank_cnt_rd, 13);
        hwif_in.SCHED_BANK_CNT_RD3.b2.next = f_bcnt(w_bank_cnt_rd, 14);
        hwif_in.SCHED_BANK_CNT_RD3.b3.next = f_bcnt(w_bank_cnt_rd, 15);
        hwif_in.SCHED_BANK_CNT_WR0.b0.next = f_bcnt(w_bank_cnt_wr, 0);
        hwif_in.SCHED_BANK_CNT_WR0.b1.next = f_bcnt(w_bank_cnt_wr, 1);
        hwif_in.SCHED_BANK_CNT_WR0.b2.next = f_bcnt(w_bank_cnt_wr, 2);
        hwif_in.SCHED_BANK_CNT_WR0.b3.next = f_bcnt(w_bank_cnt_wr, 3);
        hwif_in.SCHED_BANK_CNT_WR1.b0.next = f_bcnt(w_bank_cnt_wr, 4);
        hwif_in.SCHED_BANK_CNT_WR1.b1.next = f_bcnt(w_bank_cnt_wr, 5);
        hwif_in.SCHED_BANK_CNT_WR1.b2.next = f_bcnt(w_bank_cnt_wr, 6);
        hwif_in.SCHED_BANK_CNT_WR1.b3.next = f_bcnt(w_bank_cnt_wr, 7);
        hwif_in.SCHED_BANK_CNT_WR2.b0.next = f_bcnt(w_bank_cnt_wr, 8);
        hwif_in.SCHED_BANK_CNT_WR2.b1.next = f_bcnt(w_bank_cnt_wr, 9);
        hwif_in.SCHED_BANK_CNT_WR2.b2.next = f_bcnt(w_bank_cnt_wr, 10);
        hwif_in.SCHED_BANK_CNT_WR2.b3.next = f_bcnt(w_bank_cnt_wr, 11);
        hwif_in.SCHED_BANK_CNT_WR3.b0.next = f_bcnt(w_bank_cnt_wr, 12);
        hwif_in.SCHED_BANK_CNT_WR3.b1.next = f_bcnt(w_bank_cnt_wr, 13);
        hwif_in.SCHED_BANK_CNT_WR3.b2.next = f_bcnt(w_bank_cnt_wr, 14);
        hwif_in.SCHED_BANK_CNT_WR3.b3.next = f_bcnt(w_bank_cnt_wr, 15);
        // Ocelus
        hwif_in.MON_ERR_STATUS.REC_COUNT.next          = w_mon_stat.err_rec_count;
        hwif_in.MON_ERR_STATUS.DROPPED.next            = w_mon_stat.dropped_count;
        hwif_in.MON_RD_STATS.ERRORS.next               = w_mon_stat.rd_error_count;
        hwif_in.MON_RD_STATS.COMPLETIONS.next          = w_mon_stat.rd_compl_count;
        hwif_in.MON_WR_STATS.ERRORS.next               = w_mon_stat.wr_error_count;
        hwif_in.MON_WR_STATS.COMPLETIONS.next          = w_mon_stat.wr_compl_count;
        hwif_in.MON_CORE_STATS.ERRORS.next             = w_mon_stat.core_error_count;
    end

    scoria_csr u_csr (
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

    // ---- memtype: 1-bit CSR encoding (0 = DDR3, 1 = LPDDR3) -> family enum ----
    assign w_memtype = (hwif_out.PHY_TIMING.memtype.value == 1'b0) ? MEMTYPE_DDR3 : MEMTYPE_LPDDR3;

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

    // ---- DFI_PHASE.rd_phase / wr_phase / row_phase -> the core's PHW-bit
    // phase, CLAMPED to the build's last phase (never wrapped) ----
    localparam logic [2:0] PHMAX = 3'(DFI_RATE - 1);
    logic [2:0]     w_rd_phase_x, w_wr_phase_x, w_row_phase_x;
    logic [PHW-1:0] w_rd_phase, w_wr_phase, w_row_phase;
    always_comb begin
        w_rd_phase_x  = 3'(hwif_out.DFI_PHASE.rd_phase.value);
        w_wr_phase_x  = 3'(hwif_out.DFI_PHASE.wr_phase.value);
        w_row_phase_x = 3'(hwif_out.DFI_PHASE.row_phase.value);
        w_rd_phase    = PHW'((w_rd_phase_x > PHMAX) ? PHMAX : w_rd_phase_x);
        w_wr_phase    = PHW'((w_wr_phase_x > PHMAX) ? PHMAX : w_wr_phase_x);
        w_row_phase   = PHW'((w_row_phase_x > PHMAX) ? PHMAX : w_row_phase_x);
    end

    // ===================================================================
    // Controller core
    // ===================================================================
    scoria_core #(
        .AXI_ID_WIDTH      (IW),
        .AXI_ADDR_WIDTH    (AW),
        .UW                (UW),
        .NUM_RANKS         (NUM_RANKS),
        .NUM_CS            (NUM_CS),
        .NUM_BANKS         (NUM_BANKS),
        .ROW_WIDTH         (ROW_WIDTH),
        .COL_WIDTH         (COL_WIDTH),
        .DFI_RATE          (DFI_RATE),
        .DRAM_BEAT_WIDTH   (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH (DRAM_DEVICE_WIDTH),
        .DRAM_BL           (DRAM_BL),
        .NUM_ENTRIES       (NUM_ENTRIES),
        .N_SRAM_SLOTS      (N_SRAM_SLOTS),
        .RD_RET_DEPTH      (RD_RET_DEPTH),
        .CMD_DELAY         (CMD_DELAY),
        .SCHED_CORE        (SCHED_CORE),
        .DUAL_ISSUE        (DUAL_ISSUE),
        .FAST_RD_RELEASE   (FAST_RD_RELEASE),
        .RUNTIME_PICK_MODES(RUNTIME_PICK_MODES),
        .AGE_WIDTH        (AGE_WIDTH),
        .ROW_HIT_HELD     (ROW_HIT_HELD),
        .HEAD_HIT_FIRST   (HEAD_HIT_FIRST),
        .HEAD_REC_STORE   (HEAD_REC_STORE),
        .BANK_CAM_DEPTH   (BANK_CAM_DEPTH),
        .BANK_CAM_WR_POOL (BANK_CAM_WR_POOL),
        .HAS_STREAK_CAP   (HAS_STREAK_CAP),
        .RESTART_QUIESCE  (RESTART_QUIESCE),
        .WR_B_AW_ORDER    (WR_B_AW_ORDER),
        .DFI_CMD_FIFO_DEPTH(DFI_CMD_FIFO_DEPTH),
        .DFI_WD_FIFO_DEPTH (DFI_WD_FIFO_DEPTH),
        .DFI_RD_FIFO_DEPTH (DFI_RD_FIFO_DEPTH),
        .HAS_SNARF         (HAS_SNARF),
        .NARROW_EN         (NARROW_EN),
        .WR_MERGE_EN       (WR_MERGE_EN),
        .RD_MERGE_EN       (RD_MERGE_EN),
        .DFI_CDC_EN        (DFI_CDC_EN),
        .HAS_MON           (HAS_MON),
        .MON_ACLK_MHZ      (MON_ACLK_MHZ),
        .MON_UNIT_ID       (MON_UNIT_ID),
        .MON_AGENT_RD      (MON_AGENT_RD),
        .MON_AGENT_WR      (MON_AGENT_WR),
        .MON_AGENT_CORE    (MON_AGENT_CORE),
        .CMD_HISTORY_EN    (CMD_HISTORY_EN),
        .HIST_T_RFC_CORE   (HIST_T_RFC_CORE),
        .HIST_T_RTW_CORE   (HIST_T_RTW_CORE),
        .HIST_T_WTR_CORE   (HIST_T_WTR_CORE)
    ) u_core (
        .aclk                        (aclk),
        .aresetn                     (w_aresetn),
        .dfi_clk                     (dfi_clk),
        .dfi_rstn                    (w_dfi_rstn),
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
        // runtime pick-core knobs (scoria TASK-012)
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
        .dir_starve_i                (hwif_out.SCHED_DIR_STARVE.starve.value),
        .dir_close_i                 (hwif_out.SCHED_DIR_ADAPT.close.value),
        .dir_close_excl_i            (hwif_out.SCHED_DIR_ADAPT.close_excl.value),
        // MC-037
        .fair_bc4_otf_i              (hwif_out.SCHED_FAIR_CFG.bc4_otf.value),
        .fair_en_i                   (hwif_out.SCHED_FAIR_CFG.streak_en.value),
        .fair_cap_i                  (hwif_out.SCHED_FAIR_CFG.streak_cap.value),
        .restart_quiesce_en_i        (hwif_out.CTRL.restart_quiesce_en.value),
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
        .stat_merge_o                (w_stat_merge),
        .stat_rd_merge_o             (w_stat_rd_merge),
        .stat_bank_cnt_wr_o          (w_bank_cnt_wr),
        .stat_bank_cnt_rd_o          (w_bank_cnt_rd),
        .bank_lsb_i                  (hwif_out.ADDR_MAP.bank_lsb.value),
        .hash_en_i                   (hwif_out.ADDR_MAP.hash_en.value),
        .hash_seed_i                 (hwif_out.ADDR_MAP.hash_seed.value),
        .t_rcd_i                     (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRCD.value),
        .t_rp_i                      (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRP.value),
        .t_ras_i                     (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRAS.value),
        .t_rc_i                      (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRC.value),
        .t_wr_i                      (hwif_out.TIMINGS_CL_CWL_WR.tWR.value),
        .t_rtp_i                     (hwif_out.TIMINGS_RTP_RTW.tRTP.value),
        .t_rp_ap_rd_i                (hwif_out.TIMINGS_RP_AP.tRP_AP_RD.value),
        .t_rp_ap_wr_i                (hwif_out.TIMINGS_RP_AP.tRP_AP_WR.value),
        .t_faw_i                     (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tFAW.value),
        .t_rrd_i                     (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tRRD.value),
        .t_wtr_i                     (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tWTR.value),
        .t_rtw_i                     (w_t_rtw_eff),
        .t_ccd_i                     (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tCCD.value),
        .t_refi_i                    (hwif_out.TIMINGS_RFC_REFI.tREFI.value),
        .refi_reload_i               (refi_reload_i),
        .t_rfc_i                     (hwif_out.TIMINGS_RFC_REFI.tRFC.value),
        .refresh_burst_i             (hwif_out.PHY_TIMING.refresh_burst.value),
        .ref_postpone_i              (hwif_out.REF_CTRL.postpone_limit.value),
        .ref_pullin_i                (hwif_out.REF_CTRL.pullin_limit.value),
        .ref_mode_i                  (hwif_out.REF_CTRL.mode.value),
        .ref_trefi_pb_i              (hwif_out.REF_TIMING_PB.trefi_pb.value),
        .ref_trfc_pb_i               (hwif_out.REF_TIMING_PB.trfc_pb.value),
        .ref_elastic_en_i            (hwif_out.REF_CTRL.elastic_en.value),
        .ref_pullin_idle_streak_i    (hwif_out.REF_CTRL.pullin_idle_streak.value),
        .ref_postpone_demand_streak_i(hwif_out.REF_CTRL.postpone_demand_streak.value),
        .ref_tcr_en_i                (hwif_out.REF_CTRL.tcr_en.value),
        .ref_trefi_derate_i          (hwif_out.REF_CTRL.trefi_derate.value),
        .ref_pending_o               (w_ref_pending),
        .obs_ref_refi_cnt_o          (w_ref_refi_cnt),
        .obs_ref_drain_remaining_o   (w_ref_drain_remaining),
        .obs_ref_grants_total_o      (),
        .obs_ref_pullin_credit_o     (w_ref_pullin_credit),
        .obs_ref_postpone_events_o   (w_ref_postpone_events),
        .obs_ref_pullin_events_o     (w_ref_pullin_events),
        .t_init_wait_i               (hwif_out.INIT_TIMING0.t_init_wait.value),
        .t_dll_wait_i                (hwif_out.INIT_TIMING0.t_dll_wait.value),
        .t_mrd_wait_i                (hwif_out.INIT_TIMING1.t_mrd_wait.value),
        .t_rp_wait_i                 (hwif_out.INIT_TIMING1.t_rp_wait.value),
        .t_rfc_wait_i                (hwif_out.INIT_TIMING1.t_rfc_wait.value),
        .t_xpr_wait_i                (hwif_out.INIT_TIMING2.t_xpr_wait.value),
        .t_zqinit_wait_i             (hwif_out.INIT_TIMING2.t_zqinit_wait.value),
        .mr0_i                       (hwif_out.MR0.VAL.value),
        .mr1_i                       (hwif_out.MR1.VAL.value),
        .mr2_i                       (hwif_out.MR2.VAL.value),
        .mr3_i                       (hwif_out.MR3.VAL.value),
        .init_restart_i              (hwif_out.CTRL.init_force_restart.value),
        .mr_wr_o                     (w_mr_wr),
        .wrlvl_en_o                  (w_wrlvl_en),
        .cl_o                        (w_cl),
        .cwl_o                       (w_cwl),
        .bl_o                        (w_bl),
        .init_done_o                 (init_done_o),
        .zq_enable_i                 (hwif_out.ZQ_CFG.zq_enable.value),
        .zq_interval_i               (hwif_out.ZQ_INTERVAL.zq_interval.value),
        .t_zqcs_i                    (hwif_out.ZQ_CFG.t_zqcs.value),
        .zq_placement_i              (hwif_out.ZQ_CFG.placement.value),
        .zq_overdue_max_i            (hwif_out.ZQ_CFG.overdue_max.value),
        .zq_busy_o                   (w_zq_busy),
        .zq_total_o                  (w_zq_total),
        .zq_interval_cnt_o           (w_zq_interval_cnt),
        .zq_overdue_o                (w_zq_overdue),
        // wrlvl_strobe is a singlepulse field: .value IS the one-cycle pulse
        .wrlvl_strobe_i              (hwif_out.WRLVL_CFG.wrlvl_strobe.value),
        .wrlvl_cs_sel_i              (hwif_out.WRLVL_CFG.wrlvl_cs_sel.value),
        .t_wldqsen_i                 (hwif_out.WRLVL_TIMING0.t_wldqsen.value),
        .t_wlmrd_i                   (hwif_out.WRLVL_TIMING0.t_wlmrd.value),
        .t_wlmrd_max_i               (hwif_out.WRLVL_TIMING1.t_wlmrd_max.value),
        .t_wlo_i                     (hwif_out.WRLVL_TIMING1.t_wlo.value),
        .t_wloe_i                    (hwif_out.WRLVL_TIMING2.t_wloe.value),
        .wrlvl_result_valid_o        (w_wl_result_valid),
        .wrlvl_result_o              (w_wl_result),
        .wrlvl_attempts_o            (w_wl_attempts),
        .wrlvl_flips_o               (w_wl_flips),
        .wrlvl_timeout_o             (w_wl_timeout),
        .wrlvl_ever_done_o           (w_wl_ever_done),
        .wrlvl_state_o               (w_wl_state),
        .rd_phase_i                  (w_rd_phase),
        .wr_phase_i                  (w_wr_phase),
        .row_phase_i                 (w_row_phase),
        .t_phy_wrlat_i               (hwif_out.PHY_TIMING.t_phy_wrlat.value),
        .t_rddata_en_i               (hwif_out.PHY_TIMING.t_rddata_en.value),
        .t_phy_wrdata_i              (hwif_out.PHY_TIMING.t_phy_wrdata.value),
        .odt_static_i                (hwif_out.PHY_TIMING.odt_static.value),
        .gear_i                      (2'(GEAR_RATIO)),
        .bl_i                        (hwif_out.DFI_PHASE.bl.value),
        .mon_cfg_i                   (w_mon_cfg),
        .mon_stat_o                  (w_mon_stat),
        .mon_irq_o                   (mon_irq_o),
        .m_axil_mon_awvalid          (m_axil_mon_awvalid),
        .m_axil_mon_awready          (m_axil_mon_awready),
        .m_axil_mon_awaddr           (m_axil_mon_awaddr),
        .m_axil_mon_awprot           (m_axil_mon_awprot),
        .m_axil_mon_wvalid           (m_axil_mon_wvalid),
        .m_axil_mon_wready           (m_axil_mon_wready),
        .m_axil_mon_wdata            (m_axil_mon_wdata),
        .m_axil_mon_wstrb            (m_axil_mon_wstrb),
        .m_axil_mon_bvalid           (m_axil_mon_bvalid),
        .m_axil_mon_bready           (m_axil_mon_bready),
        .m_axil_mon_bresp            (m_axil_mon_bresp),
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
        .dfi_cas_n_o                 (dfi_cas_n_o),
        .dfi_ras_n_o                 (dfi_ras_n_o),
        .dfi_we_n_o                  (dfi_we_n_o),
        .dfi_cs_n_o                  (dfi_cs_n_o),
        .dfi_odt_o                   (dfi_odt_o),
        .dfi_cke_o                   (dfi_cke_o),
        .dfi_reset_n_o               (dfi_reset_n_o),
        .dfi_wrdata_o                (dfi_wrdata_o),
        .dfi_wrdata_en_o             (dfi_wrdata_en_o),
        .dfi_wrdata_mask_o           (dfi_wrdata_mask_o),
        .dfi_rddata_en_o             (dfi_rddata_en_o),
        .dfi_wrdata_cs_n_o           (dfi_wrdata_cs_n_o),
        .dfi_rddata_cs_n_o           (dfi_rddata_cs_n_o),
        .dfi_rddata_i                (dfi_rddata_i),
        .dfi_rddata_valid_i          (dfi_rddata_valid_i),
        .dfi_init_start_o            (dfi_init_start_o),
        .dfi_init_complete_i         (dfi_init_complete_i),
        .dfi_phylvl_req_cs_n_o       (dfi_phylvl_req_cs_n_o),
        .dfi_phylvl_ack_cs_n_i       (dfi_phylvl_ack_cs_n_i),
        .dfi_phy_wrlvl_cs_n_o        (dfi_phy_wrlvl_cs_n_o),
        .dfi_wrlvl_strobe_o          (dfi_wrlvl_strobe_o),
        .dfi_prime_dq_i              (dfi_prime_dq_i)
    );

endmodule : scoria_top

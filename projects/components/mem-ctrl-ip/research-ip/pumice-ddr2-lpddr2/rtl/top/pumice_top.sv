// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: pumice_top
// Purpose: The rearchitected pumice controller top: pumice_core (the record
//          plane, init, scheduler, training, DFI 2.1 and Ocelus planes) +
//          the PeakRDL-generated pumice_csr register block. Config is driven
//          BY-NAME from the CSR (hwif_out.*) — no config ports — so software
//          programs timings/phases/policy via the register bus. Presents the
//          register cpuif, host AXI, and the DFI 2.1 pin bus.
//
// Documentation: rtl/macro/pumice_csr.rdl (register map)
`timescale 1ns / 1ps

module pumice_top
    import pumice_pkg::*;
    import mc_common_pkg::*;   // Vivado: pkg export of the family symbols is not honored; import explicitly
#(
    // the scheduler settings (CFG_*): one file per controller, see its header
`include "pumice_sched_cfg.svh"
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int NUM_RANKS      = 1,
    parameter int NUM_BANKS      = 8,
    parameter int ROW_WIDTH      = 14,
    parameter int COL_WIDTH      = 10,
    parameter int DFI_RATE       = 2,
    parameter int DRAM_BEAT_WIDTH = 64,
    parameter int DRAM_DEVICE_WIDTH = DRAM_BEAT_WIDTH,  // physical device word (x16 => 16)
    parameter int DRAM_BL             = 8,
    parameter int NUM_ENTRIES    = CFG_NUM_ENTRIES,   // per direction; 16 since 2026-11-30 (memory-controllers MC-031; MC-015 sized it, granite's SKU since 11-16)
    // REC_MAX_BURSTS: the record store's longest record in DRAM bursts
    // (mc_axi4_plane, mc_store_cam; MC-043 width ruling 2026-12-11). Longer AXI bursts
    // are cut into more records, so this only sizes counters. 255 = the
    // longest burst the host side issues at the shipping geometry.
    parameter int REC_MAX_BURSTS = 255,
    parameter int N_SRAM_SLOTS   = NUM_ENTRIES,
    parameter int RD_RET_DEPTH   = 32,   // read bursts in flight, issue to R (the axi4-plane's return FIFO), power of 2
    parameter int AGG_DEPTH      = 0,    // MC-044 aggregation CAM entries per direction (0 = not built)
    parameter bit RD_ISS_PIPE    = 1'b0, // MC-048 registered read head-record lookup (0 = c31)
    parameter bit RD_RET_BYPASS  = 1'b0,  // retired for pumice (MC-043): an option of mc_rd_return_ring, which pumice does not build (RD_RETURN_RING 0); pumice_core requires 0
    parameter bit RD_RET_FALLTHRU = 1'b0, // retired (MC-043): as RD_RET_BYPASS; must be 0
    parameter int CMD_DELAY      = 0,    // command release delay (aclk); 0 = auto: 5 + 2*BURST_WORDS (WR data must lead)
    parameter int CMD_HISTORY_EN = 0,  // DV: arm the scheduler's history scoreboard
    parameter int SCHED_CORE     = 1,  // mc_common_pkg MC_SCHED_*: must be 1 = BANK_PICK (pumice_core $errors otherwise; the FR-FCFS core is retired for pumice, MC-043)
    // pumice TASK-063: the head-record CAM store configuration (pumice_core
    // HEAD_REC_STORE; forces BANK_PICK) and its CAM lookups; the store's
    // per-bank counts read through SCHED_BANK_CNT_*. Since MC-043 pumice_core
    // requires HEAD_REC_STORE 1 and BANK_CAM_DEPTH 0 (the per-bank CAM store,
    // MC-034, is retired for pumice).
    parameter bit HEAD_REC_STORE = (SCHED_CORE == 1),
    parameter logic [mc_common_pkg::MC_LU_N-1:0] CAM_LOOKUP = mc_common_pkg::MC_LU_N'(CFG_CAM_LOOKUP),
    parameter int BANK_CAM_DEPTH = 0,
    parameter bit CLOSE_ON_DRAIN = CFG_CLOSE_ON_DRAIN, // last same-row column carries auto-precharge (pumice_core; TASK-044)
    parameter bit RESTART_QUIESCE = CFG_RESTART_QUIESCE, // build the quiescing runtime restart (pumice_core; memory-controllers MC-041); runtime CTRL.restart_quiesce_en (reset off). 0 = not built
    parameter bit DUAL_ISSUE     = CFG_DUAL_ISSUE, // the scheduler's row lane (pumice_core; TASK-047); built by default since 2026-11-27, runtime SCHED_POLICY.dual_issue (resets on since 2026-12-17)
    parameter bit FAST_RD_RELEASE = CFG_FAST_RD_RELEASE, // build the fast release (pumice_core); runtime enable SCHED_POLICY.fast_rd_release, reset ON (since 2026-11-07, after the pumice BUG-033 fix)
    parameter bit FAST_REARM_SPAN = CFG_FAST_REARM_SPAN, // build the span re-arm (pumice_core; BUG-009); runtime select SCHED_POLICY.fast_rearm_span, reset ON (since 2026-12-09)
    parameter bit HAS_LPDDR2     = 1'b1, // LPDDR2 training plane built (0 = DDR2-only build)
    parameter bit DFI_CDC_EN     = 1'b1, // 0 = aclk and dfi_clk are one clock: no DFI crossing
    // FPGA SKU knobs (pumice_core; memory-controllers MC-006): combiners,
    // snarf and the narrow pack. All default 0 (the FPGA SKU), and since
    // MC-043 pumice_core rejects 1 on every one: the record store builds none.
    parameter bit WR_MERGE_EN    = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; 1 is an elaboration error since MC-043 (not built on the record store)
    parameter bit RD_MERGE_EN    = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; 1 is an elaboration error since MC-043 (not built on the record store)
    parameter bit HAS_SNARF      = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; 1 is an elaboration error since MC-043 (not built on the record store)
    parameter bit RD_PER_ID      = !HAS_SNARF, // must be 1 (MC-043): R interleaves ids, one id's bursts in AR order (the axi4-plane's return FIFO, RD_RETURN_RING 0, answers in issue order)
    parameter bit NARROW_EN      = 1'b0, // 0 = the FPGA SKU, THE configuration since 2026-11-08; 1 is an elaboration error since MC-043 (not built on the record store)
    // performance counters (PERF_* CSRs); 0 = not built, the registers read 0
    parameter bit PUMICE_PERF_CNT = 1'b0,
    parameter bit RUNTIME_PICK_MODES = CFG_RUNTIME_PICK_MODES, // feeds only the retired FR-FCFS core's SCHED_POLICY pick knobs (MC-009 c): inert on BANK_PICK
    parameter int HIST_T_RFC_CORE = 0,   // DV: DFI-WIRE checker windows; the
    parameter int HIST_T_RTW_CORE = 0,   // scheduler-side checker is blind to
    parameter int HIST_T_WTR_CORE = 0,   // spacing changed below its own output

    // Ocelus observability (mc_ocelus_plane in the core; MON_* CSRs at 0x200)
    parameter bit          HAS_MON        = 1'b0,
    parameter int          MON_ACLK_MHZ   = 100,
    parameter logic [7:0]  MON_UNIT_ID    = 8'h20,
    parameter logic [15:0] MON_AGENT_RD   = 16'h0010,
    parameter logic [15:0] MON_AGENT_WR   = 16'h0011,
    parameter logic [15:0] MON_AGENT_CORE = 16'h0012,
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

    // ---- Ocelus packet writer (HAS_MON; idle when 0) ----
    output logic           mon_irq_o,          // one pulse per error record landed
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
    // ---- host AXI4 ----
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
    input  logic           s_axi_rready,

    // ---- DFI 2.1 pin bus ----
    output logic [DFI_ADDR_BUS_W-1:0]  dfi_address_o,
    output logic [DFI_BANK_BUS_W-1:0]  dfi_bank_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_cas_n_o, dfi_ras_n_o, dfi_we_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cs_n_o, dfi_odt_o,
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i
);

    // the build's DFI gear: DFI_PHASE.gear_ratio reports it (read-only) and
    // the DFI plane runs at it (CSR reset ruling 2026-12-17)
    localparam int GEAR_RATIO = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 0;

    // ---- CSR register block (PeakRDL) ----
    pumice_csr_pkg::pumice_csr__in_t  hwif_in;
    pumice_csr_pkg::pumice_csr__out_t hwif_out;
    // Config decoded from hwif_out (assigned below the CSR instance); declared
    // here because the CSR hookup reads w_memtype first (pumice BUG-038).
    memtype_e         w_memtype;
    page_policy_e     w_page_policy;
    // hwif_in: everything defaults to 0 (unwired status/obs readback), the
    // live telemetry members are assigned below. always_comb so members can
    // be overridden without a second driver on the struct.
    logic [31:0] w_stall_bp, w_stall_refresh, w_stall_turnaround, w_stall_tccd, w_stall_actlimit, w_stall_banktimer, w_stall_noreq;
    logic [31:0] w_stat_page_hit, w_stat_page_miss, w_stat_page_empty;
    logic [31:0] w_stat_row_hit [NUM_BANKS];   // per-bank row hits (BUG-020)
    logic [31:0] w_stat_act, w_stat_pre, w_stat_ref;
    logic [31:0] w_stat_ref_busy;   // TASK-012: REFs with work pending
    logic [31:0] w_stat_merge;      // TASK-060: write merges in the wr CAM
    logic [31:0] w_stat_rd_merge;   // TASK-060: read merges in the rd CAM
    mc_perf_stat_t w_perf;           // PUMICE_PERF_CNT shadows ('0 when not built)
    logic [7:0]  w_bank_cnt_wr [NUM_BANKS];   // TASK-063: per-bank CAM entries
    logic [7:0]  w_bank_cnt_rd [NUM_BANKS];

    // a bank's count lane, 0 for a bank the build does not have
    function automatic logic [7:0] f_bcnt(input logic [7:0] cnt [NUM_BANKS], input int b);
        return (b < NUM_BANKS) ? cnt[(b < NUM_BANKS) ? b : 0] : 8'd0;
    endfunction

    // ---- Ocelus: MON_* CSRs -> the core's config struct, status back ----
    mc_common_pkg::mc_mon_cfg_t  w_mon_cfg;
    mc_common_pkg::mc_mon_stat_t w_mon_stat;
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
    // training plane status
    logic [DFI_DATA_WIDTH-1:0] w_mrr32_data, w_mrr40_data;
    logic                      w_cal_busy, w_cal_done, w_cal_err;
    logic                      w_zq_busy, w_zq_overdue;
    logic [15:0]               w_zqcs_total;
    always_comb begin
        hwif_in = '{default: '0};
        hwif_in.STALL_BP.VAL.next  = w_stall_bp;
        hwif_in.STALL_REFRESH.VAL.next = w_stall_refresh;
        hwif_in.STALL_TURNAROUND.VAL.next = w_stall_turnaround;
        hwif_in.STALL_TCCD.VAL.next = w_stall_tccd;
        hwif_in.STALL_ACTLIMIT.VAL.next = w_stall_actlimit;
        hwif_in.STALL_BANKTIMER.VAL.next = w_stall_banktimer;
        hwif_in.STALL_NOREQ.VAL.next = w_stall_noreq;
        hwif_in.PAGE_STATS_HIT.VAL.next    = w_stat_page_hit;
        hwif_in.STORE_STATS_MERGE.VAL.next = w_stat_merge;
        hwif_in.STORE_STATS_RD_MERGE.VAL.next = w_stat_rd_merge;
        // performance counters: the snapped shadows (all 0 when not built)
        hwif_in.PERF_INFO.built.next          = PUMICE_PERF_CNT;
        // the build's DFI gear, read-only (CSR reset ruling 2026-12-17)
        hwif_in.DFI_PHASE.gear_ratio.next     = 2'(GEAR_RATIO);
        hwif_in.PERF_CYCLES_LO.VAL.next       = w_perf.cycles[31:0];
        hwif_in.PERF_CYCLES_HI.VAL.next       = w_perf.cycles[47:32];
        hwif_in.PERF_CMD_RD.VAL.next          = w_perf.cmd_rd;
        hwif_in.PERF_CMD_RDA.VAL.next         = w_perf.cmd_rda;
        hwif_in.PERF_CMD_WR.VAL.next          = w_perf.cmd_wr;
        hwif_in.PERF_CMD_WRA.VAL.next         = w_perf.cmd_wra;
        hwif_in.PERF_CMD_ACT.VAL.next         = w_perf.cmd_act;
        hwif_in.PERF_CMD_PRE.VAL.next         = w_perf.cmd_pre;
        hwif_in.PERF_ROW_HIT.VAL.next         = w_perf.row_hit;
        hwif_in.PERF_ROW_EMPTY.VAL.next       = w_perf.row_empty;
        hwif_in.PERF_ROW_CONFLICT.VAL.next    = w_perf.row_conflict;
        hwif_in.PERF_AR_STALL.VAL.next        = w_perf.ar_stall;
        hwif_in.PERF_RDQ_OCC_SUM_LO.VAL.next  = w_perf.rdq_occ_sum[31:0];
        hwif_in.PERF_RDQ_OCC_SUM_HI.VAL.next  = w_perf.rdq_occ_sum[47:32];
        hwif_in.PERF_RDQ_OCC_MAX.VAL.next     = w_perf.rdq_occ_max;
        hwif_in.PERF_RD_LAT_SUM_LO.VAL.next   = w_perf.rd_lat_sum[31:0];
        hwif_in.PERF_RD_LAT_SUM_HI.VAL.next   = w_perf.rd_lat_sum[47:32];
        hwif_in.PERF_RD_LAT_CNT.VAL.next      = w_perf.rd_lat_cnt;
        // per-bank CAM occupancy (pumice TASK-063): 8-bit lane per bank, four
        // banks per register; banks at or above NUM_BANKS read 0. Same clock
        // as the store (aclk): no crossing. Status, timed.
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
        hwif_in.MON_ERR_STATUS.REC_COUNT.next  = w_mon_stat.err_rec_count;
        hwif_in.MON_ERR_STATUS.DROPPED.next    = w_mon_stat.dropped_count;
        hwif_in.MON_RD_STATS.ERRORS.next       = w_mon_stat.rd_error_count;
        hwif_in.MON_RD_STATS.COMPLETIONS.next  = w_mon_stat.rd_compl_count;
        hwif_in.MON_WR_STATS.ERRORS.next       = w_mon_stat.wr_error_count;
        hwif_in.MON_WR_STATS.COMPLETIONS.next  = w_mon_stat.wr_compl_count;
        hwif_in.MON_CORE_STATS.ERRORS.next     = w_mon_stat.core_error_count;
        // Per-bank row hits. These were in the register map, in the MAS and
        // in the generated docs with NOTHING driving them -- pumice_top had
        // zero hwif_in.OBS_* assignments, so all 35 OBS_* registers read 0
        // forever and a 99.4%-row-hit board workload reported no hits at all
        // (pumice BUG-020). These eight are the group worth keeping: they are
        // the only SOUND row-hit count, because the documented
        // `hits = col_ops - ACT` derivation goes negative under a
        // background-close mode (pumice ISSUE-014).
        for (int b = 0; b < NUM_BANKS; b++)
            hwif_in.OBS_ROW_HIT[b].ROW_HIT.VAL.next = w_stat_row_hit[b];
        hwif_in.PAGE_STATS_MISS.VAL.next   = w_stat_page_miss;
        hwif_in.PAGE_STATS_EMPTY.VAL.next  = w_stat_page_empty;
        hwif_in.SCHED_STATS_ACT.VAL.next   = w_stat_act;
        hwif_in.SCHED_STATS_PRE.VAL.next   = w_stat_pre;
        hwif_in.REF_STATS_REF.VAL.next     = w_stat_ref;
        hwif_in.REF_STATS_REF_BUSY.VAL.next = w_stat_ref_busy;
        // Training plane status (LPDDR2 calibration)
        for (int b = 0; b < (DFI_DATA_WIDTH / 32); b++) begin
            hwif_in.CAL_MRR32_DATA[b].VAL.VAL.next = w_mrr32_data[b*32 +: 32];
            hwif_in.CAL_MRR40_DATA[b].VAL.VAL.next = w_mrr40_data[b*32 +: 32];
        end
        hwif_in.CAL_STATUS.zq_busy.next     = w_zq_busy;
        hwif_in.CAL_STATUS.cal_busy.next    = w_cal_busy;
        hwif_in.CAL_STATUS.cal_done.next    = w_cal_done;
        hwif_in.CAL_STATUS.cal_err.next     = w_cal_err;
        hwif_in.CAL_STATUS.zq_overdue.next  = w_zq_overdue;
        hwif_in.CAL_STATUS.zqcs_total.next  = w_zqcs_total;
        // Init status. STATUS.init_done is the ONLY way software can tell
        // that bring-up finished -- and it was never driven, so it read 0
        // forever while the sequencer sat in S_DONE with init_done_o = 1.
        // Every host and testbench that polls STATUS for init_done hung
        // until its timeout.
        hwif_in.STATUS.init_done.next      = init_done_o;
        // Capability strap: per-bank refresh exists on LPDDR2 only (DDR2 has
        // no REFpb command). Software reads this before selecting mode 2.
        hwif_in.REF_CTRL.perbank_supported.next =
            (w_memtype == MEMTYPE_LPDDR2);
    end

    pumice_csr u_csr (
        .clk                 (aclk),
        .rst                 (~aresetn),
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

    // ---- config from CSR (by-name hwif_out) ----
    // Legacy CSR values map onto the family memtype_e (mc_common_pkg, doc 01
    // Table 1.0): the PHY_TIMING.memtype field keeps its 1-bit 0=DDR2 /
    // 1=LPDDR2 encoding (zero-CSR-visible-change ruling, see common-ip/docs/
    // mc_common_pkg_knobs.md); LPDDR2 is 3'b100 in the family enum, so the
    // raw cast would have aliased it to MEMTYPE_DDR3.
    assign w_memtype     = (hwif_out.PHY_TIMING.memtype.value == 1'b0)
                           ? MEMTYPE_DDR2 : MEMTYPE_LPDDR2;
    // REFRESH_TUNING.page_policy_or uses the SOFTWARE encoding (0=use build
    // default, 1=OPEN, 2=CLOSE, 3=HYBRID) while page_policy_e is OPEN=0/
    // CLOSE=1/HYBRID=2. The old raw cast made software-OPEN run CLOSE and
    // software-CLOSE run HYBRID — the entire open_page/reorder config-axis
    // corruption keyed off this (issue #42).
    localparam page_policy_e PAGE_POLICY_BUILD_DEFAULT = PAGE_POLICY_OPEN;
    always_comb begin
        unique case (hwif_out.REFRESH_TUNING.page_policy_or.value)
            2'd1:    w_page_policy = PAGE_POLICY_OPEN;
            2'd2:    w_page_policy = PAGE_POLICY_CLOSE;
            // 2'd3 was HYBRID -- retired; maps to build default. The adaptive
            // policies are PAGE_POLICY_CFG.policy_mode, not this legacy knob.
            default: w_page_policy = PAGE_POLICY_BUILD_DEFAULT;  // 0/3 = build default
        endcase
    end


    // ---- tRTW FLOOR: a read owns DQ until its capture window closes --------
    //
    // pumice BUG-014 (was PUMICE-037). tRTW is nominally the JEDEC read-to-write turnaround, and a
    // host that derives it from JESD79-2 alone gets a DRAM-internal number
    // that says nothing about how long the PHY keeps returning data. On the
    // Nexys A7 that produced tRTW=3 while the read was still on DQ, and an ILA
    // decode of the failing config found every one of 49 write-into-read
    // overlaps sitting EXACTLY 13 cycles after the most recent RD command --
    // none of them violating the programmed tRTW. The timing was being obeyed;
    // the NUMBER described a window that had already closed.
    //
    // This floors tRTW at the read window pumice itself owns: a read's capture
    // runs [t_rddata_en, t_rddata_en + RD_EN_CYC - 1] and a write drives DQ
    // t_phy_wrlat after its command, so a write issued closer than
    //     t_rddata_en + RD_EN_CYC - t_phy_wrlat
    // lands inside pumice's own read window. Programming tRTW below that is
    // never correct, so the RTL refuses to honour it.
    //
    // LIMIT, stated because it matters: this floor covers only what pumice can
    // SEE. Any read-path delay added OUTSIDE the controller is invisible here
    // -- on this board ddr2_char_harness realigns dfi_rddata to the late
    // a7ddrphy valid via its own DFI_TUNING.rddata_delay (7), which pushes true
    // DQ occupancy to ~13-14 and is a harness CSR, not a pumice one. Covering
    // that remains the integrator's contract: tRTW must include the PHY's
    // read-data return latency. The floor stops the grossly-wrong case; it
    // cannot stop the subtly-wrong one.
    localparam int RD_EN_CYC_TOP = (DRAM_BL + DFI_RATE - 1) / DFI_RATE;
    // 9-bit sum, clamped to [0, 255]: a t_phy_wrlat above the read window
    // gives floor 0 (it used to wrap to a floor near 255).
    logic [8:0] w_t_rtw_floor_raw;
    logic [7:0] w_t_rtw_floor, w_t_rtw_eff;
    always_comb begin
        w_t_rtw_floor_raw = 9'(hwif_out.PHY_TIMING.t_rddata_en.value) + 9'(RD_EN_CYC_TOP);
        if (w_t_rtw_floor_raw <= 9'(hwif_out.PHY_TIMING.t_phy_wrlat.value))
            w_t_rtw_floor = 8'd0;
        else if ((w_t_rtw_floor_raw - 9'(hwif_out.PHY_TIMING.t_phy_wrlat.value)) > 9'd255)
            w_t_rtw_floor = 8'd255;
        else
            w_t_rtw_floor = 8'(w_t_rtw_floor_raw - 9'(hwif_out.PHY_TIMING.t_phy_wrlat.value));
    end
    assign w_t_rtw_eff   = (8'(hwif_out.TIMINGS_RTP_RTW.tRTW.value) > w_t_rtw_floor)
                         ?  8'(hwif_out.TIMINGS_RTP_RTW.tRTW.value)
                         :  w_t_rtw_floor;

    pumice_core #(
        .AXI_ID_WIDTH     (IW),
        .AXI_ADDR_WIDTH   (AW),
        .NUM_RANKS        (NUM_RANKS),
        .NUM_BANKS        (NUM_BANKS),
        .ROW_WIDTH        (ROW_WIDTH),
        .COL_WIDTH        (COL_WIDTH),
        .DFI_RATE         (DFI_RATE),
        .DRAM_BEAT_WIDTH  (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH(DRAM_DEVICE_WIDTH),
        .DRAM_BL               (DRAM_BL),
        .NUM_ENTRIES      (NUM_ENTRIES),
        .REC_MAX_BURSTS   (REC_MAX_BURSTS),
        .N_SRAM_SLOTS     (N_SRAM_SLOTS),
        .RD_RET_DEPTH     (RD_RET_DEPTH),
        .AGG_DEPTH        (AGG_DEPTH),
        .RD_ISS_PIPE      (RD_ISS_PIPE),
        .RD_PER_ID        (RD_PER_ID),
        .RD_RET_BYPASS    (RD_RET_BYPASS),
        .RD_RET_FALLTHRU  (RD_RET_FALLTHRU),
        .CMD_DELAY        (CMD_DELAY),
        .CMD_HISTORY_EN   (CMD_HISTORY_EN),
        .SCHED_CORE       (SCHED_CORE),
        .HEAD_REC_STORE   (HEAD_REC_STORE),
        .CAM_LOOKUP       (CAM_LOOKUP),
        .BANK_CAM_DEPTH   (BANK_CAM_DEPTH),
        .CLOSE_ON_DRAIN   (CLOSE_ON_DRAIN),
        .DUAL_ISSUE       (DUAL_ISSUE),
        .RESTART_QUIESCE  (RESTART_QUIESCE),
        .FAST_RD_RELEASE  (FAST_RD_RELEASE),
        .FAST_REARM_SPAN  (FAST_REARM_SPAN),
        .HAS_LPDDR2       (HAS_LPDDR2),
        .DFI_CDC_EN       (DFI_CDC_EN),
        .WR_MERGE_EN      (WR_MERGE_EN),
        .RD_MERGE_EN      (RD_MERGE_EN),
        .HAS_SNARF        (HAS_SNARF),
        .NARROW_EN        (NARROW_EN),
        .PUMICE_PERF_CNT  (PUMICE_PERF_CNT),
        .RUNTIME_PICK_MODES(RUNTIME_PICK_MODES),
        .HAS_MON           (HAS_MON),
        .MON_ACLK_MHZ      (MON_ACLK_MHZ),
        .MON_UNIT_ID       (MON_UNIT_ID),
        .MON_AGENT_RD      (MON_AGENT_RD),
        .MON_AGENT_WR      (MON_AGENT_WR),
        .MON_AGENT_CORE    (MON_AGENT_CORE),
        .HIST_T_RFC_CORE  (HIST_T_RFC_CORE),
        .HIST_T_RTW_CORE  (HIST_T_RTW_CORE),
        .HIST_T_WTR_CORE  (HIST_T_WTR_CORE)
    ) u_core (
        .aclk               (aclk),
        .aresetn            (aresetn),
        .dfi_clk            (dfi_clk),
        .dfi_rstn           (dfi_rstn),
        .memtype_i          (w_memtype),
        .page_policy_i      (w_page_policy),
        .page_mode_i        (hwif_out.PAGE_POLICY_CFG.policy_mode.value),
        .page_tr_init_i     (hwif_out.PAGE_TIMEOUT_CFG.tr_init.value),
        .sched_order_mode_i (hwif_out.SCHED_POLICY.order_mode.value),
        .sched_row_sel_i    (hwif_out.SCHED_POLICY.row_sel.value),
        .sched_col_sel_i    (hwif_out.SCHED_POLICY.col_sel.value),
        .sched_access_pref_i(hwif_out.SCHED_POLICY.access_pref.value),
        .sched_wr_high_wm_i (hwif_out.SCHED_WR_WM.wr_high_wm.value),
        .sched_wr_batch_max_i (hwif_out.SCHED_WR_WM.wr_batch_max.value),
        .sched_wr_low_wm_i  (hwif_out.SCHED_WR_WM.wr_low_wm.value),
        .sched_prio_sub_i   (hwif_out.SCHED_POLICY.prio_sub.value),
        .sched_qos_en_i     (hwif_out.SCHED_POLICY.qos_en.value),
        .sched_age_thresh_i (hwif_out.SCHED_POLICY.age_thresh.value),
        .stall_bp_o        (w_stall_bp),
        .stall_refresh_o        (w_stall_refresh),
        .stall_turnaround_o        (w_stall_turnaround),
        .stall_tccd_o        (w_stall_tccd),
        .stall_actlimit_o        (w_stall_actlimit),
        .stall_banktimer_o        (w_stall_banktimer),
        .stall_noreq_o        (w_stall_noreq),
        .stat_page_hit_o    (w_stat_page_hit),
        .stat_row_hit_o     (w_stat_row_hit),
        .stat_page_miss_o   (w_stat_page_miss),
        .stat_page_empty_o  (w_stat_page_empty),
        .stat_act_o         (w_stat_act),
        .stat_pre_o         (w_stat_pre),
        .stat_ref_o         (w_stat_ref),
        .stat_ref_busy_o    (w_stat_ref_busy),
        .stat_merge_o       (w_stat_merge),
        .stat_rd_merge_o    (w_stat_rd_merge),
        .agg_enable_i       (hwif_out.AGG.enable.value),
        .agg_age_i          (hwif_out.AGG.age.value),
        .agg_bypass_thresh_i(hwif_out.AGG.bypass_thresh.value),
        .agg_idle_i         (hwif_out.AGG.idle.value),
        .perf_snap_i        (hwif_out.PERF_CTRL.snap.value),
        .perf_stat_o        (w_perf),
        .stat_bank_cnt_wr_o (w_bank_cnt_wr),
        .stat_bank_cnt_rd_o (w_bank_cnt_rd),
        // pumice TASK-063: the adaptive read / write switch (HEAD_REC_STORE)
        .fair_en_i          (hwif_out.SCHED_FAIR_CFG.streak_en.value),   // MC-037 streak cap (MC-043: always built)
        .fair_cap_i         (hwif_out.SCHED_FAIR_CFG.streak_cap.value),
        .dir_adapt_en_i     (hwif_out.SCHED_DIR_ADAPT.en.value),
        .dir_wr_hi_i        (hwif_out.SCHED_DIR_ADAPT.wr_hi.value),
        .dir_wr_lo_i        (hwif_out.SCHED_DIR_ADAPT.wr_lo.value),
        .dir_idle_i         (hwif_out.SCHED_DIR_ADAPT.idle.value),
        .dir_starve_i       (hwif_out.SCHED_DIR_STARVE.starve.value),
        .dir_close_i        (hwif_out.SCHED_DIR_ADAPT.close.value),
        .dir_close_excl_i   (hwif_out.SCHED_DIR_ADAPT.close_excl.value),
        .bank_lsb_i         (hwif_out.ADDR_MAP.bank_lsb.value),
        .hash_en_i          (hwif_out.ADDR_MAP.hash_en.value),
        .hash_seed_i        (hwif_out.ADDR_MAP.hash_seed.value),
        .t_rcd_i            (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRCD.value),
        .t_rp_i             (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRP.value),
        .t_rp_ap_rd_i       (hwif_out.TIMINGS_RP_AP.tRP_AP_RD.value),
        .t_rp_ap_wr_i       (hwif_out.TIMINGS_RP_AP.tRP_AP_WR.value),
        .t_ras_i            (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRAS.value),
        .t_rc_i             (hwif_out.TIMINGS_RC_RCD_RP_RAS.tRC.value),
        .t_wr_i             (hwif_out.TIMINGS_CL_CWL_WR.tWR.value),
        .t_rtp_i            (hwif_out.TIMINGS_RTP_RTW.tRTP.value),
        .t_faw_i            (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tFAW.value),
        .t_rrd_i            (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tRRD.value),
        .t_wtr_i            (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tWTR.value),
        .t_rtw_i            (w_t_rtw_eff),
        .t_ccd_i            (hwif_out.TIMINGS_RRD_FAW_WTR_CCD.tCCD.value),
        .t_refi_i           (hwif_out.TIMINGS_RFC_REFI.tREFI.value),
        // DV-only knob; the production build never pulses it, so the
        // tREFI counter keeps its reload-on-expiry-only behaviour.
        .refi_reload_i      (1'b0),
        .t_rfc_i            (hwif_out.TIMINGS_RFC_REFI.tRFC.value),
        .refresh_burst_i    (hwif_out.PHY_TIMING.refresh_burst.value),
        .ref_postpone_i     (hwif_out.REF_CTRL.postpone_limit.value),
        .ref_pullin_i       (hwif_out.REF_CTRL.pullin_limit.value),
        .ref_mode_i         (hwif_out.REF_CTRL.mode.value),
        .ref_trefi_pb_i     (hwif_out.REF_TIMING_PB.trefi_pb.value),
        .ref_trfc_pb_i      (hwif_out.REF_TIMING_PB.trfc_pb.value),
        .t_init_wait_i      (hwif_out.INIT_TIMING0.t_init_wait.value),
        .t_dll_wait_i       (hwif_out.INIT_TIMING0.t_dll_wait.value),
        .t_mrd_wait_i       (hwif_out.INIT_TIMING1.t_mrd_wait.value),
        .t_rp_wait_i        (hwif_out.INIT_TIMING1.t_rp_wait.value),
        .t_rfc_wait_i       (hwif_out.INIT_TIMING1.t_rfc_wait.value),
        .mr0_i              (hwif_out.MR0.VAL.value),
        .mr1_i              (hwif_out.MR1.VAL.value),
        .mr2_i              (hwif_out.MR2.VAL.value),
        .mr3_i              (hwif_out.MR3.VAL.value),
        .lp_mr1_op_i        (hwif_out.LP_MR1_OP.VAL.value),
        .lp_mr2_op_i        (hwif_out.LP_MR2_OP.VAL.value),
        .lp_mr3_op_i        (hwif_out.LP_MR3_OP.VAL.value),
        .init_restart_i     (hwif_out.CTRL.init_force_restart.value),
        .restart_quiesce_en_i(hwif_out.CTRL.restart_quiesce_en.value),
        .rd_phase_i         (hwif_out.DFI_PHASE.rd_phase.value[PHW-1:0]),
        .wr_phase_i         (hwif_out.DFI_PHASE.wr_phase.value[PHW-1:0]),
        .row_phase_i        (hwif_out.DFI_PHASE.row_phase.value[PHW-1:0]),
        .dual_issue_en_i    (hwif_out.SCHED_POLICY.dual_issue.value),
        .fast_rd_en_i       (hwif_out.SCHED_POLICY.fast_rd_release.value),
        .fast_rearm_span_i  (hwif_out.SCHED_POLICY.fast_rearm_span.value),
        // runtime pick-core knobs (MC-063; scoria TASK-012's registers). The
        // CLOSE_ON_DRAIN build parameter still gates its knob, so a
        // CLOSE_ON_DRAIN = 0 build (the TASK-044 A/B) never closes on drain.
        .close_on_drain_i            (CLOSE_ON_DRAIN && hwif_out.SCHED_KNOBS.close_on_drain.value),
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
        .t_phy_wrlat_i      (hwif_out.PHY_TIMING.t_phy_wrlat.value),
        .t_rddata_en_i      (hwif_out.PHY_TIMING.t_rddata_en.value),
        // the build's gear (CSR reset ruling 2026-12-17): DFI_PHASE.gear_ratio
        // is read-only and reports this same constant
        .gear_i             (2'(GEAR_RATIO)),
        .bl_i               (hwif_out.DFI_PHASE.bl.value),
        .cl_o               (),
        .cwl_o              (),
        .bl_o               (),
        .init_done_o        (init_done_o),
        .zq_en_i            (hwif_out.CAL_CTRL.zq_en.value),
        .zq_defer_en_i      (hwif_out.CAL_CTRL.zq_defer_en.value),
        .zq_interval_i      (hwif_out.CAL_ZQ_INTERVAL.VAL.value),
        .t_zqcs_i           (hwif_out.CAL_ZQ_TIMING.t_zqcs.value),
        .t_zqcl_i           (hwif_out.CAL_ZQ_TIMING.t_zqcl.value),
        .zq_overdue_max_i   (hwif_out.CAL_CTRL.zq_overdue_max.value),
        // cal_start / cal_abort are singlepulse command fields: the VALUE is
        // a one-cycle pulse after a write of 1 (BUG-017: the swmod strobe
        // fired on every write of the byte, whatever was written)
        .cal_start_i        (hwif_out.CAL_CTRL.cal_start.value),
        .cal_abort_i        (hwif_out.CAL_CTRL.cal_abort.value),
        .t_mrr_i            (hwif_out.CAL_TRAIN_TIMING.t_mrr.value),
        .t_readout_i        (hwif_out.CAL_TRAIN_TIMING.t_readout.value),
        .mrr32_data_o       (w_mrr32_data),
        .mrr40_data_o       (w_mrr40_data),
        .cal_busy_o         (w_cal_busy),
        .cal_done_o         (w_cal_done),
        .cal_err_o          (w_cal_err),
        .zq_busy_o          (w_zq_busy),
        .zq_overdue_o       (w_zq_overdue),
        .zqcs_total_o       (w_zqcs_total),
        .mon_cfg_i          (w_mon_cfg),
        .mon_stat_o         (w_mon_stat),
        .mon_irq_o          (mon_irq_o),
        .m_axil_mon_awvalid (m_axil_mon_awvalid),
        .m_axil_mon_awready (m_axil_mon_awready),
        .m_axil_mon_awaddr  (m_axil_mon_awaddr),
        .m_axil_mon_awprot  (m_axil_mon_awprot),
        .m_axil_mon_wvalid  (m_axil_mon_wvalid),
        .m_axil_mon_wready  (m_axil_mon_wready),
        .m_axil_mon_wdata   (m_axil_mon_wdata),
        .m_axil_mon_wstrb   (m_axil_mon_wstrb),
        .m_axil_mon_bvalid  (m_axil_mon_bvalid),
        .m_axil_mon_bready  (m_axil_mon_bready),
        .m_axil_mon_bresp   (m_axil_mon_bresp),
        .s_axi_awid         (s_axi_awid),
        .s_axi_awaddr       (s_axi_awaddr),
        .s_axi_awlen        (s_axi_awlen),
        .s_axi_awsize       (s_axi_awsize),
        .s_axi_awburst      (s_axi_awburst),
        .s_axi_awlock       (s_axi_awlock),
        .s_axi_awcache      (s_axi_awcache),
        .s_axi_awprot       (s_axi_awprot),
        .s_axi_awqos        (s_axi_awqos),
        .s_axi_awregion     (s_axi_awregion),
        .s_axi_awuser       (s_axi_awuser),
        .s_axi_awvalid      (s_axi_awvalid),
        .s_axi_awready      (s_axi_awready),
        .s_axi_wdata        (s_axi_wdata),
        .s_axi_wstrb        (s_axi_wstrb),
        .s_axi_wlast        (s_axi_wlast),
        .s_axi_wuser        (s_axi_wuser),
        .s_axi_wvalid       (s_axi_wvalid),
        .s_axi_wready       (s_axi_wready),
        .s_axi_bid          (s_axi_bid),
        .s_axi_bresp        (s_axi_bresp),
        .s_axi_buser        (s_axi_buser),
        .s_axi_bvalid       (s_axi_bvalid),
        .s_axi_bready       (s_axi_bready),
        .s_axi_arid         (s_axi_arid),
        .s_axi_araddr       (s_axi_araddr),
        .s_axi_arlen        (s_axi_arlen),
        .s_axi_arsize       (s_axi_arsize),
        .s_axi_arburst      (s_axi_arburst),
        .s_axi_arlock       (s_axi_arlock),
        .s_axi_arcache      (s_axi_arcache),
        .s_axi_arprot       (s_axi_arprot),
        .s_axi_arqos        (s_axi_arqos),
        .s_axi_arregion     (s_axi_arregion),
        .s_axi_aruser       (s_axi_aruser),
        .s_axi_arvalid      (s_axi_arvalid),
        .s_axi_arready      (s_axi_arready),
        .s_axi_rid          (s_axi_rid),
        .s_axi_rdata        (s_axi_rdata),
        .s_axi_rresp        (s_axi_rresp),
        .s_axi_rlast        (s_axi_rlast),
        .s_axi_ruser        (s_axi_ruser),
        .s_axi_rvalid       (s_axi_rvalid),
        .s_axi_rready       (s_axi_rready),
        .dfi_address_o      (dfi_address_o),
        .dfi_bank_o         (dfi_bank_o),
        .dfi_cas_n_o        (dfi_cas_n_o),
        .dfi_ras_n_o        (dfi_ras_n_o),
        .dfi_we_n_o         (dfi_we_n_o),
        .dfi_cs_n_o         (dfi_cs_n_o),
        .dfi_odt_o          (dfi_odt_o),
        .dfi_wrdata_o       (dfi_wrdata_o),
        .dfi_wrdata_en_o    (dfi_wrdata_en_o),
        .dfi_wrdata_mask_o  (dfi_wrdata_mask_o),
        .dfi_rddata_en_o    (dfi_rddata_en_o),
        .dfi_rddata_i       (dfi_rddata_i),
        .dfi_rddata_valid_i (dfi_rddata_valid_i),
        .dfi_init_start_o   (dfi_init_start_o),
        .dfi_init_complete_i(dfi_init_complete_i)
    );

endmodule : pumice_top

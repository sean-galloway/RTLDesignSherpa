// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: diorite_core_tb
// Purpose: cocotb-side DV wrapper around diorite_core (gabbro_core_tb's two
//          jobs, with andesite_core_tb's DFI 4.0 widening):
//
//          1. The DFI bus is aliased onto `phy_dfi_*` nets, because that is
//             what the CocoTBFramework `DFISlavePHY` BFM binds to. diorite_core
//             drives ONE command per DFI cycle (mc_dfi_4p0_plane); the BFM
//             decodes per phase, so the command buses are widened to
//             DFI_RATE x the per-phase width with the command on phase 0 and
//             the idle (all-high) pattern on the others, as andesite_core_tb.
//             Mapping, at a non-symmetric input: core bank 4'b1001 on a
//             4-phase build is phy_dfi_bank 16'h0009 (phase 0 = bits [3:0]),
//             not 16'h9000.
//          2. diorite_core's observable counters (ref_*, zq_*, wrlvl_*, MR
//             decode, init_done / init_err, ...) are brought out as INTERNAL
//             nets rather than left dangling.
//
//          The port declarations below come from dv/bin/gen_core_tb_decls.py
//          (rerun it and diff after a diorite_core port change). The
//          instantiation uses `.*`, so a new diorite_core port with no match
//          here breaks THIS file at elaboration instead of silently leaving a
//          new input floating.
//
//          The Ocelus monitor (HAS_MON = 0, the core's default) has its ports
//          tied off here, and the performance counters (DIORITE_PERF_CNT = 0)
//          have snap tied low.

`timescale 1ns / 1ps

module diorite_core_tb
    import mc_common_pkg::*;
    import diorite_pkg::*;
#(
`include "diorite_sched_cfg.svh"
    parameter bit FAST_REARM_SPAN = CFG_FAST_REARM_SPAN,
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int NUM_RANKS      = DIORITE_NUM_RANKS,
    parameter int NUM_CS         = NUM_RANKS,
    parameter int NUM_BANKS      = DIORITE_NUM_BANKS,
    parameter int NUM_BG         = DIORITE_NUM_BG,
    parameter int ROW_WIDTH      = DIORITE_ROW_WIDTH,
    parameter int COL_WIDTH      = DIORITE_COL_WIDTH,
    parameter int ADDR_WIDTH     = DIORITE_ADDR_WIDTH,
    parameter int DFI_RATE       = DIORITE_DFI_RATE,
    parameter int DRAM_BEAT_WIDTH   = DIORITE_DRAM_BEAT_WIDTH,
    parameter int DRAM_DEVICE_WIDTH = DIORITE_DRAM_DEVICE_WIDTH,
    parameter int DRAM_BL        = DIORITE_DRAM_BL,
    parameter bit DFI_CDC_EN     = 1'b1,
    parameter bit FIXED_TIMINGS  = 1'b0,   // 1 = the T_* constants (memory-controllers MC-051)
    // Derived, mirroring diorite_core so the net declarations below match its
    // ports exactly.
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int IW   = AXI_ID_WIDTH,
    parameter int AW   = AXI_ADDR_WIDTH,
    parameter int UW   = 1,
    parameter int DFI_DATA_WIDTH  = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DW   = DFI_DATA_WIDTH,
    parameter int SW   = DW / 8,
    parameter int PHW  = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 1,
    parameter int DFI_STRB_WIDTH  = DW / 8,
    parameter int DFI_EN_WIDTH    = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int DFI_ADDR_BUS_W  = ADDR_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W  = 4 * DFI_RATE,     // device {BG[1:0], BA[1:0]} per phase
    parameter int DFI_BG_BUS_W    = 2 * DFI_RATE,
    parameter int DFI_CTRL_BUS_W  = 1 * DFI_RATE,
    parameter int DFI_CS_BUS_W    = NUM_RANKS * DFI_RATE
) (
    input logic aclk,
    input logic aresetn,
    input logic dfi_clk,
    input logic dfi_rstn,
    input memtype_e memtype_i,
    input page_policy_e page_policy_i,
    input logic [2:0] page_mode_i,
    input logic [7:0] page_tr_init_i,
    input logic [1:0] sched_order_mode_i,
    input logic [1:0] sched_row_sel_i,
    input logic [1:0] sched_col_sel_i,
    input logic [1:0] sched_access_pref_i,
    input logic [7:0] sched_wr_high_wm_i,
    input logic [7:0] sched_wr_batch_max_i,
    input logic [7:0] sched_wr_low_wm_i,
    input logic sched_rd_prio_en_i,
    input logic [11:0] sched_wr_starve_i,
    input logic [7:0] sched_wr_burst_i,
    input logic [1:0] sched_prio_sub_i,
    input logic sched_qos_en_i,
    input logic [7:0] sched_age_thresh_i,
    input logic [4:0] bank_lsb_i,
    input logic hash_en_i,
    input logic [7:0] hash_seed_i,
    input logic [7:0] t_rcd_i,
    input logic [7:0] t_rp_i,
    input logic [7:0] t_ras_i,
    input logic [7:0] t_rc_i,
    input logic [7:0] t_wr_i,
    input logic [7:0] t_rtp_i,
    input logic [7:0] t_rp_ap_rd_i,
    input logic [7:0] t_rp_ap_wr_i,
    input logic [7:0] t_faw_i,
    input logic [7:0] t_rrd_i,
    input logic [7:0] t_wtr_i,
    input logic [7:0] t_rtw_i,
    input logic [7:0] t_ccd_i,
    input logic [7:0] t_ccd_l_i,
    input logic [7:0] t_ccd_s_i,
    input logic [7:0] t_rrd_l_i,
    input logic [7:0] t_rrd_s_i,
    input logic [15:0] t_refi_i,
    input logic refi_reload_i,
    input logic [15:0] t_rfc_i,
    input logic [1:0] fgr_factor_i,
    input logic [15:0] t_rfc_2x_i,
    input logic [15:0] t_rfc_4x_i,
    input logic [3:0] refresh_burst_i,
    input logic [3:0] ref_postpone_i,
    input logic [3:0] ref_pullin_i,
    input logic ref_elastic_en_i,
    input logic [7:0] ref_pullin_idle_streak_i,
    input logic [6:0] ref_postpone_demand_streak_i,
    input logic ref_tcr_en_i,
    input logic [1:0] ref_trefi_derate_i,
    input logic [15:0] t_init_wait_i,
    input logic [15:0] t_dll_wait_i,
    input logic [7:0] t_mrd_wait_i,
    input logic [15:0] t_cke_wait_i,
    input logic [15:0] t_mod_wait_i,
    input logic [15:0] t_zqinit_wait_i,
    input logic [15:0] mr0_i,
    input logic [15:0] mr1_i,
    input logic [15:0] mr2_i,
    input logic [15:0] mr3_i,
    input logic [15:0] mr4_i,
    input logic [15:0] mr5_i,
    input logic [15:0] mr6_i,
    input logic init_restart_i,
    input logic [PHW-1:0] rd_phase_i,
    input logic [PHW-1:0] wr_phase_i,
    input wire logic fast_rd_en_i,
    input wire logic fast_rearm_span_i,
    input logic [7:0] t_phy_wrlat_i,
    input logic [7:0] t_rddata_en_i,
    input logic [1:0] t_phy_wrdata_i,
    input logic odt_static_i,
    input logic [1:0] gear_i,
    input logic zq_en_i,
    input logic [31:0] zq_interval_i,
    input logic [15:0] t_zqcs_i,
    input logic [1:0] zq_placement_i,
    input logic [12:0] zq_overdue_max_i,
    input logic [15:0] t_zq_i,
    input logic [5:0] zq_mpc_opcode_i,
    input logic wrlvl_strobe_i,
    input logic [3:0] wrlvl_cs_sel_i,
    input logic [15:0] t_wldqsen_i,
    input logic [15:0] t_wlmrd_i,
    input logic [15:0] t_wlmrd_max_i,
    input logic [15:0] t_wlo_i,
    input logic [15:0] t_wloe_i,
    input logic [IW-1:0] s_axi_awid,
    input logic [AW-1:0] s_axi_awaddr,
    input logic [7:0] s_axi_awlen,
    input logic [2:0] s_axi_awsize,
    input logic [1:0] s_axi_awburst,
    input logic s_axi_awlock,
    input logic [3:0] s_axi_awcache,
    input logic [2:0] s_axi_awprot,
    input logic [3:0] s_axi_awqos,
    input logic [3:0] s_axi_awregion,
    input logic [UW-1:0] s_axi_awuser,
    input logic s_axi_awvalid,
    output logic s_axi_awready,
    input logic [DW-1:0] s_axi_wdata,
    input logic [SW-1:0] s_axi_wstrb,
    input logic s_axi_wlast,
    input logic [UW-1:0] s_axi_wuser,
    input logic s_axi_wvalid,
    output logic s_axi_wready,
    output logic [IW-1:0] s_axi_bid,
    output logic [1:0] s_axi_bresp,
    output logic [UW-1:0] s_axi_buser,
    output logic s_axi_bvalid,
    input logic s_axi_bready,
    input logic [IW-1:0] s_axi_arid,
    input logic [AW-1:0] s_axi_araddr,
    input logic [7:0] s_axi_arlen,
    input logic [2:0] s_axi_arsize,
    input logic [1:0] s_axi_arburst,
    input logic s_axi_arlock,
    input logic [3:0] s_axi_arcache,
    input logic [2:0] s_axi_arprot,
    input logic [3:0] s_axi_arqos,
    input logic [3:0] s_axi_arregion,
    input logic [UW-1:0] s_axi_aruser,
    input logic s_axi_arvalid,
    output logic s_axi_arready,
    output logic [IW-1:0] s_axi_rid,
    output logic [DW-1:0] s_axi_rdata,
    output logic [1:0] s_axi_rresp,
    output logic s_axi_rlast,
    output logic [UW-1:0] s_axi_ruser,
    output logic s_axi_rvalid,
    input logic s_axi_rready,
    input logic [NUM_CS-1:0] dfi_phylvl_ack_cs_n_i,
    input logic dfi_prime_dq_i
);

    // ---- observable nets: brought out, never dangled ----
    logic [3:0] ref_pending_o;
    logic [15:0] obs_ref_refi_cnt_o;
    logic [3:0] obs_ref_drain_remaining_o;
    logic [15:0] obs_ref_grants_total_o;
    logic [3:0] obs_ref_pullin_credit_o;
    logic [15:0] obs_ref_postpone_events_o;
    logic [15:0] obs_ref_pullin_events_o;
    logic wrlvl_en_o;
    logic init_done_o;
    logic init_err_o;
    logic [2:0] rtt_nom_o;
    logic [2:0] rtt_wr_o;
    logic [2:0] rtt_park_o;
    logic rd_dbi_en_o;
    logic wr_dbi_en_o;
    logic parity_enable_o;
    logic zq_busy_o;
    logic [15:0] zq_total_o;
    logic [31:0] zq_interval_cnt_o;
    logic zq_overdue_o;
    logic wrlvl_result_valid_o;
    logic wrlvl_result_o;
    logic [15:0] wrlvl_attempts_o;
    logic [15:0] wrlvl_flips_o;
    logic wrlvl_timeout_o;
    logic wrlvl_ever_done_o;
    logic [2:0] wrlvl_state_o;
    logic [31:0] stat_wr_merge_o;
    logic [31:0] stat_rd_merge_o;
    logic [NUM_CS-1:0] dfi_phylvl_req_cs_n_o;
    logic [NUM_CS-1:0] dfi_phy_wrlvl_cs_n_o;
    logic dfi_wrlvl_strobe_o;
    // performance counters (DIORITE_PERF_CNT = 0 here: snap tied low, shadows read 0)
    logic              perf_snap_i;
    logic [7:0]        perf_qd_wr_thresh_i, perf_qd_rd_thresh_i;
    mc_perf_stat_t     perf_stat_o;
    mc_age_perf_stat_t perf_age_stat_o;
    assign perf_snap_i         = 1'b0;
    assign perf_qd_wr_thresh_i = 8'd8;
    assign perf_qd_rd_thresh_i = 8'd8;

    // ---- the DFI bus under the names DFISlavePHY binds ----
    // Command buses: widened to DFI_RATE phases, the command on phase 0.
    logic [DFI_ADDR_BUS_W-1:0] phy_dfi_address;
    // phy_dfi_bank is the bank address AS THE DEVICE GETS IT, built from the
    // pins the way a DDR4 PHY wires them: {BG[1:0], BA[1:0]} = {dfi_bg,
    // dfi_bank[1:0]}. The DRAM model stores by it, so data lands by the bank
    // group and bank address on the pins, not by the controller's internal
    // flat bank index (dfi_bank's upper bits reach no device pin). The
    // controller's own dfi_bank is ctl_dfi_bank, for the monitors.
    logic [DFI_BANK_BUS_W-1:0] phy_dfi_bank;
    logic [3:0]                w_dev_bank;
    logic [BKW-1:0]            ctl_dfi_bank;
    logic [DFI_BG_BUS_W-1:0]   phy_dfi_bg;
    logic [DFI_CTRL_BUS_W-1:0] phy_dfi_act_n;
    logic [DFI_CTRL_BUS_W-1:0] phy_dfi_ras_n;
    logic [DFI_CTRL_BUS_W-1:0] phy_dfi_cas_n;
    logic [DFI_CTRL_BUS_W-1:0] phy_dfi_we_n;
    logic [DFI_CS_BUS_W-1:0]   phy_dfi_cs_n;
    logic [DFI_CS_BUS_W-1:0]   phy_dfi_odt;
    logic [DFI_CS_BUS_W-1:0]   phy_dfi_cke;
    logic                      phy_dfi_reset_n;
    logic                      phy_dfi_parity_in;
    // the core's single-phase command
    logic [ADDR_WIDTH-1:0]     core_dfi_address;
    logic [BKW-1:0]            core_dfi_bank;
    logic [1:0]                core_dfi_bg;
    logic                      core_dfi_act_n, core_dfi_ras_n, core_dfi_cas_n, core_dfi_we_n;
    logic [NUM_RANKS-1:0]      core_dfi_cs, core_dfi_odt;
    logic                      core_dfi_cke;

    assign w_dev_bank   = {2'(core_dfi_bg), 2'(core_dfi_bank)};
    assign ctl_dfi_bank = core_dfi_bank;

    generate
        if (DFI_RATE > 1) begin : g_widen_cmd
            assign phy_dfi_address = { {(DFI_RATE-1){ADDR_WIDTH'(1'b0)}}, core_dfi_address };
            assign phy_dfi_bank    = { {(DFI_RATE-1){4'b0000}},           w_dev_bank       };
            assign phy_dfi_bg      = { {(DFI_RATE-1){2'b00}},             core_dfi_bg      };
            assign phy_dfi_act_n   = { {(DFI_RATE-1){1'b1}},              core_dfi_act_n   };
            assign phy_dfi_ras_n   = { {(DFI_RATE-1){1'b1}},              core_dfi_ras_n   };
            assign phy_dfi_cas_n   = { {(DFI_RATE-1){1'b1}},              core_dfi_cas_n   };
            assign phy_dfi_we_n    = { {(DFI_RATE-1){1'b1}},              core_dfi_we_n    };
            assign phy_dfi_cs_n    = { {(DFI_RATE-1){{NUM_RANKS{1'b1}}}}, core_dfi_cs      };
        end else begin : g_direct_cmd
            assign phy_dfi_address = core_dfi_address;
            assign phy_dfi_bank    = w_dev_bank;
            assign phy_dfi_bg      = core_dfi_bg;
            assign phy_dfi_act_n   = core_dfi_act_n;
            assign phy_dfi_ras_n   = core_dfi_ras_n;
            assign phy_dfi_cas_n   = core_dfi_cas_n;
            assign phy_dfi_we_n    = core_dfi_we_n;
            assign phy_dfi_cs_n    = core_dfi_cs;
        end
    endgenerate
    // levels, held on every phase
    assign phy_dfi_odt = {DFI_RATE{core_dfi_odt}};
    assign phy_dfi_cke = {(DFI_RATE * NUM_RANKS){core_dfi_cke}};

    logic [DFI_DATA_WIDTH-1:0]  phy_dfi_wrdata;
    logic [DFI_EN_WIDTH-1:0]    phy_dfi_wrdata_en;
    logic [DFI_STRB_WIDTH-1:0]  phy_dfi_wrdata_mask;
    logic [NUM_RANKS-1:0]       phy_dfi_wrdata_cs;
    logic [DFI_EN_WIDTH-1:0]    phy_dfi_rddata_en;
    logic [DFI_DATA_WIDTH-1:0]  phy_dfi_rddata;
    logic [DFI_VALID_WIDTH-1:0] phy_dfi_rddata_valid;
    logic [DFI_STRB_WIDTH-1:0]  phy_dfi_rddata_dbi;
    logic [NUM_RANKS-1:0]       phy_dfi_rddata_cs;
    logic                       phy_dfi_init_start;
    logic                       phy_dfi_init_complete;
    assign phy_dfi_rddata_dbi = '0;           // the BFM drives no read DBI

    // ---- Ocelus monitor, tied off ----
    mc_mon_cfg_t  w_mon_cfg;
    mc_mon_stat_t w_mon_stat;
    logic w_mon_irq_o;
    logic w_m_axil_mon_awvalid;
    logic w_m_axil_mon_awready;
    logic [31:0] w_m_axil_mon_awaddr;
    logic [2:0] w_m_axil_mon_awprot;
    logic w_m_axil_mon_wvalid;
    logic w_m_axil_mon_wready;
    logic [63:0] w_m_axil_mon_wdata;
    logic [7:0] w_m_axil_mon_wstrb;
    logic w_m_axil_mon_bvalid;
    logic w_m_axil_mon_bready;
    logic [1:0] w_m_axil_mon_bresp;

    assign w_mon_cfg            = '0;
    assign w_m_axil_mon_awready = 1'b1;
    assign w_m_axil_mon_wready  = 1'b1;
    assign w_m_axil_mon_bvalid  = 1'b0;
    assign w_m_axil_mon_bresp   = 2'b00;

    // ---- DFI signals diorite does not drive: tied off as gabbro_core_tb does ----
    logic                       phy_dfi_error, phy_dfi_error_info;
    logic                       phy_dfi_crc_alert;
    logic                       phy_dfi_ctrlupd_req, phy_dfi_ctrlupd_ack;
    logic                       phy_dfi_phyupd_req, phy_dfi_phyupd_ack;
    logic [1:0]                 phy_dfi_phyupd_type;
    logic                       phy_dfi_disconnect_req;
    logic                       phy_dfi_freq_change_req, phy_dfi_freq_change_ack;
    logic                       phy_dfi_parity_check, phy_dfi_phymstr_req;
    logic                       phy_dfi_training_active, phy_dfi_training_phase;
    logic [DFI_CS_BUS_W-1:0]    phy_dfi_dram_clk_disable;

    assign phy_dfi_error            = 1'b0;
    assign phy_dfi_error_info       = 1'b0;
    assign phy_dfi_crc_alert        = 1'b0;
    assign phy_dfi_ctrlupd_req      = 1'b0;
    assign phy_dfi_ctrlupd_ack      = 1'b0;
    assign phy_dfi_phyupd_req       = 1'b0;
    assign phy_dfi_phyupd_ack       = 1'b0;
    assign phy_dfi_phyupd_type      = 2'b0;
    assign phy_dfi_disconnect_req   = 1'b0;
    assign phy_dfi_freq_change_req  = 1'b0;
    assign phy_dfi_freq_change_ack  = 1'b0;
    assign phy_dfi_parity_check     = 1'b0;
    assign phy_dfi_phymstr_req      = 1'b0;
    assign phy_dfi_training_active  = 1'b0;
    assign phy_dfi_training_phase   = 1'b0;
    assign phy_dfi_dram_clk_disable = '0;

    // ---- the DUT ----
    diorite_core #(
        .AXI_ID_WIDTH(AXI_ID_WIDTH), .AXI_ADDR_WIDTH(AXI_ADDR_WIDTH),
        .NUM_RANKS(NUM_RANKS), .NUM_CS(NUM_CS), .NUM_BANKS(NUM_BANKS),
        .NUM_BG(NUM_BG), .ROW_WIDTH(ROW_WIDTH), .COL_WIDTH(COL_WIDTH),
        .ADDR_WIDTH(ADDR_WIDTH),
        .DFI_RATE(DFI_RATE), .DRAM_BEAT_WIDTH(DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH(DRAM_DEVICE_WIDTH), .DRAM_BL(DRAM_BL),
        .DFI_CDC_EN(DFI_CDC_EN), .FIXED_TIMINGS(FIXED_TIMINGS), .FAST_REARM_SPAN(FAST_REARM_SPAN)
    ) u_core (
        .*,
        .mon_cfg_i           (w_mon_cfg),
        .mon_stat_o          (w_mon_stat),
        .mon_irq_o           (w_mon_irq_o),
        .m_axil_mon_awvalid  (w_m_axil_mon_awvalid),
        .m_axil_mon_awready  (w_m_axil_mon_awready),
        .m_axil_mon_awaddr   (w_m_axil_mon_awaddr),
        .m_axil_mon_awprot   (w_m_axil_mon_awprot),
        .m_axil_mon_wvalid   (w_m_axil_mon_wvalid),
        .m_axil_mon_wready   (w_m_axil_mon_wready),
        .m_axil_mon_wdata    (w_m_axil_mon_wdata),
        .m_axil_mon_wstrb    (w_m_axil_mon_wstrb),
        .m_axil_mon_bvalid   (w_m_axil_mon_bvalid),
        .m_axil_mon_bready   (w_m_axil_mon_bready),
        .m_axil_mon_bresp    (w_m_axil_mon_bresp),
        .dfi_address_o       (core_dfi_address),
        .dfi_bank_o          (core_dfi_bank),
        .dfi_bg_o            (core_dfi_bg),
        .dfi_act_n_o         (core_dfi_act_n),
        .dfi_ras_n_o         (core_dfi_ras_n),
        .dfi_cas_n_o         (core_dfi_cas_n),
        .dfi_we_n_o          (core_dfi_we_n),
        .dfi_cs_o            (core_dfi_cs),
        .dfi_cke_o           (core_dfi_cke),
        .dfi_odt_o           (core_dfi_odt),
        .dfi_reset_n_o       (phy_dfi_reset_n),
        .dfi_parity_in_o     (phy_dfi_parity_in),
        .dfi_wrdata_o        (phy_dfi_wrdata),
        .dfi_wrdata_en_o     (phy_dfi_wrdata_en),
        .dfi_wrdata_mask_o   (phy_dfi_wrdata_mask),
        .dfi_wrdata_cs_o     (phy_dfi_wrdata_cs),
        .dfi_rddata_en_o     (phy_dfi_rddata_en),
        .dfi_rddata_i        (phy_dfi_rddata),
        .dfi_rddata_valid_i  (phy_dfi_rddata_valid),
        .dfi_rddata_dbi_i    (phy_dfi_rddata_dbi),
        .dfi_rddata_cs_o     (phy_dfi_rddata_cs),
        .dfi_init_start_o    (phy_dfi_init_start),
        .dfi_init_complete_i (phy_dfi_init_complete)
    );

endmodule : diorite_core_tb

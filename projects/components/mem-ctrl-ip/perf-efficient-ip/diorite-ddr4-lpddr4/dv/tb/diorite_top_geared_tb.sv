// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: diorite_top_geared_tb
// Purpose: cocotb-side DV wrapper around diorite_top_geared (gabbro_top_geared_tb's
//          jobs, with diorite_core_tb's DFI 4.0 widening):
//
//          1. The DFI bus is aliased onto `phy_dfi_*` nets, because that is
//             what the CocoTBFramework `DFISlavePHY` BFM binds to. The top
//             drives ONE command per DFI cycle; the BFM decodes per phase, so
//             the command buses are widened to DFI_RATE x the per-phase width
//             with the command on phase 0 and the idle (all-high) pattern on
//             the others. Mapping, at a non-symmetric input: top bank 4'b1001
//             on a 4-phase build is phy_dfi_bank 16'h0009 (phase 0 = bits
//             [3:0]), not 16'h9000.
//          2. The Ocelus AXI-Lite master's responses are held idle (HAS_MON =
//             0, the SKU) and the DFI signals diorite does not drive are tied
//             off as diorite_core_tb does.
//
//          Everything the controller is configured with arrives through the
//          CSR cpuif (s_cpuif_*): the test programs registers BY NAME and the
//          core sees only what the CSR block drives.

`timescale 1ns / 1ps

module diorite_top_geared_tb
    import mc_common_pkg::*;
    import diorite_pkg::*;
#(
    parameter int HOST_AXI_DATA_WIDTH = 128,
    parameter int AXI_USER_WIDTH = 8,
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int NUM_RANKS      = DIORITE_NUM_RANKS,
    parameter int NUM_CS         = NUM_RANKS,
    parameter int NUM_BANKS      = DIORITE_NUM_BANKS,
    parameter int ROW_WIDTH      = DIORITE_ROW_WIDTH,
    parameter int COL_WIDTH      = DIORITE_COL_WIDTH,
    parameter int ADDR_WIDTH     = DIORITE_ADDR_WIDTH,
    parameter int DFI_RATE       = DIORITE_DFI_RATE,
    parameter int DRAM_BEAT_WIDTH   = DIORITE_DRAM_BEAT_WIDTH,
    parameter int DRAM_DEVICE_WIDTH = DIORITE_DRAM_DEVICE_WIDTH,
    parameter int DRAM_BL        = DIORITE_DRAM_BL,
    parameter bit DFI_CDC_EN     = 1'b1,
    parameter bit FIXED_TIMINGS  = 1'b0,   // 1 = the T_* constants (memory-controllers MC-051)
    parameter bit DIORITE_PERF_CNT = 1'b0,  // the performance counters (PERF_* CSRs)
    parameter int CSR_ADDR_W     = 12,
    // Derived, mirroring diorite_top_geared.
    parameter int HSW  = HOST_AXI_DATA_WIDTH / 8,
    parameter int IW   = AXI_ID_WIDTH,
    parameter int AW   = AXI_ADDR_WIDTH,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int DFI_DATA_WIDTH  = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DFI_STRB_WIDTH  = DFI_DATA_WIDTH / 8,
    parameter int DFI_EN_WIDTH    = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int DFI_ADDR_BUS_W  = ADDR_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W  = 4 * DFI_RATE,     // device {BG[1:0], BA[1:0]} per phase
    parameter int DFI_BG_BUS_W    = 2 * DFI_RATE,
    parameter int DFI_CTRL_BUS_W  = 1 * DFI_RATE,
    parameter int DFI_CS_BUS_W    = NUM_RANKS * DFI_RATE
) (
    input  logic aclk,
    input  logic aresetn,
    input  logic dfi_clk,
    input  logic dfi_rstn,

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
    output logic                    init_err_o,
    input  logic                    refi_reload_i,

    input  logic [IW-1:0]  s_axi_awid,
    input  logic [AW-1:0]  s_axi_awaddr,
    input  logic [7:0]     s_axi_awlen,
    input  logic [2:0]     s_axi_awsize,
    input  logic [1:0]     s_axi_awburst,
    input  logic           s_axi_awlock,
    input  logic [3:0]     s_axi_awcache,
    input  logic [2:0]     s_axi_awprot,
    input  logic [3:0]     s_axi_awqos,
    input  logic [3:0]     s_axi_awregion,
    input  logic [AXI_USER_WIDTH-1:0] s_axi_awuser,
    input  logic           s_axi_awvalid,
    output logic           s_axi_awready,
    input  logic [HOST_AXI_DATA_WIDTH-1:0] s_axi_wdata,
    input  logic [HSW-1:0] s_axi_wstrb,
    input  logic           s_axi_wlast,
    input  logic [AXI_USER_WIDTH-1:0] s_axi_wuser,
    input  logic           s_axi_wvalid,
    output logic           s_axi_wready,
    output logic [IW-1:0]  s_axi_bid,
    output logic [1:0]     s_axi_bresp,
    output logic [AXI_USER_WIDTH-1:0] s_axi_buser,
    output logic           s_axi_bvalid,
    input  logic           s_axi_bready,
    input  logic [IW-1:0]  s_axi_arid,
    input  logic [AW-1:0]  s_axi_araddr,
    input  logic [7:0]     s_axi_arlen,
    input  logic [2:0]     s_axi_arsize,
    input  logic [1:0]     s_axi_arburst,
    input  logic           s_axi_arlock,
    input  logic [3:0]     s_axi_arcache,
    input  logic [2:0]     s_axi_arprot,
    input  logic [3:0]     s_axi_arqos,
    input  logic [3:0]     s_axi_arregion,
    input  logic [AXI_USER_WIDTH-1:0] s_axi_aruser,
    input  logic           s_axi_arvalid,
    output logic           s_axi_arready,
    output logic [IW-1:0]  s_axi_rid,
    output logic [HOST_AXI_DATA_WIDTH-1:0] s_axi_rdata,
    output logic [1:0]     s_axi_rresp,
    output logic           s_axi_rlast,
    output logic [AXI_USER_WIDTH-1:0] s_axi_ruser,
    output logic           s_axi_rvalid,
    input  logic           s_axi_rready,

    input  logic [NUM_CS-1:0] dfi_phylvl_ack_cs_n_i,
    input  logic              dfi_prime_dq_i
);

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
    // the top's single-phase command
    logic [ADDR_WIDTH-1:0]     top_dfi_address;
    logic [BKW-1:0]            top_dfi_bank;
    logic [1:0]                top_dfi_bg;
    logic                      top_dfi_act_n, top_dfi_ras_n, top_dfi_cas_n, top_dfi_we_n;
    logic [NUM_RANKS-1:0]      top_dfi_cs, top_dfi_odt;
    logic                      top_dfi_cke;

    assign w_dev_bank   = {2'(top_dfi_bg), 2'(top_dfi_bank)};
    assign ctl_dfi_bank = top_dfi_bank;

    generate
        if (DFI_RATE > 1) begin : g_widen_cmd
            assign phy_dfi_address = { {(DFI_RATE-1){ADDR_WIDTH'(1'b0)}}, top_dfi_address };
            assign phy_dfi_bank    = { {(DFI_RATE-1){4'b0000}},           w_dev_bank       };
            assign phy_dfi_bg      = { {(DFI_RATE-1){2'b00}},             top_dfi_bg      };
            assign phy_dfi_act_n   = { {(DFI_RATE-1){1'b1}},              top_dfi_act_n   };
            assign phy_dfi_ras_n   = { {(DFI_RATE-1){1'b1}},              top_dfi_ras_n   };
            assign phy_dfi_cas_n   = { {(DFI_RATE-1){1'b1}},              top_dfi_cas_n   };
            assign phy_dfi_we_n    = { {(DFI_RATE-1){1'b1}},              top_dfi_we_n    };
            assign phy_dfi_cs_n    = { {(DFI_RATE-1){{NUM_RANKS{1'b1}}}}, top_dfi_cs      };
        end else begin : g_direct_cmd
            assign phy_dfi_address = top_dfi_address;
            assign phy_dfi_bank    = w_dev_bank;
            assign phy_dfi_bg      = top_dfi_bg;
            assign phy_dfi_act_n   = top_dfi_act_n;
            assign phy_dfi_ras_n   = top_dfi_ras_n;
            assign phy_dfi_cas_n   = top_dfi_cas_n;
            assign phy_dfi_we_n    = top_dfi_we_n;
            assign phy_dfi_cs_n    = top_dfi_cs;
        end
    endgenerate
    // levels, held on every phase
    assign phy_dfi_odt = {DFI_RATE{top_dfi_odt}};
    assign phy_dfi_cke = {(DFI_RATE * NUM_RANKS){top_dfi_cke}};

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

    // ---- write-leveling handshake outputs: brought out, never dangled ----
    logic [NUM_CS-1:0] dfi_phylvl_req_cs_n_o;
    logic [NUM_CS-1:0] dfi_phy_wrlvl_cs_n_o;
    logic              dfi_wrlvl_strobe_o;

    // ---- Ocelus packet writer (HAS_MON = 0), responses held idle ----
    logic        w_mon_irq;
    logic        w_mon_awvalid, w_mon_wvalid, w_mon_bready;
    logic [31:0] w_mon_awaddr;
    logic [2:0]  w_mon_awprot;
    logic [63:0] w_mon_wdata;
    logic [7:0]  w_mon_wstrb;

    // ---- DFI signals diorite does not drive: tied off as diorite_core_tb does ----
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

    diorite_top_geared #(
        .HOST_AXI_DATA_WIDTH(HOST_AXI_DATA_WIDTH),
        .AXI_USER_WIDTH     (AXI_USER_WIDTH),
        .AXI_ID_WIDTH       (AXI_ID_WIDTH),
        .AXI_ADDR_WIDTH     (AXI_ADDR_WIDTH),
        .NUM_RANKS          (NUM_RANKS),
        .NUM_CS             (NUM_CS),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .ADDR_WIDTH         (ADDR_WIDTH),
        .DFI_RATE           (DFI_RATE),
        .DRAM_BEAT_WIDTH    (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH  (DRAM_DEVICE_WIDTH),
        .DRAM_BL            (DRAM_BL),
        .DFI_CDC_EN         (DFI_CDC_EN), .FIXED_TIMINGS(FIXED_TIMINGS),
        .DIORITE_PERF_CNT   (DIORITE_PERF_CNT),
        .CSR_ADDR_W         (CSR_ADDR_W)
    ) u_top (
        .aclk                 (aclk),
        .aresetn              (aresetn),
        .dfi_clk              (dfi_clk),
        .dfi_rstn             (dfi_rstn),
        .s_cpuif_req          (s_cpuif_req),
        .s_cpuif_req_is_wr    (s_cpuif_req_is_wr),
        .s_cpuif_addr         (s_cpuif_addr),
        .s_cpuif_wr_data      (s_cpuif_wr_data),
        .s_cpuif_wr_biten     (s_cpuif_wr_biten),
        .s_cpuif_req_stall_wr (s_cpuif_req_stall_wr),
        .s_cpuif_req_stall_rd (s_cpuif_req_stall_rd),
        .s_cpuif_rd_ack       (s_cpuif_rd_ack),
        .s_cpuif_rd_err       (s_cpuif_rd_err),
        .s_cpuif_rd_data      (s_cpuif_rd_data),
        .s_cpuif_wr_ack       (s_cpuif_wr_ack),
        .s_cpuif_wr_err       (s_cpuif_wr_err),
        .init_done_o          (init_done_o),
        .init_err_o           (init_err_o),
        .refi_reload_i        (refi_reload_i),
        .mon_irq_o            (w_mon_irq),
        .m_axil_mon_awvalid   (w_mon_awvalid),
        .m_axil_mon_awready   (1'b1),
        .m_axil_mon_awaddr    (w_mon_awaddr),
        .m_axil_mon_awprot    (w_mon_awprot),
        .m_axil_mon_wvalid    (w_mon_wvalid),
        .m_axil_mon_wready    (1'b1),
        .m_axil_mon_wdata     (w_mon_wdata),
        .m_axil_mon_wstrb     (w_mon_wstrb),
        .m_axil_mon_bvalid    (1'b0),
        .m_axil_mon_bready    (w_mon_bready),
        .m_axil_mon_bresp     (2'b00),
        .s_axi_awid           (s_axi_awid),
        .s_axi_awaddr         (s_axi_awaddr),
        .s_axi_awlen          (s_axi_awlen),
        .s_axi_awsize         (s_axi_awsize),
        .s_axi_awburst        (s_axi_awburst),
        .s_axi_awlock         (s_axi_awlock),
        .s_axi_awcache        (s_axi_awcache),
        .s_axi_awprot         (s_axi_awprot),
        .s_axi_awqos          (s_axi_awqos),
        .s_axi_awregion       (s_axi_awregion),
        .s_axi_awuser         (s_axi_awuser),
        .s_axi_awvalid        (s_axi_awvalid),
        .s_axi_awready        (s_axi_awready),
        .s_axi_wdata          (s_axi_wdata),
        .s_axi_wstrb          (s_axi_wstrb),
        .s_axi_wlast          (s_axi_wlast),
        .s_axi_wuser          (s_axi_wuser),
        .s_axi_wvalid         (s_axi_wvalid),
        .s_axi_wready         (s_axi_wready),
        .s_axi_bid            (s_axi_bid),
        .s_axi_bresp          (s_axi_bresp),
        .s_axi_buser          (s_axi_buser),
        .s_axi_bvalid         (s_axi_bvalid),
        .s_axi_bready         (s_axi_bready),
        .s_axi_arid           (s_axi_arid),
        .s_axi_araddr         (s_axi_araddr),
        .s_axi_arlen          (s_axi_arlen),
        .s_axi_arsize         (s_axi_arsize),
        .s_axi_arburst        (s_axi_arburst),
        .s_axi_arlock         (s_axi_arlock),
        .s_axi_arcache        (s_axi_arcache),
        .s_axi_arprot         (s_axi_arprot),
        .s_axi_arqos          (s_axi_arqos),
        .s_axi_arregion       (s_axi_arregion),
        .s_axi_aruser         (s_axi_aruser),
        .s_axi_arvalid        (s_axi_arvalid),
        .s_axi_arready        (s_axi_arready),
        .s_axi_rid            (s_axi_rid),
        .s_axi_rdata          (s_axi_rdata),
        .s_axi_rresp          (s_axi_rresp),
        .s_axi_rlast          (s_axi_rlast),
        .s_axi_ruser          (s_axi_ruser),
        .s_axi_rvalid         (s_axi_rvalid),
        .s_axi_rready         (s_axi_rready),
        .dfi_address_o        (top_dfi_address),
        .dfi_bank_o           (top_dfi_bank),
        .dfi_bg_o             (top_dfi_bg),
        .dfi_act_n_o          (top_dfi_act_n),
        .dfi_ras_n_o          (top_dfi_ras_n),
        .dfi_cas_n_o          (top_dfi_cas_n),
        .dfi_we_n_o           (top_dfi_we_n),
        .dfi_cs_o             (top_dfi_cs),
        .dfi_cke_o            (top_dfi_cke),
        .dfi_odt_o            (top_dfi_odt),
        .dfi_reset_n_o        (phy_dfi_reset_n),
        .dfi_parity_in_o      (phy_dfi_parity_in),
        .dfi_wrdata_o         (phy_dfi_wrdata),
        .dfi_wrdata_en_o      (phy_dfi_wrdata_en),
        .dfi_wrdata_mask_o    (phy_dfi_wrdata_mask),
        .dfi_wrdata_cs_o      (phy_dfi_wrdata_cs),
        .dfi_rddata_en_o      (phy_dfi_rddata_en),
        .dfi_rddata_i         (phy_dfi_rddata),
        .dfi_rddata_valid_i   (phy_dfi_rddata_valid),
        .dfi_rddata_dbi_i     (phy_dfi_rddata_dbi),
        .dfi_rddata_cs_o      (phy_dfi_rddata_cs),
        .dfi_init_start_o     (phy_dfi_init_start),
        .dfi_init_complete_i  (phy_dfi_init_complete),
        .dfi_phylvl_req_cs_n_o(dfi_phylvl_req_cs_n_o),
        .dfi_phylvl_ack_cs_n_i(dfi_phylvl_ack_cs_n_i),
        .dfi_phy_wrlvl_cs_n_o (dfi_phy_wrlvl_cs_n_o),
        .dfi_wrlvl_strobe_o   (dfi_wrlvl_strobe_o),
        .dfi_prime_dq_i       (dfi_prime_dq_i)
    );

endmodule : diorite_top_geared_tb

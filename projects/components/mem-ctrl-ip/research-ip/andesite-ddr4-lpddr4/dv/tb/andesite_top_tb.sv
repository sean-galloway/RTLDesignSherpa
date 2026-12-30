// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: andesite_top_tb
// Purpose: cocotb-side DV wrapper around andesite_top (register block +
//          andesite_core). The same naming job as andesite_core_tb: the DFI
//          4.0 bus is aliased onto the `phy_dfi_*` nets the CocoTBFramework
//          DFISlavePHY binds to, the single-phase command bus widened to
//          DFI_RATE phases (phase 0 carries the command, the others NOP), and
//          the DFI signals andesite_top does not drive are declared and tied
//          off. Configuration reaches the controller ONLY through the CSR port
//          (s_cpuif_*), by register name from the generated regmap.

`timescale 1ns / 1ps

module andesite_top_tb
#(
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int NUM_RANKS      = 1,
    parameter int NUM_CS         = NUM_RANKS,
    parameter int NUM_BANKS      = 16,   // flat {BG, BA}: 4 bank groups x 4 banks
    parameter int NUM_BG         = 4,
    parameter int ROW_WIDTH      = 14,
    parameter int COL_WIDTH      = 10,
    parameter int ADDR_WIDTH     = 18,
    parameter int DFI_RATE       = 2,
    parameter int DRAM_BEAT_WIDTH = 64,
    parameter int DRAM_DEVICE_WIDTH = DRAM_BEAT_WIDTH,
    parameter int DRAM_BL        = 8,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int BGW  = (NUM_BG > 1) ? $clog2(NUM_BG) : 1,
    parameter int IW   = AXI_ID_WIDTH,
    parameter int AW   = AXI_ADDR_WIDTH,
    parameter int UW   = 1,
    parameter int DW   = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int SW   = DW / 8,
    parameter int DFI_DATA_WIDTH  = DW,
    parameter int DFI_STRB_WIDTH  = DW / 8,
    parameter int DFI_EN_WIDTH    = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int DFI_ADDR_BUS_W  = ADDR_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W  = 4 * DFI_RATE,     // device {BG[1:0], BA[1:0]} per phase
    parameter int DFI_BG_BUS_W    = BGW * DFI_RATE,
    parameter int DFI_CTRL_BUS_W  = 1 * DFI_RATE,
    parameter int DFI_CS_BUS_W    = NUM_RANKS * DFI_RATE,
    parameter int CSR_ADDR_W      = 12
) (
    input  logic aclk, aresetn, dfi_clk, dfi_rstn,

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
    input  logic                    refi_reload_i,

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

    // leveling / training pins the TB drives idle
    input  logic [NUM_CS-1:0]          dfi_phylvl_ack_cs_n_i,
    input  logic                       dfi_prime_dq_i,
    input  logic [NUM_CS-1:0]          dfi_phylvl_req_cs_n_i,
    input  logic                       mpr_pattern_i,
    input  logic                       ca_sample_i,
    input  logic                       wdq_sample_i
);

    // ---- the DFI 4.0 bus under the names DFISlavePHY binds ----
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
    logic                      phy_dfi_cke;
    logic                      phy_dfi_parity_in;

    logic [ADDR_WIDTH-1:0] top_dfi_address;
    logic [BKW-1:0]        top_dfi_bank;
    logic [BGW-1:0]        top_dfi_bg;
    logic                  top_dfi_act_n;
    logic                  top_dfi_ras_n;
    logic                  top_dfi_cas_n;
    logic                  top_dfi_we_n;
    logic [NUM_RANKS-1:0]  top_dfi_cs_n;

    assign w_dev_bank   = {2'(top_dfi_bg), 2'(top_dfi_bank)};
    assign ctl_dfi_bank = top_dfi_bank;

    generate
        if (DFI_RATE > 1) begin : g_widen_cmd
            assign phy_dfi_address = { {(DFI_RATE-1){ADDR_WIDTH'(1'b0)}}, top_dfi_address };
            assign phy_dfi_bank    = { {(DFI_RATE-1){4'b0000}},           w_dev_bank       };
            assign phy_dfi_bg      = { {(DFI_RATE-1){BGW'(1'b0)}},        top_dfi_bg      };
            assign phy_dfi_act_n   = { {(DFI_RATE-1){1'b1}},              top_dfi_act_n   };
            assign phy_dfi_ras_n   = { {(DFI_RATE-1){1'b1}},              top_dfi_ras_n   };
            assign phy_dfi_cas_n   = { {(DFI_RATE-1){1'b1}},              top_dfi_cas_n   };
            assign phy_dfi_we_n    = { {(DFI_RATE-1){1'b1}},              top_dfi_we_n    };
            assign phy_dfi_cs_n    = { {(DFI_RATE-1){1'b1}},              top_dfi_cs_n    };
        end else begin : g_pass_cmd
            assign phy_dfi_address = top_dfi_address;
            assign phy_dfi_bank    = w_dev_bank;
            assign phy_dfi_bg      = top_dfi_bg;
            assign phy_dfi_act_n   = top_dfi_act_n;
            assign phy_dfi_ras_n   = top_dfi_ras_n;
            assign phy_dfi_cas_n   = top_dfi_cas_n;
            assign phy_dfi_we_n    = top_dfi_we_n;
            assign phy_dfi_cs_n    = top_dfi_cs_n;
        end
    endgenerate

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

    // DFI signals andesite_top does not drive (the BFM expects the v4.0 set)
    logic                  phy_dfi_reset_n;
    logic [NUM_RANKS-1:0]  phy_dfi_odt;
    logic                  phy_dfi_error, phy_dfi_error_info;
    logic                  phy_dfi_crc_alert;
    logic                  phy_dfi_ctrlupd_req, phy_dfi_ctrlupd_ack;
    logic                  phy_dfi_phyupd_req, phy_dfi_phyupd_ack;
    logic [1:0]            phy_dfi_phyupd_type;
    logic                  phy_dfi_disconnect_req;
    logic                  phy_dfi_freq_change_req, phy_dfi_freq_change_ack;
    logic                  phy_dfi_parity_check, phy_dfi_phymstr_req;
    logic                  phy_dfi_training_active, phy_dfi_training_phase;
    logic [DFI_CS_BUS_W-1:0] phy_dfi_dram_clk_disable;

    // phy_dfi_odt: the controller's dfi_odt_o, connected below (BUG-031)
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

    // leveling outputs, observable
    logic [NUM_CS-1:0] dfi_phylvl_req_cs_n_o, dfi_phy_wrlvl_cs_n_o;
    logic [NUM_CS-1:0] dfi_phylvl_ack_cs_n_o, dfi_phy_rdlvl_cs_n_o;
    logic              dfi_wrlvl_strobe_o;

    andesite_top #(
        .AXI_ID_WIDTH(AXI_ID_WIDTH), .AXI_ADDR_WIDTH(AXI_ADDR_WIDTH),
        .NUM_RANKS(NUM_RANKS), .NUM_CS(NUM_CS), .NUM_BANKS(NUM_BANKS), .NUM_BG(NUM_BG),
        .ROW_WIDTH(ROW_WIDTH), .COL_WIDTH(COL_WIDTH), .ADDR_WIDTH(ADDR_WIDTH),
        .DFI_RATE(DFI_RATE), .DRAM_BEAT_WIDTH(DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH(DRAM_DEVICE_WIDTH), .DRAM_BL(DRAM_BL),
        .CSR_ADDR_W(CSR_ADDR_W)
    ) u_top (
        .*,
        .dfi_address_o       (top_dfi_address),
        .dfi_bank_o          (top_dfi_bank),
        .dfi_bg_o            (top_dfi_bg),
        .dfi_act_n_o         (top_dfi_act_n),
        .dfi_ras_n_o         (top_dfi_ras_n),
        .dfi_cas_n_o         (top_dfi_cas_n),
        .dfi_we_n_o          (top_dfi_we_n),
        .dfi_cs_o            (top_dfi_cs_n),
        .dfi_cke_o           (phy_dfi_cke),
        .dfi_parity_in_o     (phy_dfi_parity_in),
        .dfi_reset_n_o       (phy_dfi_reset_n),
        .dfi_odt_o           (phy_dfi_odt),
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

endmodule : andesite_top_tb

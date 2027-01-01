// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: gabbro_char_uart_tb_top
// Purpose: cocotb wrapper around the FULL gabbro_char_harness -- the real
//          uart_axil_bridge, config bridge, harness_csr, char engines, the
//          gabbro DDR3 controller and the board-side DFI alignment stages --
//          with the PHY-side DFI on phy_dfi_* nets for the framework
//          DFISlavePHY BFM. The host program drives it over a cocotb UART with
//          the same ASCII byte stream it sends the Genesys 2: this is the
//          board gate (dv/tests/test_gabbro_char_uart.py).
//
// The DFI seen here is what the k7ddrphy sees on the board: after
// dfi_cmd_delay, with gabbro's own ODT and write-data offset (gabbro_csr
// PHY_TIMING.odt_static / t_phy_wrdata). Only the PHY itself
// and the pads are absent; the BFM models the k7ddrphy's DFI contract
// (see the test).
//
// Parameters: as gabbro_char_harness; CLKS_PER_BIT is the sim UART divisor.

`timescale 1ns / 1ps

module gabbro_char_uart_tb_top
    import gabbro_pkg::*;
#(
    parameter int CLKS_PER_BIT      = 4,
    parameter int CLK_HZ            = 100_000_000,
    parameter int AXI_DATA_WIDTH    = 256,
    parameter int NUM_GEN           = 4,
    parameter bit FIXED_TIMINGS     = 1'b1,   // as the board build; the host refuses a set it did not derive
    parameter logic [111:0] FIXED_T     = 112'h010201010405050205010407011a, // the FIXED_TIMINGS set, host/gabbro_fixed_timings.py's order; default = 100 MHz board
    // the board build's value (build-gabbro/Makefile GABBRO_PERF_CNT ?= 1)
    parameter bit GABBRO_PERF_CNT   = 1'b1,
    parameter int NUM_RANKS         = GABBRO_NUM_RANKS,
    parameter int NUM_BANKS         = GABBRO_NUM_BANKS,
    parameter int ROW_WIDTH         = GABBRO_ROW_WIDTH,
    parameter int COL_WIDTH         = GABBRO_COL_WIDTH,
    parameter int DFI_RATE          = GABBRO_DFI_RATE,
    parameter int DRAM_BL           = GABBRO_DRAM_BL,
    parameter int DRAM_BEAT_WIDTH   = GABBRO_DRAM_BEAT_WIDTH,
    parameter int DRAM_DEVICE_WIDTH = GABBRO_DRAM_DEVICE_WIDTH,
    parameter int DFI_DATA_WIDTH    = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DFI_STRB_WIDTH    = DFI_DATA_WIDTH / 8,
    parameter int DFI_ADDR_BUS_W    = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W    = $clog2(NUM_BANKS) * DFI_RATE,
    parameter int DFI_CTRL_BUS_W    = DFI_RATE,
    parameter int DFI_CS_BUS_W      = NUM_RANKS * DFI_RATE
) (
    input  logic aclk,
    input  logic aresetn,
    input  logic i_uart_rx,
    output logic o_uart_tx
);

    // ---- PHY-side DFI (DFISlavePHY binds by the phy_dfi_ prefix) ----
    logic [DFI_ADDR_BUS_W-1:0]  phy_dfi_address;
    logic [DFI_BANK_BUS_W-1:0]  phy_dfi_bank;
    logic [DFI_CTRL_BUS_W-1:0]  phy_dfi_cas_n;
    logic [DFI_CTRL_BUS_W-1:0]  phy_dfi_ras_n;
    logic [DFI_CTRL_BUS_W-1:0]  phy_dfi_we_n;
    logic [DFI_CS_BUS_W-1:0]    phy_dfi_cs_n;
    logic [DFI_CS_BUS_W-1:0]    phy_dfi_cke;
    logic [DFI_CS_BUS_W-1:0]    phy_dfi_odt;
    logic                       phy_dfi_reset_n;
    logic [DFI_DATA_WIDTH-1:0]  phy_dfi_wrdata;
    logic [DFI_RATE-1:0]        phy_dfi_wrdata_en;
    logic [DFI_STRB_WIDTH-1:0]  phy_dfi_wrdata_mask;
    logic [DFI_RATE-1:0]        phy_dfi_rddata_en;

    // BFM-driven
    logic [DFI_DATA_WIDTH-1:0]  phy_dfi_rddata;
    logic [DFI_RATE-1:0]        phy_dfi_rddata_valid;
    logic                       phy_dfi_init_complete;   // unused: the harness ties it high
    logic                       phy_dfi_ctrlupd_ack;
    logic                       phy_dfi_phyupd_req;
    logic [1:0]                 phy_dfi_phyupd_type;

    // Present so the BFM's signal binding resolves; the harness has none.
    logic                       phy_dfi_init_start;
    logic [DFI_CS_BUS_W-1:0]    phy_dfi_dram_clk_disable;
    logic                       phy_dfi_ctrlupd_req, phy_dfi_phyupd_ack;
    logic                       phy_dfi_error, phy_dfi_error_info, phy_dfi_crc_alert;
    logic                       phy_dfi_training_active, phy_dfi_training_phase;
    logic                       phy_dfi_parity_check, phy_dfi_freq_change_ack;
    logic                       phy_dfi_freq_change_req, phy_dfi_disconnect_req;
    logic                       phy_dfi_phymstr_req;
    assign phy_dfi_init_start       = 1'b0;
    assign phy_dfi_dram_clk_disable = '0;
    assign phy_dfi_ctrlupd_req      = 1'b0;
    assign phy_dfi_phyupd_ack       = 1'b0;

    gabbro_char_harness #(
        .CLKS_PER_BIT      (CLKS_PER_BIT),
        .NUM_RANKS         (NUM_RANKS),
        .NUM_BANKS         (NUM_BANKS),
        .ROW_WIDTH         (ROW_WIDTH),
        .COL_WIDTH         (COL_WIDTH),
        .DFI_RATE          (DFI_RATE),
        .DRAM_BL           (DRAM_BL),
        .DRAM_BEAT_WIDTH   (DRAM_BEAT_WIDTH),
        .DRAM_DEVICE_WIDTH (DRAM_DEVICE_WIDTH),
        .AXI_DATA_WIDTH    (AXI_DATA_WIDTH),
        .CLK_HZ            (CLK_HZ),
        .GABBRO_PERF_CNT   (GABBRO_PERF_CNT),
        .NUM_GEN           (NUM_GEN),
        .FIXED_TIMINGS     (FIXED_TIMINGS),
        .FIXED_T           (FIXED_T)
    ) u_dut (
        .aclk              (aclk),
        .aresetn           (aresetn),
        .i_uart_rx         (i_uart_rx),
        .o_uart_tx         (o_uart_tx),
        .o_led             (),
        .o_dfi_address     (phy_dfi_address),
        .o_dfi_bank        (phy_dfi_bank),
        .o_dfi_cas_n       (phy_dfi_cas_n),
        .o_dfi_ras_n       (phy_dfi_ras_n),
        .o_dfi_we_n        (phy_dfi_we_n),
        .o_dfi_cs_n        (phy_dfi_cs_n),
        .o_dfi_cke         (phy_dfi_cke),
        .o_dfi_odt         (phy_dfi_odt),
        .o_dfi_reset_n     (phy_dfi_reset_n),
        .o_dfi_wrdata      (phy_dfi_wrdata),
        .o_dfi_wrdata_en   (phy_dfi_wrdata_en),
        .o_dfi_wrdata_mask (phy_dfi_wrdata_mask),
        .o_dfi_rddata_en   (phy_dfi_rddata_en),
        .i_dfi_rddata      (phy_dfi_rddata),
        .i_dfi_rddata_valid(phy_dfi_rddata_valid),
        // No PHY CSR bank in sim: reads return 0.
        .o_phy_csr_adr     (),
        .o_phy_csr_we      (),
        .o_phy_csr_dat_w   (),
        .i_phy_csr_dat_r   (32'h0)
    );

    wire unused = ^{ phy_dfi_init_complete, phy_dfi_ctrlupd_ack, phy_dfi_phyupd_req,
                     phy_dfi_phyupd_type, phy_dfi_error, phy_dfi_error_info,
                     phy_dfi_crc_alert, phy_dfi_training_active,
                     phy_dfi_training_phase, phy_dfi_parity_check,
                     phy_dfi_freq_change_ack, phy_dfi_freq_change_req,
                     phy_dfi_disconnect_req, phy_dfi_phymstr_req };

endmodule : gabbro_char_uart_tb_top

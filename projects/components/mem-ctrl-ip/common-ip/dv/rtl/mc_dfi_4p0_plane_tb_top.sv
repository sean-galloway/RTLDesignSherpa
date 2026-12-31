// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// Macro testbench top for mc_dfi_4p0_plane, ODT window only: the command,
// write and read streams are tied idle; cocotb drives init_done_i,
// odt_static_i and the two clocks / resets and watches dfi_odt_o.
// DFI_CDC_EN is a parameter so one test body covers both builds.

`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_dfi_4p0_plane_tb_top
    import mc_common_pkg::*;
#(
    parameter int NUM_RANKS = 2,
    parameter bit DFI_CDC_EN = 1'b1
) (
    input  logic                 ctl_clk,
    input  logic                 ctl_rstn,
    input  logic                 dfi_clk,
    input  logic                 dfi_rstn,

    input  logic                 init_done,
    input  logic                 odt_static,

    output logic [NUM_RANKS-1:0] dfi_odt
);

    localparam int NUM_BANKS = 8;
    localparam int NUM_BG    = 4;
    localparam int ROW_WIDTH = 14;
    localparam int COL_WIDTH = 10;
    localparam int ADDR_WIDTH = 18;
    localparam int DFI_RATE  = 2;
    localparam int DRAM_BEAT_WIDTH = 64;
    localparam int DFI_DATA_WIDTH  = DRAM_BEAT_WIDTH * DFI_RATE;
    localparam int DFI_STRB_WIDTH  = DFI_DATA_WIDTH / 8;
    localparam int RKW = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1;
    localparam int BKW = $clog2(NUM_BANKS);
    localparam int BGW = $clog2(NUM_BG);
    localparam int CMD_DW = $bits(dram_op_e) + RKW + BKW + BGW + ROW_WIDTH + COL_WIDTH + 1;

    logic [ADDR_WIDTH-1:0]      w_address;
    logic [BKW-1:0]             w_bank;
    logic [1:0]                 w_bg;
    logic                       w_act_n, w_ras_n, w_cas_n, w_we_n;
    logic [NUM_RANKS-1:0]       w_cs;
    logic                       w_cke, w_parity;
    logic [DFI_DATA_WIDTH-1:0]  w_wrdata;
    logic [DFI_RATE-1:0]        w_wrdata_en;
    logic [DFI_STRB_WIDTH-1:0]  w_wrdata_mask;
    logic [NUM_RANKS-1:0]       w_wrdata_cs;
    logic [DFI_RATE-1:0]        w_rddata_en;
    logic [NUM_RANKS-1:0]       w_rddata_cs;
    logic                       w_init_start;
    logic                       w_cmd_ready, w_wd_ready, w_rd_valid, w_rd_last;
    logic [DFI_DATA_WIDTH-1:0]  w_rd_data;
    logic [DFI_STRB_WIDTH-1:0]  w_rd_dbi;
    logic [1:0]                 w_rd_resp;

    mc_dfi_4p0_plane #(
        .NUM_RANKS  (NUM_RANKS),
        .NUM_BANKS  (NUM_BANKS),
        .NUM_BG     (NUM_BG),
        .ROW_WIDTH  (ROW_WIDTH),
        .COL_WIDTH  (COL_WIDTH),
        .ADDR_WIDTH (ADDR_WIDTH),
        .DFI_RATE   (DFI_RATE),
        .DRAM_BEAT_WIDTH(DRAM_BEAT_WIDTH),
        .DFI_CDC_EN (DFI_CDC_EN)
    ) u_dut (
        .ctl_clk            (ctl_clk),
        .ctl_rstn           (ctl_rstn),
        .cmd_valid_i        (1'b0),
        .cmd_ready_o        (w_cmd_ready),
        .cmd_data_i         ('0),
        .wd_valid_i         (1'b0),
        .wd_ready_o         (w_wd_ready),
        .wd_data_i          ('0),
        .wd_strb_i          ('0),
        .wd_dbi_i           ('0),
        .wd_last_i          (1'b0),
        .rd_valid_o         (w_rd_valid),
        .rd_ready_i         (1'b1),
        .rd_data_o          (w_rd_data),
        .rd_dbi_o           (w_rd_dbi),
        .rd_resp_o          (w_rd_resp),
        .rd_last_o          (w_rd_last),
        .init_busy_i        (~init_done),
        .init_done_i        (init_done),
        .odt_static_i       (odt_static),
        .rd_dbi_en_i        (1'b0),
        .wr_dbi_en_i        (1'b0),
        .memtype_i          (MEMTYPE_DDR4),
        .parity_en_i        (1'b0),
        .gear_i             (2'd0),
        .rd_phase_i         ('0),
        .wr_phase_i         ('0),
        .t_phy_wrlat_i      (8'd0),
        .t_rddata_en_i      (8'd0),
        .cke_i              (1'b0),
        .dfi_clk            (dfi_clk),
        .dfi_rstn           (dfi_rstn),
        .dfi_address_o      (w_address),
        .dfi_bank_o         (w_bank),
        .dfi_bg_o           (w_bg),
        .dfi_act_n_o        (w_act_n),
        .dfi_ras_n_o        (w_ras_n),
        .dfi_cas_n_o        (w_cas_n),
        .dfi_we_n_o         (w_we_n),
        .dfi_cs_o           (w_cs),
        .dfi_cke_o          (w_cke),
        .dfi_parity_in_o    (w_parity),
        .dfi_odt_o          (dfi_odt),
        .dfi_wrdata_o       (w_wrdata),
        .dfi_wrdata_en_o    (w_wrdata_en),
        .dfi_wrdata_mask_o  (w_wrdata_mask),
        .dfi_wrdata_cs_o    (w_wrdata_cs),
        .dfi_rddata_en_o    (w_rddata_en),
        .dfi_rddata_i       ('0),
        .dfi_rddata_valid_i ('0),
        .dfi_rddata_dbi_i   ('0),
        .dfi_rddata_cs_o    (w_rddata_cs),
        .dfi_init_start_o   (w_init_start),
        .dfi_init_complete_i(1'b1)
    );

    wire unused = &{1'b0, w_address, w_bank, w_bg, w_act_n, w_ras_n, w_cas_n,
                    w_we_n, w_cs, w_cke, w_parity, w_wrdata, w_wrdata_en,
                    w_wrdata_mask, w_wrdata_cs, w_rddata_en, w_rddata_cs,
                    w_init_start, w_cmd_ready, w_wd_ready, w_rd_valid,
                    w_rd_last, w_rd_data, w_rd_dbi, w_rd_resp, 1'b0};

endmodule : mc_dfi_4p0_plane_tb_top

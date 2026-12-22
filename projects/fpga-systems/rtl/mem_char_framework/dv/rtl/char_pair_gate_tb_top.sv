// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: char_pair_gate_tb_top
// Purpose: GAXI-facing wrapper for the char_pair_gate unit test
//==============================================================================
// The gate's channels are bare handshakes. Each gets an 8-bit tag that rides
// alongside, untouched, so RDS-DV GAXI masters and slaves can drive and
// receive them:
//   arm_* (GAXI master, the refill engine)  -> gate -> ars_* (GAXI slave, the merge)
//   awm_* (GAXI master, the victim engine)  -> gate -> aws_* (GAXI slave, the merge)
//   bm_*  (GAXI master, the controller's B)  -> always accepted; the handshake
//                                               is the gate's b_hs_i
//==============================================================================
`timescale 1ns / 1ps

module char_pair_gate_tb_top (
    input  logic       aclk,
    input  logic       aresetn,

    input  logic       en,
    input  logic [3:0] depth,
    input  logic [7:0] copy,
    input  logic       clear,

    input  logic       arm_valid,
    output logic       arm_ready,
    input  logic [7:0] arm_tag,
    output logic       ars_valid,
    input  logic       ars_ready,
    output logic [7:0] ars_tag,

    input  logic       awm_valid,
    output logic       awm_ready,
    input  logic [7:0] awm_tag,
    output logic       aws_valid,
    input  logic       aws_ready,
    output logic [7:0] aws_tag,

    input  logic       bm_valid,
    output logic       bm_ready,
    input  logic [7:0] bm_tag
);
    assign ars_tag  = arm_tag;
    assign aws_tag  = awm_tag;
    assign bm_ready = 1'b1;

    char_pair_gate u_dut (
        .clk        (aclk),
        .rst_n      (aresetn),
        .en_i       (en),
        .depth_i    (depth),
        .copy_i     (copy),
        .clear_i    (clear),
        .ar_valid_i (arm_valid),
        .ar_ready_o (arm_ready),
        .ar_valid_o (ars_valid),
        .ar_ready_i (ars_ready),
        .aw_valid_i (awm_valid),
        .aw_ready_o (awm_ready),
        .aw_valid_o (aws_valid),
        .aw_ready_i (aws_ready),
        .b_hs_i     (bm_valid && bm_ready)
    );

    // bm_tag is carried for the BFM only
    logic unused_ok;
    assign unused_ok = &{1'b0, bm_tag};
endmodule : char_pair_gate_tb_top

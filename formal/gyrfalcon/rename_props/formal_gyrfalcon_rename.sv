// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: formal_gyrfalcon_rename
// Purpose: Harness for the properties spliced into gyrfalcon_rename
//          (gyrfalcon_rename_props.svh; riscv-ip/gyrfalcon-rv32ima
//          TASK-003).  Every rename input is free; the spliced shadow ROB
//          constrains them to what gyrfalcon_core drives (dispatch in
//          order, commits from the head, restores to a live checkpoint,
//          CDB writes for live producers) and checks the rename state
//          against it.  Reset is held for the first two cycles.
//          Sized down for the solver: ROB_ENTRIES 4 (NUM_PREGS 36, the
//          sizing invariant) and NUM_CKPT 2.  The rules do not depend on
//          the size; a small free list wraps sooner, which is where the
//          pointer cases are.  CKPT_EN selects the RECOVERY_MODE:
//          0 = FLUSH_RESTART (flush only), 1 = CKPT_RESTORE.
//
// Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md §5
// Subsystem: riscv-ip/gyrfalcon-rv32ima
//
// Author: sean galloway
// Created: 2026-12-01

`timescale 1ns / 1ps

module formal_gyrfalcon_rename #(
    parameter bit CKPT_EN     = 1'b1,
    parameter int ROB_ENTRIES = 4,
    parameter int NUM_CKPT    = 2,
    // 1: rd / rs1 / rs2 name only x0..x3.  Rename treats every architectural
    // register alike, so four keep every aliasing case (x0, WAW, WAR,
    // same-rd pairs); the other 28 map entries stay checked (identity).
    parameter bit REG4        = 1'b1,
    localparam int NUM_PREGS = 32 + ROB_ENTRIES,
    localparam int PW  = $clog2(NUM_PREGS),
    localparam int CKW = (NUM_CKPT > 1) ? $clog2(NUM_CKPT) : 1
) (
    input  logic                clk,
    input  logic                adv,
    input  logic                flush,
    input  logic [1:0][4:0]     rs1,
    input  logic [1:0][4:0]     rs2,
    input  logic [1:0][4:0]     rd,
    input  logic [1:0]          has_rd,
    input  logic [1:0]          alloc,
    input  logic [1:0]          cdb_valid,
    input  logic [1:0][PW-1:0]  cdb_tag,
    input  logic [1:0]          commit_alloc,
    input  logic [1:0][4:0]     commit_rd,
    input  logic [1:0][PW-1:0]  commit_pd,
    input  logic [1:0][PW-1:0]  commit_pd_old,
    input  logic                ckpt_save,
    input  logic                ckpt_slot,
    input  logic [CKW-1:0]      ckpt_id,
    input  logic                restore,
    input  logic [CKW-1:0]      restore_id
);

    logic [1:0] r_rst_cnt = 2'd0;
    logic       rst_n;

    always_ff @(posedge clk) begin
        if (r_rst_cnt != 2'd2) r_rst_cnt <= r_rst_cnt + 2'd1;
    end
    assign rst_n = (r_rst_cnt == 2'd2);

    always @* begin
        if (REG4) begin
            for (int s = 0; s < 2; s++) begin
                assume (rd[s]  < 5'd4);
                assume (rs1[s] < 5'd4);
                assume (rs2[s] < 5'd4);
            end
        end
    end

    gyrfalcon_rename #(
        .NUM_PREGS   (NUM_PREGS),
        .ROB_ENTRIES (ROB_ENTRIES),
        .CKPT_EN     (CKPT_EN),
        .NUM_CKPT    (NUM_CKPT)
    ) u_rn (
        .clk           (clk),
        .rst_n         (rst_n),
        .adv           (adv),
        .flush         (flush),
        .rs1           (rs1),
        .rs2           (rs2),
        .rd            (rd),
        .has_rd        (has_rd),
        .ps1           (),
        .ps2           (),
        .rdy1          (),
        .rdy2          (),
        .pd_new        (),
        .pd_old        (),
        .free_cnt      (),
        .alloc         (alloc),
        .cdb_valid     (cdb_valid),
        .cdb_tag       (cdb_tag),
        .commit_alloc  (commit_alloc),
        .commit_rd     (commit_rd),
        .commit_pd     (commit_pd),
        .commit_pd_old (commit_pd_old),
        .ckpt_save     (ckpt_save),
        .ckpt_slot     (ckpt_slot),
        .ckpt_id       (ckpt_id),
        .restore       (restore),
        .restore_id    (restore_id)
    );

endmodule : formal_gyrfalcon_rename

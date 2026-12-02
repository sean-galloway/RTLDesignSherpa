// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: formal_gyrfalcon_rob
// Purpose: Harness for the properties spliced into gyrfalcon_rob
//          (gyrfalcon_rob_props.svh; riscv-ip/gyrfalcon-rv32ima TASK-003,
//          PRD §5 "in-order commit").  Every ROB input is free; the spliced
//          shadow queue constrains them to what gyrfalcon_core drives and
//          checks the head against it.  Reset is held for the first two
//          cycles.  ROB_ENTRIES 4 for the solver (the pointer arithmetic
//          wraps every four allocations, which is where it can go wrong).
//
// Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md §5
// Subsystem: riscv-ip/gyrfalcon-rv32ima
//
// Author: sean galloway
// Created: 2026-12-01

`timescale 1ns / 1ps

module formal_gyrfalcon_rob #(
    parameter int ROB_ENTRIES = 4,
    parameter int PW          = 6,
    parameter int STW         = 4,
    localparam int RW = $clog2(ROB_ENTRIES)
) (
    input  logic                  clk,
    input  logic                  adv,
    input  logic                  flush,
    input  logic [1:0]            alloc,
    input  logic [1:0][31:0]      alloc_pc,
    input  logic [1:0][31:0]      alloc_insn,
    input  logic [1:0][31:0]      alloc_next_pc,
    input  logic [1:0]            alloc_done,
    input  logic [1:0][3:0]       alloc_exc,
    input  logic [1:0][4:0]       alloc_rd,
    input  logic [1:0][PW-1:0]    alloc_pd,
    input  logic [1:0][PW-1:0]    alloc_pd_old,
    input  logic [1:0][PW-1:0]    alloc_ps1,
    input  logic [1:0]            alloc_is_load,
    input  logic [1:0]            alloc_is_store,
    input  logic [1:0]            alloc_fence,
    input  logic [3:0]            alloc_ser,
    input  logic [STW-1:0]        alloc_stamp,
    input  logic [1:0]            alloc_pred_taken,
    input  logic [1:0][31:0]      alloc_pred_npc,
    input  logic [1:0]            alloc_ckpt,
    input  logic                  restore_valid,
    input  logic [RW-1:0]         restore_idx,
    input  logic [2:0]            cmp_valid,
    input  logic [2:0][RW-1:0]    cmp_idx,
    input  logic [2:0][3:0]       cmp_exc,
    input  logic [2:0]            cmp_set_npc,
    input  logic [2:0][31:0]      cmp_next_pc,
    input  logic [2:0]            cmp_mispredict,
    input  logic [2:0][31:0]      cmp_mem_addr,
    input  logic [2:0][31:0]      cmp_mem_rdata,
    input  logic [2:0][31:0]      cmp_rs1,
    input  logic [2:0][31:0]      cmp_rs2,
    input  logic [2:0]            iss_valid,
    input  logic [2:0][RW-1:0]    iss_idx,
    input  logic [2:0][STW-1:0]   iss_seq,
    input  logic [1:0]            retire_cnt
);

    logic [1:0] r_rst_cnt = 2'd0;
    logic       rst_n;

    always_ff @(posedge clk) begin
        if (r_rst_cnt != 2'd2) r_rst_cnt <= r_rst_cnt + 2'd1;
    end
    assign rst_n = (r_rst_cnt == 2'd2);

    gyrfalcon_rob #(
        .ROB_ENTRIES (ROB_ENTRIES),
        .PW          (PW),
        .STW         (STW)
    ) u_rob (
        .clk              (clk),
        .rst_n            (rst_n),
        .adv              (adv),
        .flush            (flush),
        .alloc            (alloc),
        .alloc_pc         (alloc_pc),
        .alloc_insn       (alloc_insn),
        .alloc_next_pc    (alloc_next_pc),
        .alloc_done       (alloc_done),
        .alloc_exc        (alloc_exc),
        .alloc_rd         (alloc_rd),
        .alloc_pd         (alloc_pd),
        .alloc_pd_old     (alloc_pd_old),
        .alloc_ps1        (alloc_ps1),
        .alloc_is_load    (alloc_is_load),
        .alloc_is_store   (alloc_is_store),
        .alloc_fence      (alloc_fence),
        .alloc_ser        (alloc_ser),
        .alloc_stamp      (alloc_stamp),
        .alloc_pred_taken (alloc_pred_taken),
        .alloc_pred_npc   (alloc_pred_npc),
        .alloc_ckpt       (alloc_ckpt),
        .restore_valid    (restore_valid),
        .restore_idx      (restore_idx),
        .alloc_idx        (),
        .free_cnt         (),
        .empty            (),
        .head_idx         (),
        .cmp_valid        (cmp_valid),
        .cmp_idx          (cmp_idx),
        .cmp_exc          (cmp_exc),
        .cmp_set_npc      (cmp_set_npc),
        .cmp_next_pc      (cmp_next_pc),
        .cmp_mispredict   (cmp_mispredict),
        .cmp_mem_addr     (cmp_mem_addr),
        .cmp_mem_rdata    (cmp_mem_rdata),
        .cmp_rs1          (cmp_rs1),
        .cmp_rs2          (cmp_rs2),
        .iss_valid        (iss_valid),
        .iss_idx          (iss_idx),
        .iss_seq          (iss_seq),
        .head_valid       (),
        .head_done        (),
        .head_pc          (),
        .head_insn        (),
        .head_next_pc     (),
        .head_mispredict  (),
        .head_exc         (),
        .head_rd          (),
        .head_pd          (),
        .head_pd_old      (),
        .head_ps1         (),
        .head_is_load     (),
        .head_is_store    (),
        .head_fence       (),
        .head_ser         (),
        .head_mem_addr    (),
        .head_mem_rdata   (),
        .head_rs1         (),
        .head_rs2         (),
        .head_stamp       (),
        .head_iss         (),
        .head_pred_taken  (),
        .head_pred_npc    (),
        .head_ckpt        (),
        .retire_cnt       (retire_cnt)
    );

endmodule : formal_gyrfalcon_rob

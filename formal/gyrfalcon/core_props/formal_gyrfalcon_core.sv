// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: formal_gyrfalcon_core
// Purpose: Harness for the properties spliced into gyrfalcon_core
//          (gyrfalcon_core_props.svh; riscv-ip/gyrfalcon-rv32ima TASK-003,
//          PRD §5).  The cacheless gyrfalcon-A core (CACHE_EN 0, A_EXT 1,
//          dual dispatch and commit) with every input free: the fetched
//          pair, load data, mem_wait (any pattern) and the three interrupt
//          lines, so traps, interrupts, mret, mispredicts, restores, store
//          drains and the head A unit all occur.  Reset is held for the
//          first two cycles; the core's own 3-flop synchronizer follows.
//          Sized down for the solver: ROB 4 (36 physical registers), two
//          entries per station, a 2-entry store buffer, 2 checkpoints, no
//          M unit and no predictor (predict-not-taken still mispredicts
//          every taken branch).  RECOVERY_MODE is set per task.
//
// Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md §5
// Subsystem: riscv-ip/gyrfalcon-rv32ima
//
// Author: sean galloway
// Created: 2026-12-01

`timescale 1ns / 1ps

module formal_gyrfalcon_core #(
    parameter int RECOVERY_MODE = 1,
    parameter bit M_EXT         = 1'b0,
    // 1: every fetched word names only x0..x3: rd, rs1 and rs2 below 4 in
    // the formats where the field is a register (a CSR address, an
    // immediate or a U/J immediate is left free, so CSR writes and
    // interrupt enables stay reachable).  Rename and the stations treat
    // every architectural register alike, so four keep every aliasing case
    // (x0, WAW, WAR, same-rd pairs) at a fraction of the solver's choices.
    parameter bit REG4          = 1'b1
) (
    input  logic        clk,
    input  logic        mem_wait,
    input  logic [63:0] imem_rdata,
    input  logic [31:0] dmem_rdata,
    input  logic        irq_software,
    input  logic        irq_timer,
    input  logic        irq_external
);

    logic [1:0] r_rst_cnt = 2'd0;
    logic       rst_n;

    always_ff @(posedge clk) begin
        if (r_rst_cnt != 2'd2) r_rst_cnt <= r_rst_cnt + 2'd1;
    end
    assign rst_n = (r_rst_cnt == 2'd2);

    function automatic logic f_has_rd(input logic [6:0] op);
        f_has_rd = (op == 7'b0110011) || (op == 7'b0010011) || (op == 7'b0000011) ||
               (op == 7'b1100111) || (op == 7'b0110111) || (op == 7'b0010111) ||
               (op == 7'b1101111) || (op == 7'b1110011) || (op == 7'b0101111);
    endfunction
    function automatic logic f_has_rs1(input logic [6:0] op);
        f_has_rs1 = (op == 7'b0110011) || (op == 7'b0010011) || (op == 7'b0000011) ||
               (op == 7'b0100011) || (op == 7'b1100011) || (op == 7'b1100111) ||
               (op == 7'b0101111);
    endfunction
    function automatic logic f_has_rs2(input logic [6:0] op);
        f_has_rs2 = (op == 7'b0110011) || (op == 7'b0100011) || (op == 7'b1100011) ||
               (op == 7'b0101111);
    endfunction

    always @* begin
        if (REG4) begin
            for (int h = 0; h < 2; h++) begin
                if (f_has_rd(imem_rdata[32*h +: 7]))  assume (imem_rdata[32*h + 11 -: 3] == 3'd0);
                if (f_has_rs1(imem_rdata[32*h +: 7])) assume (imem_rdata[32*h + 19 -: 3] == 3'd0);
                if (f_has_rs2(imem_rdata[32*h +: 7])) assume (imem_rdata[32*h + 24 -: 3] == 3'd0);
            end
        end
    end

    gyrfalcon_core #(
        .RESET_ADDR     (32'h0000_0000),
        .DISPATCH_W     (2),
        .COMMIT_W       (2),
        .NUM_PREGS      (36),
        .ROB_ENTRIES    (4),
        .RS_ALU_ENTRIES (2),
        .RS_LS_ENTRIES  (2),
        .SB_ENTRIES     (2),
        .RECOVERY_MODE  (RECOVERY_MODE),
        .NUM_CKPT       (2),
        .RESTORE_REG    (1'b0),
        .M_EXT          (M_EXT),
        .MUL_DSP        (1'b1),
        .BP_EN          (1'b0),
        .CACHE_EN       (1'b0),
        .A_EXT          (1'b1)
    ) u_core (
        .clk                 (clk),
        .rst_n               (rst_n),
        .mem_wait            (mem_wait),
        .imem_addr           (),
        .imem_addr_next      (),
        .imem_rdata          (imem_rdata),
        .imem_stall          (1'b0),
        .imem_fault          (1'b0),
        .dmem_req            (),
        .dmem_ready          (1'b1),
        .dmem_addr           (),
        .dmem_rdata          (dmem_rdata),
        .dmem_rvalid         (1'b0),
        .dmem_rerr           (1'b0),
        .dmem_wstrb          (),
        .dmem_wdata          (),
        .fencei_req          (),
        .fencei_done         (1'b0),
        .irq_software        (irq_software),
        .irq_timer           (irq_timer),
        .irq_external        (irq_external),
        .irq_buserr          (1'b0),
        .buserr_info         (32'd0),
        .buserr_clear        (),
        .rvfi_valid          (),
        .rvfi_order          (),
        .rvfi_pc_rdata       (),
        .rvfi_pc_wdata       (),
        .rvfi_insn           (),
        .rvfi_trap           (),
        .rvfi_rs1_addr       (),
        .rvfi_rs2_addr       (),
        .rvfi_rs1_rdata      (),
        .rvfi_rs2_rdata      (),
        .rvfi_rd_addr        (),
        .rvfi_rd_wdata       (),
        .rvfi_mem_addr       (),
        .rvfi_mem_rmask      (),
        .rvfi_mem_wmask      (),
        .rvfi_mem_rdata      (),
        .rvfi_mem_wdata      (),
        .rvfi_trap_cause     (),
        .rvfi_bp_pred_taken  (),
        .rvfi_bp_pred_target (),
        .rvfi_bp_mispredict  (),
        .rvfi_rob_idx        (),
        .rvfi_iss_seq        (),
        .rvfi_dsp_lat        ()
    );

endmodule : formal_gyrfalcon_core

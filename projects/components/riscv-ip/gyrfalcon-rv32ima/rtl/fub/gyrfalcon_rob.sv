// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: gyrfalcon_rob
// Purpose: The reorder buffer (PRD §4.1, G4): a circular buffer allocated in
//          program order at dispatch, completed out of order by the
//          execute units, and retired in order from the head.  It holds no
//          result values (merged PRF, G9); it holds what the head needs to
//          commit or trap, and what RVFI reports.
//
// Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
// Subsystem: riscv-ip/gyrfalcon-rv32ima
//
// Author: sean galloway
// Created: 2026-11-29
//
// Parameters:
//   - ROB_ENTRIES: depth (power of two; PRD default 32).
//   - PW: physical register tag width.
//
// Notes:
//   - Three completion ports: 0 = ALU0, 1 = ALU1 or the LSU's load
//     writeback (they share CDB1 and never complete together), 2 = the
//     LSU's address stage (a store, or a load / store that faults there).
//     Each writes a different entry in a cycle.
//   - next_pc is set at allocation to the fall-through (or the JAL target
//     decode redirected to) and overwritten by an ALU completion, so every
//     entry reports its RVFI pc_wdata from one field.
//   - Flush empties the buffer (FLUSH_RESTART and traps, both taken at the
//     head, so nothing older than the flush point is left in it).
//   - Stage 1 (DISPATCH_W = COMMIT_W = 1): one allocation and one retire a
//     cycle.

`timescale 1ns / 1ps

`include "reset_defs.svh"

module gyrfalcon_rob #(
    parameter int ROB_ENTRIES = 32,
    parameter int PW          = 6,
    localparam int RW = $clog2(ROB_ENTRIES)
) (
    input  logic          clk,
    input  logic          rst_n,
    input  logic          adv,
    input  logic          flush,
    // Allocate (dispatch)
    input  logic          alloc,
    input  logic [31:0]   alloc_pc,
    input  logic [31:0]   alloc_insn,
    input  logic [31:0]   alloc_next_pc,
    input  logic          alloc_done,      // completes at dispatch (decode exception, fence)
    input  logic [3:0]    alloc_exc,
    input  logic [4:0]    alloc_rd,        // 0 when the instruction writes no register
    input  logic [PW-1:0] alloc_pd,
    input  logic [PW-1:0] alloc_pd_old,
    input  logic [PW-1:0] alloc_ps1,
    input  logic          alloc_is_load,
    input  logic          alloc_is_store,
    input  logic          alloc_fence,
    input  gyrfalcon_pkg::ser_e alloc_ser,
    output logic [RW-1:0] alloc_idx,
    output logic          full,
    output logic          empty,
    output logic [RW-1:0] head_idx,
    // Completion
    input  logic [2:0]            cmp_valid,
    input  logic [2:0][RW-1:0]    cmp_idx,
    input  logic [2:0][3:0]       cmp_exc,
    input  logic [2:0]            cmp_set_npc,     // write next_pc / mispredict
    input  logic [2:0][31:0]      cmp_next_pc,
    input  logic [2:0]            cmp_mispredict,
    input  logic [2:0][31:0]      cmp_mem_addr,
    input  logic [2:0][31:0]      cmp_mem_rdata,
    input  logic [2:0][31:0]      cmp_rs1,
    input  logic [2:0][31:0]      cmp_rs2,
    // Head (oldest in flight)
    output logic          head_valid,
    output logic          head_done,
    output logic [31:0]   head_pc,
    output logic [31:0]   head_insn,
    output logic [31:0]   head_next_pc,
    output logic          head_mispredict,
    output logic [3:0]    head_exc,
    output logic [4:0]    head_rd,
    output logic [PW-1:0] head_pd,
    output logic [PW-1:0] head_pd_old,
    output logic [PW-1:0] head_ps1,
    output logic          head_is_load,
    output logic          head_is_store,
    output logic          head_fence,
    output gyrfalcon_pkg::ser_e head_ser,
    output logic [31:0]   head_mem_addr,
    output logic [31:0]   head_mem_rdata,
    output logic [31:0]   head_rs1,
    output logic [31:0]   head_rs2,
    input  logic          retire         // the head leaves (commit or trap)
);

    import gyrfalcon_pkg::*;

    logic [RW:0] r_head, r_tail;

    logic          r_done      [ROB_ENTRIES];
    logic [31:0]   r_pc        [ROB_ENTRIES];
    logic [31:0]   r_insn      [ROB_ENTRIES];
    logic [31:0]   r_next_pc   [ROB_ENTRIES];
    logic          r_mispred   [ROB_ENTRIES];
    logic [3:0]    r_exc       [ROB_ENTRIES];
    logic [4:0]    r_rd        [ROB_ENTRIES];
    logic [PW-1:0] r_pd        [ROB_ENTRIES];
    logic [PW-1:0] r_pd_old    [ROB_ENTRIES];
    logic [PW-1:0] r_ps1       [ROB_ENTRIES];
    logic          r_is_load   [ROB_ENTRIES];
    logic          r_is_store  [ROB_ENTRIES];
    logic          r_fence     [ROB_ENTRIES];
    ser_e          r_ser       [ROB_ENTRIES];
    logic [31:0]   r_mem_addr  [ROB_ENTRIES];
    logic [31:0]   r_mem_rdata [ROB_ENTRIES];
    logic [31:0]   r_rs1       [ROB_ENTRIES];
    logic [31:0]   r_rs2       [ROB_ENTRIES];

    logic [RW-1:0] w_h;
    assign w_h       = r_head[RW-1:0];
    assign alloc_idx = r_tail[RW-1:0];
    assign head_idx  = w_h;
    assign empty     = (r_head == r_tail);
    assign full      = (r_head[RW-1:0] == r_tail[RW-1:0]) && (r_head[RW] != r_tail[RW]);

    // ---- Pointers ---------------------------------------------------------
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_head <= '0;
            r_tail <= '0;
        end else if (adv) begin
            if (flush) begin
                r_head <= r_head + (RW+1)'(retire);
                r_tail <= r_head + (RW+1)'(retire);
            end else begin
                if (retire) r_head <= r_head + 1'b1;
                if (alloc)  r_tail <= r_tail + 1'b1;
            end
        end
    )

    // ---- Done bits (reset: an empty buffer reads none done) --------------
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            for (int i = 0; i < ROB_ENTRIES; i++) r_done[i] <= 1'b0;
        end else if (adv) begin
            for (int c = 0; c < 3; c++) begin
                if (cmp_valid[c]) r_done[cmp_idx[c]] <= 1'b1;
            end
            if (alloc && !flush) r_done[alloc_idx] <= alloc_done;
        end
    )

    // ---- Payload (no reset: written at allocation before any read) -------
    always_ff @(posedge clk) begin
        if (adv) begin
            for (int c = 0; c < 3; c++) begin
                if (cmp_valid[c]) begin
                    if (cmp_exc[c] != EXC_NONE) r_exc[cmp_idx[c]] <= cmp_exc[c];
                    if (cmp_set_npc[c]) begin
                        r_next_pc[cmp_idx[c]] <= cmp_next_pc[c];
                        r_mispred[cmp_idx[c]] <= cmp_mispredict[c];
                    end
                    r_mem_addr[cmp_idx[c]]  <= cmp_mem_addr[c];
                    r_mem_rdata[cmp_idx[c]] <= cmp_mem_rdata[c];
                    r_rs1[cmp_idx[c]]       <= cmp_rs1[c];
                    r_rs2[cmp_idx[c]]       <= cmp_rs2[c];
                end
            end
            if (alloc && !flush) begin
                r_pc[alloc_idx]       <= alloc_pc;
                r_insn[alloc_idx]     <= alloc_insn;
                r_next_pc[alloc_idx]  <= alloc_next_pc;
                r_mispred[alloc_idx]  <= 1'b0;
                r_exc[alloc_idx]      <= alloc_exc;
                r_rd[alloc_idx]       <= alloc_rd;
                r_pd[alloc_idx]       <= alloc_pd;
                r_pd_old[alloc_idx]   <= alloc_pd_old;
                r_ps1[alloc_idx]      <= alloc_ps1;
                r_is_load[alloc_idx]  <= alloc_is_load;
                r_is_store[alloc_idx] <= alloc_is_store;
                r_fence[alloc_idx]    <= alloc_fence;
                r_ser[alloc_idx]      <= alloc_ser;
                r_mem_addr[alloc_idx] <= '0;
                r_mem_rdata[alloc_idx] <= '0;
                r_rs1[alloc_idx]      <= '0;
                r_rs2[alloc_idx]      <= '0;
            end
        end
    end

    // ---- Head ---------------------------------------------------------------
    assign head_valid      = ~empty;
    assign head_done       = r_done[w_h];
    assign head_pc         = r_pc[w_h];
    assign head_insn       = r_insn[w_h];
    assign head_next_pc    = r_next_pc[w_h];
    assign head_mispredict = r_mispred[w_h];
    assign head_exc        = r_exc[w_h];
    assign head_rd         = r_rd[w_h];
    assign head_pd         = r_pd[w_h];
    assign head_pd_old     = r_pd_old[w_h];
    assign head_ps1        = r_ps1[w_h];
    assign head_is_load    = r_is_load[w_h];
    assign head_is_store   = r_is_store[w_h];
    assign head_fence      = r_fence[w_h];
    assign head_ser        = r_ser[w_h];
    assign head_mem_addr   = r_mem_addr[w_h];
    assign head_mem_rdata  = r_mem_rdata[w_h];
    assign head_rs1        = r_rs1[w_h];
    assign head_rs2        = r_rs2[w_h];

endmodule : gyrfalcon_rob

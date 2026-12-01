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
//   - next_pc is set at allocation to the next PC the front end followed
//     (the fall-through, a JAL's target, or a branch or JALR's predicted
//     next PC, stage 4) and overwritten by an ALU completion, so every
//     entry reports its RVFI pc_wdata from one field.  The prediction
//     itself (pred_taken, pred_npc) stays for commit-time training and
//     RVFI.
//   - ckpt marks an entry that holds a branch checkpoint (CKPT_RESTORE):
//     its commit frees the oldest checkpoint.
//   - Restore (CKPT_RESTORE, stage 4): the tail returns to the entry after
//     the mispredicted branch (restore_idx), emptying every younger entry
//     in one cycle.  Completions of younger instructions in that cycle may
//     still write their (now empty) entries; an allocation rewrites every
//     field it reads, so nothing stale survives.  A flush wins.
//   - Flush empties the buffer (FLUSH_RESTART and traps, both taken at the
//     head, so nothing older than the flush point is left in it).
//   - Two allocations a cycle (stage 3, G10): slot 0 at the tail, slot 1
//     behind it; slot 1 allocates only with slot 0.  free_cnt is the
//     number of empty entries.
//   - Two head views: slot 0 is the head, slot 1 the entry behind it
//     (head_valid[1] when the buffer holds two).  retire_cnt (0..2) is how
//     many leave this cycle, in order; the core retires slot 1 only with
//     slot 0, and flushes only with slot 0 alone.
//   - Observation (G19, RVFI only): each entry keeps its dispatch cycle and
//     the issue sequence number its last issue stamped (three issue ports:
//     ALU0, ALU1 and LS select).  A load that replays is stamped again.

`timescale 1ns / 1ps

`include "reset_defs.svh"

module gyrfalcon_rob #(
    parameter int ROB_ENTRIES = 32,
    parameter int PW          = 6,
    parameter int STW         = 16,             // G19 stamp width
    localparam int RW = $clog2(ROB_ENTRIES)
) (
    input  logic                  clk,
    input  logic                  rst_n,
    input  logic                  adv,
    input  logic                  flush,
    // Allocate (dispatch), slot 0 older
    input  logic [1:0]            alloc,
    input  logic [1:0][31:0]      alloc_pc,
    input  logic [1:0][31:0]      alloc_insn,
    input  logic [1:0][31:0]      alloc_next_pc,
    input  logic [1:0]            alloc_done,      // completes at dispatch (decode exception, fence)
    input  logic [1:0][3:0]       alloc_exc,
    input  logic [1:0][4:0]       alloc_rd,        // 0 when the instruction writes no register
    input  logic [1:0][PW-1:0]    alloc_pd,
    input  logic [1:0][PW-1:0]    alloc_pd_old,
    input  logic [1:0][PW-1:0]    alloc_ps1,
    input  logic [1:0]            alloc_is_load,
    input  logic [1:0]            alloc_is_store,
    input  logic [1:0]            alloc_fence,
    input  gyrfalcon_pkg::ser_e [1:0] alloc_ser,
    input  logic [STW-1:0]        alloc_stamp,     // this cycle (G19)
    input  logic [1:0]            alloc_pred_taken,
    input  logic [1:0][31:0]      alloc_pred_npc,
    input  logic [1:0]            alloc_ckpt,
    // Restore (CKPT_RESTORE): the tail moves to restore_idx + 1
    input  logic                  restore_valid,
    input  logic [RW-1:0]         restore_idx,
    output logic [1:0][RW-1:0]    alloc_idx,
    output logic [RW:0]           free_cnt,
    output logic                  empty,
    output logic [RW-1:0]         head_idx,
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
    // Issue stamps (G19)
    input  logic [2:0]            iss_valid,
    input  logic [2:0][RW-1:0]    iss_idx,
    input  logic [2:0][STW-1:0]   iss_seq,
    // Head (slot 0 oldest in flight, slot 1 behind it)
    output logic [1:0]            head_valid,
    output logic [1:0]            head_done,
    output logic [1:0][31:0]      head_pc,
    output logic [1:0][31:0]      head_insn,
    output logic [1:0][31:0]      head_next_pc,
    output logic [1:0]            head_mispredict,
    output logic [1:0][3:0]       head_exc,
    output logic [1:0][4:0]       head_rd,
    output logic [1:0][PW-1:0]    head_pd,
    output logic [1:0][PW-1:0]    head_pd_old,
    output logic [1:0][PW-1:0]    head_ps1,
    output logic [1:0]            head_is_load,
    output logic [1:0]            head_is_store,
    output logic [1:0]            head_fence,
    output gyrfalcon_pkg::ser_e [1:0] head_ser,
    output logic [1:0][31:0]      head_mem_addr,
    output logic [1:0][31:0]      head_mem_rdata,
    output logic [1:0][31:0]      head_rs1,
    output logic [1:0][31:0]      head_rs2,
    output logic [1:0][STW-1:0]   head_stamp,
    output logic [1:0][STW-1:0]   head_iss,
    output logic [1:0]            head_pred_taken,
    output logic [1:0][31:0]      head_pred_npc,
    output logic [1:0]            head_ckpt,
    input  logic [1:0]            retire_cnt       // 0, 1 or 2 leave (commit or trap)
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
    logic [STW-1:0] r_stamp    [ROB_ENTRIES];
    logic [STW-1:0] r_iss      [ROB_ENTRIES];
    logic          r_ptaken    [ROB_ENTRIES];
    logic [31:0]   r_pnpc      [ROB_ENTRIES];
    logic          r_ckpt      [ROB_ENTRIES];

    logic [RW:0]   w_count;
    logic [1:0][RW-1:0] w_h;
    assign w_count      = r_tail - r_head;
    assign w_h[0]       = r_head[RW-1:0];
    assign w_h[1]       = r_head[RW-1:0] + 1'b1;
    assign alloc_idx[0] = r_tail[RW-1:0];
    assign alloc_idx[1] = r_tail[RW-1:0] + 1'b1;
    assign head_idx     = w_h[0];
    assign empty        = (w_count == '0);
    assign free_cnt     = (RW+1)'(ROB_ENTRIES) - w_count;

    // ---- Pointers ---------------------------------------------------------
    logic [RW:0] w_head_next;
    logic [RW-1:0] w_rs_dist;       // restore_idx's distance from the head
    assign w_rs_dist = restore_idx - w_h[0];
    assign w_head_next = r_head + (RW+1)'(retire_cnt);

    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_head <= '0;
            r_tail <= '0;
        end else if (adv) begin
            r_head <= w_head_next;
            if (flush)              r_tail <= w_head_next;
            else if (restore_valid) r_tail <= r_head + {1'b0, w_rs_dist} + 1'b1;
            else                    r_tail <= r_tail + (RW+1)'(alloc[0]) + (RW+1)'(alloc[1]);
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
            for (int k = 0; k < 2; k++) begin
                if (alloc[k] && !flush) r_done[alloc_idx[k]] <= alloc_done[k];
            end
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
            for (int c = 0; c < 3; c++) begin
                if (iss_valid[c]) r_iss[iss_idx[c]] <= iss_seq[c];
            end
            for (int k = 0; k < 2; k++) begin
                if (alloc[k] && !flush) begin
                    r_pc[alloc_idx[k]]        <= alloc_pc[k];
                    r_insn[alloc_idx[k]]      <= alloc_insn[k];
                    r_next_pc[alloc_idx[k]]   <= alloc_next_pc[k];
                    r_mispred[alloc_idx[k]]   <= 1'b0;
                    r_exc[alloc_idx[k]]       <= alloc_exc[k];
                    r_rd[alloc_idx[k]]        <= alloc_rd[k];
                    r_pd[alloc_idx[k]]        <= alloc_pd[k];
                    r_pd_old[alloc_idx[k]]    <= alloc_pd_old[k];
                    r_ps1[alloc_idx[k]]       <= alloc_ps1[k];
                    r_is_load[alloc_idx[k]]   <= alloc_is_load[k];
                    r_is_store[alloc_idx[k]]  <= alloc_is_store[k];
                    r_fence[alloc_idx[k]]     <= alloc_fence[k];
                    r_ser[alloc_idx[k]]       <= alloc_ser[k];
                    r_mem_addr[alloc_idx[k]]  <= '0;
                    r_mem_rdata[alloc_idx[k]] <= '0;
                    r_rs1[alloc_idx[k]]       <= '0;
                    r_rs2[alloc_idx[k]]       <= '0;
                    r_stamp[alloc_idx[k]]     <= alloc_stamp;
                    r_iss[alloc_idx[k]]       <= '0;
                    r_ptaken[alloc_idx[k]]    <= alloc_pred_taken[k];
                    r_pnpc[alloc_idx[k]]      <= alloc_pred_npc[k];
                    r_ckpt[alloc_idx[k]]      <= alloc_ckpt[k];
                end
            end
        end
    end

    // ---- Head ---------------------------------------------------------------
    assign head_valid[0] = (w_count != '0);
    assign head_valid[1] = (w_count > (RW+1)'(1));
    always_comb begin
        for (int k = 0; k < 2; k++) begin
            head_done[k]       = r_done[w_h[k]];
            head_pc[k]         = r_pc[w_h[k]];
            head_insn[k]       = r_insn[w_h[k]];
            head_next_pc[k]    = r_next_pc[w_h[k]];
            head_mispredict[k] = r_mispred[w_h[k]];
            head_exc[k]        = r_exc[w_h[k]];
            head_rd[k]         = r_rd[w_h[k]];
            head_pd[k]         = r_pd[w_h[k]];
            head_pd_old[k]     = r_pd_old[w_h[k]];
            head_ps1[k]        = r_ps1[w_h[k]];
            head_is_load[k]    = r_is_load[w_h[k]];
            head_is_store[k]   = r_is_store[w_h[k]];
            head_fence[k]      = r_fence[w_h[k]];
            head_ser[k]        = r_ser[w_h[k]];
            head_mem_addr[k]   = r_mem_addr[w_h[k]];
            head_mem_rdata[k]  = r_mem_rdata[w_h[k]];
            head_rs1[k]        = r_rs1[w_h[k]];
            head_rs2[k]        = r_rs2[w_h[k]];
            head_stamp[k]      = r_stamp[w_h[k]];
            head_iss[k]        = r_iss[w_h[k]];
            head_pred_taken[k] = r_ptaken[w_h[k]];
            head_pred_npc[k]   = r_pnpc[w_h[k]];
            head_ckpt[k]       = r_ckpt[w_h[k]];
        end
    end

endmodule : gyrfalcon_rob

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: gyrfalcon_rename
// Purpose: Register rename (PRD §4.3, G3): the speculative map table, the
//          committed map table, the free list and the busy bits over a
//          merged physical register file (G9).
//
// Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
// Subsystem: riscv-ip/gyrfalcon-rv32ima
//
// Author: sean galloway
// Created: 2026-11-29
//
// Parameters:
//   - NUM_PREGS: physical registers; must equal 32 + ROB_ENTRIES (the PRD
//     §4.1 sizing invariant, checked at elaboration).
//   - ROB_ENTRIES: the ROB depth; also the free list's depth.
//
// Notes:
//   - x0 never renames: it maps to p0, which is never allocated, never
//     busy and reads zero (the PRF's rule).
//   - The free list is a FIFO with three pointers.  Dispatch pops at
//     r_head; a commit that allocated pushes its old mapping at r_tail and
//     advances r_chead past its own allocation.  [r_chead, r_tail) is the
//     set of registers free in the committed state: always ROB_ENTRIES of
//     them, so the FIFO is exactly full at r_chead and the push at r_tail
//     overwrites the slot r_chead leaves in the same cycle.  [r_head,
//     r_tail) is free now; [r_chead, r_head) is held by in-flight
//     instructions, in program order.
//   - Flush (FLUSH_RESTART recovery, a trap): the speculative map takes the
//     committed map (with this cycle's commit applied) and r_head returns
//     to r_chead, which frees every in-flight allocation at once.
//   - Busy bits: set by an allocation, cleared by a CDB write.  A source is
//     ready at dispatch when its register is not busy or is being written
//     on a CDB this cycle (that write lands in the PRF at this edge).
//   - Stage 1 (DISPATCH_W=1): one rename per cycle, one commit per cycle.

`timescale 1ns / 1ps

`include "reset_defs.svh"

module gyrfalcon_rename #(
    parameter int NUM_PREGS   = 64,
    parameter int ROB_ENTRIES = 32,
    localparam int PW = $clog2(NUM_PREGS),
    localparam int FW = $clog2(ROB_ENTRIES)
) (
    input  logic          clk,
    input  logic          rst_n,
    input  logic          adv,          // 0: hold all state (mem_wait)
    input  logic          flush,
    // Rename (dispatch)
    input  logic [4:0]    rs1,
    input  logic [4:0]    rs2,
    input  logic [4:0]    rd,
    output logic [PW-1:0] ps1,
    output logic [PW-1:0] ps2,
    output logic          rdy1,
    output logic          rdy2,
    output logic [PW-1:0] pd_new,       // the register an allocation takes
    output logic [PW-1:0] pd_old,       // rd's mapping before it
    output logic          free_empty,
    input  logic          alloc,        // dispatch fires with an rd != x0
    // CDB writes (clear busy)
    input  logic [1:0]          cdb_valid,
    input  logic [1:0][PW-1:0]  cdb_tag,
    // Commit (the ROB head retires an instruction that allocated)
    input  logic          commit_alloc,
    input  logic [4:0]    commit_rd,
    input  logic [PW-1:0] commit_pd,
    input  logic [PW-1:0] commit_pd_old
);

    initial begin
        if (NUM_PREGS != 32 + ROB_ENTRIES)
            $error("gyrfalcon_rename: NUM_PREGS (%0d) must be 32 + ROB_ENTRIES (%0d)",
                   NUM_PREGS, ROB_ENTRIES);
    end

    logic [PW-1:0] r_spec_map [32];
    logic [PW-1:0] r_com_map  [32];
    logic [PW-1:0] r_fl       [ROB_ENTRIES];
    logic [FW:0]   r_head, r_chead, r_tail;
    logic [NUM_PREGS-1:0] r_busy;

    // ---- Rename lookups -------------------------------------------------
    function automatic logic on_cdb(input logic [PW-1:0] p,
                                    input logic [1:0] v,
                                    input logic [1:0][PW-1:0] t);
        return (v[0] && (t[0] == p)) || (v[1] && (t[1] == p));
    endfunction

    assign ps1    = r_spec_map[rs1];
    assign ps2    = r_spec_map[rs2];
    assign rdy1   = ~r_busy[ps1] | on_cdb(ps1, cdb_valid, cdb_tag);
    assign rdy2   = ~r_busy[ps2] | on_cdb(ps2, cdb_valid, cdb_tag);
    assign pd_new = r_fl[r_head[FW-1:0]];
    assign pd_old = r_spec_map[rd];
    assign free_empty = (r_head == r_tail);

    // ---- Map tables -----------------------------------------------------
    // Not reset through the macro: the reset value of each entry is its own
    // index (identity map), written by the reset branch below.
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            for (int i = 0; i < 32; i++) begin
                r_spec_map[i] <= PW'(i);
                r_com_map[i]  <= PW'(i);
            end
        end else if (adv) begin
            if (commit_alloc) r_com_map[commit_rd] <= commit_pd;
            if (flush) begin
                for (int i = 0; i < 32; i++) begin
                    r_spec_map[i] <= (commit_alloc && (commit_rd == 5'(i))) ? commit_pd
                                                                          : r_com_map[i];
                end
            end else if (alloc) begin
                r_spec_map[rd] <= pd_new;
            end
        end
    )

    // ---- Free list --------------------------------------------------------
    logic [FW:0] w_chead_next;
    assign w_chead_next = r_chead + (FW+1)'(commit_alloc);

    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            for (int i = 0; i < ROB_ENTRIES; i++) r_fl[i] <= PW'(32 + i);
            r_head  <= '0;
            r_chead <= '0;
            r_tail  <= (FW+1)'(ROB_ENTRIES);
        end else if (adv) begin
            if (commit_alloc) begin
                r_fl[r_tail[FW-1:0]] <= commit_pd_old;
                r_tail  <= r_tail + 1'b1;
                r_chead <= w_chead_next;
            end
            if (flush)      r_head <= w_chead_next;
            else if (alloc) r_head <= r_head + 1'b1;
        end
    )

    // ---- Busy bits ------------------------------------------------------
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_busy <= '0;
        end else if (adv) begin
            for (int c = 0; c < 2; c++) begin
                if (cdb_valid[c]) r_busy[cdb_tag[c]] <= 1'b0;
            end
            if (alloc && !flush) r_busy[pd_new] <= 1'b1;
        end
    )

endmodule : gyrfalcon_rename

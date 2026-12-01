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
//   - CKPT_EN: 1 builds the branch checkpoints (CKPT_RESTORE, stage 4,
//     G13); 0 (FLUSH_RESTART) builds none and ignores the ckpt / restore
//     ports.
//   - NUM_CKPT: checkpoints, a power of two (G13: 4).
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
//   - Two renames a cycle (stage 3, G10).  Slot 0 is older.  Slot 1 pops
//     the free-list entry after slot 0's (r_head + has_rd[0]) and sees slot
//     0 through the intra-pair bypass: a slot-1 source that names slot 0's
//     rd takes slot 0's new register, not ready; a slot-1 rd equal to slot
//     0's takes slot 0's new register as its old mapping.  Both map writes
//     land; slot 1 wins on the same rd.  has_rd is the decode's (rd != x0,
//     no exception), independent of whether the pair dispatches, so the
//     bypass does not wait on the stall logic; alloc is the dispatch.
//   - Two commits a cycle: committed-map writes in order (slot 1 wins on
//     the same rd), pushes compacted at r_tail.  free_cnt is the number of
//     free registers now; dispatch needs one per allocating slot.
//   - Checkpoints (CKPT_RESTORE, stage 4): ckpt_save copies the speculative
//     map and r_head as they stand after the checkpointing instruction's
//     own rename (a JALR allocates its rd) into checkpoint ckpt_id: after
//     slot 0, or after both slots when ckpt_slot names slot 1.  restore
//     puts both back.  Every register a younger instruction popped returns
//     to the free list with r_head (the slots between the checkpoint's
//     head and r_head are untouched: commits push at r_tail, which only
//     reaches slots popped by instructions older than the branch).  Busy
//     bits need no restore: a register the restored map names is either
//     written or has an older, surviving producer in flight, and a freed
//     register is set busy again when it is next allocated.  A flush wins
//     over a restore in the same cycle.

`timescale 1ns / 1ps

`include "reset_defs.svh"

module gyrfalcon_rename #(
    parameter int NUM_PREGS   = 64,
    parameter int ROB_ENTRIES = 32,
    parameter bit CKPT_EN     = 1'b0,
    parameter int NUM_CKPT    = 4,
    localparam int PW  = $clog2(NUM_PREGS),
    localparam int FW  = $clog2(ROB_ENTRIES),
    localparam int CKW = (NUM_CKPT > 1) ? $clog2(NUM_CKPT) : 1
) (
    input  logic                clk,
    input  logic                rst_n,
    input  logic                adv,          // 0: hold all state (mem_wait)
    input  logic                flush,
    // Rename (dispatch), slot 0 older
    input  logic [1:0][4:0]     rs1,
    input  logic [1:0][4:0]     rs2,
    input  logic [1:0][4:0]     rd,
    input  logic [1:0]          has_rd,       // decode: rd != x0, no exception
    output logic [1:0][PW-1:0]  ps1,
    output logic [1:0][PW-1:0]  ps2,
    output logic [1:0]          rdy1,
    output logic [1:0]          rdy2,
    output logic [1:0][PW-1:0]  pd_new,       // the register an allocation takes
    output logic [1:0][PW-1:0]  pd_old,       // rd's mapping before it
    output logic [FW:0]         free_cnt,
    input  logic [1:0]          alloc,        // slot dispatches with has_rd
    // CDB writes (clear busy)
    input  logic [1:0]          cdb_valid,
    input  logic [1:0][PW-1:0]  cdb_tag,
    // Commit (the ROB head and the entry behind it retire)
    input  logic [1:0]          commit_alloc,
    input  logic [1:0][4:0]     commit_rd,
    input  logic [1:0][PW-1:0]  commit_pd,
    input  logic [1:0][PW-1:0]  commit_pd_old,
    // Checkpoints (CKPT_EN)
    input  logic                ckpt_save,
    input  logic                ckpt_slot,    // 1: the checkpoint is after slot 1
    input  logic [CKW-1:0]      ckpt_id,
    input  logic                restore,
    input  logic [CKW-1:0]      restore_id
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

    // ---- Checkpoints ------------------------------------------------------
    logic          w_restore;
    logic [PW-1:0] w_rs_map  [32];
    logic [FW:0]   w_rs_head;

    if (CKPT_EN) begin : g_ckpt
        logic [PW-1:0] r_ck_map  [NUM_CKPT][32];
        logic [FW:0]   r_ck_head [NUM_CKPT];
        logic [PW-1:0] w_snap    [32];
        logic [FW:0]   w_snap_head;

        always_comb begin
            for (int i = 0; i < 32; i++) begin
                w_snap[i] = r_spec_map[i];
                if (alloc[0] && (rd[0] == 5'(i)))              w_snap[i] = pd_new[0];
                if (ckpt_slot && alloc[1] && (rd[1] == 5'(i))) w_snap[i] = pd_new[1];
            end
        end
        assign w_snap_head = r_head + (FW+1)'(alloc[0]) + (FW+1)'(ckpt_slot && alloc[1]);

        always_ff @(posedge clk) begin
            if (adv && ckpt_save && !flush) begin
                for (int i = 0; i < 32; i++) r_ck_map[ckpt_id][i] <= w_snap[i];
                r_ck_head[ckpt_id] <= w_snap_head;
            end
        end

        assign w_restore = restore && !flush;
        always_comb begin
            for (int i = 0; i < 32; i++) w_rs_map[i] = r_ck_map[restore_id][i];
        end
        assign w_rs_head = r_ck_head[restore_id];
    end else begin : g_no_ckpt
        assign w_restore = 1'b0;
        always_comb begin
            for (int i = 0; i < 32; i++) w_rs_map[i] = '0;
        end
        assign w_rs_head = '0;
        logic w_unused_ck;
        assign w_unused_ck = &{1'b0, ckpt_save, ckpt_slot, ckpt_id, restore, restore_id};
    end

    // ---- Rename lookups -------------------------------------------------
    function automatic logic on_cdb(input logic [PW-1:0] p,
                                    input logic [1:0] v,
                                    input logic [1:0][PW-1:0] t);
        return (v[0] && (t[0] == p)) || (v[1] && (t[1] == p));
    endfunction

    logic [FW:0] w_head1;
    assign w_head1   = r_head + (FW+1)'(has_rd[0]);
    assign pd_new[0] = r_fl[r_head[FW-1:0]];
    assign pd_new[1] = r_fl[w_head1[FW-1:0]];
    assign free_cnt  = r_tail - r_head;

    // Slot 0: the map.  Slot 1: the map, or slot 0's new register.
    logic [1:0] w_byp1, w_byp2, w_bypd;
    assign w_byp1 = {has_rd[0] && (rd[0] == rs1[1]), 1'b0};
    assign w_byp2 = {has_rd[0] && (rd[0] == rs2[1]), 1'b0};
    assign w_bypd = {has_rd[0] && (rd[0] == rd[1]),  1'b0};

    always_comb begin
        for (int s = 0; s < 2; s++) begin
            logic [PW-1:0] m1, m2;
            m1 = r_spec_map[rs1[s]];
            m2 = r_spec_map[rs2[s]];
            ps1[s]    = w_byp1[s] ? pd_new[0] : m1;
            ps2[s]    = w_byp2[s] ? pd_new[0] : m2;
            rdy1[s]   = !w_byp1[s] && (~r_busy[m1] | on_cdb(m1, cdb_valid, cdb_tag));
            rdy2[s]   = !w_byp2[s] && (~r_busy[m2] | on_cdb(m2, cdb_valid, cdb_tag));
            pd_old[s] = w_bypd[s] ? pd_new[0] : r_spec_map[rd[s]];
        end
    end

    // ---- Map tables -----------------------------------------------------
    // The committed map after this cycle's commits (slot 1 wins), for the
    // flush copy.
    function automatic logic [PW-1:0] com_next(input int i,
                                               input logic [PW-1:0] cur,
                                               input logic [1:0] ca,
                                               input logic [1:0][4:0] crd,
                                               input logic [1:0][PW-1:0] cpd);
        logic [PW-1:0] v;
        v = cur;
        if (ca[0] && (crd[0] == 5'(i))) v = cpd[0];
        if (ca[1] && (crd[1] == 5'(i))) v = cpd[1];
        return v;
    endfunction

    // Not reset through the macro: the reset value of each entry is its own
    // index (identity map), written by the reset branch below.
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            for (int i = 0; i < 32; i++) begin
                r_spec_map[i] <= PW'(i);
                r_com_map[i]  <= PW'(i);
            end
        end else if (adv) begin
            for (int i = 0; i < 32; i++) begin
                r_com_map[i] <= com_next(i, r_com_map[i], commit_alloc, commit_rd, commit_pd);
            end
            if (flush) begin
                for (int i = 0; i < 32; i++) begin
                    r_spec_map[i] <= com_next(i, r_com_map[i], commit_alloc, commit_rd,
                                              commit_pd);
                end
            end else if (w_restore) begin
                for (int i = 0; i < 32; i++) r_spec_map[i] <= w_rs_map[i];
            end else begin
                if (alloc[0]) r_spec_map[rd[0]] <= pd_new[0];
                if (alloc[1]) r_spec_map[rd[1]] <= pd_new[1];
            end
        end
    )

    // ---- Free list --------------------------------------------------------
    logic [FW:0] w_ncommit, w_chead_next, w_tail1;
    assign w_ncommit    = (FW+1)'(commit_alloc[0]) + (FW+1)'(commit_alloc[1]);
    assign w_chead_next = r_chead + w_ncommit;
    assign w_tail1      = r_tail + (FW+1)'(commit_alloc[0]);

    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            for (int i = 0; i < ROB_ENTRIES; i++) r_fl[i] <= PW'(32 + i);
            r_head  <= '0;
            r_chead <= '0;
            r_tail  <= (FW+1)'(ROB_ENTRIES);
        end else if (adv) begin
            if (commit_alloc[0]) r_fl[r_tail[FW-1:0]]  <= commit_pd_old[0];
            if (commit_alloc[1]) r_fl[w_tail1[FW-1:0]] <= commit_pd_old[1];
            r_tail  <= r_tail + w_ncommit;
            r_chead <= w_chead_next;
            if (flush)          r_head <= w_chead_next;
            else if (w_restore) r_head <= w_rs_head;
            else                r_head <= r_head + (FW+1)'(alloc[0]) + (FW+1)'(alloc[1]);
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
            if (!flush && !w_restore) begin
                if (alloc[0]) r_busy[pd_new[0]] <= 1'b1;
                if (alloc[1]) r_busy[pd_new[1]] <= 1'b1;
            end
        end
    )

endmodule : gyrfalcon_rename

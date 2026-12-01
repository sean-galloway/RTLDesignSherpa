// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: gyrfalcon_lsu
// Purpose: The load/store unit (PRD §4.5, G7, G14): the store buffer, the
//          address stage (A), the load writeback stage (B), and the
//          in-order drain of committed stores to the data port.
//
// Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
// Subsystem: riscv-ip/gyrfalcon-rv32ima
//
// Author: sean galloway
// Created: 2026-11-29
//
// Parameters:
//   - SB_ENTRIES: store buffer depth (power of two; G14: 8).
//   - RS_ENTRIES: the LS station depth (the replay wait bits are per entry).
//   - PW, RW: physical register tag and ROB index widths.
//
// Notes:
//   - The store buffer is the store queue: a store takes the tail entry at
//     dispatch, in program order, so the buffer orders every store in
//     flight.  A store executes (address and data into its entry) out of
//     order, is marked committed when it retires (r_sq_cmt), and drains
//     from the head in order.  A flush drops the uncommitted entries
//     (tail returns to r_sq_cmt); committed ones still drain.
//   - Kill (a CKPT_RESTORE restore, stage 4): the tail returns to the
//     branch's checkpoint (kill_sq_tail), dropping the stores younger than
//     the branch; stage A and stage B drop an instruction younger than
//     kill_rob (by ROB age from rob_head), and every replay wait clears (a
//     load that waited on a dropped store would otherwise wait for a drain
//     that never comes; a woken load that still overlaps just replays
//     again).
//   - Conservative disambiguation (G14): a load is eligible to issue only
//     when every store older than it (the buffer entries before the tail
//     it saw at dispatch) has its address.  ls_elig is that rule, for the
//     LS station.
//   - Stage A (one cycle after select): address, misalignment, and for a
//     load the buffer search.  The youngest older store whose bytes
//     overlap the load's decides: it covers every byte -> forward its data;
//     it covers some -> replay (the load returns to the station, marked to
//     wait until the buffer drains an entry); none overlaps -> the data
//     port.  A store writes its entry and completes in A.  A misaligned
//     access completes in A with its exception and touches nothing.
//   - Stage B: the load's word (forwarded, or the port's registered read),
//     aligned and extended, onto CDB1.  While a load is in A the LSU
//     reserves CDB1 for the next cycle (cdb1_claim); the core holds ALU1's
//     select for it (LSU first, G11).
//   - The data port: a load in A uses it; otherwise the committed head
//     entry drains.  Port blocked by a load is decided off the A register
//     (not the load's outcome), so the drain decision is early.
//   - Stage 1: the data port has the cacheless build's contract (request
//     this cycle, registered read data next cycle, mem_wait holds all).

`timescale 1ns / 1ps

`include "reset_defs.svh"

module gyrfalcon_lsu #(
    parameter int SB_ENTRIES = 8,
    parameter int RS_ENTRIES = 6,
    parameter int PW         = 6,
    parameter int RW         = 5,
    localparam int SW = $clog2(SB_ENTRIES),
    localparam int EW = (RS_ENTRIES > 1) ? $clog2(RS_ENTRIES) : 1
) (
    input  logic                  clk,
    input  logic                  rst_n,
    input  logic                  adv,
    input  logic                  flush,
    input  logic                  kill_valid,
    input  logic [RW-1:0]         kill_rob,
    input  logic [SW:0]           kill_sq_tail,
    input  logic [RW-1:0]         rob_head,
    // Dispatch: a store takes the tail entry
    input  logic                  sq_alloc,
    output logic [SW:0]           sq_tail,
    output logic                  sq_full,
    output logic                  sq_empty,
    output logic                  sq_drained,     // every committed store is in memory
    // Commit: 0, 1 or 2 stores retire this cycle (stage 3: two commits a
    // cycle may both be stores; the commit pointer advances by the count)
    input  logic [1:0]            sq_commit,
    // LS station view and verdicts
    input  logic [RS_ENTRIES-1:0]           ls_ent_valid,
    input  logic [RS_ENTRIES-1:0]           ls_ent_store,
    input  logic [RS_ENTRIES-1:0][SW:0]     ls_ent_sq,
    output logic [RS_ENTRIES-1:0]           ls_elig,
    output logic                  rs_dealloc_valid,
    output logic [EW-1:0]         rs_dealloc_idx,
    output logic                  rs_replay_valid,
    output logic [EW-1:0]         rs_replay_idx,
    // Issue into A (the selected entry and its operands)
    input  logic                  a_in_valid,
    input  logic [EW-1:0]         a_in_rsidx,
    input  logic [31:0]           a_in_base,
    input  logic [31:0]           a_in_rs2,
    input  logic [31:0]           a_in_imm,
    input  logic [2:0]            a_in_funct3,
    input  logic                  a_in_store,
    input  logic [SW:0]           a_in_sq,
    input  logic [PW-1:0]         a_in_pd,
    input  logic                  a_in_has_rd,
    input  logic [RW-1:0]         a_in_rob,
    output logic                  cdb1_claim,     // B drives CDB1 next cycle
    // Completion in A (stores; faulting loads)
    output logic                  ca_valid,
    output logic [RW-1:0]         ca_rob,
    output logic [3:0]            ca_exc,
    output logic [31:0]           ca_addr,
    output logic [31:0]           ca_rs1,
    output logic [31:0]           ca_rs2,
    // Load writeback in B (CDB1 and ROB completion port 1)
    output logic                  cb_valid,
    output logic                  cb_wen,
    output logic [PW-1:0]         cb_pd,
    output logic [31:0]           cb_data,
    output logic [RW-1:0]         cb_rob,
    output logic [31:0]           cb_addr,
    output logic [31:0]           cb_word,
    output logic [31:0]           cb_rs1,
    // Data port
    output logic                  dmem_req,
    output logic [31:0]           dmem_addr,
    output logic [3:0]            dmem_wstrb,
    output logic [31:0]           dmem_wdata,
    input  logic [31:0]           dmem_rdata
);

    import gyrfalcon_pkg::*;

    localparam logic [3:0] STRB_BYTE = 4'b0001;
    localparam logic [3:0] STRB_HALF = 4'b0011;
    localparam logic [3:0] STRB_WORD = 4'b1111;

    // ---- Store buffer ---------------------------------------------------
    logic [SW:0]   r_sq_head, r_sq_cmt, r_sq_tail;
    logic [SB_ENTRIES-1:0]         r_sq_addr_v;
    logic [SB_ENTRIES-1:0][29:0]   r_sq_addr;      // word address
    logic [SB_ENTRIES-1:0][31:0]   r_sq_data;      // lane-aligned
    logic [SB_ENTRIES-1:0][3:0]    r_sq_strb;

    assign sq_tail  = r_sq_tail;
    assign sq_full  = (r_sq_tail - r_sq_head) == (SW+1)'(SB_ENTRIES);
    assign sq_empty = (r_sq_tail == r_sq_head);
    // fence / fence.i at the head wait for this, not for sq_empty: a younger
    // store may already hold an (uncommitted) entry behind the fence, and it
    // cannot commit before the fence does.
    assign sq_drained = (r_sq_cmt == r_sq_head);

    // Distance from the buffer head (program-order age among the stores).
    function automatic logic [SW:0] sq_dist(input logic [SW:0] p, input logic [SW:0] h);
        return p - h;
    endfunction

    // Replay wait bits, per LS station entry: set when a load replays,
    // cleared when the buffer drains an entry (the overlap may be gone) or
    // when the entry leaves the station.
    logic [RS_ENTRIES-1:0] r_wait;

    // ---- Eligibility: every older store has its address ------------------
    // w_addr_wait: the loads held by that rule this cycle (observation: the
    // directed suite's coverage counts it).
    logic [RS_ENTRIES-1:0] w_addr_wait;
    always_comb begin
        for (int e = 0; e < RS_ENTRIES; e++) begin
            logic ok;
            ok = 1'b1;
            for (int s = 0; s < SB_ENTRIES; s++) begin
                logic [SW:0] ds;
                ds = {1'b0, SW'(s) - r_sq_head[SW-1:0]};
                if ((ds < sq_dist(ls_ent_sq[e], r_sq_head)) && !r_sq_addr_v[s]) ok = 1'b0;
            end
            ls_elig[e] = ls_ent_valid[e] && (ls_ent_store[e] || (ok && !r_wait[e]));
            w_addr_wait[e] = ls_ent_valid[e] && !ls_ent_store[e] && !ok;
        end
    end

    // ---- Kill: is an instruction younger than the restoring branch? -------
    function automatic logic younger(input logic [RW-1:0] r);
        return kill_valid && ((r - rob_head) > (kill_rob - rob_head));
    endfunction

    // ---- Stage A ------------------------------------------------------------
    logic          r_a_valid;
    logic [EW-1:0] r_a_rsidx;
    logic [31:0]   r_a_base, r_a_rs2, r_a_imm;
    logic [2:0]    r_a_f3;
    logic          r_a_store;
    logic [SW:0]   r_a_sq;
    logic [PW-1:0] r_a_pd;
    logic          r_a_has_rd;
    logic [RW-1:0] r_a_rob;

    logic [31:0]   w_addr;
    logic [1:0]    w_off;
    logic [3:0]    w_size_mask;
    logic [3:0]    w_strb;
    logic          w_mis;

    assign w_addr = r_a_base + r_a_imm;
    assign w_off  = w_addr[1:0];
    always_comb begin
        unique case (r_a_f3[1:0])
            2'b00:   w_size_mask = STRB_BYTE;
            2'b01:   w_size_mask = STRB_HALF;
            default: w_size_mask = STRB_WORD;
        endcase
    end
    assign w_strb = w_size_mask << w_off;
    assign w_mis  = (r_a_f3[1:0] == 2'b01) ? w_off[0] :
                    (r_a_f3[1:0] == 2'b10) ? (w_off != 2'b00) : 1'b0;

    // Buffer search for a load: the youngest older overlapping store.
    logic          w_hit;
    logic [SW-1:0] w_hit_slot;
    logic [SW:0]   w_hit_dist;
    always_comb begin
        w_hit      = 1'b0;
        w_hit_slot = '0;
        w_hit_dist = '0;
        for (int s = 0; s < SB_ENTRIES; s++) begin
            logic [SW:0] ds;
            ds = {1'b0, SW'(s) - r_sq_head[SW-1:0]};
            if ((ds < sq_dist(r_a_sq, r_sq_head)) && r_sq_addr_v[s] &&
                (r_sq_addr[s] == w_addr[31:2]) && |(r_sq_strb[s] & w_strb) &&
                (!w_hit || (ds > w_hit_dist))) begin
                w_hit      = 1'b1;
                w_hit_slot = SW'(s);
                w_hit_dist = ds;
            end
        end
    end

    logic w_a_load, w_ld_fault, w_ld_mem, w_ld_fwd, w_ld_replay;
    assign w_a_load    = r_a_valid & ~r_a_store;
    assign w_ld_fault  = w_a_load & w_mis;
    assign w_ld_fwd    = w_a_load & ~w_mis & w_hit &
                         ((r_sq_strb[w_hit_slot] & w_strb) == w_strb);
    assign w_ld_replay = w_a_load & ~w_mis & w_hit & ~w_ld_fwd;
    assign w_ld_mem    = w_a_load & ~w_mis & ~w_hit;

    assign cdb1_claim = w_a_load;

    // A's completion (stores, faulting loads) and its station verdict.
    assign ca_valid = r_a_valid & (r_a_store | w_mis) & ~flush;
    assign ca_rob   = r_a_rob;
    assign ca_exc   = !w_mis ? EXC_NONE : (r_a_store ? EXC_SALIGN : EXC_LALIGN);
    assign ca_addr  = w_addr;
    assign ca_rs1   = r_a_base;
    assign ca_rs2   = r_a_store ? r_a_rs2 : 32'd0;

    assign rs_dealloc_valid = r_a_valid & ~w_ld_replay;
    assign rs_dealloc_idx   = r_a_rsidx;
    assign rs_replay_valid  = w_ld_replay;
    assign rs_replay_idx    = r_a_rsidx;

    // ---- Stage B ------------------------------------------------------------
    logic          r_b_valid;
    logic          r_b_has_rd;
    logic [PW-1:0] r_b_pd;
    logic [RW-1:0] r_b_rob;
    logic [2:0]    r_b_f3;
    logic [31:0]   r_b_addr;
    logic          r_b_fwd;
    logic [31:0]   r_b_fwd_word;
    logic [31:0]   r_b_base;

    logic [31:0] w_b_word, w_b_shift;
    assign w_b_word  = r_b_fwd ? r_b_fwd_word : dmem_rdata;
    assign w_b_shift = w_b_word >> {r_b_addr[1:0], 3'b000};

    always_comb begin
        unique case (r_b_f3)
            3'b000:  cb_data = {{24{w_b_shift[7]}},  w_b_shift[7:0]};    // LB
            3'b100:  cb_data = {24'b0,               w_b_shift[7:0]};    // LBU
            3'b001:  cb_data = {{16{w_b_shift[15]}}, w_b_shift[15:0]};   // LH
            3'b101:  cb_data = {16'b0,               w_b_shift[15:0]};   // LHU
            default: cb_data = w_b_word;                                 // LW
        endcase
    end
    assign cb_valid = r_b_valid & ~flush;
    assign cb_wen   = r_b_valid & r_b_has_rd;
    assign cb_pd    = r_b_pd;
    assign cb_rob   = r_b_rob;
    assign cb_addr  = r_b_addr;
    assign cb_word  = w_b_word;
    assign cb_rs1   = r_b_base;

    // ---- Data port ------------------------------------------------------
    logic w_drain;
    assign w_drain = ~w_a_load & (r_sq_head != r_sq_cmt);

    always_comb begin
        dmem_req   = 1'b0;
        dmem_addr  = '0;
        dmem_wstrb = 4'b0000;
        dmem_wdata = '0;
        if (w_ld_mem) begin
            dmem_req  = adv;
            dmem_addr = {w_addr[31:2], 2'b00};
        end else if (w_drain) begin
            dmem_req   = adv;
            dmem_addr  = {r_sq_addr[r_sq_head[SW-1:0]], 2'b00};
            dmem_wstrb = r_sq_strb[r_sq_head[SW-1:0]];
            dmem_wdata = r_sq_data[r_sq_head[SW-1:0]];
        end
    end

    // ---- State -------------------------------------------------------------
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_sq_head   <= '0;
            r_sq_cmt    <= '0;
            r_sq_tail   <= '0;
            r_sq_addr_v <= '0;
            r_wait      <= '0;
            r_a_valid   <= 1'b0;
            r_b_valid   <= 1'b0;
        end else if (adv) begin
            // drain
            if (w_drain) r_sq_head <= r_sq_head + 1'b1;
            r_sq_cmt <= r_sq_cmt + (SW+1)'(sq_commit);
            // replay waits
            if (flush || w_drain || kill_valid) r_wait <= '0;
            else if (w_ld_replay) r_wait[r_a_rsidx] <= 1'b1;
            else if (rs_dealloc_valid) r_wait[r_a_rsidx] <= 1'b0;
            if (flush) begin
                r_sq_tail <= r_sq_cmt + (SW+1)'(sq_commit);
                r_a_valid <= 1'b0;
                r_b_valid <= 1'b0;
            end else if (kill_valid) begin
                r_sq_tail <= kill_sq_tail;
                if (r_a_valid && r_a_store && !younger(r_a_rob)) r_sq_addr_v[r_a_sq[SW-1:0]] <= 1'b1;
                r_a_valid <= a_in_valid && !younger(a_in_rob);
                r_b_valid <= (w_ld_mem | w_ld_fwd) && !younger(r_a_rob);
            end else begin
                if (sq_alloc) begin
                    r_sq_tail <= r_sq_tail + 1'b1;
                    r_sq_addr_v[r_sq_tail[SW-1:0]] <= 1'b0;
                end
                if (r_a_valid && r_a_store) r_sq_addr_v[r_a_sq[SW-1:0]] <= 1'b1;
                r_a_valid <= a_in_valid;
                r_b_valid <= w_ld_mem | w_ld_fwd;
            end
        end
    )

    always_ff @(posedge clk) begin
        if (adv) begin
            if (!flush && r_a_valid && r_a_store) begin
                r_sq_addr[r_a_sq[SW-1:0]] <= w_addr[31:2];
                r_sq_data[r_a_sq[SW-1:0]] <= r_a_rs2 << {w_off, 3'b000};
                r_sq_strb[r_a_sq[SW-1:0]] <= w_mis ? 4'b0000 : w_strb;
            end
            if (a_in_valid) begin
                r_a_rsidx  <= a_in_rsidx;
                r_a_base   <= a_in_base;
                r_a_rs2    <= a_in_rs2;
                r_a_imm    <= a_in_imm;
                r_a_f3     <= a_in_funct3;
                r_a_store  <= a_in_store;
                r_a_sq     <= a_in_sq;
                r_a_pd     <= a_in_pd;
                r_a_has_rd <= a_in_has_rd;
                r_a_rob    <= a_in_rob;
            end
            if (w_ld_mem || w_ld_fwd) begin
                r_b_has_rd   <= r_a_has_rd;
                r_b_pd       <= r_a_pd;
                r_b_rob      <= r_a_rob;
                r_b_f3       <= r_a_f3;
                r_b_addr     <= w_addr;
                r_b_fwd      <= w_ld_fwd;
                r_b_fwd_word <= r_sq_data[w_hit_slot];
                r_b_base     <= r_a_base;
            end
        end
    end

endmodule : gyrfalcon_lsu

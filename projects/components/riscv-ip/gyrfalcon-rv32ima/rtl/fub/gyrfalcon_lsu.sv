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
//   - Stage B: the load's word (forwarded, or the port's response),
//     aligned and extended, onto CDB1.  While a load is in A the LSU
//     reserves CDB1 for the next cycle (cdb1_claim); the core holds ALU1's
//     select for it (LSU first, G11).  A load whose response is late (a D$
//     miss) waits in B and claims CDB1 again the cycle its data arrives or
//     after; it writes back in a cycle it holds a claim.  An error
//     response completes the load with EXC_LFAULT and no register write.
//   - The data port (stage 5, per-port stalls): one access in flight
//     (r_out, until its response) and a one-entry skid (r_req_v) holding
//     a request the port did not accept, which it keeps presenting, so a
//     request is never withdrawn.  A load in A issues when B is free next
//     cycle and the port can take a request; otherwise A holds it (a_hold,
//     the LS station does not select) while the ALUs, the other stations
//     and commit continue.  Without a load in A the committed head entry
//     drains; it leaves the buffer when it issues (one in flight orders it
//     ahead of any later load).  Port blocked by a load is decided off the
//     A register (not the load's outcome), so the drain decision is early.
//     A drain's response is not read: a store bus error is the wrapper's
//     (imprecise, platform interrupt 16).
//   - The cacheless build ties dreq_ready high and answers every accepted
//     request the next cycle (the registered-read contract); then nothing
//     holds and the timing is stage 4's exactly.
//   - Uncached window (CACHE_EN, G15): a load whose address is in it
//     ((addr & UC_MASK) == UC_BASE, and not the CLINT, whose reads have no
//     side effects) issues only as the ROB head with every committed store
//     drained; before that it replays and waits (r_ucw) until it is the
//     head.  It never forwards.  uc_busy marks an uncached load in A or B,
//     or one that wrote back last cycle (r_uc_wb: done at the head, it
//     commits this cycle), which the core does not interrupt: the read
//     cannot be undone, and an interrupt taken on the done load would
//     re-execute it (found by irq_uc.s, 2026-12-01).

`timescale 1ns / 1ps

`include "reset_defs.svh"

module gyrfalcon_lsu #(
    parameter int SB_ENTRIES = 8,
    parameter int RS_ENTRIES = 6,
    parameter int PW         = 6,
    parameter int RW         = 5,
    parameter bit          CACHE_EN = 1'b0,
    parameter logic [31:0] UC_BASE  = 32'h1000_0000,
    parameter logic [31:0] UC_MASK  = 32'hF000_0000,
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
    output logic                  a_hold,         // A keeps its load: no LS select
    output logic                  uc_busy,        // an uncached load in A or B
    output logic                  port_idle,      // nothing in flight or pending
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
    output logic [3:0]            cb_exc,
    output logic [PW-1:0]         cb_pd,
    output logic [31:0]           cb_data,
    output logic [RW-1:0]         cb_rob,
    output logic [31:0]           cb_addr,
    output logic [31:0]           cb_word,
    output logic [31:0]           cb_rs1,
    // Data port: valid / ready request, one response per accepted request
    output logic                  dreq_valid,
    input  logic                  dreq_ready,
    output logic [31:0]           dreq_addr,
    output logic [3:0]            dreq_wstrb,
    output logic [31:0]           dreq_wdata,
    input  logic                  drsp_valid,
    input  logic [31:0]           drsp_rdata,
    input  logic                  drsp_err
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
    // Uncached wait bits (CACHE_EN): the entry is an uncached load that
    // replayed before it was the head; it is eligible again as the head.
    logic [RS_ENTRIES-1:0]         r_ucw;
    logic [RS_ENTRIES-1:0][RW-1:0] r_ucw_rob;
    logic                          w_a_hold;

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
            ls_elig[e] = ls_ent_valid[e] && !w_a_hold &&
                         (ls_ent_store[e] || (ok && !r_wait[e] &&
                          (!r_ucw[e] || ((r_ucw_rob[e] == rob_head) && sq_drained))));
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

    // Uncached (CACHE_EN only): the window, less the CLINT (0x0200_xxxx,
    // peregrine P7: its decode wins over the window).
    logic w_uc, w_uc_ok;
    assign w_uc    = CACHE_EN && ((w_addr & UC_MASK) == UC_BASE) && (w_addr[31:16] != 16'h0200);
    assign w_uc_ok = (r_a_rob == rob_head) && sq_drained;

    logic w_a_load, w_ld_fault, w_ld_mem, w_ld_fwd, w_ld_replay, w_uc_wait;
    assign w_a_load    = r_a_valid & ~r_a_store;
    assign w_ld_fault  = w_a_load & w_mis;
    assign w_uc_wait   = w_a_load & ~w_mis & w_uc & ~w_uc_ok;
    assign w_ld_fwd    = w_a_load & ~w_mis & ~w_uc_wait & w_hit &
                         ((r_sq_strb[w_hit_slot] & w_strb) == w_strb);
    assign w_ld_replay = w_a_load & ~w_mis & ~w_uc_wait & w_hit & ~w_ld_fwd;
    assign w_ld_mem    = w_a_load & ~w_mis & ~w_uc_wait & ~w_hit;

    // ---- Data port state ------------------------------------------------------
    logic          r_out;          // an accepted access awaits its response
    logic          r_req_v;        // a presented request not yet accepted
    logic [31:0]   r_req_addr;
    logic [3:0]    r_req_strb;
    logic [31:0]   r_req_data;
    logic          w_can_issue;    // the port can take a new request now
    assign w_can_issue = ~r_req_v & (~r_out | drsp_valid);

    // ---- Stage B state (declared here: A's move depends on B) ----------------
    logic          r_b_valid;
    logic          r_b_mine;       // B's data comes from the port's response
    logic          r_b_have;       // B's data is in r_b_data (forwarded or captured)
    logic          r_b_claim;      // CDB1 is B's this cycle
    logic          r_b_err;        // the captured response was an error
    logic          r_b_uc;         // B's load is uncached
    logic          r_uc_wb;        // an uncached load wrote back last cycle
    logic [31:0]   r_b_data;
    logic          w_b_rdy, w_b_wb, w_b_free;
    assign w_b_rdy  = r_b_have | (r_b_mine & drsp_valid);
    assign w_b_wb   = r_b_valid & r_b_claim & w_b_rdy;
    assign w_b_free = ~r_b_valid | w_b_wb;

    // A's load moves to B: forwarded, or issued to the port.
    logic w_issue_ld, w_a_mv, w_claim_a, w_claim_b;
    assign w_issue_ld = w_ld_mem & w_b_free & w_can_issue;
    assign w_a_mv     = w_b_free & (w_ld_fwd | w_issue_ld);
    assign w_a_hold   = (w_ld_fwd | w_ld_mem) & ~w_a_mv;
    assign a_hold     = w_a_hold;

    // CDB1 for next cycle: A's load (any load in A that is not held, as
    // stage 4 claimed: the claim is decided off the A register), or B's
    // load whose data is in or arriving and which is not writing now.
    assign w_claim_a  = w_a_load & ~w_a_hold;
    assign w_claim_b  = r_b_valid & ~w_b_wb & w_b_rdy;
    assign cdb1_claim = w_claim_a | w_claim_b;

    assign uc_busy   = (w_a_load & ~w_mis & w_uc & w_uc_ok) | (r_b_valid & r_b_uc) | r_uc_wb;
    assign port_idle = ~r_out & ~r_req_v;

    // A's completion (stores, faulting loads) and its station verdict.
    assign ca_valid = r_a_valid & (r_a_store | w_mis) & ~flush;
    assign ca_rob   = r_a_rob;
    assign ca_exc   = !w_mis ? EXC_NONE : (r_a_store ? EXC_SALIGN : EXC_LALIGN);
    assign ca_addr  = w_addr;
    assign ca_rs1   = r_a_base;
    assign ca_rs2   = r_a_store ? r_a_rs2 : 32'd0;

    assign rs_dealloc_valid = r_a_valid & ~w_ld_replay & ~w_uc_wait & ~w_a_hold;
    assign rs_dealloc_idx   = r_a_rsidx;
    assign rs_replay_valid  = w_ld_replay | w_uc_wait;
    assign rs_replay_idx    = r_a_rsidx;

    // ---- Stage B ------------------------------------------------------------
    logic          r_b_has_rd;
    logic [PW-1:0] r_b_pd;
    logic [RW-1:0] r_b_rob;
    logic [2:0]    r_b_f3;
    logic [31:0]   r_b_addr;
    logic [31:0]   r_b_base;

    logic [31:0] w_b_word, w_b_shift;
    logic        w_b_err;
    assign w_b_word  = r_b_have ? r_b_data : drsp_rdata;
    assign w_b_err   = r_b_have ? r_b_err  : drsp_err;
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
    assign cb_valid = w_b_wb & ~flush;
    assign cb_wen   = w_b_wb & r_b_has_rd & ~w_b_err;
    assign cb_exc   = w_b_err ? EXC_LFAULT : EXC_NONE;
    assign cb_pd    = r_b_pd;
    assign cb_rob   = r_b_rob;
    assign cb_addr  = r_b_addr;
    assign cb_word  = w_b_word;
    assign cb_rs1   = r_b_base;

    // ---- Data port ------------------------------------------------------
    // A drain issues when A holds no load and the port can take it.
    logic w_drain;
    assign w_drain = ~w_a_load & (r_sq_head != r_sq_cmt) & w_can_issue;

    logic [31:0] w_new_addr, w_new_data;
    logic [3:0]  w_new_strb;
    always_comb begin
        if (w_issue_ld) begin
            w_new_addr = {w_addr[31:2], 2'b00};
            w_new_strb = 4'b0000;
            w_new_data = '0;
        end else begin
            w_new_addr = {r_sq_addr[r_sq_head[SW-1:0]], 2'b00};
            w_new_strb = r_sq_strb[r_sq_head[SW-1:0]];
            w_new_data = r_sq_data[r_sq_head[SW-1:0]];
        end
    end
    assign dreq_valid = r_req_v | w_issue_ld | w_drain;
    assign dreq_addr  = r_req_v ? r_req_addr : w_new_addr;
    assign dreq_wstrb = r_req_v ? r_req_strb : w_new_strb;
    assign dreq_wdata = r_req_v ? r_req_data : w_new_data;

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
            r_b_mine    <= 1'b0;
            r_b_have    <= 1'b0;
            r_b_claim   <= 1'b0;
            r_b_err     <= 1'b0;
            r_b_uc      <= 1'b0;
            r_uc_wb     <= 1'b0;
            r_ucw       <= '0;
            r_out       <= 1'b0;
            r_req_v     <= 1'b0;
        end else if (adv) begin
            // the port: one access in flight, a skid for an unaccepted request
            if (dreq_valid && dreq_ready) r_out <= 1'b1;
            else if (drsp_valid)          r_out <= 1'b0;
            if (!r_req_v && dreq_valid && !dreq_ready) r_req_v <= 1'b1;
            else if (r_req_v && dreq_ready)            r_req_v <= 1'b0;
            // drain
            if (w_drain) r_sq_head <= r_sq_head + 1'b1;
            r_sq_cmt <= r_sq_cmt + (SW+1)'(sq_commit);
            // replay waits
            if (flush || w_drain || kill_valid) r_wait <= '0;
            else if (w_ld_replay) r_wait[r_a_rsidx] <= 1'b1;
            else if (rs_dealloc_valid) r_wait[r_a_rsidx] <= 1'b0;
            if (flush || kill_valid) r_ucw <= '0;
            else if (w_uc_wait) r_ucw[r_a_rsidx] <= 1'b1;
            else if (rs_dealloc_valid) r_ucw[r_a_rsidx] <= 1'b0;
            // B: the response to B's issued load is captured if B is not
            // writing it back now; the claim for next cycle is cdb1_claim.
            r_b_claim <= cdb1_claim;
            r_uc_wb   <= w_b_wb & r_b_uc & ~flush;
            if (!w_b_wb && r_b_mine && drsp_valid) begin
                r_b_mine <= 1'b0;
                r_b_have <= 1'b1;
                r_b_err  <= drsp_err;
            end
            if (w_b_wb) begin
                r_b_valid <= 1'b0;
                r_b_mine  <= 1'b0;
                r_b_have  <= 1'b0;
            end
            if (w_a_mv) begin
                r_b_valid <= 1'b1;
                r_b_mine  <= w_issue_ld;
                r_b_have  <= w_ld_fwd;
                r_b_err   <= 1'b0;
                r_b_uc    <= w_uc;
            end
            if (flush) begin
                r_sq_tail <= r_sq_cmt + (SW+1)'(sq_commit);
                r_a_valid <= 1'b0;
                r_b_valid <= 1'b0;
                r_b_mine  <= 1'b0;
            end else if (kill_valid) begin
                r_sq_tail <= kill_sq_tail;
                if (r_a_valid && r_a_store && !younger(r_a_rob)) r_sq_addr_v[r_a_sq[SW-1:0]] <= 1'b1;
                if (w_a_hold)
                    r_a_valid <= !younger(r_a_rob);
                else
                    r_a_valid <= a_in_valid && !younger(a_in_rob);
                if (w_a_mv) begin
                    r_b_valid <= !younger(r_a_rob);
                    r_b_mine  <= w_issue_ld && !younger(r_a_rob);
                end else if (r_b_valid && !w_b_wb && younger(r_b_rob)) begin
                    r_b_valid <= 1'b0;
                    r_b_mine  <= 1'b0;
                end
            end else begin
                if (sq_alloc) begin
                    r_sq_tail <= r_sq_tail + 1'b1;
                    r_sq_addr_v[r_sq_tail[SW-1:0]] <= 1'b0;
                end
                if (r_a_valid && r_a_store) r_sq_addr_v[r_a_sq[SW-1:0]] <= 1'b1;
                if (!w_a_hold) r_a_valid <= a_in_valid;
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
            if (!r_req_v && dreq_valid && !dreq_ready) begin
                r_req_addr <= dreq_addr;
                r_req_strb <= dreq_wstrb;
                r_req_data <= dreq_wdata;
            end
            if (w_uc_wait) r_ucw_rob[r_a_rsidx] <= r_a_rob;
            if (a_in_valid && !w_a_hold) begin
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
            if (w_a_mv) begin
                r_b_has_rd   <= r_a_has_rd;
                r_b_pd       <= r_a_pd;
                r_b_rob      <= r_a_rob;
                r_b_f3       <= r_a_f3;
                r_b_addr     <= w_addr;
                r_b_base     <= r_a_base;
            end
            if (w_a_mv && w_ld_fwd)
                r_b_data <= r_sq_data[w_hit_slot];
            else if (!w_b_wb && r_b_mine && drsp_valid)
                r_b_data <= drsp_rdata;
        end
    end

endmodule : gyrfalcon_lsu

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: gyrfalcon_rs
// Purpose: A reservation station (PRD §4.4, G5, G11): entries waiting for
//          their source physical registers, woken by tag broadcasts on the
//          two CDBs, and an oldest-ready select (age by ROB index).
//
// Documentation: projects/components/riscv-ip/gyrfalcon-rv32ima/PRD.md
// Subsystem: riscv-ip/gyrfalcon-rv32ima
//
// Author: sean galloway
// Created: 2026-11-29
//
// Parameters:
//   - ENTRIES: station depth (G11: 4 per ALU station, 6 in LS).
//   - PW: physical register tag width.  RW: ROB index width.
//   - PAY_W: width of the opaque payload the station carries for its unit.
//   - KEEP: 0 an entry leaves when it is selected (the ALU stations);
//     1 a selected entry stays, marked issued, until its unit deallocates
//     it, or replays it (issued cleared, it may be selected again).  The LS
//     station: a load that finds a partial overlap in the store buffer goes
//     back to wait, so it never blocks the LS pipe (an older load behind it
//     must still be able to issue).
//
// Notes:
//   - Wakeup and select in one cycle: an entry whose source is on a CDB this
//     cycle is selectable this cycle, and its operand comes from that CDB
//     (sel_byp*); otherwise from the PRF.  The CDB tags come from registers
//     (the execute stage latches), so the tag compare is early; only the
//     CDB data is late, and it goes to the operand mux, not to select.
//   - elig masks entries the unit cannot take now (the LS station's store-
//     address rule); sel_en blocks the whole station for a cycle (ALU1 when
//     CDB1 is reserved for a load).
//   - Flush clears every entry.  Kill (a CKPT_RESTORE restore, stage 4)
//     clears the entries younger than kill_rob, by ROB age from rob_head;
//     older entries stay and may be selected that cycle.
//   - Two insert ports (stage 3, G10, Micro Architect 2026-11-29): port 0 takes the
//     lowest free entry, port 1 the next free one (the lowest, when port 0
//     is idle).  Dispatch never inserts more than free_count entries.  The
//     LS station ties port 1 off (one memory operation per dispatch pair).

`timescale 1ns / 1ps

`include "reset_defs.svh"

module gyrfalcon_rs #(
    parameter int ENTRIES = 4,
    parameter int PW      = 6,
    parameter int RW      = 5,
    parameter int PAY_W   = 8,
    parameter bit KEEP    = 1'b0,
    localparam int EW = (ENTRIES > 1) ? $clog2(ENTRIES) : 1
) (
    input  logic                  clk,
    input  logic                  rst_n,
    input  logic                  adv,
    input  logic                  flush,
    input  logic                  kill_valid,
    input  logic [RW-1:0]         kill_rob,
    // Insert
    input  logic [1:0]                 ins_valid,
    input  logic [1:0][PW-1:0]         ins_ps1,
    input  logic [1:0][PW-1:0]         ins_ps2,
    input  logic [1:0]                 ins_rdy1,
    input  logic [1:0]                 ins_rdy2,
    input  logic [1:0][RW-1:0]         ins_rob,
    input  logic [1:0][PAY_W-1:0]      ins_pay,
    output logic                  full,
    output logic [EW:0]           free_count,
    // Wakeup
    input  logic [1:0]            cdb_valid,
    input  logic [1:0][PW-1:0]    cdb_tag,
    // Select
    input  logic                  sel_en,
    input  logic [ENTRIES-1:0]    elig,
    input  logic [RW-1:0]         rob_head,
    output logic                  sel_valid,
    output logic [EW-1:0]         sel_idx,
    output logic [PW-1:0]         sel_ps1,
    output logic [PW-1:0]         sel_ps2,
    output logic [1:0]            sel_byp1,   // one-hot {cdb1, cdb0}; 0 = PRF
    output logic [1:0]            sel_byp2,
    output logic [RW-1:0]         sel_rob,
    output logic [PAY_W-1:0]      sel_pay,
    // KEEP: the unit's verdict on an issued entry
    input  logic                  dealloc_valid,
    input  logic [EW-1:0]         dealloc_idx,
    input  logic                  replay_valid,
    input  logic [EW-1:0]         replay_idx,
    // Entry view (the unit's eligibility needs the payload)
    output logic [ENTRIES-1:0]            ent_valid,
    output logic [ENTRIES-1:0][PAY_W-1:0] ent_pay
);

    logic [ENTRIES-1:0]            r_valid;
    logic [ENTRIES-1:0]            r_issued;
    logic [ENTRIES-1:0]            r_rdy1, r_rdy2;
    logic [ENTRIES-1:0][PW-1:0]    r_ps1, r_ps2;
    logic [ENTRIES-1:0][RW-1:0]    r_rob;
    logic [ENTRIES-1:0][PAY_W-1:0] r_pay;

    assign ent_valid = r_valid;
    assign ent_pay   = r_pay;

    // ---- Wakeup (this cycle's CDB tags) ---------------------------------
    logic [ENTRIES-1:0][1:0] w_hit1, w_hit2;
    logic [ENTRIES-1:0]      w_ready;

    always_comb begin
        for (int e = 0; e < ENTRIES; e++) begin
            for (int c = 0; c < 2; c++) begin
                w_hit1[e][c] = cdb_valid[c] && (cdb_tag[c] == r_ps1[e]) && !r_rdy1[e];
                w_hit2[e][c] = cdb_valid[c] && (cdb_tag[c] == r_ps2[e]) && !r_rdy2[e];
            end
            w_ready[e] = r_valid[e] && !r_issued[e] && elig[e] &&
                         (r_rdy1[e] || (|w_hit1[e])) &&
                         (r_rdy2[e] || (|w_hit2[e]));
        end
    end

    // ---- Select: the ready entry with the oldest ROB index ----------------
    logic [RW-1:0] w_best_age;
    always_comb begin
        sel_valid  = 1'b0;
        sel_idx    = '0;
        w_best_age = '1;
        for (int e = 0; e < ENTRIES; e++) begin
            if (w_ready[e] && (!sel_valid || ((r_rob[e] - rob_head) < w_best_age))) begin
                sel_valid  = 1'b1;
                sel_idx    = EW'(e);
                w_best_age = r_rob[e] - rob_head;
            end
        end
        sel_valid = sel_valid && sel_en;
    end

    assign sel_ps1  = r_ps1[sel_idx];
    assign sel_ps2  = r_ps2[sel_idx];
    assign sel_byp1 = w_hit1[sel_idx];
    assign sel_byp2 = w_hit2[sel_idx];
    assign sel_rob  = r_rob[sel_idx];
    assign sel_pay  = r_pay[sel_idx];

    // ---- Kill: entries younger than the restoring branch ------------------
    logic [ENTRIES-1:0] w_younger;
    logic [RW-1:0]      w_kill_age;
    assign w_kill_age = kill_rob - rob_head;
    always_comb begin
        for (int e = 0; e < ENTRIES; e++) begin
            logic [RW-1:0] age;
            age          = r_rob[e] - rob_head;
            w_younger[e] = age > w_kill_age;
        end
    end

    // ---- Free entries for insert ------------------------------------------
    // w_ins_idx[0]: the lowest free entry; w_ins_idx[1]: port 1's entry, the
    // second-lowest free when port 0 inserts, else the lowest.
    logic [1:0][EW-1:0] w_ins_idx;
    logic [EW-1:0]      w_free0, w_free1;
    always_comb begin
        logic f0;
        w_free0    = '0;
        w_free1    = '0;
        f0         = 1'b0;
        free_count = '0;
        for (int e = 0; e < ENTRIES; e++) begin
            if (!r_valid[e]) begin
                if (!f0) w_free0 = EW'(e);
                else if (free_count == (EW+1)'(1)) w_free1 = EW'(e);
                f0         = 1'b1;
                free_count = free_count + 1'b1;
            end
        end
        full = !f0;
    end
    assign w_ins_idx[0] = w_free0;
    assign w_ins_idx[1] = ins_valid[0] ? w_free1 : w_free0;

    // ---- State -------------------------------------------------------------
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_valid  <= '0;
            r_issued <= '0;
            r_rdy1   <= '0;
            r_rdy2   <= '0;
        end else if (adv) begin
            if (flush) begin
                r_valid  <= '0;
                r_issued <= '0;
            end else begin
                for (int e = 0; e < ENTRIES; e++) begin
                    if (|w_hit1[e]) r_rdy1[e] <= 1'b1;
                    if (|w_hit2[e]) r_rdy2[e] <= 1'b1;
                end
                if (sel_valid) begin
                    if (KEEP) r_issued[sel_idx] <= 1'b1;
                    else      r_valid[sel_idx]  <= 1'b0;
                end
                if (KEEP && replay_valid)  r_issued[replay_idx] <= 1'b0;
                if (KEEP && dealloc_valid) begin
                    r_valid[dealloc_idx]  <= 1'b0;
                    r_issued[dealloc_idx] <= 1'b0;
                end
                for (int k = 0; k < 2; k++) begin
                    if (ins_valid[k]) begin
                        r_valid[w_ins_idx[k]]  <= 1'b1;
                        r_issued[w_ins_idx[k]] <= 1'b0;
                        r_rdy1[w_ins_idx[k]]   <= ins_rdy1[k];
                        r_rdy2[w_ins_idx[k]]   <= ins_rdy2[k];
                    end
                end
                if (kill_valid) begin
                    for (int e = 0; e < ENTRIES; e++) begin
                        if (w_younger[e]) begin
                            r_valid[e]  <= 1'b0;
                            r_issued[e] <= 1'b0;
                        end
                    end
                end
            end
        end
    )

    always_ff @(posedge clk) begin
        for (int k = 0; k < 2; k++) begin
            if (adv && !flush && ins_valid[k]) begin
                r_ps1[w_ins_idx[k]] <= ins_ps1[k];
                r_ps2[w_ins_idx[k]] <= ins_ps2[k];
                r_rob[w_ins_idx[k]] <= ins_rob[k];
                r_pay[w_ins_idx[k]] <= ins_pay[k];
            end
        end
    end

endmodule : gyrfalcon_rs

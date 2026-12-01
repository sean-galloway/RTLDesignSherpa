// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_row_hit_track
// Purpose: A row-hit bit held beside every store slot, so the FR-FCFS
//          classify reads one flop per entry instead of comparing the entry's
//          row against its bank's open row through an 8:1 mux every cycle
//          (memory-controllers MC-033 cut 1). Both directions, one bank-event
//          front end.
//
//          hit_o[e]      == bank_row_active(t-1)[bank_e] && row_e == bank_open_row(t-1)[bank_e]
//                           -- the compare mc_cmd_arb_frfcfs makes against its
//                           REGISTERED bank image (r_bank_row_active /
//                           r_bank_open_row), for every slot, every cycle.
//          hit_next_o[e] == the same compare against the LIVE image, i.e. the
//                           value hit_o takes next cycle (the scheduler plane's
//                           open-row demand reads it).
//
//          How the bit is kept, per slot:
//            load      the cycle a slot becomes visible (load_i rises) its row
//                      was pushed the cycle before; one compare per direction
//                      at the push (r_*_push_hit) is the slot's bit.
//            close     a bank whose row_active is low clears its slots.
//            open      a bank that opens a row (row_active rises, or the open
//                      row changes) recomputes its slots against that row,
//                      broadcast on one of TWO buses: mc_bank_timers sets a
//                      row from at most two event ports a cycle (evt_*, the
//                      row lane's evt2_*), so at most two banks open a cycle.
//            otherwise hold.
//          The slot's row is never re-read through a bank mux; each slot
//          compares its row against the two broadcast rows instead.
//
// Store contract (what makes the bit exact; formal/mc_common/mc_row_hit_track
// proves the bit against both CAMs as pumice builds them):
//   - a slot's bank / row change only in the cycle its load_i rises, and that
//     cycle's fields are the push_* of the cycle before (mc_rd_cmd_cam: an
//     allocation sets r_valid; mc_wr_data_cam: it sets r_valid, so pend |
//     sch_valid rises). A merge into a live slot loads nothing.
//   - mc_wr_data_cam's fill-time fallback allocation (WR_MERGE_EN = 1) loads a
//     row from its fill queue, not from the push: build with WR_MERGE_EN = 0.
//
// Parameters:
//   NUM_ENTRIES  slots per direction
//   NUM_BANKS    banks (rank 0)
//   ROW_WIDTH    row address width
//
// Notes:
//   - Rank 0 only, as the FR-FCFS classify (RK0).
//   - The fire stage's live row check (w_col_row_ok) stays the column
//     authority, so the bit only steers the pick.

`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_row_hit_track #(
    parameter int NUM_ENTRIES = 8,
    parameter int NUM_BANKS   = 8,
    parameter int ROW_WIDTH   = 14,
    parameter int BKW         = $clog2(NUM_BANKS)
) (
    input  logic                              aclk,
    input  logic                              aresetn,

    // live bank image (mc_bank_timers, rank 0)
    input  logic [NUM_BANKS-1:0]                bank_row_active_i,
    input  logic [NUM_BANKS-1:0][ROW_WIDTH-1:0] bank_open_row_i,

    // read store: visible = allocated
    input  logic [NUM_ENTRIES-1:0]            rd_load_i,
    input  logic [NUM_ENTRIES*BKW-1:0]        rd_bank_i,
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0]  rd_row_i,
    input  logic [BKW-1:0]                    rd_push_bank_i,
    input  logic [ROW_WIDTH-1:0]              rd_push_row_i,
    output logic [NUM_ENTRIES-1:0]            rd_hit_o,
    output logic [NUM_ENTRIES-1:0]            rd_hit_next_o,

    // write store: load_i = pend | sch_valid (allocated and not yet handed to
    // the drain), which rises exactly on an allocation: a slot leaves it only
    // by commit (sched), and sched clears only when the slot is evicted
    input  logic [NUM_ENTRIES-1:0]            wr_load_i,
    input  logic [NUM_ENTRIES*BKW-1:0]        wr_bank_i,
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0]  wr_row_i,
    input  logic [BKW-1:0]                    wr_push_bank_i,
    input  logic [ROW_WIDTH-1:0]              wr_push_row_i,
    output logic [NUM_ENTRIES-1:0]            wr_hit_o,
    output logic [NUM_ENTRIES-1:0]            wr_hit_next_o
);

    // ---- the registered bank image and its open events ----------------------
    logic [NUM_BANKS-1:0]                r_act_q;
    logic [NUM_BANKS-1:0][ROW_WIDTH-1:0] r_open_q;
    logic [NUM_BANKS-1:0]                w_open_ev;

    always_comb begin
        for (int b = 0; b < NUM_BANKS; b++)
            w_open_ev[b] = bank_row_active_i[b]
                        && (!r_act_q[b] || (bank_open_row_i[b] != r_open_q[b]));
    end

    // Two broadcast buses: the lowest and the highest opening bank.
    logic                 w_ev0_vld, w_ev1_vld;
    logic [BKW-1:0]       w_ev0_bank, w_ev1_bank;
    logic [ROW_WIDTH-1:0] w_ev0_row, w_ev1_row;
    always_comb begin
        w_ev0_bank = '0;
        w_ev1_bank = '0;
        for (int b = NUM_BANKS-1; b >= 0; b--)
            if (w_open_ev[b]) w_ev0_bank = BKW'(b);
        for (int b = 0; b < NUM_BANKS; b++)
            if (w_open_ev[b]) w_ev1_bank = BKW'(b);
    end
    assign w_ev0_vld = |w_open_ev;
    assign w_ev1_vld = w_ev0_vld && (w_ev1_bank != w_ev0_bank);
    assign w_ev0_row = bank_open_row_i[w_ev0_bank];
    assign w_ev1_row = bank_open_row_i[w_ev1_bank];

    // ---- the push-time compare, one per direction ---------------------------
    logic r_rd_push_hit, r_wr_push_hit;

    // ---- per-slot next state -------------------------------------------------
    // cur  = this cycle's bit (the push compare on the load cycle)
    // next = cur after this cycle's bank events
    logic [NUM_ENTRIES-1:0] r_rd_hit, r_wr_hit, r_rd_load_q, r_wr_load_q;

    function automatic logic f_next(input logic                 cur,
                                    input logic [BKW-1:0]       bank,
                                    input logic [ROW_WIDTH-1:0] row,
                                    input logic [NUM_BANKS-1:0] act,
                                    input logic                 e0v,
                                    input logic [BKW-1:0]       e0b,
                                    input logic [ROW_WIDTH-1:0] e0r,
                                    input logic                 e1v,
                                    input logic [BKW-1:0]       e1b,
                                    input logic [ROW_WIDTH-1:0] e1r);
        if (!act[bank])                  return 1'b0;
        else if (e0v && (bank == e0b))   return row == e0r;
        else if (e1v && (bank == e1b))   return row == e1r;
        else                             return cur;
    endfunction

    always_comb begin
        for (int e = 0; e < NUM_ENTRIES; e++) begin
            rd_hit_o[e] = (rd_load_i[e] && !r_rd_load_q[e]) ? r_rd_push_hit : r_rd_hit[e];
            wr_hit_o[e] = (wr_load_i[e] && !r_wr_load_q[e]) ? r_wr_push_hit : r_wr_hit[e];
            rd_hit_next_o[e] = f_next(rd_hit_o[e], rd_bank_i[e*BKW +: BKW],
                                      rd_row_i[e*ROW_WIDTH +: ROW_WIDTH], bank_row_active_i,
                                      w_ev0_vld, w_ev0_bank, w_ev0_row,
                                      w_ev1_vld, w_ev1_bank, w_ev1_row);
            wr_hit_next_o[e] = f_next(wr_hit_o[e], wr_bank_i[e*BKW +: BKW],
                                      wr_row_i[e*ROW_WIDTH +: ROW_WIDTH], bank_row_active_i,
                                      w_ev0_vld, w_ev0_bank, w_ev0_row,
                                      w_ev1_vld, w_ev1_bank, w_ev1_row);
        end
    end

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_act_q       <= '0;
            r_open_q      <= '0;
            r_rd_push_hit <= 1'b0;
            r_wr_push_hit <= 1'b0;
            r_rd_hit      <= '0;
            r_wr_hit      <= '0;
            r_rd_load_q   <= '0;
            r_wr_load_q   <= '0;
        end else begin
            r_act_q       <= bank_row_active_i;
            r_open_q      <= bank_open_row_i;
            r_rd_push_hit <= bank_row_active_i[rd_push_bank_i]
                          && (rd_push_row_i == bank_open_row_i[rd_push_bank_i]);
            r_wr_push_hit <= bank_row_active_i[wr_push_bank_i]
                          && (wr_push_row_i == bank_open_row_i[wr_push_bank_i]);
            r_rd_hit      <= rd_hit_next_o;
            r_wr_hit      <= wr_hit_next_o;
            r_rd_load_q   <= rd_load_i;
            r_wr_load_q   <= wr_load_i;
        end
    )

endmodule : mc_row_hit_track

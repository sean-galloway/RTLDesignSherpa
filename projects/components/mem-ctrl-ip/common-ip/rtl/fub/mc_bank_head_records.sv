// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_bank_head_records
// Purpose: The storage -> scheduler plane contract, derived from a backend's
//          per-entry vectors. For each bank it finds the OLDEST schedulable
//          entry (head) and the one behind it (head2) using the backend's
//          insert-time age matrix, and REGISTERS both as mc_head_rec_t
//          (mc_common_pkg). The scheduler plane sees only these flops: no
//          array view, no pointer-indexed read, no state of another plane
//          crosses the boundary combinationally.
//
//          Why registered: the aged per-bank core (MC-003, 2026-10-19) read
//          its sixteen head views combinationally straight out of the FIFO
//          arrays and reached -35 ns WNS at 75 MHz on a 56-level cone that
//          spanned two planes. A record that changes only on push / pop /
//          aging tick is one flop deep from the scheduler's decode.
//
//          Age semantics: sch_older_i[j*N + i] = 1 means entry j was inserted
//          strictly before entry i (the CAMs' r_older[j][i]). The head of
//          bank b is the candidate with no older candidate in b; head2 has
//          exactly one. behind_empty on head = b has exactly one candidate;
//          on head2 = exactly two.
//
//          behind_same_row: a YOUNGER entry of the same bank and the same row
//          exists behind this one -- schedulable (sch_valid) or pending
//          (sch_pend: allocated, not yet schedulable; a write whose data has
//          not landed). The scheduler's close-on-drain reads it as "do not
//          auto-precharge, the row has more to come". Pending entries count
//          because the write CAM allocates a burst's entries at AW time and
//          fills them beat by beat; closing the row between two columns of
//          the same burst re-activates it every few columns (BUG-027).
//
//          hit: the entry's row equals the scheduler's registered open row for
//          its bank (bank_row_active_i / bank_open_row_i, the bank timers'
//          flops) as of the cycle the record is formed -- one cycle stale by
//          contract; the consumer ANDs it with its live safe bits. Living here
//          keeps the row compare off the scheduler's fire cone.
//
//          Latency: one cycle. A push into an empty bank is visible the cycle
//          after it lands in the backend; a pop (commit / issue) likewise.
//          The scheduler's registered-winner rule absorbs that (the winner is
//          decided a cycle ahead of its fire anyway).
//
// Documentation: docs/superpowers/plans/2026-10-21-mem-ctrl-recovery.md (section 2.1)
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_bank_head_records
    import mc_common_pkg::*;
#(
    parameter int NUM_ENTRIES = 8,
    parameter int NUM_BANKS   = 8,
    parameter int ROW_WIDTH   = 14,
    parameter int COL_WIDTH   = 10,
    // HIT_FIRST (memory-controllers MC-034): rank a bank's candidates by
    // (row hit, then age) instead of age alone -- FR-FCFS inside the bank, so
    // the pick core sees the oldest row hit of each bank as its head. A bank
    // that holds an age-exceeded candidate ranks by age alone (the FR-FCFS
    // starvation bound). 0 = the oldest-first records, bit-identical.
    parameter bit HIT_FIRST   = 1'b0,
    // BANK_CAM_DEPTH (memory-controllers MC-034): the backend is the per-bank
    // CAM store (mc_rd_cmd_cam / mc_wr_data_cam BANK_CAM_DEPTH), slot i in bank
    // i / BANK_CAM_DEPTH, and its age matrix holds only same-group bits. The
    // records then scan each bank's own BANK_CAM_DEPTH slots: no bank compare, a
    // D x D rank per bank instead of N x N. 0 = the pooled CAM store (or the
    // per-bank age-FIFO store's vectors): any entry in any bank, as before.
    parameter int BANK_CAM_DEPTH  = 0,
    // Derived
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int PTRW = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1
) (
    input  logic                                clk,
    input  logic                                rst_n,

    // ---- backend per-entry vectors (flops inside the backend) ----
    input  logic [NUM_ENTRIES-1:0]              sch_valid_i,       // schedulable
    input  logic [NUM_ENTRIES-1:0]              sch_pend_i,        // allocated, not yet schedulable
    input  logic [NUM_ENTRIES*BKW-1:0]          sch_bank_i,
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0]    sch_row_i,
    input  logic [NUM_ENTRIES*COL_WIDTH-1:0]    sch_col_i,
    input  logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  sch_older_i,       // [j*N+i]: j older than i
    input  logic [NUM_ENTRIES-1:0]              sch_age_exceed_i,

    // ---- scheduler's registered row image (bank timers' flops): the record's
    //      hit flag is classified against it, one cycle stale by contract ----
    input  logic [NUM_BANKS-1:0]                bank_row_active_i,
    input  logic [NUM_BANKS*ROW_WIDTH-1:0]      bank_open_row_i,

    // ---- the contract: registered per-bank records ----
    output mc_head_rec_t [NUM_BANKS-1:0]        head_o,
    output mc_head_rec_t [NUM_BANKS-1:0]        head2_o
);

    localparam int CNTW = $clog2(NUM_ENTRIES + 1);

    mc_head_rec_t [NUM_BANKS-1:0] w_head, w_head2;

    // ---- BANKED: each bank's group of BANK_CAM_DEPTH slots, ranked alone ------
    localparam int GD   = (BANK_CAM_DEPTH > 0) ? BANK_CAM_DEPTH : 1;
    localparam int GCNTW = $clog2(GD + 1);
    generate if (BANK_CAM_DEPTH > 0) begin : g_banked
        if (NUM_ENTRIES != NUM_BANKS * BANK_CAM_DEPTH) begin : g_bad_depth
            $error("mc_bank_head_records: BANK_CAM_DEPTH > 0 needs NUM_ENTRIES == NUM_BANKS * BANK_CAM_DEPTH");
        end
        always_comb begin
            for (int b = 0; b < NUM_BANKS; b++) begin
                automatic logic [GD-1:0]    cand, hit, bsr, hf;
                automatic logic [GCNTW-1:0] n_cand;
                automatic logic             any_exc;
                automatic mc_head_rec_t     h, h2;
                h  = '0;
                h2 = '0;
                n_cand  = '0;
                any_exc = 1'b0;
                for (int k = 0; k < GD; k++) begin
                    automatic int i = b * GD + k;
                    cand[k] = sch_valid_i[i];
                    n_cand  = n_cand + (cand[k] ? GCNTW'(1) : GCNTW'(0));
                    if (cand[k] && sch_age_exceed_i[i]) any_exc = 1'b1;
                    hit[k]  = bank_row_active_i[b]
                           && (sch_row_i[i*ROW_WIDTH +: ROW_WIDTH] == bank_open_row_i[b*ROW_WIDTH +: ROW_WIDTH]);
                    bsr[k]  = 1'b0;
                    for (int m = 0; m < GD; m++) begin
                        automatic int j = b * GD + m;
                        if ((m != k) && (sch_valid_i[j] || sch_pend_i[j])
                            && sch_older_i[i*NUM_ENTRIES + j]
                            && (sch_row_i[j*ROW_WIDTH +: ROW_WIDTH] == sch_row_i[i*ROW_WIDTH +: ROW_WIDTH]))
                            bsr[k] = 1'b1;
                    end
                end
                for (int k = 0; k < GD; k++)
                    hf[k] = HIT_FIRST && !any_exc && hit[k];
                for (int k = 0; k < GD; k++) begin
                    automatic int i = b * GD + k;
                    automatic logic [GCNTW-1:0] n_older;
                    n_older = '0;
                    for (int m = 0; m < GD; m++) begin
                        automatic int j = b * GD + m;
                        if ((m != k) && cand[m]
                            && ((hf[m] && !hf[k])
                                || ((hf[m] == hf[k]) && sch_older_i[j*NUM_ENTRIES + i])))
                            n_older = n_older + GCNTW'(1);
                    end
                    if (cand[k] && (n_older == '0)) begin
                        h.vld             = 1'b1;
                        h.row             = MC_HEAD_ROW_W'(sch_row_i[i*ROW_WIDTH +: ROW_WIDTH]);
                        h.col             = MC_HEAD_COL_W'(sch_col_i[i*COL_WIDTH +: COL_WIDTH]);
                        h.slot            = MC_HEAD_SLOT_W'(i);
                        h.behind_same_row = bsr[k];
                        h.age_exceed      = sch_age_exceed_i[i];
                        h.hit             = hit[k];
                    end
                    if (cand[k] && (n_older == GCNTW'(1))) begin
                        h2.vld             = 1'b1;
                        h2.row             = MC_HEAD_ROW_W'(sch_row_i[i*ROW_WIDTH +: ROW_WIDTH]);
                        h2.col             = MC_HEAD_COL_W'(sch_col_i[i*COL_WIDTH +: COL_WIDTH]);
                        h2.slot            = MC_HEAD_SLOT_W'(i);
                        h2.behind_same_row = bsr[k];
                        h2.age_exceed      = sch_age_exceed_i[i];
                        h2.hit             = hit[k];
                    end
                end
                h.behind_empty  = h.vld  && (n_cand == GCNTW'(1));
                h2.behind_empty = h2.vld && (n_cand == GCNTW'(2));
                w_head [b] = h;
                w_head2[b] = h2;
            end
        end
        wire _unused_bank = &{1'b0, sch_bank_i};
    end else begin : g_flat
        // ---- per-entry "a younger same-bank same-row entry exists behind me" --
        // Bank- and row-equality over entry pairs, independent of which bank is
        // being scanned, so it is computed once per entry (N*(N-1) compares) and
        // picked up by the per-bank mux below like any other entry field.
        logic [NUM_ENTRIES-1:0] w_bsr;
        always_comb begin
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                w_bsr[i] = 1'b0;
                for (int j = 0; j < NUM_ENTRIES; j++) begin
                    if ((j != i) && (sch_valid_i[j] || sch_pend_i[j])
                        && sch_older_i[i*NUM_ENTRIES + j]                       // i older than j
                        && (sch_bank_i[j*BKW +: BKW] == sch_bank_i[i*BKW +: BKW])
                        && (sch_row_i[j*ROW_WIDTH +: ROW_WIDTH] == sch_row_i[i*ROW_WIDTH +: ROW_WIDTH]))
                        w_bsr[i] = 1'b1;
                end
            end
        end

        // ---- per-entry row hit against the scheduler's registered row image ----
        // One compare per entry (N of them), picked up by the per-bank mux like
        // any other field; registered with the record it describes.
        logic [NUM_ENTRIES-1:0] w_hit;
        always_comb begin
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                automatic logic [BKW-1:0] bk = sch_bank_i[i*BKW +: BKW];
                w_hit[i] = bank_row_active_i[bk]
                        && (sch_row_i[i*ROW_WIDTH +: ROW_WIDTH] == bank_open_row_i[bk*ROW_WIDTH +: ROW_WIDTH]);
            end
        end

        // ---- per-bank candidate masks and per-entry "older candidates" counts --
        // n_older[b][i] = number of candidates of bank b inserted before entry i.
        // head  = candidate with n_older == 0; head2 = candidate with n_older == 1.
        // NUM_ENTRIES-wide popcounts, one per (bank, entry): shallow, and the
        // result is registered, so the cone never leaves this module.

        always_comb begin
            for (int b = 0; b < NUM_BANKS; b++) begin
                automatic logic [NUM_ENTRIES-1:0] cand;
                automatic logic [CNTW-1:0]        n_cand;
                automatic mc_head_rec_t           h, h2;
                automatic logic                   any_exc;
                automatic logic [NUM_ENTRIES-1:0] hf;     // effective hit for the rank (HIT_FIRST)
                h  = '0;
                h2 = '0;
                n_cand = '0;
                any_exc = 1'b0;
                for (int i = 0; i < NUM_ENTRIES; i++) begin
                    cand[i] = sch_valid_i[i] && (sch_bank_i[i*BKW +: BKW] == BKW'(b));
                    n_cand  = n_cand + (cand[i] ? CNTW'(1) : CNTW'(0));
                    if (cand[i] && sch_age_exceed_i[i]) any_exc = 1'b1;
                end
                for (int i = 0; i < NUM_ENTRIES; i++)
                    hf[i] = HIT_FIRST && !any_exc && w_hit[i];
                for (int i = 0; i < NUM_ENTRIES; i++) begin
                    automatic logic [CNTW-1:0] n_older;
                    n_older = '0;
                    // n_older = candidates ranked ahead of i: a hit ahead of a
                    // miss, otherwise insert order (hf is all-0 without HIT_FIRST)
                    for (int j = 0; j < NUM_ENTRIES; j++) begin
                        if ((j != i) && cand[j]
                            && ((hf[j] && !hf[i])
                                || ((hf[j] == hf[i]) && sch_older_i[j*NUM_ENTRIES + i])))
                            n_older = n_older + CNTW'(1);
                    end
                    if (cand[i] && (n_older == '0)) begin
                        h.vld             = 1'b1;
                        h.row             = MC_HEAD_ROW_W'(sch_row_i[i*ROW_WIDTH +: ROW_WIDTH]);
                        h.col             = MC_HEAD_COL_W'(sch_col_i[i*COL_WIDTH +: COL_WIDTH]);
                        h.slot            = MC_HEAD_SLOT_W'(i);
                        h.behind_same_row = w_bsr[i];
                        h.age_exceed      = sch_age_exceed_i[i];
                        h.hit             = w_hit[i];
                    end
                    if (cand[i] && (n_older == CNTW'(1))) begin
                        h2.vld             = 1'b1;
                        h2.row             = MC_HEAD_ROW_W'(sch_row_i[i*ROW_WIDTH +: ROW_WIDTH]);
                        h2.col             = MC_HEAD_COL_W'(sch_col_i[i*COL_WIDTH +: COL_WIDTH]);
                        h2.slot            = MC_HEAD_SLOT_W'(i);
                        h2.behind_same_row = w_bsr[i];
                        h2.age_exceed      = sch_age_exceed_i[i];
                        h2.hit             = w_hit[i];
                    end
                end
                h.behind_empty  = h.vld  && (n_cand == CNTW'(1));
                h2.behind_empty = h2.vld && (n_cand == CNTW'(2));
                w_head [b] = h;
                w_head2[b] = h2;
            end
        end
    end endgenerate

    // ---- the registered edge --------------------------------------------
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            head_o  <= '0;
            head2_o <= '0;
        end else begin
            head_o  <= w_head;
            head2_o <= w_head2;
        end
    )

endmodule : mc_bank_head_records

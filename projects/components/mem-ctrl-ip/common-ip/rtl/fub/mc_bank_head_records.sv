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
//          HEAD_EXACT (scoria TASK-013, the head-record CAM store): the records
//          carry NO lag. The CAM reports what its next edge does (ev_i,
//          mc_common_pkg mc_store_ev_t: one insert, one pop, a resync) and the
//          records register the POST-edge state: head / head2 come from the
//          bank's three oldest candidates ranked from the CAM flops this cycle
//          (rank 0 / 1 / 2) with the popped one skipped, and an insert (the
//          youngest of its bank) fills the first empty record. Rules:
//            pop of head    -> head <= rank 1, head2 <= rank 2
//            pop of head2   -> head2 <= rank 2
//            pop deeper     -> records unchanged (count only)
//            insert         -> head if the bank (after the pop) is empty,
//                              head2 if it holds one, else nothing
//            pop + insert   -> the pop first, then the insert
//            rsync on b, or a streak-block change (blk_chg_i) -> every record
//                              of b (all banks for blk_chg_i) shows vld 0 for
//                              one cycle; the next cycle is exact again (the
//                              records are recomputed from the CAM flops every
//                              cycle, so nothing stale survives).
//          The MC-037 streak block (blk_i, the scheduler plane's registered
//          mask) is applied here: a blocked entry is not a candidate, an
//          insert during a batch (blk_act_i) is blocked, and the plane's mask
//          changes only through blk_chg_i. behind_same_row is exact (the live
//          set after the pop, plus the allocation of this cycle); age_exceed
//          and hit are the CAM / row-image values of this cycle, one cycle
//          stale as before.
//          CAM_LOOKUP (pumice TASK-063; was HEAD_HIT_REC): a bit mask of CAM
//          lookups (mc_common_pkg MC_LU_*), each a registered per-bank record
//          lane of lu_o. MC_LU_ROW_HIT = the OLDEST candidate of the bank whose
//          row is the registered open row (the row image of this cycle). With
//          HEAD_EXACT the popped slot is excluded (an insert shows a cycle
//          later); on the lagged builds (the pooled CAM store without
//          HEAD_EXACT, the per-bank CAM store) it is formed from this cycle's
//          flops and lags one cycle like the heads -- the pick core masks the
//          lane the cycle after it fires from it (mc_cmd_arb_bank). The
//          consumer re-qualifies the hit at issue against the live bank timers,
//          as it does the head's.
//          BANK_CNT: cnt_o[b] = the number of ALLOCATED entries of bank b in
//          the CAM (a write counts from AW admission, pending data included,
//          to its eviction; a read from insert to issue), 0..NUM_ENTRIES,
//          kept from ev_i's alloc / free and exact the cycle after each.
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
    // per-bank FIFO store's vectors): any entry in any bank, as before.
    parameter int BANK_CAM_DEPTH  = 0,
    // The head-record CAM store (scoria TASK-013; see the header). All
    // default off: the records as before, bit for bit, lu_o / cnt_o read 0.
    //   HEAD_EXACT : exact (lag-free) records from ev_i. Pooled CAM store
    //                only (BANK_CAM_DEPTH 0), age order only (HIT_FIRST 0).
    //   CAM_LOOKUP : the CAM lookups to build, one bit per mc_common_pkg
    //                MC_LU_* kind (pumice TASK-063). Any CAM-based store:
    //                exact with HEAD_EXACT, one cycle lagged otherwise.
    //   BANK_CNT   : the per-bank allocated-entry count.
    parameter bit HEAD_EXACT      = 1'b0,
    parameter logic [MC_LU_N-1:0] CAM_LOOKUP = '0,
    parameter bit BANK_CNT        = 1'b0,
    // Derived
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int CNTW = $clog2(NUM_ENTRIES + 1)
) (
    input  logic                                clk,
    input  logic                                rst_n,

    // ---- backend per-entry vectors (flops inside the backend) ----
    input  logic [NUM_ENTRIES-1:0]              sch_valid_i,       // schedulable
    input  logic [NUM_ENTRIES-1:0]              sch_pend_i,        // allocated, not yet schedulable
    input  logic [NUM_ENTRIES*BKW-1:0]          sch_bank_i,
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0]    sch_row_i,
    input  logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  sch_older_i,       // [j*N+i]: j older than i
    input  logic [NUM_ENTRIES-1:0]              sch_age_exceed_i,

    // ---- scheduler's registered row image (bank timers' flops): the record's
    //      hit flag is classified against it, one cycle stale by contract ----
    input  logic [NUM_BANKS-1:0]                bank_row_active_i,
    input  logic [NUM_BANKS*ROW_WIDTH-1:0]      bank_open_row_i,

    // ---- HEAD_EXACT / BANK_CNT: the CAM's next-edge events ----
    input  wire mc_store_ev_t                   ev_i       = '0,
    // ---- HEAD_EXACT: the MC-037 streak block (mc_scheduler_plane, registers):
    //      blocked entries, a batch is active (new arrivals blocked), and the
    //      mask changes at the next edge ----
    input  wire logic [NUM_ENTRIES-1:0]         blk_i      = '0,
    input  wire logic                           blk_act_i  = 1'b0,
    input  wire logic                           blk_chg_i  = 1'b0,

    // ---- the contract: registered per-bank records ----
    output mc_head_rec_t [NUM_BANKS-1:0]        head_o,
    output mc_head_rec_t [NUM_BANKS-1:0]        head2_o,
    // CAM_LOOKUP: one registered record lane per lookup kind ('0 when the
    // kind is not built); lane MC_LU_ROW_HIT = the oldest row hit per bank
    output mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] lu_o,
    // BANK_CNT: allocated entries per bank ('0 otherwise)
    output logic [NUM_BANKS-1:0][CNTW-1:0]      cnt_o
);

    generate if (HEAD_EXACT && ((BANK_CAM_DEPTH > 0) || HIT_FIRST)) begin : g_bad_exact
        $error("mc_bank_head_records: HEAD_EXACT needs the pooled CAM store (BANK_CAM_DEPTH 0) and HIT_FIRST 0");
    end endgenerate
    generate if ((HEAD_EXACT || BANK_CNT) && ((NUM_BANKS > (1 << MC_HEAD_BANK_W)) || (NUM_ENTRIES > (1 << MC_HEAD_SLOT_W)))) begin : g_bad_ev_w
        $error("mc_bank_head_records: mc_store_ev_t carries at most 16 banks and 256 slots");
    end endgenerate

    // the lookup lanes, as formed this cycle (registered below per kind)
    mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] w_lu;

    // the head-record CAM store inputs, unread on a lagged-record build
    generate if (!HEAD_EXACT) begin : g_no_exact_in
        wire _unused_exact = &{1'b0, blk_i, blk_act_i, blk_chg_i,
                               (BANK_CNT ? 1'b0 : ^ev_i)};
    end endgenerate

    mc_head_rec_t [NUM_BANKS-1:0] w_head, w_head2;

    // ---- BANKED: each bank's group of BANK_CAM_DEPTH slots, ranked alone ------
    localparam int GD   = (BANK_CAM_DEPTH > 0) ? BANK_CAM_DEPTH : 1;

    // thermometer of a vector's population, ge[k] = (popcount >= k+1),
    // k = 0..3, in parallel prefix form: t1[m] / t2[m] / t3[m] = "at
    // least 1 / 2 / 3 set below m", each an independent AND-OR (no carry
    // chain, no serial counter -- the first form here was a 16-step
    // saturating counter, 18 levels on the Nexys A7)
    function automatic logic [3:0] f_therm(input logic [NUM_ENTRIES-1:0] v);
        logic [NUM_ENTRIES-1:0] t1, t2, t3;
        logic [3:0] ge;
        for (int m = 0; m < NUM_ENTRIES; m++) begin
            t1[m] = 1'b0;
            for (int j = 0; j < m; j++) t1[m] = t1[m] | v[j];
        end
        for (int m = 0; m < NUM_ENTRIES; m++) begin
            t2[m] = 1'b0;
            for (int j = 0; j < m; j++) t2[m] = t2[m] | (v[j] & t1[j]);
        end
        for (int m = 0; m < NUM_ENTRIES; m++) begin
            t3[m] = 1'b0;
            for (int j = 0; j < m; j++) t3[m] = t3[m] | (v[j] & t2[j]);
        end
        ge[0] = |v;
        ge[1] = |(v & t1);
        ge[2] = |(v & t2);
        ge[3] = |(v & t3);
        return ge;
    endfunction

    // one-hot field select: an AND-OR, no priority
    function automatic mc_head_rec_t f_sel(input logic [NUM_ENTRIES-1:0] oh,
                                           input mc_head_rec_t [NUM_ENTRIES-1:0] rec);
        mc_head_rec_t r;
        r = '0;
        for (int i = 0; i < NUM_ENTRIES; i++)
            if (oh[i]) r = r | rec[i];
        return r;
    endfunction

    // ---- CAM_LOOKUP MC_LU_ROW_HIT: the HELD per-slot row hit ----------------
    // The lane ranks on last cycle's compare, kept for a slot that was live
    // then (FR-FCFS's held hit, MC-033 cut 1 / mc_row_hit_track, ported to the
    // lane; pumice TASK-063). The open-row compare -> 16 x 16 older-hit matrix
    // -> select was the 75 MHz cone (10 levels, 80 % route, -0.29 ns on the
    // Nexys A7). Every branch shows its pick only if it is STILL a hit against
    // this cycle's image (hr.vld &= hr.hit): the lane never offers a miss, and
    // a row opened last cycle reaches the lane one cycle after the head's hit
    // flag. A slot is never reallocated without a cycle not live, so a held
    // bit never carries over to a new entry.
    logic [NUM_ENTRIES-1:0] w_slot_hit, r_lu_hit;
    // The LAGGED lanes leave out the slot the CAM pops at the next edge
    // (ev_i; pumice TASK-063 tweak 1): the lane registered at this edge is
    // then right the cycle after a lane fire, and the pick core takes it at
    // once instead of idling the pair a cycle (multigen incremental: read
    // columns every other cycle, 0.83x). The pop is late (arbiter fire ->
    // CAM), so it never enters the rank: each bank ranks its oldest (A) and
    // second-oldest (B) held hit from flops, and the pop only picks B when it
    // takes A's slot (first cut masked the rank: +0.006 ns at 75 MHz).
    // A lagged record's behind_same_row also counts the entry the CAM
    // allocates at this edge (ev_i.alloc, early: the AXI side), as the exact
    // records do (w_bsr_al): without it a burst's last column, inserted the
    // cycle the column ahead of it fires, read "nothing behind" and the
    // column took the auto-precharge -- the row re-opened for one column
    // (pumice TASK-063 tweak 3: windows random reads split 92 rows against
    // FR-FCFS's 31). Built with the lookup lanes only, so a CAM_LOOKUP = 0
    // build (granite, gabbro) keeps its records bit for bit.
    localparam bit LAG_ALLOC_BSR = (CAM_LOOKUP != '0);
    function automatic logic f_al_bsr(input logic [BKW-1:0] bank, input logic [ROW_WIDTH-1:0] row);
        return LAG_ALLOC_BSR && ev_i.alloc
            && (ev_i.alloc_bank == MC_HEAD_BANK_W'(bank))
            && (ev_i.alloc_row  == MC_HEAD_ROW_W'(row));
    endfunction
    function automatic mc_head_rec_t f_lu_pick(input mc_head_rec_t a, input mc_head_rec_t b);
        return (ev_i.pop && a.vld && (ev_i.pop_slot == a.slot)) ? b : a;
    endfunction
    always_comb
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            automatic int sbk = (BANK_CAM_DEPTH > 0) ? (i / GD) : int'(sch_bank_i[i*BKW +: BKW]);
            w_slot_hit[i] = bank_row_active_i[sbk]
                         && (sch_row_i[i*ROW_WIDTH +: ROW_WIDTH] == bank_open_row_i[sbk*ROW_WIDTH +: ROW_WIDTH]);
        end
    generate if (CAM_LOOKUP != '0) begin : g_lu_hit
        `ALWAYS_FF_RST(clk, rst_n,
            if (`RST_ASSERTED(rst_n)) r_lu_hit <= '0;
            else                      r_lu_hit <= w_slot_hit & (sch_valid_i | sch_pend_i);
        )
    end else begin : g_no_lu_hit
        assign r_lu_hit = '0;
        wire _unused_slot_hit = &{1'b0, w_slot_hit};
    end endgenerate
    localparam int GCNTW = $clog2(GD + 1);
    generate if (HEAD_EXACT) begin : g_exact
        // Structured for a LATE pop (pumice TASK-063). The pop is the
        // scheduler's fire of this cycle (issue / commit), the end of the
        // pick cone; on the Nexys A7 at 75 MHz the first form -- the pop
        // inside a per-bank re-rank -- was 19 levels and -1.13 ns. Here
        // every term but the pop is formed from flops, ONCE PER ENTRY (an
        // entry's rank only counts its own bank), and the pop enters only
        // through a slot decode, one 16-wide AND-OR and the record select:
        //   rank'(i) = rank(i) - [the popped slot is a same-bank candidate
        //              older than i], so rank' 0 = rank 0 | (rank 1 & popped
        //              older), rank' 1 = (rank 1 & !popped older) |
        //              (rank 2 & popped older); the popped entry itself drops.
        //   behind_same_row(i) = OR over the live younger same-row entries,
        //              the popped one masked; the lookup likewise.
        // Cycle-for-cycle the records of the per-bank re-rank it replaces
        // (macro test test_mc_head_rec_store, formal mc_head_rec_store).
        logic [NUM_ENTRIES-1:0] w_cand;    // schedulable and not streak-blocked
        logic [NUM_ENTRIES-1:0] w_popv;    // the slot ev_i pops at the next edge (LATE)
        logic [NUM_ENTRIES-1:0] w_hit;     // row hit against this cycle's row image
        logic [NUM_ENTRIES-1:0] w_bsr;     // exact behind_same_row after the edge
        logic [NUM_ENTRIES-1:0] w_bsr_al;  // ... from this cycle's allocation (early)
        logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] w_ao;   // [i][j]: j a same-bank candidate older than i
        logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] w_bm;   // [i][j]: j live, younger, same bank and row
        logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] w_hm;   // [i][j]: j a same-bank row-hit candidate older than i
        logic [NUM_ENTRIES-1:0] w_r0, w_r1, w_r2;        // |w_ao[i]| == 0 / 1 / 2
        logic [NUM_BANKS-1:0][NUM_ENTRIES-1:0] w_inb;    // entry in bank b
        logic [NUM_BANKS-1:0][3:0]             w_nge;    // candidates per bank >= 1 / 2 / 3 / 4 (early)
        logic [NUM_ENTRIES-1:0] w_rk0, w_rk1, w_ho;      // post-edge rank 0 / 1, oldest hit (late)
        mc_head_rec_t [NUM_ENTRIES-1:0] w_erec;   // the record an entry would show
        mc_head_rec_t           w_irec;    // the record the insert would show


        // ---- early: flops only -------------------------------------------
        always_comb begin
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                automatic logic [BKW-1:0] bk = sch_bank_i[i*BKW +: BKW];
                w_cand[i] = sch_valid_i[i] && !blk_i[i];
                w_hit[i]  = bank_row_active_i[bk]
                         && (sch_row_i[i*ROW_WIDTH +: ROW_WIDTH] == bank_open_row_i[bk*ROW_WIDTH +: ROW_WIDTH]);
                for (int b = 0; b < NUM_BANKS; b++)
                    w_inb[b][i] = (bk == BKW'(b));
            end
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                // a write admitted this cycle on the same row (a younger entry)
                w_bsr_al[i] = ev_i.alloc
                           && (ev_i.alloc_bank == MC_HEAD_BANK_W'(sch_bank_i[i*BKW +: BKW]))
                           && (ev_i.alloc_row  == MC_HEAD_ROW_W'(sch_row_i[i*ROW_WIDTH +: ROW_WIDTH]));
                for (int j = 0; j < NUM_ENTRIES; j++) begin
                    automatic logic sb = (j != i)
                        && (sch_bank_i[j*BKW +: BKW] == sch_bank_i[i*BKW +: BKW]);
                    automatic logic sr = sch_row_i[j*ROW_WIDTH +: ROW_WIDTH] == sch_row_i[i*ROW_WIDTH +: ROW_WIDTH];
                    w_ao[i][j] = sb && w_cand[j] && sch_older_i[j*NUM_ENTRIES + i];
                    w_hm[i][j] = sb && w_cand[j] && r_lu_hit[j] && sch_older_i[j*NUM_ENTRIES + i];
                    w_bm[i][j] = sb && sr && (sch_valid_i[j] || sch_pend_i[j])
                              && sch_older_i[i*NUM_ENTRIES + j];
                end
                begin
                    automatic logic [3:0] ge = f_therm(w_ao[i]);
                    w_r0[i] = !ge[0];
                    w_r1[i] = ge[0] && !ge[1];
                    w_r2[i] = ge[1] && !ge[2];
                end
            end
            for (int b = 0; b < NUM_BANKS; b++)
                w_nge[b] = f_therm(w_cand & w_inb[b]);
        end


        // ---- late: the pop -------------------------------------------------
        always_comb begin
            for (int i = 0; i < NUM_ENTRIES; i++)
                w_popv[i] = ev_i.pop && (ev_i.pop_slot == MC_HEAD_SLOT_W'(i));
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                automatic logic pin  = |(w_popv & w_ao[i]);
                w_rk0[i] = w_cand[i] && !w_popv[i] && (w_r0[i] || (w_r1[i] && pin));
                w_rk1[i] = w_cand[i] && !w_popv[i] && ((w_r1[i] && !pin) || (w_r2[i] && pin));
                // oldest row hit after the edge: no older same-bank hit
                // candidate survives the pop (no count needed)
                w_ho[i]  = w_cand[i] && r_lu_hit[i] && !w_popv[i] && !(|(w_hm[i] & ~w_popv));
                w_bsr[i] = w_bsr_al[i] || |(w_bm[i] & ~w_popv);
            end
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                w_erec[i]                 = '0;
                w_erec[i].vld             = 1'b1;
                w_erec[i].slot            = MC_HEAD_SLOT_W'(i);
                w_erec[i].behind_same_row = w_bsr[i];
                w_erec[i].age_exceed      = sch_age_exceed_i[i];
                w_erec[i].hit             = w_hit[i];
            end
            // the inserted entry: the youngest candidate of its bank, so only
            // pending entries (later writes still filling) can be behind it
            w_irec      = '0;
            w_irec.vld  = 1'b1;
            w_irec.slot = ev_i.ins_slot;
            w_irec.hit  = bank_row_active_i[BKW'(ev_i.ins_bank)]
                       && (ROW_WIDTH'(ev_i.ins_row) == bank_open_row_i[BKW'(ev_i.ins_bank)*ROW_WIDTH +: ROW_WIDTH]);
            for (int j = 0; j < NUM_ENTRIES; j++)
                if (sch_pend_i[j] && (MC_HEAD_SLOT_W'(j) != ev_i.ins_slot)
                    && (MC_HEAD_BANK_W'(sch_bank_i[j*BKW +: BKW]) == ev_i.ins_bank)
                    && (MC_HEAD_ROW_W'(sch_row_i[j*ROW_WIDTH +: ROW_WIDTH]) == ev_i.ins_row)
                    && sch_older_i[32'(ev_i.ins_slot)*NUM_ENTRIES + j])
                    w_irec.behind_same_row = 1'b1;
            // a write admitted this cycle on the same row (a read's alloc IS
            // its insert: same slot, excluded)
            if (ev_i.alloc && (ev_i.alloc_slot != ev_i.ins_slot)
                && (ev_i.alloc_bank == ev_i.ins_bank) && (ev_i.alloc_row == ev_i.ins_row))
                w_irec.behind_same_row = 1'b1;
        end


        always_comb begin
            for (int b = 0; b < NUM_BANKS; b++) begin
                automatic logic          pany, ib, rs, e1, e2;
                automatic logic [3:0]    g;   // candidates >= 1 / 2 / 3 / 4
                automatic mc_head_rec_t  a, bb, h, h2, hr;
                a    = f_sel(w_rk0 & w_inb[b], w_erec);
                bb   = f_sel(w_rk1 & w_inb[b], w_erec);
                hr   = f_sel(w_ho  & w_inb[b], w_erec);
                pany = |(w_popv & w_cand & w_inb[b]);
                // the insert: a candidate only outside a streak batch
                ib   = ev_i.ins && (ev_i.ins_bank == MC_HEAD_BANK_W'(b)) && !blk_act_i;
                h  = a.vld  ? a  : (ib ? w_irec : '0);
                h2 = bb.vld ? bb : ((a.vld && ib) ? w_irec : '0);
                // post-edge population n = ncand - pany + ib, as early compares
                // selected by the late pany: n == 1 and n == 2
                g  = w_nge[b];
                // n == k is ge[k-1] & !ge[k] (n == 0 is !ge[0])
                e1 = pany ? (ib ? (g[0] && !g[1]) : (g[1] && !g[2]))
                          : (ib ? !g[0]           : (g[0] && !g[1]));
                e2 = pany ? (ib ? (g[1] && !g[2]) : (g[2] && !g[3]))
                          : (ib ? (g[0] && !g[1]) : (g[1] && !g[2]));
                h.behind_empty  = h.vld  && e1;
                h2.behind_empty = h2.vld && e2;
                hr.vld          = hr.vld && hr.hit;     // still a hit now
                hr.behind_empty = hr.vld && e1;
                // resync: unmodelled candidacy change -> nothing shown this edge
                rs = blk_chg_i || (ev_i.rsync && (ev_i.rsync_bank == MC_HEAD_BANK_W'(b)));
                if (rs) begin
                    h.vld  = 1'b0;
                    h2.vld = 1'b0;
                    hr.vld = 1'b0;
                end
                w_head [b] = h;
                w_head2[b] = h2;
                w_lu[MC_LU_ROW_HIT][b] = hr;
            end
        end
    end else if (BANK_CAM_DEPTH > 0) begin : g_banked
        if (NUM_ENTRIES != NUM_BANKS * BANK_CAM_DEPTH) begin : g_bad_depth
            $error("mc_bank_head_records: BANK_CAM_DEPTH > 0 needs NUM_ENTRIES == NUM_BANKS * BANK_CAM_DEPTH");
        end
        always_comb begin
            for (int b = 0; b < NUM_BANKS; b++) begin
                automatic logic [GD-1:0]    cand, hit, bsr, hf;
                automatic logic [GCNTW-1:0] n_cand;
                automatic logic             any_exc, a_fnd;
                automatic mc_head_rec_t     h, h2, hr, hr2;
                h   = '0;
                h2  = '0;
                hr  = '0;
                hr2 = '0;
                a_fnd = 1'b0;
                n_cand  = '0;
                any_exc = 1'b0;
                for (int k = 0; k < GD; k++) begin
                    automatic int i = b * GD + k;
                    cand[k] = sch_valid_i[i];
                    n_cand  = n_cand + (cand[k] ? GCNTW'(1) : GCNTW'(0));
                    if (cand[k] && sch_age_exceed_i[i]) any_exc = 1'b1;
                    hit[k]  = bank_row_active_i[b]
                           && (sch_row_i[i*ROW_WIDTH +: ROW_WIDTH] == bank_open_row_i[b*ROW_WIDTH +: ROW_WIDTH]);
                    bsr[k]  = f_al_bsr(BKW'(b), sch_row_i[i*ROW_WIDTH +: ROW_WIDTH]);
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
                        h.slot            = MC_HEAD_SLOT_W'(i);
                        h.behind_same_row = bsr[k];
                        h.age_exceed      = sch_age_exceed_i[i];
                        h.hit             = hit[k];
                    end
                    if (cand[k] && (n_older == GCNTW'(1))) begin
                        h2.vld             = 1'b1;
                        h2.slot            = MC_HEAD_SLOT_W'(i);
                        h2.behind_same_row = bsr[k];
                        h2.age_exceed      = sch_age_exceed_i[i];
                        h2.hit             = hit[k];
                    end
                end
                // MC_LU_ROW_HIT: the oldest candidate on the open row, in age
                // order whatever HIT_FIRST does to the heads (lagged)
                for (int k = 0; k < GD; k++) begin
                    automatic int  i  = b * GD + k;
                    automatic logic [GCNTW-1:0] n_ho = '0;
                    automatic mc_head_rec_t     e    = '0;
                    for (int m = 0; m < GD; m++)
                        if ((m != k) && cand[m] && r_lu_hit[b * GD + m]
                            && sch_older_i[(b * GD + m)*NUM_ENTRIES + i])
                            n_ho = n_ho + GCNTW'(1);
                    e.vld             = hit[k];   // still a hit now
                    e.slot            = MC_HEAD_SLOT_W'(i);
                    e.behind_same_row = bsr[k];
                    e.age_exceed      = sch_age_exceed_i[i];
                    e.hit             = hit[k];
                    if (cand[k] && r_lu_hit[i] && (n_ho == '0))        begin hr = e; a_fnd = 1'b1; end
                    if (cand[k] && r_lu_hit[i] && (n_ho == GCNTW'(1))) hr2 = e;
                end
                // A popped this edge: show B (pop_slot compared to A's slot
                // only, so A must not drop out on "no longer a hit" first)
                if (ev_i.pop && a_fnd && (hr.slot == ev_i.pop_slot))
                    hr = hr2;
                h.behind_empty  = h.vld  && (n_cand == GCNTW'(1));
                h2.behind_empty = h2.vld && (n_cand == GCNTW'(2));
                hr.behind_empty = hr.vld && (n_cand == GCNTW'(1));
                w_head [b] = h;
                w_head2[b] = h2;
                w_lu[MC_LU_ROW_HIT][b] = hr;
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
                w_bsr[i] = f_al_bsr(sch_bank_i[i*BKW +: BKW], sch_row_i[i*ROW_WIDTH +: ROW_WIDTH]);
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

        // ---- per-entry rank, once per entry (pumice TASK-063) ----------------
        // An entry's rank only counts candidates of ITS OWN bank, so it is
        // formed once per entry (ahead[i][j]: j is ranked ahead of i -- a hit
        // ahead of a miss under HIT_FIRST, otherwise insert order) and the
        // per-bank records are one-hot selects of rank 0 / 1. The form it
        // replaces re-ranked every entry for every bank (an 8 x replication
        // of the 16 x 16 popcounts: ~5 k LUT on the Nexys A7 pumice build);
        // the records are the same, bit for bit (fub / macro tests, formal).
        logic [NUM_ENTRIES-1:0] w_cand, w_exc, w_hf, w_r0, w_r1, w_ho, w_ho2;
        logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] w_sb;
        logic [NUM_BANKS-1:0][NUM_ENTRIES-1:0]   w_inb;
        logic [NUM_BANKS-1:0][3:0]               w_nge;
        mc_head_rec_t [NUM_ENTRIES-1:0]           w_erec;
        always_comb begin
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                w_cand[i] = sch_valid_i[i];
                for (int b = 0; b < NUM_BANKS; b++)
                    w_inb[b][i] = (sch_bank_i[i*BKW +: BKW] == BKW'(b));
                for (int j = 0; j < NUM_ENTRIES; j++)
                    w_sb[i][j] = (sch_bank_i[j*BKW +: BKW] == sch_bank_i[i*BKW +: BKW]);
            end
            // HIT_FIRST: a bank holding an age-exceeded candidate ranks by age
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                w_exc[i] = 1'b0;
                for (int j = 0; j < NUM_ENTRIES; j++)
                    if (w_sb[i][j] && w_cand[j] && sch_age_exceed_i[j]) w_exc[i] = 1'b1;
                w_hf[i] = HIT_FIRST && !w_exc[i] && w_hit[i];
            end
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                automatic logic [NUM_ENTRIES-1:0] ahead, hm;
                automatic logic [3:0]             ge, gh;
                for (int j = 0; j < NUM_ENTRIES; j++) begin
                    ahead[j] = (j != i) && w_sb[i][j] && w_cand[j]
                            && ((w_hf[j] && !w_hf[i])
                                || ((w_hf[j] == w_hf[i]) && sch_older_i[j*NUM_ENTRIES + i]));
                    // MC_LU_ROW_HIT: older same-bank candidates with the held hit
                    hm[j]    = (j != i) && w_sb[i][j] && w_cand[j] && r_lu_hit[j]
                            && sch_older_i[j*NUM_ENTRIES + i];
                end
                ge = f_therm(ahead);
                w_r0[i] = w_cand[i] && !ge[0];
                w_r1[i] = w_cand[i] && ge[0] && !ge[1];
                gh = f_therm(hm);
                w_ho [i] = w_cand[i] && r_lu_hit[i] && !gh[0];          // oldest held hit (A)
                w_ho2[i] = w_cand[i] && r_lu_hit[i] && gh[0] && !gh[1]; // second (B)
                w_erec[i]                 = '0;
                w_erec[i].vld             = 1'b1;
                w_erec[i].slot            = MC_HEAD_SLOT_W'(i);
                w_erec[i].behind_same_row = w_bsr[i];
                w_erec[i].age_exceed      = sch_age_exceed_i[i];
                w_erec[i].hit             = w_hit[i];
            end
            for (int b = 0; b < NUM_BANKS; b++)
                w_nge[b] = f_therm(w_cand & w_inb[b]);
        end

        always_comb begin
            for (int b = 0; b < NUM_BANKS; b++) begin
                automatic mc_head_rec_t h, h2, hr;
                automatic logic [3:0]   g = w_nge[b];
                h  = f_sel(w_r0 & w_inb[b], w_erec);
                h2 = f_sel(w_r1 & w_inb[b], w_erec);
                hr = f_lu_pick(f_sel(w_ho & w_inb[b], w_erec), f_sel(w_ho2 & w_inb[b], w_erec));
                hr.vld          = hr.vld && hr.hit;          // still a hit now
                h.behind_empty  = h.vld  && g[0] && !g[1];   // n == 1
                h2.behind_empty = h2.vld && g[1] && !g[2];   // n == 2
                hr.behind_empty = hr.vld && g[0] && !g[1];
                w_head [b] = h;
                w_head2[b] = h2;
                w_lu[MC_LU_ROW_HIT][b] = hr;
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

    // ---- CAM_LOOKUP: one registered record lane per built lookup kind -------
    // An unbuilt kind reads 0 and its formation is pruned (unread).
    generate for (genvar k = 0; k < MC_LU_N; k++) begin : g_lu
        if (CAM_LOOKUP[k]) begin : g_on
            `ALWAYS_FF_RST(clk, rst_n,
                if (`RST_ASSERTED(rst_n)) lu_o[k] <= '0;
                else                      lu_o[k] <= w_lu[k];
            )
        end else begin : g_off
            assign lu_o[k] = '0;
            wire _unused_lu = &{1'b0, w_lu[k]};
        end
    end endgenerate

    // ---- BANK_CNT: allocated entries per bank -------------------------------
    generate if (BANK_CNT) begin : g_cnt
        logic [NUM_BANKS-1:0] w_inc, w_dec;
        always_comb begin
            for (int b = 0; b < NUM_BANKS; b++) begin
                w_inc[b] = ev_i.alloc && (ev_i.alloc_bank == MC_HEAD_BANK_W'(b));
                w_dec[b] = ev_i.free  && (ev_i.free_bank  == MC_HEAD_BANK_W'(b));
            end
        end
        `ALWAYS_FF_RST(clk, rst_n,
            if (`RST_ASSERTED(rst_n)) begin
                cnt_o <= '0;
            end else begin
                for (int b = 0; b < NUM_BANKS; b++) begin
                    if (w_inc[b] && !w_dec[b])      cnt_o[b] <= cnt_o[b] + CNTW'(1);
                    else if (w_dec[b] && !w_inc[b]) cnt_o[b] <= cnt_o[b] - CNTW'(1);
                end
            end
        )
    end else begin : g_no_cnt
        assign cnt_o = '0;
    end endgenerate

endmodule : mc_bank_head_records

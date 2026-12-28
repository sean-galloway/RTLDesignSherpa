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
//          later); on a lagged build (HEAD_EXACT 0; none is built today,
//          mc_store_cam sets HEAD_EXACT) it is formed from this cycle's
//          flops and lags one cycle like the heads -- the pick core masks the
//          lane the cycle after it fires from it (mc_cmd_arb_bank). The
//          consumer re-qualifies the hit at issue against the live bank timers,
//          as it does the head's.
//          RECORD (memory-controllers MC-043, the record store; design
//          common-ip/docs/mc_record_store.md section 4): the backend's entries
//          are RECORDS (mc_rec_rd_cam / mc_rec_wr_cam), each issuing `left`
//          bursts. HEAD_EXACT gains one event, STEP (step_i / step_slot_i): a
//          non-last burst issued -- the record stays, no pop, head / head2 do
//          not move, only its left drops. Then:
//            behind_same_row = the record's own left > 1 after the edge, OR
//                              the younger live same-row term above (pending
//                              write records counted: BUG-027 carries over);
//                              so close-on-drain can put AP only on a record's
//                              last burst, and only with nothing behind it.
//            the row-hit lane ranks COLUMN candidates only (sch_col_ok_i: the
//                              read CAM's same-id gate); a gated record stays a
//                              head (a row candidate).
//          The record carries the per-record facts the pick core needs, as
//          post-edge values (mc_common_pkg mc_head_rec_t gated / more / more2
//          / gsoon): the read same-id gate after the edge (sch_colok_nx_i;
//          an insert's from ins_gated_i), left > 1 and left > 2 after the
//          STEP, and the gate-soon hint (sch_gsoon_nx_i). MC-043 timing round
//          1 moved them here from a slot-indexed CAM lookup in the core.
//          The issue arrives as ONE strobe (iss_i at step_slot_i) and is
//          split here by the entry's own flops: its last burst (left == 1)
//          pops, any other STEPs, and a STEP of an entry flagged sch_drop_i
//          (a write record whose next burst's data is not in: it goes
//          pending) leaves the rank at the edge like a pop, and leaves
//          behind_same_row too unless sch_bsr_pend_i counts it pending. So
//          the pop / step split never waits on a slot-indexed mux behind the
//          scheduler's fire, and a write record running out of W needs no
//          resync. The write CAM's one-return-per-edge ins / rsync are the
//          insert and resync rules above; a write ins is a pending record
//          coming back, so its own fields (left) are read from the CAM.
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
    // CAM store (the archived mc_rd_cmd_cam / mc_wr_data_cam BANK_CAM_DEPTH), slot i in bank
    // i / BANK_CAM_DEPTH, and its age matrix holds only same-group bits. The
    // records then scan each bank's own BANK_CAM_DEPTH slots: no bank compare, a
    // D x D rank per bank instead of N x N. 0 = one CAM for all banks (what
    // mc_store_cam builds, the only builder): any entry in any bank, as before.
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
    // RECORD (memory-controllers MC-043, the record store; see the header's
    // RECORD paragraph): the backend holds RECORDS (mc_rec_rd_cam /
    // mc_rec_wr_cam), which issue `left` bursts each and report a STEP event
    // per non-last burst. HEAD_EXACT only. 0 = the records as before, bit for
    // bit; the step / record inputs are unread and the *_x_o vectors read 0.
    parameter bit RECORD          = 1'b0,
    parameter int LEFT_W          = 9,     // the CAM's sch_left field width
    // LEFT_FLAGS: take left > 1 / > 2 / > 3 from the CAM's flops (sch_lgt*_i)
    // instead of comparing sch_left_i here (MC-043 routed timing)
    parameter bit LEFT_FLAGS      = 1'b0,
    // ISS_FROM_BANK (RECORD, MC-043 timing round 4): the issue version takes
    // the issuing entry from iss_bank_i and this block's own records (the
    // pick core's candidate rule) instead of decoding step_slot_i. Only for
    // a store whose issues are the BANK_PICK core's (REC_LOCK on an exact
    // store); a bench that issues any entry keeps 0.
    parameter bit ISS_FROM_BANK   = 1'b0,
    // ISS_OH_REG (RECORD + ISS_FROM_BANK, memory-controllers MC-049): the
    // issuing entry is decoded from two REGISTERED per-entry flags loaded
    // with the records -- r_hoh[i] "entry i is its bank's head record",
    // r_loh[i] "... its bank's row-hit lane record" -- instead of an 8:1
    // record mux by the entry's bank and a slot compare per entry. Exact:
    // the flags are the records' own one-hots, so the derived entry is the
    // same every cycle (the ISS_FROM_BANK check below compares it with the
    // core's issued slot on every fire). 0 = the MC-043 round-4 decode.
    parameter bit ISS_OH_REG      = 1'b0,
    // GS_HIT_REG (RECORD, MC-049): the gate-soon hint's row-hit guard reads
    // each predecessor's row hit REGISTERED (r_hitd: the compare against the
    // row image a cycle earlier) OR its row being opened (sch_opening_i, an
    // ACT of the slot fired in the last two cycles), instead of a compare
    // against this cycle's row image -- the bank timers' open row leaves the
    // gsoon cone. gsoon is a request hint only (the fire re-checks the gate),
    // so a guard a cycle late can cost a cycle, never a wrong command;
    // measured on the perf suite. 0 = the guard on this cycle's image.
    parameter bit GS_HIT_REG      = 1'b0,
    // Derived
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int CNTW = $clog2(NUM_ENTRIES + 1),
    parameter int PTRW = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1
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
    // MC-043 B2: the banks blk_chg_i resyncs (the plane's per-bank mask; a
    // bank whose entries keep their block bit keeps its records)
    input  wire logic [NUM_BANKS-1:0]           blk_chg_bank_i = '1,
    // ---- RECORD: the record CAM's extra event and per-record fields ----
    //   step_i / step_slot_i : mc_rec_pkg mc_rec_ev_t step / step_slot (a
    //                          non-last burst issues; the record stays)
    //   sch_col_ok_i         : column candidate (read: the CAM's sch_col_ok,
    //                          the same-id gate; write: tie '1)
    //   sch_left_i           : bursts not yet issued, LEFT_W per slot
    //   ins_left_i           : the INSERTED record's left (read: the record
    //                          presented at insert; write: tie 0, its ins is a
    //                          pending record coming back, whose own left is read)
    input  wire logic                           step_i       = 1'b0,
    input  wire logic [MC_HEAD_SLOT_W-1:0]      step_slot_i  = '0,
    input  wire logic [NUM_ENTRIES-1:0]         sch_col_ok_i = '0,
    input  wire logic [NUM_ENTRIES*LEFT_W-1:0]  sch_left_i   = '0,
    input  wire logic [LEFT_W-1:0]              ins_left_i   = '0,
    // RECORD (MC-043 fix round, round 11 cause 1): which PENDING entries count
    // in behind_same_row (sch_bsr_pend_i[j]), and whether this cycle's
    // allocation does (alloc_bsr_i). The defaults count every one, as before
    // (BUG-027); the record store's write side narrows them (see the header).
    input  wire logic [NUM_ENTRIES-1:0]         sch_bsr_pend_i = '1,
    input  wire logic                           alloc_bsr_i    = 1'b1,
    // RECORD (MC-043 c23): a record waiting at the intake for an entry
    // (the record register, valid until the CAM takes it). It is known
    // demand for its row: it counts in behind_same_row like this cycle's
    // allocation, so a last column does not take the AP while the next
    // record of the same row waits for the entry that column's fetch frees
    // (every bank_interleave col_major_bl16 under out-of-order slot reclaim:
    // 4,105 of 4,105 same-row reopens after a WRA had it waiting there).
    // Defaults 0: every other instance unchanged.
    input  wire logic                           pins_vld_i     = 1'b0,
    input  wire logic [BKW-1:0]                 pins_bank_i    = '0,
    input  wire logic [ROW_WIDTH-1:0]           pins_row_i     = '0,
    // c24: the record behind it (a 2-deep intake record buffer)
    input  wire logic                           pins1_vld_i    = 1'b0,
    input  wire logic [BKW-1:0]                 pins1_bank_i   = '0,
    input  wire logic [ROW_WIDTH-1:0]           pins1_row_i    = '0,
    // RECORD (MC-043 timing round 1): the issue as ONE late strobe, split
    // here by flops. The CAM's pop / step split reads the issued slot's left
    // through a slot-indexed mux AFTER the scheduler's fire; here the split is
    // a per-entry flop term ANDed with the slot decode.
    //   iss_i          : a burst issues from step_slot_i (pop or step)
    //   sch_drop_i     : per entry, from flops: a STEP of this entry takes it
    //                    out of the schedulable set (a write record whose next
    //                    burst's data is not in: it goes pending). It leaves
    //                    the rank at the edge exactly as a pop does, and
    //                    behind_same_row too unless sch_bsr_pend_i counts it
    //                    pending (no rsync for it any more)
    //   sch_colok_nx_i : per entry, the post-edge column permission if NO
    //                    burst issues (read: the same-id gate after this edge;
    //                    write: '1) -> gated
    //   sch_gsoon_nx_i : per entry, the post-edge gate-soon hint if no burst
    //                    issues -> gsoon
    //   ins_gated_i    : the inserted record's gate if no burst issues (read;
    //                    write: 0)
    input  wire logic                           iss_i          = 1'b0,
    input  wire logic [NUM_ENTRIES-1:0]         sch_drop_i     = '0,
    input  wire logic [NUM_ENTRIES-1:0]         sch_colok_nx_i = '1,
    input  wire logic [NUM_ENTRIES-1:0]         sch_gsoon_nx_i = '0,
    input  wire logic                           ins_gated_i    = 1'b0,
    // LEFT_FLAGS (MC-043 routed timing): the CAM's left > 1 / > 2 / > 3 as
    // flops, used in place of the compares on sch_left_i
    input  wire logic [NUM_ENTRIES-1:0]         sch_lgt1_i     = '0,
    input  wire logic [NUM_ENTRIES-1:0]         sch_lgt2_i     = '0,
    input  wire logic [NUM_ENTRIES-1:0]         sch_lgt3_i     = '0,
    // ... the same three as they are if the burst at step_slot_i issues
    // (the records are formed both ways and iss_i picks; see the late block)
    input  wire logic [NUM_ENTRIES-1:0]         sch_colok_iss_i = '1,
    input  wire logic [NUM_ENTRIES-1:0]         sch_gsoon_iss_i = '0,
    input  wire logic                           ins_gated_iss_i = 1'b0,
    // RECORD, read: the CAM's early-request hints (mc_rec_rd_cam sch_gp*_o)
    // and the older records each needs to be a row hit; folded into gsoon
    // below as hint AND (those records hit now). '0 = not used.
    input  wire logic [NUM_ENTRIES-1:0]         sch_gp1_nx_i   = '0,
    // MC-043 hop bubble: the entry's row is being opened (an ACT request out
    // for it): the gate-soon hint's row-hit guard counts it as a hit
    input  wire logic [NUM_ENTRIES-1:0]         sch_opening_i  = '0,
    input  wire logic [NUM_ENTRIES-1:0]         sch_gp2_nx_i   = '0,
    input  wire logic [NUM_ENTRIES-1:0]         sch_gp1_iss_i  = '0,
    input  wire logic [NUM_ENTRIES-1:0]         sch_gp2_iss_i  = '0,
    input  wire logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] sch_pred_oh_i  = '0,
    input  wire logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] sch_pred2_oh_i = '0,
    // RECORD (MC-043 timing round 4): the bank of the pick core's winner
    // pair (mc_cmd_arb_bank cand_bank_o, a flop). The burst that issues is
    // that bank's candidate record -- its row-hit lane record when the
    // core takes the lane over the head, else its head (the core's exact
    // rule, mc_cmd_arb_bank w_cand on an exact store) -- so the entry is
    // derived HERE from this block's own record flops, instead of decoding
    // step_slot_i (the core's candidate-slot mux, the latest input of the
    // issue version). step_slot_i is then only checked against it.
    input  wire logic [BKW-1:0]                 iss_bank_i      = '0,

    // ---- the contract: registered per-bank records ----
    output mc_head_rec_t [NUM_BANKS-1:0]        head_o,
    output mc_head_rec_t [NUM_BANKS-1:0]        head2_o,
    // CAM_LOOKUP: one registered record lane per lookup kind ('0 when the
    // kind is not built); lane MC_LU_ROW_HIT = the oldest row hit per bank
    output mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] lu_o,
    // BANK_CNT: allocated entries per bank ('0 otherwise)
    output logic [NUM_BANKS-1:0][CNTW-1:0]      cnt_o,
    // RECORD: the entry that issues if the core fires (one-hot, w_iss1),
    // for a CAM's *_iss precomputes (mc_store_cam w_rd_iss_oh)
    output logic [NUM_ENTRIES-1:0]              iss_oh_o
);

    generate if (HEAD_EXACT && ((BANK_CAM_DEPTH > 0) || HIT_FIRST)) begin : g_bad_exact
        $error("mc_bank_head_records: HEAD_EXACT needs the pooled CAM store (BANK_CAM_DEPTH 0) and HIT_FIRST 0");
    end endgenerate
    generate if (ISS_OH_REG && !(RECORD && ISS_FROM_BANK)) begin : g_bad_iss_oh
        $error("mc_bank_head_records: ISS_OH_REG needs RECORD and ISS_FROM_BANK");
    end endgenerate
    generate if (GS_HIT_REG && !RECORD) begin : g_bad_gs_hit
        $error("mc_bank_head_records: GS_HIT_REG needs RECORD");
    end endgenerate
    generate if (RECORD && !HEAD_EXACT) begin : g_bad_record
        $error("mc_bank_head_records: RECORD needs HEAD_EXACT (the exact store's STEP event)");
    end endgenerate
    generate if (!RECORD) begin : g_no_record_in
        wire _unused_record = &{1'b0, step_i, step_slot_i, sch_col_ok_i, sch_left_i,
                                ins_left_i, sch_bsr_pend_i, alloc_bsr_i, iss_i, sch_drop_i,
                                sch_colok_nx_i, sch_gsoon_nx_i, ins_gated_i, sch_colok_iss_i,
                                sch_gsoon_iss_i, ins_gated_iss_i, iss_bank_i,
                                sch_gp1_nx_i, sch_gp2_nx_i, sch_gp1_iss_i, sch_gp2_iss_i,
                                sch_pred_oh_i, sch_pred2_oh_i};
    end else begin : g_record_in
        // RECORD splits the issue itself (iss_i): the CAM's own pop / step
        // strobes are not read
        wire _unused_record_ev = &{1'b0, step_i, ev_i.pop, ev_i.pop_slot};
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
        logic [NUM_ENTRIES-1:0] w_hit;     // row hit against this cycle's row image
        logic [NUM_ENTRIES-1:0] w_bsr_al;  // ... from this cycle's allocation (early)
        logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] w_ao;   // [i][j]: j a same-bank candidate older than i
        logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] w_bm;   // [i][j]: j live, younger, same bank and row
        logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] w_hm;   // [i][j]: j a same-bank row-hit candidate older than i
        logic [NUM_ENTRIES-1:0] w_r0, w_r1, w_r2;        // |w_ao[i]| == 0 / 1 / 2
        logic [NUM_BANKS-1:0][NUM_ENTRIES-1:0] w_inb;    // entry in bank b
        logic [NUM_BANKS-1:0][3:0]             w_nge;    // candidates per bank >= 1 / 2 / 3 / 4 (early)
        // RECORD (see the header): per-entry left > 1 / 2 (early), the slot
        // the next edge STEPs (late), the post-edge "more bursts" (left > 1
        // after the edge), and the lane's candidates (column candidates only)
        logic [NUM_ENTRIES-1:0] w_gt1, w_gt2, w_gt3, w_lcand;
        logic [NUM_ENTRIES-1:0] w_lst1;    // left == 1 (early, RECORD)
        // RECORD, the issue version (MC-043 timing round 3): the issued
        // entry is ONE slot (step_slot_i), so "the issue drops an older
        // candidate" etc. are a slot-indexed bit select of a flop-formed
        // row (an N:1 mux on the late slot), not an AND-OR over a decoded
        // one-hot. w_dfl / w_bdfl: an issue of the entry drops it from the
        // rank / from behind_same_row. *_any / *_one: the row holds at least
        // one / exactly one bit (early).
        logic [NUM_ENTRIES-1:0] w_dfl, w_bdfl;
        // the entry that issues if the core fires (round 4, see iss_bank_i)
        logic [NUM_BANKS-1:0]   w_lsel;    // the core takes bank b's lane record
        logic [NUM_ENTRIES-1:0] w_iss1;
        // ISS_OH_REG: entry i is its bank's head / lane record (registered
        // with the records), and their D values (g_late_rec)
        logic [NUM_ENTRIES-1:0] r_hoh, r_loh, w_hoh_d, w_loh_d;
        logic [NUM_ENTRIES-1:0] w_hm_any, w_hm_one, w_bm_any, w_bm_one;
        // the entries behind_same_row counts: schedulable, or pending and
        // counted (RECORD: sch_bsr_pend_i; otherwise every pending entry)
        logic [NUM_ENTRIES-1:0] w_bsr_live;
        logic                   w_al_cnt;  // this cycle's allocation counts
        logic                   w_imore;   // the inserted record's left > 1


        // ---- RECORD: the pair matrices as registers (round 5) ---------------
        // r_sb[i][j]: entries i and j are in the same bank (i != j); r_sr:
        // ... and the same row. An entry's bank and row are fixed from its
        // allocation to the next one, so the bits of a pair change only when
        // one of the two is allocated: at an allocation of slot k (ev_i
        // alloc: one per edge, its bank and row are what the CAM writes) row
        // and column k are reloaded from k's new bank / row against every
        // other entry's current one. The bank and row compares and their
        // CAM-to-here routes leave the rank. Bits of a never-allocated entry
        // are don't-care: every use is masked by that entry being live.
        logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] r_sb, r_sr;
        if (RECORD) begin : g_pair_reg
            logic [NUM_ENTRIES-1:0] w_ab, w_ar;   // entry j's bank / row equals the allocation's
            logic [PTRW-1:0]        w_ak;
            always_comb begin
                w_ak = PTRW'(ev_i.alloc_slot);
                for (int j = 0; j < NUM_ENTRIES; j++) begin
                    w_ab[j] = (j != int'(w_ak))
                           && (ev_i.alloc_bank == MC_HEAD_BANK_W'(sch_bank_i[j*BKW +: BKW]));
                    w_ar[j] = w_ab[j]
                           && (ev_i.alloc_row  == MC_HEAD_ROW_W'(sch_row_i[j*ROW_WIDTH +: ROW_WIDTH]));
                end
            end
            `ALWAYS_FF_RST(clk, rst_n,
                if (`RST_ASSERTED(rst_n)) begin
                    r_sb <= '0;
                    r_sr <= '0;
                end else if (ev_i.alloc) begin
                    for (int j = 0; j < NUM_ENTRIES; j++) begin
                        r_sb[w_ak][j] <= w_ab[j];
                        r_sb[j][w_ak] <= w_ab[j];
                        r_sr[w_ak][j] <= w_ar[j];
                        r_sr[j][w_ak] <= w_ar[j];
                    end
                end
            )
        end else begin : g_pair_cmp
            assign r_sb = '0;
            assign r_sr = '0;
        end

        // ---- early: flops only -------------------------------------------
        always_comb begin
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                automatic logic [BKW-1:0] bk = sch_bank_i[i*BKW +: BKW];
                w_cand[i] = sch_valid_i[i] && !blk_i[i];
                begin
                    automatic logic [LEFT_W-1:0] lf = sch_left_i[i*LEFT_W +: LEFT_W];
                    automatic logic              lv = sch_valid_i[i] || sch_pend_i[i];
                    w_gt1[i] = RECORD && lv && (LEFT_FLAGS ? sch_lgt1_i[i] : (lf > LEFT_W'(1)));
                    w_gt2[i] = RECORD && lv && (LEFT_FLAGS ? sch_lgt2_i[i] : (lf > LEFT_W'(2)));
                    w_gt3[i] = RECORD && lv && (LEFT_FLAGS ? sch_lgt3_i[i] : (lf > LEFT_W'(3)));
                    // an issuing entry is live with left >= 1
                    w_lst1[i] = RECORD && (LEFT_FLAGS ? !sch_lgt1_i[i] : (lf <= LEFT_W'(1)));
                    w_dfl[i]  = w_lst1[i] || sch_drop_i[i];
                    w_bdfl[i] = w_lst1[i] || (sch_drop_i[i] && !sch_bsr_pend_i[i]);
                end
                // the row-hit lane serves columns: a same-id-gated read record
                // is a row candidate, never the lane's
                w_lcand[i] = w_cand[i] && (!RECORD || sch_col_ok_i[i]);
                w_hit[i]  = bank_row_active_i[bk]
                         && (sch_row_i[i*ROW_WIDTH +: ROW_WIDTH] == bank_open_row_i[bk*ROW_WIDTH +: ROW_WIDTH]);
                for (int b = 0; b < NUM_BANKS; b++)
                    w_inb[b][i] = (bk == BKW'(b));
            end
            for (int j = 0; j < NUM_ENTRIES; j++)
                w_bsr_live[j] = sch_valid_i[j]
                             || (sch_pend_i[j] && (!RECORD || sch_bsr_pend_i[j]));
            w_al_cnt = ev_i.alloc && (!RECORD || alloc_bsr_i);
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                // a write admitted this cycle on the same row (a younger entry)
                w_bsr_al[i] = (w_al_cnt
                               && (ev_i.alloc_bank == MC_HEAD_BANK_W'(sch_bank_i[i*BKW +: BKW]))
                               && (ev_i.alloc_row  == MC_HEAD_ROW_W'(sch_row_i[i*ROW_WIDTH +: ROW_WIDTH])))
                           // c23: the record waiting at the intake, same row
                           || (RECORD && pins_vld_i
                               && (pins_bank_i == sch_bank_i[i*BKW +: BKW])
                               && (pins_row_i  == sch_row_i[i*ROW_WIDTH +: ROW_WIDTH]))
                           || (RECORD && pins1_vld_i
                               && (pins1_bank_i == sch_bank_i[i*BKW +: BKW])
                               && (pins1_row_i  == sch_row_i[i*ROW_WIDTH +: ROW_WIDTH]));
                for (int j = 0; j < NUM_ENTRIES; j++) begin
                    // RECORD: the registered pair matrices (round 5)
                    automatic logic sb = RECORD ? r_sb[i][j]
                        : ((j != i) && (sch_bank_i[j*BKW +: BKW] == sch_bank_i[i*BKW +: BKW]));
                    automatic logic sr = RECORD ? r_sr[i][j]
                        : (sch_row_i[j*ROW_WIDTH +: ROW_WIDTH] == sch_row_i[i*ROW_WIDTH +: ROW_WIDTH]);
                    w_ao[i][j] = sb && w_cand[j] && sch_older_i[j*NUM_ENTRIES + i];
                    w_hm[i][j] = sb && w_lcand[j] && r_lu_hit[j] && sch_older_i[j*NUM_ENTRIES + i];
                    w_bm[i][j] = sb && sr && w_bsr_live[j]
                              && sch_older_i[i*NUM_ENTRIES + j];
                end
                begin
                    automatic logic [3:0] ge = f_therm(w_ao[i]);
                    automatic logic [3:0] gh = f_therm(w_hm[i]);
                    automatic logic [3:0] gb = f_therm(w_bm[i]);
                    w_r0[i] = !ge[0];
                    w_r1[i] = ge[0] && !ge[1];
                    w_r2[i] = ge[1] && !ge[2];
                    w_hm_any[i] = gh[0];
                    w_hm_one[i] = gh[0] && !gh[1];
                    w_bm_any[i] = gb[0];
                    w_bm_one[i] = gb[0] && !gb[1];
                end
            end
            for (int b = 0; b < NUM_BANKS; b++)
                w_nge[b] = f_therm(w_cand & w_inb[b]);
        end


        // ---- RECORD: the entry that issues if the core fires -----------------
        // (round 4) The core's candidate for bank b's pair on an exact store:
        // the lane record when it is valid and the head is neither an
        // ungated row hit nor age-exceeded (mc_cmd_arb_bank w_cand, REC_LOCK),
        // else the head. From this block's registered records, so the issue
        // version's decode needs only the core's winner bank (a flop).
        localparam bit LSEL_LANE = CAM_LOOKUP[MC_LU_ROW_HIT];
        always_comb begin
            for (int b = 0; b < NUM_BANKS; b++)
                w_lsel[b] = LSEL_LANE && lu_o[MC_LU_ROW_HIT][b].vld
                         && !(head_o[b].vld && ((head_o[b].hit && !head_o[b].gated)
                                                || head_o[b].age_exceed));
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                automatic logic [BKW-1:0] bk = sch_bank_i[i*BKW +: BKW];
                automatic mc_head_rec_t   c  = w_lsel[bk] ? lu_o[MC_LU_ROW_HIT][bk] : head_o[bk];
                if (ISS_OH_REG)
                    // MC-049: the winner bank's lane select once (a mux by
                    // the core's flop), then the entry's own registered flags
                    w_iss1[i] = (bk == iss_bank_i)
                             && (w_lsel[iss_bank_i] ? r_loh[i] : r_hoh[i]);
                else
                    w_iss1[i] = RECORD && (ISS_FROM_BANK
                                           ? ((bk == iss_bank_i) && c.vld && (c.slot == MC_HEAD_SLOT_W'(i)))
                                           : (step_slot_i == MC_HEAD_SLOT_W'(i)));
            end
        end
        assign iss_oh_o = w_iss1;
`ifndef SYNTHESIS
`ifndef FORMAL
        // the derived entry IS the core's issued slot whenever it fires
        always @(posedge clk)
            if (rst_n && RECORD && ISS_FROM_BANK && iss_i)
                assert (w_iss1 == (NUM_ENTRIES'(1) << step_slot_i))
                  else $error("HEAD_REC @%0t: issue of slot %0d, derived entry %b (bank %0d)",
                              $time, step_slot_i, w_iss1, iss_bank_i);
`endif
`endif

        // ---- the early-request hint (MC-043 same-id chains) ---------------
        // gsoon = the CAM's gate-soon OR its early-request hint while the
        // older records it waits on are row hits (w_hit: this cycle's row
        // image, flops). Read only through gsoon (the decode's request).
        logic [NUM_ENTRIES-1:0] w_hok1, w_hok2, w_gs_nx, w_gs_iss;
        // GS_HIT_REG (MC-049): the guard's hit, registered (see the parameter)
        logic [NUM_ENTRIES-1:0] w_ghit1, w_ghit2;
        if (GS_HIT_REG) begin : g_gs_hit_reg
            logic [NUM_ENTRIES-1:0] r_hitd;
            `ALWAYS_FF_RST(clk, rst_n,
                if (`RST_ASSERTED(rst_n)) r_hitd <= '0;
                else                      r_hitd <= w_hit;
            )
            // a row opened by an ACT of the slot shows through sch_opening_i
            // for the two cycles until r_hitd has it (both guards)
            assign w_ghit1 = r_hitd | sch_opening_i;
            assign w_ghit2 = r_hitd | sch_opening_i;
        end else begin : g_gs_hit_now
            assign w_ghit1 = w_hit | sch_opening_i;
            assign w_ghit2 = w_hit;
        end
        always_comb
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                // every record named is a row hit
                w_hok1[i]   = &(~sch_pred_oh_i[i] | w_ghit1);
                w_hok2[i]   = w_hok1[i] && &(~sch_pred2_oh_i[i] | w_ghit2);
                w_gs_nx[i]  = sch_gsoon_nx_i[i]  || (sch_gp1_nx_i[i]  && w_hok1[i])
                                                 || (sch_gp2_nx_i[i]  && w_hok2[i]);
                w_gs_iss[i] = sch_gsoon_iss_i[i] || (sch_gp1_iss_i[i] && w_hok1[i])
                                                 || (sch_gp2_iss_i[i] && w_hok2[i]);
            end

        // ---- late: the pop -------------------------------------------------
        // RECORD (MC-043 timing round 2): the issue is the scheduler's fire,
        // the very end of its cone, so the post-edge records are formed
        // TWICE -- v = 0 as if no burst issues, v = 1 as if the burst at
        // step_slot_i (the candidate's slot, known before the fire) issues --
        // and iss_i picks one in front of the register: one mux level after
        // the fire instead of the whole rank / select. Each version reads its
        // own copy of the CAM's post-edge facts (sch_colok_nx_i /
        // sch_gsoon_nx_i / ins_gated_i for v = 0, the *_iss_i ports for
        // v = 1). Without RECORD both versions are the same pop-driven form
        // and v = 1 is the record (v = 0 is unread and pruned).
        localparam int NV = 2;
        logic         [NV-1:0][NUM_ENTRIES-1:0] v_issv, v_popv, v_stepv, v_dropv, v_bdropv;
        logic         [NV-1:0][NUM_ENTRIES-1:0] v_more, v_more2, v_rk0, v_rk1, v_ho, v_bsr;
        mc_head_rec_t [NV-1:0][NUM_ENTRIES-1:0] v_erec;
        mc_head_rec_t [NV-1:0]                  v_irec;
        mc_head_rec_t [NV-1:0][NUM_BANKS-1:0]   v_head, v_head2, v_lu;
        always_comb begin
            for (int v = 0; v < NV; v++) begin
                for (int i = 0; i < NUM_ENTRIES; i++) begin
                    if (RECORD) begin
                        // the issue, split by the entry's own flops: its last
                        // burst pops it; any other STEPs it (it stays), and a
                        // step into pending (sch_drop_i) takes it out of the rank
                        v_issv[v][i]   = (v == 1) && w_iss1[i];
                        v_popv[v][i]   = v_issv[v][i] && w_lst1[i];
                        v_stepv[v][i]  = v_issv[v][i] && !w_lst1[i];
                        v_dropv[v][i]  = v_issv[v][i] && (w_lst1[i] || sch_drop_i[i]);
                        v_bdropv[v][i] = v_issv[v][i] && (w_lst1[i] || (sch_drop_i[i] && !sch_bsr_pend_i[i]));
                    end else begin
                        v_issv[v][i]   = 1'b0;
                        v_popv[v][i]   = ev_i.pop && (ev_i.pop_slot == MC_HEAD_SLOT_W'(i));
                        v_stepv[v][i]  = 1'b0;
                        v_dropv[v][i]  = v_popv[v][i];
                        v_bdropv[v][i] = v_popv[v][i];
                    end
                    v_more[v][i]  = v_stepv[v][i] ? w_gt2[i] : w_gt1[i];
                    v_more2[v][i] = v_stepv[v][i] ? w_gt3[i] : w_gt2[i];
                end
                for (int i = 0; i < NUM_ENTRIES; i++) begin
                    automatic logic pin, hsurv, bsurv;
                    if (RECORD && (v == 1)) begin
                        // the issuing entry's bit of the entry's flop-formed
                        // rows (w_iss1 one-hot, formed from flops)
                        pin   = |(w_iss1 & w_dfl & w_ao[i]);
                        hsurv = w_hm_any[i] && !(w_hm_one[i] && |(w_iss1 & w_dfl & w_hm[i]));
                        bsurv = w_bm_any[i] && !(w_bm_one[i] && |(w_iss1 & w_bdfl & w_bm[i]));
                    end else begin
                        pin   = |(v_dropv[v] & w_ao[i]);
                        hsurv = |(w_hm[i] & ~v_dropv[v]);
                        bsurv = |(w_bm[i] & ~v_bdropv[v]);
                    end
                    v_rk0[v][i] = w_cand[i] && !v_dropv[v][i] && (w_r0[i] || (w_r1[i] && pin));
                    v_rk1[v][i] = w_cand[i] && !v_dropv[v][i] && ((w_r1[i] && !pin) || (w_r2[i] && pin));
                    // oldest row hit after the edge: no older same-bank hit
                    // candidate survives the pop (no count needed)
                    v_ho[v][i]  = w_lcand[i] && r_lu_hit[i] && !v_dropv[v][i] && !hsurv;
                    // RECORD: the record's own later bursts are "same row behind"
                    v_bsr[v][i] = w_bsr_al[i] || bsurv || v_more[v][i];
                end
                for (int i = 0; i < NUM_ENTRIES; i++) begin
                    v_erec[v][i]                 = '0;
                    v_erec[v][i].vld             = 1'b1;
                    v_erec[v][i].slot            = MC_HEAD_SLOT_W'(i);
                    v_erec[v][i].behind_same_row = v_bsr[v][i];
                    v_erec[v][i].age_exceed      = sch_age_exceed_i[i];
                    v_erec[v][i].hit             = w_hit[i];
                    // RECORD: the record's post-edge per-record facts
                    // (mc_common_pkg mc_head_rec_t gated / more / more2 / gsoon)
                    v_erec[v][i].gated = RECORD && !((v == 1) ? sch_colok_iss_i[i] : sch_colok_nx_i[i]);
                    v_erec[v][i].more  = v_more[v][i];
                    v_erec[v][i].more2 = v_more2[v][i];
                    v_erec[v][i].gsoon = RECORD && ((v == 1) ? w_gs_iss[i] : w_gs_nx[i]);
                end
                // the inserted entry: the youngest candidate of its bank, so
                // only pending entries (later writes still filling) can be
                // behind it
                v_irec[v]      = '0;
                v_irec[v].vld  = 1'b1;
                v_irec[v].slot = ev_i.ins_slot;
                v_irec[v].hit  = bank_row_active_i[BKW'(ev_i.ins_bank)]
                              && (ROW_WIDTH'(ev_i.ins_row) == bank_open_row_i[BKW'(ev_i.ins_bank)*ROW_WIDTH +: ROW_WIDTH]);
                // (RECORD: a step into pending this edge is pending after it)
                for (int j = 0; j < NUM_ENTRIES; j++)
                    if ((sch_pend_i[j] || (v_issv[v][j] && sch_drop_i[j])) && (!RECORD || sch_bsr_pend_i[j])
                        && (MC_HEAD_SLOT_W'(j) != ev_i.ins_slot)
                        && (MC_HEAD_BANK_W'(sch_bank_i[j*BKW +: BKW]) == ev_i.ins_bank)
                        && (MC_HEAD_ROW_W'(sch_row_i[j*ROW_WIDTH +: ROW_WIDTH]) == ev_i.ins_row)
                        && sch_older_i[32'(ev_i.ins_slot)*NUM_ENTRIES + j])
                        v_irec[v].behind_same_row = 1'b1;
                // a write admitted this cycle on the same row (a read's alloc
                // IS its insert: same slot, excluded)
                if (w_al_cnt && (ev_i.alloc_slot != ev_i.ins_slot)
                    && (ev_i.alloc_bank == ev_i.ins_bank) && (ev_i.alloc_row == ev_i.ins_row))
                    v_irec[v].behind_same_row = 1'b1;
                // c23: ... or one waiting at the intake
                if (RECORD && pins_vld_i && (MC_HEAD_BANK_W'(pins_bank_i) == ev_i.ins_bank)
                    && (MC_HEAD_ROW_W'(pins_row_i) == ev_i.ins_row))
                    v_irec[v].behind_same_row = 1'b1;
                if (RECORD && pins1_vld_i && (MC_HEAD_BANK_W'(pins1_bank_i) == ev_i.ins_bank)
                    && (MC_HEAD_ROW_W'(pins1_row_i) == ev_i.ins_row))
                    v_irec[v].behind_same_row = 1'b1;
                // RECORD: a write's ins is a pending record coming back (live:
                // its own fields); a read's is a new record (from the insert)
                begin
                    automatic logic [PTRW-1:0] is = PTRW'(ev_i.ins_slot);
                    automatic logic il = sch_valid_i[is] || sch_pend_i[is];
                    w_imore = RECORD && (il ? w_gt1[is] : (ins_left_i > LEFT_W'(1)));
                    v_irec[v].more  = w_imore;
                    v_irec[v].more2 = RECORD && (il ? w_gt2[is] : (ins_left_i > LEFT_W'(2)));
                    v_irec[v].gated = RECORD && ((v == 1) ? ins_gated_iss_i : ins_gated_i);
                end
                if (w_imore) v_irec[v].behind_same_row = 1'b1;
            end
        end

        if (!RECORD) begin : g_late_pop
            assign r_hoh   = '0;
            assign r_loh   = '0;
            assign w_hoh_d = '0;
            assign w_loh_d = '0;
            always_comb begin
                for (int v = 0; v < NV; v++)
                    for (int b = 0; b < NUM_BANKS; b++) begin
                        automatic logic          pany, ib, rs, e1, e2;
                        automatic logic [3:0]    g;   // candidates >= 1 / 2 / 3 / 4
                        automatic mc_head_rec_t  a, bb, h, h2, hr;
                        a    = f_sel(v_rk0[v] & w_inb[b], v_erec[v]);
                        bb   = f_sel(v_rk1[v] & w_inb[b], v_erec[v]);
                        hr   = f_sel(v_ho[v]  & w_inb[b], v_erec[v]);
                        pany = |(v_dropv[v] & w_cand & w_inb[b]);
                        // the insert: a candidate only outside a streak batch
                        ib   = ev_i.ins && (ev_i.ins_bank == MC_HEAD_BANK_W'(b)) && !blk_act_i;
                        h  = a.vld  ? a  : (ib ? v_irec[v] : '0);
                        h2 = bb.vld ? bb : ((a.vld && ib) ? v_irec[v] : '0);
                        // post-edge population n = ncand - pany + ib, as early
                        // compares selected by the late pany: n == 1 and n == 2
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
                        // resync: unmodelled candidacy change -> nothing shown
                        rs = (blk_chg_i && blk_chg_bank_i[b]) || (ev_i.rsync && (ev_i.rsync_bank == MC_HEAD_BANK_W'(b)));
                        if (rs) begin
                            h.vld  = 1'b0;
                            h2.vld = 1'b0;
                            hr.vld = 1'b0;
                        end
                        v_head [v][b] = h;
                        v_head2[v][b] = h2;
                        v_lu   [v][b] = hr;
                    end
            end
            // the late select: the fire picks the version (RECORD); v = 1 otherwise
            logic w_vsel;
            assign w_vsel = !RECORD || iss_i;
            always_comb
                for (int b = 0; b < NUM_BANKS; b++) begin
                    w_head [b]             = w_vsel ? v_head [1][b] : v_head [0][b];
                    w_head2[b]             = w_vsel ? v_head2[1][b] : v_head2[0][b];
                    w_lu[MC_LU_ROW_HIT][b] = w_vsel ? v_lu   [1][b] : v_lu   [0][b];
                end
        end else begin : g_late_rec
            // RECORD (MC-043 timing round 5, area): an issue changes the rank,
            // behind_same_row, the lane and the counts of ONE bank only -- the
            // issuing entry's (w_ibank: the core's winner bank, a flop) -- so
            // the issue version is formed once, for that bank, instead of
            // for every bank. Every other bank shows its no-issue record,
            // except the same-id gate and gate-soon bits, which an issue can
            // change in any bank (the predecessor's last burst ungates its
            // successor wherever that lives): those two bits are carried in
            // both versions through the same one-hot selects.
            logic [BKW-1:0]          w_ibank;
            logic [NUM_ENTRIES-1:0]  w_inbI, w_giss, w_gsiss;
            mc_head_rec_t [NUM_BANKS-1:0] r0_h, r0_h2, r0_hr;
            logic [NUM_BANKS-1:0]    gi_h, gi_h2, gi_hr, gs_h, gs_h2, gs_hr;
            mc_head_rec_t            i_h, i_h2, i_hr;
            always_comb begin
                w_ibank = ISS_FROM_BANK ? iss_bank_i
                                        : sch_bank_i[PTRW'(step_slot_i)*BKW +: BKW];
                for (int i = 0; i < NUM_ENTRIES; i++) begin
                    w_inbI[i] = (sch_bank_i[i*BKW +: BKW] == w_ibank);
                    w_giss[i] = !sch_colok_iss_i[i];
                    w_gsiss[i] = w_gs_iss[i];
                end
            end
            // the no-issue records, every bank, with their issue-version
            // gate bits
            always_comb
                for (int b = 0; b < NUM_BANKS; b++) begin
                    automatic logic [NUM_ENTRIES-1:0] oa, ob, oh;
                    automatic logic          ib, rs, e1, e2;
                    automatic logic [3:0]    g;
                    automatic mc_head_rec_t  a, bb, h, h2, hr;
                    oa = v_rk0[0] & w_inb[b];
                    ob = v_rk1[0] & w_inb[b];
                    oh = v_ho[0]  & w_inb[b];
                    a  = f_sel(oa, v_erec[0]);
                    bb = f_sel(ob, v_erec[0]);
                    hr = f_sel(oh, v_erec[0]);
                    ib = ev_i.ins && (ev_i.ins_bank == MC_HEAD_BANK_W'(b)) && !blk_act_i;
                    h  = a.vld  ? a  : (ib ? v_irec[0] : '0);
                    h2 = bb.vld ? bb : ((a.vld && ib) ? v_irec[0] : '0);
                    gi_h[b]  = a.vld  ? |(oa & w_giss) : (ib && ins_gated_iss_i);
                    gi_h2[b] = bb.vld ? |(ob & w_giss) : (a.vld && ib && ins_gated_iss_i);
                    gi_hr[b] = |(oh & w_giss);
                    gs_h[b]  = a.vld  && |(oa & w_gsiss);
                    gs_h2[b] = bb.vld && |(ob & w_gsiss);
                    gs_hr[b] = |(oh & w_gsiss);
                    g  = w_nge[b];
                    e1 = ib ? !g[0] : (g[0] && !g[1]);
                    e2 = ib ? (g[0] && !g[1]) : (g[1] && !g[2]);
                    h.behind_empty  = h.vld  && e1;
                    h2.behind_empty = h2.vld && e2;
                    hr.vld          = hr.vld && hr.hit;
                    hr.behind_empty = hr.vld && e1;
                    rs = (blk_chg_i && blk_chg_bank_i[b]) || (ev_i.rsync && (ev_i.rsync_bank == MC_HEAD_BANK_W'(b)));
                    if (rs) begin
                        h.vld  = 1'b0;
                        h2.vld = 1'b0;
                        hr.vld = 1'b0;
                    end
                    r0_h [b] = h;
                    r0_h2[b] = h2;
                    r0_hr[b] = hr;
                end
            // the issue version, the issuing bank only
            always_comb begin
                automatic logic          pany, ib, rs, e1, e2;
                automatic logic [3:0]    g;
                automatic mc_head_rec_t  a, bb, h, h2, hr;
                a    = f_sel(v_rk0[1] & w_inbI, v_erec[1]);
                bb   = f_sel(v_rk1[1] & w_inbI, v_erec[1]);
                hr   = f_sel(v_ho[1]  & w_inbI, v_erec[1]);
                pany = |(v_dropv[1] & w_cand & w_inbI);
                ib   = ev_i.ins && (ev_i.ins_bank == MC_HEAD_BANK_W'(w_ibank)) && !blk_act_i;
                h  = a.vld  ? a  : (ib ? v_irec[1] : '0);
                h2 = bb.vld ? bb : ((a.vld && ib) ? v_irec[1] : '0);
                g  = w_nge[w_ibank];
                e1 = pany ? (ib ? (g[0] && !g[1]) : (g[1] && !g[2]))
                          : (ib ? !g[0]           : (g[0] && !g[1]));
                e2 = pany ? (ib ? (g[1] && !g[2]) : (g[2] && !g[3]))
                          : (ib ? (g[0] && !g[1]) : (g[1] && !g[2]));
                h.behind_empty  = h.vld  && e1;
                h2.behind_empty = h2.vld && e2;
                hr.vld          = hr.vld && hr.hit;
                hr.behind_empty = hr.vld && e1;
                rs = (blk_chg_i && blk_chg_bank_i[w_ibank]) || (ev_i.rsync && (ev_i.rsync_bank == MC_HEAD_BANK_W'(w_ibank)));
                if (rs) begin
                    h.vld  = 1'b0;
                    h2.vld = 1'b0;
                    hr.vld = 1'b0;
                end
                i_h  = h;
                i_h2 = h2;
                i_hr = hr;
            end
            // the late select: the fire takes the issuing bank's issue version
            // and the issue-version gate bits everywhere else
            always_comb
                for (int b = 0; b < NUM_BANKS; b++) begin
                    automatic logic isb = (BKW'(b) == w_ibank);
                    automatic mc_head_rec_t h, h2, hr;
                    h = r0_h[b]; h2 = r0_h2[b]; hr = r0_hr[b];
                    if (iss_i) begin
                        h.gated  = gi_h[b];  h2.gated = gi_h2[b];  hr.gated = gi_hr[b];
                        h.gsoon  = gs_h[b];  h2.gsoon = gs_h2[b];  hr.gsoon = gs_hr[b];
                        if (isb) begin
                            h = i_h; h2 = i_h2; hr = i_hr;
                        end
                    end
                    w_head [b]             = h;
                    w_head2[b]             = h2;
                    w_lu[MC_LU_ROW_HIT][b] = hr;
                end
            // ISS_OH_REG (MC-049): the head / lane membership of each entry
            // after the edge, formed per entry beside the records (the same
            // terms the record selects use, without the 16-wide field
            // select): entry i heads its bank from the rank (rank 0 of the
            // version its bank takes, its bank not resynced) or as the insert
            // into a bank left empty; it is the lane record when it is the
            // version's oldest held hit and still a hit now. Loaded with
            // head_o / lu_o, so r_hoh[i] == (head_o[bank(i)].vld &&
            // head_o[bank(i)].slot == i) every cycle (lane likewise).
            if (ISS_OH_REG) begin : g_iss_oh
                logic [NUM_BANKS-1:0] w_rsb, w_any0;
                logic                 w_anyI, w_ins_hd;
                always_comb begin
                    for (int b = 0; b < NUM_BANKS; b++) begin
                        w_rsb[b]  = (blk_chg_i && blk_chg_bank_i[b])
                                 || (ev_i.rsync && (ev_i.rsync_bank == MC_HEAD_BANK_W'(b)));
                        w_any0[b] = |(v_rk0[0] & w_inb[b]);
                    end
                    w_anyI = |(v_rk0[1] & w_inbI);
                    // the insert heads its bank: no rank-0 record in the
                    // version the bank takes, not resynced, outside a batch
                    w_ins_hd = ev_i.ins && !blk_act_i
                            && !w_rsb[BKW'(ev_i.ins_bank)]
                            && !((iss_i && (BKW'(ev_i.ins_bank) == w_ibank)) ? w_anyI
                                                                             : w_any0[BKW'(ev_i.ins_bank)]);
                    for (int i = 0; i < NUM_ENTRIES; i++) begin
                        automatic logic [BKW-1:0] bk = sch_bank_i[i*BKW +: BKW];
                        automatic logic           vi = iss_i && w_inbI[i];
                        w_hoh_d[i] = (!w_rsb[bk] && (vi ? v_rk0[1][i] : v_rk0[0][i]))
                                  || (w_ins_hd && (ev_i.ins_slot == MC_HEAD_SLOT_W'(i)));
                        w_loh_d[i] = !w_rsb[bk] && w_hit[i] && (vi ? v_ho[1][i] : v_ho[0][i]);
                    end
                end
                `ALWAYS_FF_RST(clk, rst_n,
                    if (`RST_ASSERTED(rst_n)) begin
                        r_hoh <= '0;
                        r_loh <= '0;
                    end else begin
                        r_hoh <= w_hoh_d;
                        r_loh <= w_loh_d;
                    end
                )
            end else begin : g_no_iss_oh
                assign r_hoh   = '0;
                assign r_loh   = '0;
                assign w_hoh_d = '0;
                assign w_loh_d = '0;
            end
        end
    end else if (BANK_CAM_DEPTH > 0) begin : g_banked
        assign iss_oh_o = '0;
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
        assign iss_oh_o = '0;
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

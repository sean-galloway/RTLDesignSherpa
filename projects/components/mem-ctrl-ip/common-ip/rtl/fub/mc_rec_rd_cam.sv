// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_rec_rd_cam
// Purpose: The record store's READ CAM (memory-controllers MC-043,
//          common-ip/docs/mc_record_store.md sections 1, 4 and 6). The form of
//          the archived mc_rd_cmd_cam, holding RECORDS instead of DRAM bursts:
//          a record is the part of one AR that falls in one page chunk
//          (mc_rec_pkg mc_rec_rd_t, from the record intake), so it never
//          changes bank or row and issues `left` bursts in column order.
//
//          mc_rd_cmd_cam is archived (fub/archive/, with mc_storage_plane; no
//          controller builds it); mc_store_cam builds this block.
//
//          Life of a record:
//            insert  : a free slot (lowest), the youngest of the age matrix;
//                      the same-id gate counter loaded (below).
//            STEP    : a burst issues and the record has more: col += the
//                      burst's column stride, left -= 1, skip -> 0 (only the
//                      record's FIRST burst drops leading beats). It stays put:
//                      no pop, the head records do not move (ev_o.step).
//            pop     : its LAST burst issues (left == 1): the slot frees
//                      (ev_o.base.pop / free). A read record retires exactly
//                      when its last burst takes its return-FIFO entry.
//          One issue a cycle; the stepper writes only the issued slot, whose
//          number is the scheduler's (registered) winner.
//
//          Same-id issue gate (spec section 6, option A, ruled NQ2; MC-043
//          early request): a COUNTER per record, r_ahead = bursts of OLDER
//          live read records of my AXI id not yet issued; the gate r_sid is
//          registered as r_ahead != 0.
//            * loaded at insert: the total (bursts ahead plus own left) of
//              the YOUNGEST live record of the new id, a one-hot AND-OR
//              select, less one if a same-id burst issues in the same edge;
//              r_sm[i] latches the set of older same-id records;
//            * decremented as each burst of an older same-id record issues
//              (r_sm row against the issuing slot; ISS_REG takes it a cycle
//              late), with r_sm column k cleared at k's pop. The gate opens
//              when the predecessor's LAST burst issues, and r_ahead in 1..2
//              drives the registered early-request hint (r_gsoon).
//          A gated record is NOT a column candidate (sch_col_ok_o) but stays a
//          row candidate (sch_valid_o): the row lane may open its row while
//          the older same-id record streams. With tickets taken at issue
//          (mc_rec_rd_return), same-id issue order = AR order, and the return
//          is a FIFO in issue order, so R keeps the AXI same-id order.
//
//          Issue: issue_valid_i / issue_slot_i name the record; the burst's
//          return metadata leaves on iss_* in the same cycle for the return
//          FIFO's one-per-cycle entry, and issue_ready_o is that FIFO's
//          entry ready (structural: FIFO room, never slot-qualified).
//            iss_skip_o : leading beats to drop (the record's skip on its
//                         first burst, else 0)
//            iss_keep_o : index of the last beat kept (the record's keep on
//                         its last burst, else AXI_BEATS_PER_BURST - 1)
//            iss_last_o : RLAST rides this burst (the record's rlast and
//                         this is its last burst)
//
//          Not built (spec section 8): read combining (no MERGE_EN), the
//          per-bank CAM store (no BANK_CAM_DEPTH), the FR-FCFS core's
//          lookups and oldest port (mc_cmd_arb_frfcfs retires).
//
// Documentation: common-ip/docs/mc_record_store.md
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_rec_rd_cam
    import mc_common_pkg::*;
    import mc_rec_pkg::*;
#(
    parameter int NUM_ENTRIES         = 16,
    parameter int NUM_BANKS           = 8,
    parameter int ROW_WIDTH           = 14,
    parameter int COL_WIDTH           = 10,
    parameter int AXI_ID_WIDTH        = 8,
    parameter int AGE_WIDTH           = 16,
    // OLD_AGE (MC-043 fairness age gate, Micro Architect 2026-12-12): a
    // power of 2, or 0 = off. sch_old_o[i]: the record has been in the store
    // at least OLD_AGE cycles -- registered, sticky while the record lives
    // (the 16-bit age counter's wrap cannot clear it), cleared at its insert
    parameter int OLD_AGE              = 0,
    parameter int AXI_BEATS_PER_BURST = 4,    // AXI beats per DRAM burst
    parameter int COL_STRIDE          = 8,    // columns per DRAM burst (pumice SUB_COL_STRIDE)

    parameter int IW   = AXI_ID_WIDTH,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int PTRW = $clog2(NUM_ENTRIES),
    parameter int BCW  = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1,
    parameter int LW   = MC_REC_LEFT_W,
    // ISS_OH (MC-043 timing round 4): the *_iss precomputes read the
    // issuing entry from iss_oh_i (one-hot, from the head records' own
    // flops: mc_bank_head_records iss_oh_o) instead of decoding issue_slot_i.
    // The two agree whenever the issue fires (checked there). 0 = decode.
    parameter bit ISS_OH = 1'b0,
    // HAS_MLAST (memory-controllers MC-044): each record also keeps the
    // aggregation CAM's member-boundary mask (a bit per beat of its one
    // burst) and hands it to the return at issue (iss_mlast_o). 0 = not built.
    parameter bit HAS_MLAST = 1'b0,
    // ISS_REG (memory-controllers MC-048, mc_store_cam RD_ISS_PIPE;
    // common-ip/docs/mc_record_store.md section 13): one pipeline stage on the
    // issue's way into the same-id counters. r_ahead and r_tot take each issue
    // a cycle late, from registers loaded at the fire (r_dd: an older same-id
    // burst issued, r_do: the record's own); the gate's bursts-ahead compares
    // are registers too (r_ae, "ahead == 0..3" as the scheduler must see it),
    // loaded at the fire with one select. Every other update (valid, the
    // predecessor rows, the stepper) uses the issuing entry from iss_oh_i (the
    // plane's one-hot, from flops) ANDed with the fire, not a decode of the
    // late issue slot. The outputs are those of the unregistered CAM, cycle
    // for cycle. 0 = as before.
    parameter bit ISS_REG   = 1'b0,
    // TOT_SPLIT (memory-controllers MC-049, mc_store_cam HR_INS_TOT;
    // common-ip/docs/mc_record_store.md section 14): a record's same-id total
    // (its bursts ahead plus its own) is r_ahead + r_left, formed from flops
    // per entry, instead of a stored r_tot that the insert loads from the
    // sum of the youngest same-id record's total and the new record's left.
    // The insert then selects that total and loads r_ahead only: the add
    // runs beside the id compare, not after the select. r_tot == r_ahead +
    // r_left held at every edge (every update moves both by the same burst),
    // so the counters are those of the stored form cycle for cycle. 1 builds
    // no r_tot at all (g_tot_stored below); 0 = the stored r_tot.
    parameter bit TOT_SPLIT = 1'b0
) (
    input  logic                                aclk,
    input  logic                                aresetn,

    //=========================================================================
    // Insert (the record intake, AR order; the records of one AR back to back)
    //=========================================================================
    input  logic                                ins_valid_i,
    output logic                                ins_ready_o,
    input  mc_rec_rd_t                          ins_rec_i,
    input  wire logic [AXI_BEATS_PER_BURST-1:0] ins_mlast_i = '0,   // HAS_MLAST: member boundaries

    //=========================================================================
    // Per-entry vectors (registered fields), indexed by slot
    //=========================================================================
    output logic [NUM_ENTRIES-1:0]              sch_valid_o,     // live: a row candidate
    output logic [NUM_ENTRIES-1:0]              sch_col_ok_o,    // live and not gated: a column candidate
    output logic [NUM_ENTRIES-1:0]              sch_sid_o,       // gated: an older same-id record is live
    output logic [NUM_ENTRIES-1:0]              sch_gsoon_o,     // gated, the gate opens soon (a hint; see r_gsoon)
    output logic [NUM_ENTRIES-1:0]              sch_more_o,      // left > 1 (behind_same_row's own term)
    // the head records' post-edge per-record facts (mc_bank_head_records
    // RECORD): the gate and the gate-soon hint after this edge, and the
    // inserted record's gate, each as it is if no burst issues (*_nx_o,
    // ins_gated_o: flops and the insert only) and if the burst at
    // issue_slot_i issues (*_iss_o, ins_gated_iss_o: no fire in them). The
    // head records pick with the fire (MC-043 timing round 2).
    output logic [NUM_ENTRIES-1:0]              sch_colok_nx_o,
    output logic [NUM_ENTRIES-1:0]              sch_gsoon_nx_o,
    output logic                                ins_gated_o,
    output logic [NUM_ENTRIES-1:0]              sch_colok_iss_o,
    output logic [NUM_ENTRIES-1:0]              sch_gsoon_iss_o,
    output logic                                ins_gated_iss_o,
    // early request (MC-043, same-id chains): a gated record whose gate
    // opens within the request pipe -- at most 2 bursts of older records of
    // its id are left after this edge -- as it is if no burst issues (*_nx)
    // and if the burst at issue_slot_i issues (*_iss):
    //   sch_gp1_* : its predecessor is ungated with left <= 2
    //   sch_gp2_* : its predecessor is gated with left == 1, and the
    //               predecessor's predecessor is ungated with left == 1
    // with the records each needs to be a row hit (one-hot, from flops):
    //   sch_pred_oh_o[i]  : i's predecessor; sch_pred2_oh_o[i] : its predecessor
    // The head records AND the hints with those hits (mc_bank_head_records
    // gsoon): a hint only while the older records are column-ready, so a
    // hinted column never holds the pick against an ACT its predecessor
    // waits for (the level-hint livelock, rec_pick bound SEED 34418).
    output logic [NUM_ENTRIES-1:0]              sch_gp1_nx_o,
    output logic [NUM_ENTRIES-1:0]              sch_gp2_nx_o,
    output logic [NUM_ENTRIES-1:0]              sch_gp1_iss_o,
    output logic [NUM_ENTRIES-1:0]              sch_gp2_iss_o,
    output logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] sch_pred_oh_o,
    // the oldest live record (no live record inserted before it), from flops
    output logic [NUM_ENTRIES-1:0]              sch_oldest_o,
    output logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] sch_pred2_oh_o,
    input  wire logic [NUM_ENTRIES-1:0]         iss_oh_i = '0,
    output logic [NUM_ENTRIES*BKW-1:0]          sch_bank_o,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0]    sch_row_o,
    output logic [NUM_ENTRIES*COL_WIDTH-1:0]    sch_col_o,       // the NEXT burst's column
    output logic [NUM_ENTRIES*IW-1:0]           sch_id_o,
    output logic [NUM_ENTRIES*LW-1:0]           sch_left_o,      // bursts not yet issued
    // [i*N + j] = entry i is OLDER than entry j (insert order)
    output logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  sch_older_o,
    input  logic [7:0]                          age_thresh_i,    // MC cycles / 16; 0 = off
    output logic [NUM_ENTRIES-1:0]              sch_age_exceed_o,
    output logic [NUM_ENTRIES-1:0]              sch_old_o,       // OLD_AGE: in the store >= OLD_AGE cycles
    output logic [NUM_ENTRIES*4-1:0]            sch_qos_o,

    //=========================================================================
    // Column issue (one burst of one record) and its return metadata
    //=========================================================================
    input  logic                                issue_valid_i,
    output logic                                issue_ready_o,
    input  logic [PTRW-1:0]                     issue_slot_i,
    output logic                                iss_valid_o,
    input  logic                                iss_ready_i,     // the return FIFO's entry ready
    output logic [IW-1:0]                       iss_id_o,
    output logic [BCW-1:0]                      iss_skip_o,
    output logic [BCW-1:0]                      iss_keep_o,
    output logic                                iss_last_o,
    output logic [AXI_BEATS_PER_BURST-1:0]      iss_mlast_o,     // HAS_MLAST: the record's mask (0 = a plain record)

    // head-record events: insert, STEP, pop (mc_rec_pkg mc_rec_ev_t)
    output mc_rec_ev_t                          ev_o,

    output logic                                busy_o
);

    generate
        if (BKW > MC_REC_BANK_W || ROW_WIDTH > MC_REC_ROW_W || COL_WIDTH > MC_REC_COL_W
            || IW > MC_REC_ID_W || BCW > MC_REC_BEAT_W) begin : g_bad_width
            $error("mc_rec_rd_cam: a field is wider than its mc_rec_rd_t pad");
        end
        if (PTRW > MC_HEAD_SLOT_W) begin : g_bad_slots
            $error("mc_rec_rd_cam: NUM_ENTRIES exceeds the head-record slot field");
        end
    endgenerate

    localparam logic [BCW-1:0] LAST_BEAT = BCW'(AXI_BEATS_PER_BURST - 1);

    // ---- record state --------------------------------------------------------
    logic [NUM_ENTRIES-1:0] r_valid;
    logic [NUM_ENTRIES-1:0] r_sid;
    logic [NUM_ENTRIES-1:0] r_older [NUM_ENTRIES];   // [i][j]: i inserted before j
    always_comb
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            sch_oldest_o[i] = r_valid[i];
            for (int j = 0; j < NUM_ENTRIES; j++)
                if (r_valid[j] && r_older[j][i]) sch_oldest_o[i] = 1'b0;
        end
    logic [NUM_ENTRIES-1:0] r_age_exceed;
    logic [NUM_ENTRIES-1:0] r_old;              // OLD_AGE (see the parameter)
    logic [AGE_WIDTH-1:0]   r_age_ctr;

    logic [BKW-1:0]         r_bank  [NUM_ENTRIES];
    logic [ROW_WIDTH-1:0]   r_row   [NUM_ENTRIES];
    logic [COL_WIDTH-1:0]   r_col   [NUM_ENTRIES];
    logic [IW-1:0]          r_id    [NUM_ENTRIES];
    logic [3:0]             r_qos   [NUM_ENTRIES];
    logic [LW-1:0]          r_left  [NUM_ENTRIES];
    logic [BCW-1:0]         r_skip  [NUM_ENTRIES];
    logic [BCW-1:0]         r_keep  [NUM_ENTRIES];
    logic                   r_rlast [NUM_ENTRIES];
    logic [AGE_WIDTH-1:0]   r_age   [NUM_ENTRIES];
    // bursts ahead (MC-043 early request): bursts of OLDER live records of
    // my id not yet issued -- the same-id gate is r_ahead != 0 (r_sid), the
    // early request r_ahead in 1..2. r_sm[i][k]: k is an older live record
    // of i's id (reloaded at i's insert, column k cleared at k's pop): the
    // per-record same-id compare against the issuing entry, as a flop row.
    localparam int AHW = LW + PTRW;
    logic [AHW-1:0]         r_ahead [NUM_ENTRIES];
    logic [NUM_ENTRIES-1:0] r_sm    [NUM_ENTRIES];
    logic [NUM_ENTRIES-1:0] r_gsoon;                 // gated, the gate opens soon (registered hint)

    // ---- the record in, at this block's widths -------------------------------
    logic [BKW-1:0]       w_in_bank;
    logic [ROW_WIDTH-1:0] w_in_row;
    logic [COL_WIDTH-1:0] w_in_col;
    logic [IW-1:0]        w_in_id;
    assign w_in_bank = ins_rec_i.bank[BKW-1:0];
    assign w_in_row  = ins_rec_i.row[ROW_WIDTH-1:0];
    assign w_in_col  = ins_rec_i.col[COL_WIDTH-1:0];
    assign w_in_id   = ins_rec_i.id[IW-1:0];

    // ---- free slot (lowest), registered ---------------------------------------
    // MC-043 timing round 1: the insert's slot is a flop, so the insert's
    // write enables (every payload field of the slot) start from a register,
    // not from a 16-way priority encode of r_valid. r_free is the lowest slot
    // free after the edge, counting this edge's insert and NOT this edge's
    // pop (a popped slot is offered from the cycle after next: one cycle
    // later, which matters only with every record live).
    logic            r_have_free;
    logic [PTRW-1:0] r_free;
    logic            w_have_free;
    logic [PTRW-1:0] w_free_slot;
    assign w_have_free = r_have_free;
    assign w_free_slot = r_free;

    logic w_ins_fire;
    assign ins_ready_o = w_have_free;
    assign w_ins_fire  = ins_valid_i && w_have_free;

    logic            w_nf_have;
    logic [PTRW-1:0] w_nf_slot;
    always_comb begin
        automatic logic [NUM_ENTRIES-1:0] busy = r_valid;
        if (w_ins_fire) busy[w_free_slot] = 1'b1;
        w_nf_have = 1'b0;
        w_nf_slot = '0;
        for (int i = NUM_ENTRIES-1; i >= 0; i--)
            if (!busy[i]) begin
                w_nf_have = 1'b1;
                w_nf_slot = PTRW'(i);
            end
    end

    // ---- issue: STEP or pop --------------------------------------------------
    logic w_iss_fire, w_iss_lastb, w_pop, w_step;
    assign issue_ready_o = iss_ready_i;
    assign iss_valid_o   = issue_valid_i;
    assign w_iss_fire    = issue_valid_i && iss_ready_i;
    assign w_iss_lastb   = (r_left[issue_slot_i] == LW'(1));
    assign w_pop         = w_iss_fire && w_iss_lastb;
    assign w_step        = w_iss_fire && !w_iss_lastb;

    // MC-043 timing round 1: per-entry forms of the issue, so the state that
    // follows it is a slot decode ANDed with flops (no slot-indexed mux of
    // r_left behind the scheduler's fire)
    //   w_lst1[k] : entry k is on its last burst
    //   w_issk[k] : entry k issues a burst at this edge
    //   w_popk[k] : ... its last (it retires)
    logic [NUM_ENTRIES-1:0] w_lst1, w_issk, w_popk;
    // the entry that issues if the issue fires (the *_iss precomputes)
    logic [NUM_ENTRIES-1:0] w_iss_oh;
    always_comb
        for (int k = 0; k < NUM_ENTRIES; k++)
            w_iss_oh[k] = ISS_OH ? iss_oh_i[k] : (issue_slot_i == PTRW'(k));
    // ISS_REG: the issuing entry from iss_oh_i (flops in the plane) ANDed
    // with the fire, so every load the fire enables is one gate past it
    always_comb begin
        for (int k = 0; k < NUM_ENTRIES; k++) begin
            w_lst1[k] = (r_left[k] == LW'(1));
            w_issk[k] = w_iss_fire && (ISS_REG ? w_iss_oh[k] : (issue_slot_i == PTRW'(k)));
            w_popk[k] = w_issk[k] && w_lst1[k];
        end
    end

    assign iss_id_o   = r_id[issue_slot_i];
    assign iss_skip_o = r_skip[issue_slot_i];
    assign iss_keep_o = w_iss_lastb ? r_keep[issue_slot_i] : LAST_BEAT;
    assign iss_last_o = w_iss_lastb && r_rlast[issue_slot_i];

    // ---- MC-044: the member-boundary mask of a gathered record ------------------
    // A gathered record is one burst (left == 1), so its mask rides its only
    // issue; the field is reset-free payload like r_keep.
    generate if (HAS_MLAST) begin : g_mlast
        logic [AXI_BEATS_PER_BURST-1:0] r_mlast [NUM_ENTRIES];
        always_ff @(posedge aclk)
            if (w_ins_fire) r_mlast[w_free_slot] <= ins_mlast_i;
        assign iss_mlast_o = r_mlast[issue_slot_i];
    end else begin : g_nomlast
        assign iss_mlast_o = '0;
        wire _unused_mlast = &{1'b0, ins_mlast_i};
    end endgenerate

    // ---- same-id gate: bursts ahead ------------------------------------------
    // Insert: r_ahead = the left of every live record of the new id (all
    // older); a same-id burst issuing at this edge comes off it like any
    // other (w_dec below). r_sm row = those records.
    // The new record's ahead = r_tot of the YOUNGEST live record of its id
    // (that record's own bursts plus every burst ahead of it), picked by a
    // one-hot AND-OR: no adder on the insert path (a 16-input sum put 19-25
    // levels there in OOC synthesis). The same-id burst issuing this edge
    // comes off it through a late select between two early values.
    logic [NUM_ENTRIES-1:0] w_ins_m, w_ins_y;
    logic [AHW-1:0]         w_ins_sum, w_ins_sum_m1;
    // ISS_REG: the counters one issue late (r_dd / r_do, see the parameter);
    // w_tot_e is r_tot with that issue applied (flops only)
    logic [NUM_ENTRIES-1:0] r_dd, r_do;
    logic [AHW-1:0]         w_tot_e [NUM_ENTRIES];
    always_comb begin
        for (int k = 0; k < NUM_ENTRIES; k++)
            w_ins_m[k] = r_valid[k] && (r_id[k] == w_in_id);
        for (int k = 0; k < NUM_ENTRIES; k++)
            w_ins_y[k] = w_ins_m[k] && !(|(w_ins_m & r_older[k]));
        w_ins_sum = '0;
        for (int k = 0; k < NUM_ENTRIES; k++)
            w_ins_sum = w_ins_sum | (w_ins_y[k] ? w_tot_e[k] : '0);
        w_ins_sum_m1 = w_ins_sum - AHW'(1);
    end
    // the same-id issue decrements (w_dec below)
    logic [NUM_ENTRIES-1:0] w_dec_iss, w_dec;
    logic                   w_ins_dec_iss;
    // every subtract / add runs on flops; the fire only selects (late)
    logic [AHW-1:0] w_ahead_m1 [NUM_ENTRIES];
    always_comb
        for (int i = 0; i < NUM_ENTRIES; i++)
            w_ahead_m1[i] = r_ahead[i] - AHW'(1);
    generate if (TOT_SPLIT) begin : g_tot_split
        // the registered issue lags r_ahead only (r_dd); r_left already
        // took the record's own burst at the fire
        always_comb
            for (int i = 0; i < NUM_ENTRIES; i++)
                w_tot_e[i] = ((ISS_REG && r_dd[i]) ? w_ahead_m1[i] : r_ahead[i]) + AHW'(r_left[i]);
    end else begin : g_tot_stored
        // r_tot = r_ahead + r_left stored: my id's bursts up to and
        // including mine. Loaded at the insert from the youngest same-id
        // record's total plus the new record's left; each issue of an
        // older same-id burst (w_dec) or of the record's own (w_issk)
        // takes one off. ISS_REG: one issue late (r_dd / r_do).
        logic [AHW-1:0] r_tot    [NUM_ENTRIES];
        logic [AHW-1:0] w_tot_m1 [NUM_ENTRIES];
        logic [AHW-1:0] w_ins_tot, w_ins_tot_m1;
        always_comb begin
            w_ins_tot    = w_ins_sum + AHW'(ins_rec_i.left);
            w_ins_tot_m1 = w_ins_tot - AHW'(1);
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                w_tot_m1[i] = r_tot[i] - AHW'(1);
                w_tot_e[i]  = (ISS_REG && (r_dd[i] || r_do[i])) ? w_tot_m1[i] : r_tot[i];
            end
        end
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) begin
                for (int i = 0; i < NUM_ENTRIES; i++) r_tot[i] <= '0;
            end else begin
                for (int i = 0; i < NUM_ENTRIES; i++)
                    r_tot[i] <= ISS_REG ? w_tot_e[i]
                              : ((w_dec[i] || w_issk[i]) ? w_tot_m1[i] : r_tot[i]);
                if (w_ins_fire)
                    r_tot[w_free_slot] <= (!ISS_REG && w_iss_fire && |(w_ins_m & w_issk))
                                          ? w_ins_tot_m1 : w_ins_tot;
            end
        )
    end endgenerate
    // Issue: a burst of an older same-id record comes off r_ahead. Only the
    // oldest record of an id issues (the gate), so the issuer is older than
    // every other live record of its id; w_dec_iss without the fire (the
    // head records' issue version), w_dec with it (declared above, read by
    // g_tot_stored).
    always_comb begin
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            w_dec_iss[i] = |(r_sm[i] & w_iss_oh);
            w_dec[i]     = w_iss_fire && |(r_sm[i] & w_issk);
        end
        w_ins_dec_iss = |(w_ins_m & w_iss_oh);
    end
    // the insert's gate if no burst issues / if the burst at issue_slot_i
    // issues (no fire in either)
    // w_ins_one: exactly one burst ahead (one live record of the id, on its
    // last burst) -- a bit test, not a compare on the sum's carry chain
    // (that put the insert's adder on the head records' gated path)
    logic w_ins_one;
    assign w_ins_one       = (w_ins_m != '0) && ((w_ins_m & (w_ins_m - NUM_ENTRIES'(1))) == '0)
                          && |(w_ins_m & w_lst1);
    assign ins_gated_o     = |w_ins_m;
    assign ins_gated_iss_o = |w_ins_m && !(w_ins_dec_iss && w_ins_one);

    // r_ahead == 0 / 1 / 2 / 3 (flops). ISS_REG: the registered flags r_ae
    // (the same compares, of the ahead the scheduler sees), and w_eq the
    // compares of that ahead now (r_ahead less the registered decrement),
    // 0..4, from which r_ae loads
    logic [NUM_ENTRIES-1:0] w_a0, w_a1, w_a2, w_a3;
    logic [3:0]             r_ae [NUM_ENTRIES];
    logic [4:0]             w_eq [NUM_ENTRIES];
    always_comb
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            for (int k = 0; k < 5; k++)
                w_eq[i][k] = (r_ahead[i] == AHW'(k + (r_dd[i] ? 1 : 0)));
            w_a0[i] = ISS_REG ? r_ae[i][0] : (r_ahead[i] == AHW'(0));
            w_a1[i] = ISS_REG ? r_ae[i][1] : (r_ahead[i] == AHW'(1));
            w_a2[i] = ISS_REG ? r_ae[i][2] : (r_ahead[i] == AHW'(2));
            w_a3[i] = ISS_REG ? r_ae[i][3] : (r_ahead[i] == AHW'(3));
        end

    // ---- early request (gate-soon) -----------------------------------------
    // A column's request reaches the fire two edges after the head records
    // show it (decode r_req, winner r_win) and the gate opens the edge the
    // last older burst issues, so a record shows its request while 1 or 2
    // bursts are ahead after the edge: it then follows that burst at tCCD.
    // A hint: the head records AND it with "every older same-id record is a
    // row hit" (sch_pred_oh_o = r_sm), and the core's fire still needs COLOK.
    logic [NUM_ENTRIES-1:0] w_gsoon_nx, w_gsoon_iss;
    // (flops-only and issue-version terms in separate blocks: the issue
    // version reads w_iss_oh, which the plane forms from this CAM's bank
    // vector -- one block reads as a loop to a simulator's block ordering)
    always_comb
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            w_gsoon_nx[i]     = r_valid[i] && (w_a1[i] || w_a2[i]);
            sch_gp1_nx_o[i]   = w_gsoon_nx[i];
            sch_gp2_nx_o[i]   = 1'b0;
            sch_pred_oh_o[i]  = r_sm[i];
            sch_pred2_oh_o[i] = '0;
        end
    always_comb
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            w_gsoon_iss[i]   = r_valid[i] && (w_dec_iss[i] ? (w_a2[i] || w_a3[i]) : (w_a1[i] || w_a2[i]));
            sch_gp1_iss_o[i] = w_gsoon_iss[i];
            sch_gp2_iss_o[i] = 1'b0;
        end

    // ---- per-entry vectors ---------------------------------------------------
    // the gate (r_sid == (r_ahead != 0); ISS_REG: the registered flag)
    logic [NUM_ENTRIES-1:0] w_sid;
    always_comb
        for (int i = 0; i < NUM_ENTRIES; i++)
            w_sid[i] = ISS_REG ? !r_ae[i][0] : r_sid[i];
    logic [AGE_WIDTH-1:0] w_rel [NUM_ENTRIES];
    always_comb begin
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            w_rel[i] = r_age_ctr - r_age[i];
            sch_valid_o[i]                          = r_valid[i];
            sch_old_o[i]                            = r_valid[i] && r_old[i];
            sch_sid_o[i]                            = r_valid[i] && w_sid[i];
            sch_col_ok_o[i]                         = r_valid[i] && !w_sid[i];
            sch_gsoon_o[i]                          = r_valid[i] && w_sid[i] && r_gsoon[i];
            sch_more_o[i]                           = r_valid[i] && (r_left[i] != LW'(1));
            sch_colok_nx_o[i]                       = !w_sid[i];
            sch_gsoon_nx_o[i]                       = w_gsoon_nx[i];   // unguarded (see sch_gp1_*)
            sch_bank_o [i*BKW       +: BKW]         = r_bank[i];
            sch_row_o  [i*ROW_WIDTH +: ROW_WIDTH]   = r_row[i];
            sch_col_o  [i*COL_WIDTH +: COL_WIDTH]   = r_col[i];
            sch_id_o   [i*IW        +: IW]          = r_id[i];
            sch_left_o [i*LW        +: LW]          = r_left[i];
            sch_older_o[i*NUM_ENTRIES +: NUM_ENTRIES] = r_older[i];
            sch_qos_o  [i*4 +: 4]                   = r_qos[i];
            sch_age_exceed_o[i]                     = r_valid[i] && r_age_exceed[i];
        end
    end

    // the issue version's facts, in a block of their own: they read the
    // issuing entry (iss_oh_i under ISS_OH), which the plane forms from this
    // CAM's bank vector -- one block with sch_bank_o reads as a loop to a
    // simulator's per-block ordering
    always_comb
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            sch_colok_iss_o[i] = w_a0[i] || (w_a1[i] && w_dec_iss[i]);
            sch_gsoon_iss_o[i] = w_gsoon_iss[i];
        end

    assign busy_o      = |r_valid;

    // ---- events --------------------------------------------------------------
    always_comb begin
        ev_o                 = '0;
        ev_o.base.ins        = w_ins_fire;
        ev_o.base.ins_slot   = MC_HEAD_SLOT_W'(w_free_slot);
        ev_o.base.ins_bank   = MC_HEAD_BANK_W'(w_in_bank);
        ev_o.base.ins_row    = MC_HEAD_ROW_W'(w_in_row);
        ev_o.base.pop        = w_pop;
        ev_o.base.pop_slot   = MC_HEAD_SLOT_W'(issue_slot_i);
        ev_o.base.alloc      = w_ins_fire;
        ev_o.base.alloc_slot = MC_HEAD_SLOT_W'(w_free_slot);
        ev_o.base.alloc_bank = MC_HEAD_BANK_W'(w_in_bank);
        ev_o.base.alloc_row  = MC_HEAD_ROW_W'(w_in_row);
        ev_o.base.free       = w_pop;
        ev_o.base.free_bank  = MC_HEAD_BANK_W'(r_bank[issue_slot_i]);
        ev_o.step            = w_step;
        ev_o.step_slot       = MC_HEAD_SLOT_W'(issue_slot_i);
        ev_o.step_bank       = MC_HEAD_BANK_W'(r_bank[issue_slot_i]);
    end

    // ---- reset-free record payload --------------------------------------------
    // Written at insert (a free slot) and by the stepper (the issued slot, a
    // live one): never the same slot in one edge. Read only through a slot
    // r_valid says is live.
    always_ff @(posedge aclk) begin
        if (w_ins_fire) begin
            r_bank [w_free_slot] <= w_in_bank;
            r_row  [w_free_slot] <= w_in_row;
            r_col  [w_free_slot] <= w_in_col;
            r_id   [w_free_slot] <= w_in_id;
            r_qos  [w_free_slot] <= ins_rec_i.qos;
            r_left [w_free_slot] <= LW'(ins_rec_i.left);   // the intake caps left at the plane's LW
            r_skip [w_free_slot] <= ins_rec_i.skip[BCW-1:0];
            r_keep [w_free_slot] <= ins_rec_i.keep[BCW-1:0];
            r_rlast[w_free_slot] <= ins_rec_i.rlast;
            r_age  [w_free_slot] <= r_age_ctr;
        end
        // every issue steps its entry (a last burst too: the entry retires
        // at the same edge and its payload is unread until the next insert)
        for (int k = 0; k < NUM_ENTRIES; k++)
            if (w_issk[k]) begin
                r_col [k] <= r_col[k] + COL_WIDTH'(COL_STRIDE);
                r_left[k] <= r_left[k] - LW'(1);
                r_skip[k] <= '0;
            end
    end

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_age_ctr    <= '0;
            r_valid      <= '0;
            r_sid        <= '0;
            r_gsoon      <= '0;
            r_age_exceed <= '0;
            r_old        <= '0;
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                r_ahead[i] <= '0;
                r_sm[i]    <= '0;
                r_ae[i]    <= 4'b0001;     // ahead 0
            end
            r_dd <= '0;
            r_do <= '0;
            r_have_free  <= 1'b1;
            r_free       <= '0;
            for (int i = 0; i < NUM_ENTRIES; i++) r_older[i] <= '0;
        end else begin
            r_age_ctr <= r_age_ctr + 1'b1;
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                // sticky while the record lives (cleared at allocation): the
                // AGE_WIDTH-bit difference wraps after 2**AGE_WIDTH cycles
                r_age_exceed[i] <= r_valid[i] && (age_thresh_i != 8'd0)
                                && (r_age_exceed[i] || (w_rel[i] >= AGE_WIDTH'({age_thresh_i, 4'h0})));
                // a power of 2: >= OLD_AGE is any bit at or above log2(OLD_AGE)
                r_old[i] <= (OLD_AGE != 0) && r_valid[i]
                         && (r_old[i] || ((w_rel[i] >> $clog2(OLD_AGE > 0 ? OLD_AGE : 1)) != '0));
            end

            for (int i = 0; i < NUM_ENTRIES; i++) begin
                if (ISS_REG) begin
                    // one issue late (r_dd / r_do), the flags at the fire
                    r_ahead[i] <= r_dd[i] ? w_ahead_m1[i] : r_ahead[i];
                    r_dd[i]    <= w_iss_fire && w_dec_iss[i];
                    r_do[i]    <= w_issk[i];
                    r_ae[i]    <= (w_iss_fire && w_dec_iss[i]) ? w_eq[i][4:1] : w_eq[i][3:0];
                end else begin
                    r_ahead[i] <= w_dec[i] ? w_ahead_m1[i] : r_ahead[i];
                end
                r_sid[i]   <= !(w_a0[i] || (w_a1[i] && w_dec[i]));
                r_gsoon[i] <= w_iss_fire ? w_gsoon_iss[i] : w_gsoon_nx[i];
                for (int k = 0; k < NUM_ENTRIES; k++)
                    if (w_popk[k]) r_sm[i][k] <= 1'b0;
            end
            r_valid <= r_valid & ~w_popk;
            r_have_free <= w_nf_have;
            r_free      <= w_nf_slot;

            if (w_ins_fire) begin
                r_valid     [w_free_slot] <= 1'b1;
                // ISS_REG: the sum with the registered issue applied (w_tot_e);
                // this cycle's same-id burst comes off a cycle later (r_dd)
                if (ISS_REG) begin
                    r_ahead   [w_free_slot] <= w_ins_sum;
                    r_dd      [w_free_slot] <= w_iss_fire && w_ins_dec_iss;
                    r_do      [w_free_slot] <= 1'b0;
                    r_ae      [w_free_slot] <= (w_iss_fire && w_ins_dec_iss)
                                               ? {w_ins_sum == AHW'(4), w_ins_sum == AHW'(3), w_ins_sum == AHW'(2), w_ins_sum == AHW'(1)}
                                               : {w_ins_sum == AHW'(3), w_ins_sum == AHW'(2), w_ins_sum == AHW'(1), w_ins_sum == AHW'(0)};
                end else begin
                    r_ahead   [w_free_slot] <= (w_iss_fire && |(w_ins_m & w_issk)) ? w_ins_sum_m1 : w_ins_sum;
                end
                r_sid       [w_free_slot] <= |w_ins_m && !(w_ins_one && w_iss_fire && |(w_ins_m & w_issk));
                r_sm        [w_free_slot] <= w_ins_m & ~w_popk;
                r_gsoon     [w_free_slot] <= 1'b0;
                r_age_exceed[w_free_slot] <= 1'b0;
                for (int j = 0; j < NUM_ENTRIES; j++) begin
                    r_older[w_free_slot][j] <= 1'b0;
                    if (j != int'(w_free_slot)) r_older[j][w_free_slot] <= 1'b1;
                end
            end
        end
    )

endmodule : mc_rec_rd_cam

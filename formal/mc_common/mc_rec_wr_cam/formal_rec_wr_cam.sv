// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for mc_rec_wr_cam -- the record store's write CAM and its
// circular W pool (memory-controllers MC-043 package 2; design
// common-ip/docs/mc_record_store.md section 10, properties 3, 4, 5 and the
// pool's slot conservation).
//
// PORTS ONLY. The harness sees the DUT's ports and the three pool positions it
// exports (pool_head_o / pool_fill_o / pool_alloc_o); no hierarchical
// reference (they elaborate as free wires in yosys -- formal_wr_data_cam's
// fifth model). Every stream position and beat index below is the harness's
// OWN count from the handshakes, never the DUT's.
//
// THE TRACKED BURST. P (anyconst) is one W stream position, P < 2^(PW-1) so
// the bounded run never wraps. At the insert of the record that covers P the
// harness takes: the entry it went to (ev alloc_slot), P's burst index k in
// the record, its beat window (skip on burst 0, keep on the last burst), and
// the host-beat index range [lo, lo+cnt) of P's beats in the W stream (the
// sum of every earlier record's in-window beats, plus this record's bursts
// before k). It captures those W beats as they fire, and the drain-order
// index of P's commit (the drain runs in commit order).
//
// FAMILIES (one sby task each):
//   ELIG  a_elig     : P's commit fires only after every host beat P holds was
//                      taken (property 3, W eligibility). Mutant: eligibility
//                      at wpos <= fill (">=").
//   DATA  a_data     : P drains exactly its window: captured beats in place,
//                      zero strobe and zero data outside it, burst last on
//                      the top beat (properties 4 and 7's W half). A slot
//                      refilled before its burst was read out drains the
//                      wrong bytes. Mutant: done bit at issue ("free at
//                      issue").
//   POOL  a_cons_*   : slot conservation -- alloc equals the harness's
//                      admitted-burst count, 0 <= fill - head <= N_SRAM_SLOTS,
//                      fill - head < N_SRAM_SLOTS whenever W is accepted, and
//                      alloc - fill bounded by the live records.
//                      Mutant: room at N_SRAM_SLOTS + 1.
//                      Reclaim (MC-043 c22: out of order from a free list;
//                      pool_head_o = fill - bursts held, no in-order head):
//                      the old a_reclaim (pool_head_o <= P while P is
//                      uncommitted) is FALSE now -- P unfilled while later
//                      bursts fill, commit and drain moves the head past P.
//                      Its successor is spliced into the CAM's flat
//                      (rec_wr_cam_props.svh: a_slot_reuse / a_slot_rsv,
//                      the RTL carries no assertions): a slot is never
//                      re-reserved while it holds a filled burst whose last
//                      beat has not been fetched, so P's slot is not reused
//                      before P drains. Mutant: free at commit instead of at
//                      fetch-last. a_data above remains the end-to-end check.
//                      Run 2026-12-13 (c30): prove_elig/data/pool/b PASS at
//                      their depths, cover reaches all 4. Mutants: free at
//                      commit fails a_slot_reuse (step 0..) and, with the
//                      spliced props removed, a_data; no re-reservation
//                      after a completed burst fails a_slot_rsv.
//   B     a_b_*      : one B per AW in AW order -- never more Bs than closed
//                      AWs; the Q-th B (Q anyconst) carries AW Q's id and
//                      record count and fires only after every record of AW
//                      Q has drained its last burst (property 5). Mutant: the
//                      B released without the AW's last record (closed term).
//
// ENVIRONMENT (the record intake's contract, mc_rec_pkg mc_rec_wr_t):
//   left in 1..MAXB; one-burst records have skip <= keep; first == "no AW
//   open"; at most two records per AW (bounds the harness, not the DUT); a
//   non-first record starts burst-aligned (skip 0) and a non-last one ends
//   burst-aligned (keep top). The scheduler commits only a schedulable entry.
//
// Geometry: 2 entries, 2 banks, 2 beats per burst, records up to 3 bursts,
// 2 pool slots, 2 B entries.
`timescale 1ns / 1ps

module formal_rec_wr_cam #(
    parameter bit F_ELIG = 1'b0,
    parameter bit F_DATA = 1'b0,
    parameter bit F_POOL = 1'b0,
    parameter bit F_B    = 1'b0
) (
    input logic aclk,
    input logic aresetn
);
    localparam int NE   = 2;
    localparam int NB   = 2;
    localparam int RW   = 1;
    localparam int CW   = 3;
    localparam int IW   = 1;
    localparam int DW   = 8;
    localparam int SW   = 1;
    localparam int BPB  = 2;
    localparam int MAXB = 3;
    localparam int NS   = 2;
    localparam int BQ   = 2;
    localparam int LW   = 2;                 // $clog2(MAXB+1)
    localparam int PW   = 4;                 // $clog2(NE*MAXB+NS)+1
    localparam int CNTW = 6;                 // harness beat / burst counters

    // ---- free inputs --------------------------------------------------------
    (* anyseq *) reg            ins_valid_i;
    (* anyseq *) reg            in_bank, in_row, in_id, in_first, in_last;
    (* anyseq *) reg [CW-1:0]   in_col;
    (* anyseq *) reg [LW-1:0]   in_left;
    (* anyseq *) reg            in_skip, in_keep;
    (* anyseq *) reg            wd_valid_i;
    (* anyseq *) reg [DW-1:0]   wd_data_i;
    (* anyseq *) reg [SW-1:0]   wd_strb_i;
    (* anyseq *) reg            commit_valid_i;
    (* anyseq *) reg            commit_slot_i;
    (* anyseq *) reg            cm_rd_ready_i;
    (* anyseq *) reg            commit_done_ready_i;
    (* anyconst *) reg [PW-1:0] P;
    (* anyconst *) reg [1:0]    Q;

    // mc_rec_wr_t, packed MSB first: bank 4, row 18, col 14, id 16, qos 4,
    // left 9, skip 4, keep 4, first, last (75 bits)
    wire [74:0] ins_rec_i = {4'(in_bank), 18'(in_row), 14'(in_col), 16'(in_id), 4'd0,
                             9'(in_left), 4'(in_skip), 4'(in_keep), in_first, in_last};

    wire ins_ready_o, wd_ready_o, commit_ready_o, commit_ready_now_o;
    wire cm_rd_valid_o, cm_rd_last_o, commit_done_valid_o, busy_o;
    wire [DW-1:0] cm_rd_data_o;
    wire [SW-1:0] cm_rd_strb_o;
    wire [IW-1:0] commit_done_id_o;
    wire [LW-1:0] commit_done_nrec_o;
    wire [NE-1:0] sch_valid_o, sch_pend_o, sch_age_exceed_o, sch_more_o;
    wire [NE-1:0] sch_bank_o;
    wire [NE*RW-1:0] sch_row_o;
    wire [NE*CW-1:0] sch_col_o;
    wire [NE*NE-1:0] sch_older_o;
    wire [NE*4-1:0]  sch_qos_o;
    wire [NE*LW-1:0] sch_left_o;
    wire [93:0] ev_o;
    wire [PW-1:0] pool_head_o, pool_fill_o, pool_alloc_o;

    mc_rec_wr_cam #(
        .NUM_ENTRIES(NE), .NUM_BANKS(NB), .ROW_WIDTH(RW), .COL_WIDTH(CW),
        .AXI_ID_WIDTH(IW), .AXI_DATA_WIDTH(DW), .AXI_BEATS_PER_BURST(BPB),
        .COL_STRIDE(1), .MAX_BURSTS(MAXB), .AGE_WIDTH(2), .N_SRAM_SLOTS(NS),
        .WR_DRAIN_AHEAD(2), .B_Q_DEPTH(BQ), .KW(LW)   // the harness k width (records per AW fit LW here)
    ) dut (
        .aclk(aclk), .aresetn(aresetn),
        .ins_valid_i(ins_valid_i), .ins_ready_o(ins_ready_o), .ins_rec_i(ins_rec_i),
        .wd_valid_i(wd_valid_i), .wd_ready_o(wd_ready_o), .wd_data_i(wd_data_i),
        .wd_strb_i(wd_strb_i),
        .sch_valid_o(sch_valid_o), .sch_pend_o(sch_pend_o), .sch_bank_o(sch_bank_o),
        .sch_row_o(sch_row_o), .sch_col_o(sch_col_o), .sch_older_o(sch_older_o),
        .age_thresh_i(8'd0), .sch_age_exceed_o(sch_age_exceed_o), .sch_qos_o(sch_qos_o),
        .sch_left_o(sch_left_o), .sch_more_o(sch_more_o),
        .commit_valid_i(commit_valid_i), .commit_slot_i(commit_slot_i),
        .commit_ready_o(commit_ready_o), .commit_ready_now_o(commit_ready_now_o),
        .cm_rd_valid_o(cm_rd_valid_o), .cm_rd_ready_i(cm_rd_ready_i),
        .cm_rd_data_o(cm_rd_data_o), .cm_rd_strb_o(cm_rd_strb_o), .cm_rd_last_o(cm_rd_last_o),
        .commit_done_valid_o(commit_done_valid_o), .commit_done_ready_i(commit_done_ready_i),
        .commit_done_id_o(commit_done_id_o), .commit_done_nrec_o(commit_done_nrec_o),
        .ev_o(ev_o),
        .pool_head_o(pool_head_o), .pool_fill_o(pool_fill_o), .pool_alloc_o(pool_alloc_o),
        .busy_o(busy_o)
    );

    // mc_rec_ev_t = {base (mc_store_ev_t, 81 b), step, step_slot 8, step_bank 4};
    // base.alloc at base bit 35, alloc_slot at base [34:27]; base starts at 13
    wire ev_alloc      = ev_o[13 + 35];
    wire ev_alloc_slot = ev_o[13 + 27];      // slot bit 0 (NE = 2)

    wire w_ins = ins_valid_i && ins_ready_o;
    wire w_wd  = wd_valid_i && wd_ready_o;
    wire w_cmt = commit_valid_i && commit_ready_now_o;
    wire w_cm  = cm_rd_valid_o && cm_rd_ready_i;
    wire w_b   = commit_done_valid_o && commit_done_ready_i;

    // ---- reset ---------------------------------------------------------------
    reg [3:0] f_past = 0;
    always @(posedge aclk) if (f_past != 4'hF) f_past <= f_past + 1'b1;
    initial assume (!aresetn);
    always @(posedge aclk) if (f_past >= 2) assume (aresetn);
    wire f_run = aresetn && (f_past >= 3);

    // ---- harness state (declared before the environment reads it) -------------
    reg            f_aw_open;          // an AW's last record still to come
    reg            f_aw_n2;            // the open AW already has one record
    reg [PW-1:0]   f_walloc;           // bursts admitted
    reg [CNTW-1:0] f_wbefore;          // host beats of every record admitted
    reg [CNTW-1:0] f_wfires;           // host beats taken
    reg [CNTW-1:0] f_ncommit, f_ndrained;
    reg            f_dbeat;            // beat inside the burst draining
    reg [LW-1:0]   f_ent_c    [NE];    // commits of the entry's record so far
    reg [LW-1:0]   f_ent_left [NE];
    reg            f_ent_q    [NE];    // the entry holds a record of AW Q
    // P
    reg            f_p_in, f_p_cm;
    reg            f_p_ent;
    reg [LW-1:0]   f_p_k;
    reg [CNTW-1:0] f_p_lo, f_p_cnt, f_p_cidx;
    reg            f_p_s, f_p_e;       // window: beats f_p_s .. f_p_e
    reg [SW+DW-1:0] f_p_dat [BPB];
    // Q
    reg [2:0]      f_naw, f_nawc, f_nb;
    reg [IW-1:0]   f_q_id;
    reg [1:0]      f_q_k;
    reg            f_q_closed;
    reg [1:0]      f_q_nlast;
    reg [CNTW-1:0] f_q_lastc [2];

    // ---- environment ---------------------------------------------------------
    always @(*) begin
        assume (in_left >= 1 && in_left <= MAXB);
        if (in_left == 1) assume (in_skip <= in_keep);
        assume (in_first == !f_aw_open);
        if (f_aw_n2) assume (in_last);                 // two records per AW at most
        if (!in_first) assume (in_skip == 1'b0);
        if (!in_last)  assume (in_keep == 1'b1);
        if (commit_valid_i) assume (sch_valid_o[commit_slot_i]);
        assume (P[PW-1] == 1'b0);
    end

    // ---- this insert's numbers ------------------------------------------------
    wire [CNTW-1:0] w_nreal = CNTW'(in_left) * BPB - CNTW'(in_skip) - CNTW'(1 - in_keep);
    // real beats of this record in bursts 0..j-1
    function automatic [CNTW-1:0] f_thru(input [LW-1:0] j, input s, input [CNTW-1:0] n);
        reg [CNTW-1:0] e;
        e = CNTW'(j) * BPB;
        f_thru = (e <= CNTW'(s)) ? '0 : (((e < (CNTW'(s) + n)) ? e : (CNTW'(s) + n)) - CNTW'(s));
    endfunction
    wire            w_p_here = (P >= f_walloc) && (P < f_walloc + PW'(in_left));
    wire [LW-1:0]   w_p_k    = LW'(P - f_walloc);
    wire [2:0]      w_awidx  = in_first ? f_naw : (f_naw - 3'd1);

    // ---- harness bookkeeping -------------------------------------------------
    integer e;
    always @(posedge aclk) begin
        if (!aresetn) begin
            f_aw_open <= 0; f_aw_n2 <= 0; f_walloc <= 0; f_wbefore <= 0; f_wfires <= 0;
            f_ncommit <= 0; f_ndrained <= 0; f_dbeat <= 0;
            f_p_in <= 0; f_p_cm <= 0; f_naw <= 0; f_nawc <= 0; f_nb <= 0;
            f_q_k <= 0; f_q_closed <= 0; f_q_nlast <= 0;
            for (e = 0; e < NE; e = e + 1) begin
                f_ent_c[e] <= 0; f_ent_left[e] <= 0; f_ent_q[e] <= 0;
            end
        end else begin
            if (w_ins) begin
                f_aw_open <= !in_last;
                f_aw_n2   <= !in_last;
                f_walloc  <= f_walloc + PW'(in_left);
                f_wbefore <= f_wbefore + w_nreal;
                if (in_first) f_naw <= f_naw + 3'd1;
                if (in_last)  f_nawc <= f_nawc + 3'd1;
                f_ent_c   [ev_alloc_slot] <= 0;
                f_ent_left[ev_alloc_slot] <= in_left;
                f_ent_q   [ev_alloc_slot] <= (w_awidx == {1'b0, Q});
                if (w_awidx == {1'b0, Q}) begin
                    if (in_first) f_q_id <= in_id;
                    f_q_k <= f_q_k + 2'd1;
                    if (in_last) f_q_closed <= 1'b1;
                end
                if (w_p_here) begin
                    f_p_in  <= 1'b1;
                    f_p_ent <= ev_alloc_slot;
                    f_p_k   <= w_p_k;
                    f_p_lo  <= f_wbefore + f_thru(w_p_k, in_skip, w_nreal);
                    f_p_cnt <= f_thru(w_p_k + 1'b1, in_skip, w_nreal)
                             - f_thru(w_p_k, in_skip, w_nreal);
                    f_p_s   <= (w_p_k == 0) ? in_skip : 1'b0;
                    f_p_e   <= (w_p_k == in_left - 1'b1) ? in_keep : 1'b1;
                end
            end
            if (w_wd) begin
                f_wfires <= f_wfires + 1'b1;
                if (f_p_in && (f_wfires >= f_p_lo) && (f_wfires < f_p_lo + f_p_cnt))
                    f_p_dat[f_p_s + (f_wfires - f_p_lo)] <= {wd_strb_i, wd_data_i};
            end
            if (w_cmt) begin
                f_ncommit <= f_ncommit + 1'b1;
                f_ent_c[commit_slot_i] <= f_ent_c[commit_slot_i] + 1'b1;
                if (f_p_in && !f_p_cm && (commit_slot_i == f_p_ent)
                    && (f_ent_c[commit_slot_i] == f_p_k)) begin
                    f_p_cm   <= 1'b1;
                    f_p_cidx <= f_ncommit;
                end
                if (f_ent_q[commit_slot_i]
                    && (f_ent_c[commit_slot_i] == f_ent_left[commit_slot_i] - 1'b1)) begin
                    f_q_lastc[f_q_nlast[0]] <= f_ncommit;
                    f_q_nlast <= f_q_nlast + 2'd1;
                end
            end
            if (w_cm) begin
                f_dbeat <= !f_dbeat;
                if (cm_rd_last_o) f_ndrained <= f_ndrained + 1'b1;
            end
            if (w_b) f_nb <= f_nb + 3'd1;
        end
    end

    // AW Q's records whose last burst has drained
    wire [1:0] w_q_done = ((f_q_nlast >= 2'd1) && (f_ndrained > f_q_lastc[0]) ? 2'd1 : 2'd0)
                        + ((f_q_nlast >= 2'd2) && (f_ndrained > f_q_lastc[1]) ? 2'd1 : 2'd0);

    wire [PW-1:0] w_used  = pool_fill_o  - pool_head_o;
    wire [PW-1:0] w_ahead = pool_alloc_o - pool_fill_o;

    // ---- properties ------------------------------------------------------------
    always @(posedge aclk) if (f_run) begin
        if (F_ELIG) begin
            // P issues only with every host beat it holds already taken
            if (w_cmt && f_p_in && !f_p_cm && (commit_slot_i == f_p_ent)
                && (f_ent_c[commit_slot_i] == f_p_k))
                a_elig: assert (f_wfires >= f_p_lo + f_p_cnt);
        end
        if (F_DATA) begin
            if (w_cm && f_p_cm && (f_ndrained == f_p_cidx)) begin
                a_data_last: assert (cm_rd_last_o == f_dbeat);
                if ((f_dbeat >= f_p_s) && (f_dbeat <= f_p_e))
                    a_data: assert ({cm_rd_strb_o, cm_rd_data_o} == f_p_dat[f_dbeat]);
                else
                    a_data_pad: assert ({cm_rd_strb_o, cm_rd_data_o} == '0);
            end
        end
        if (F_POOL) begin
            a_cons_alloc: assert (pool_alloc_o == f_walloc);
            a_cons_used:  assert (w_used <= PW'(NS));
            a_cons_ahead: assert (w_ahead <= PW'(NE * MAXB));
            if (w_wd) a_cons_room: assert (w_used < PW'(NS));
            // a_reclaim retired (c22 out-of-order reclaim): see the header
        end
        if (F_B) begin
            if (w_b) begin
                a_b_closed: assert (f_nb < f_nawc);
                if (f_nb == {1'b0, Q}) begin
                    a_b_id:    assert (commit_done_id_o == f_q_id);
                    a_b_nrec:  assert (commit_done_nrec_o == LW'(f_q_k));
                    a_b_drain: assert (f_q_closed && (w_q_done == f_q_k));
                end
            end
        end
    end

    // ---- covers ----------------------------------------------------------------
    always @(posedge aclk) if (f_run) begin
        c_pool_full:  cover (w_used == PW'(NS) && wd_valid_i && w_cmt);
        c_p_drained:  cover (w_cm && f_p_cm && (f_ndrained == f_p_cidx) && cm_rd_last_o
                             && (f_p_s || !f_p_e));
        c_b_two_recs: cover (w_b && (commit_done_nrec_o == 2));
        c_reuse:      cover (w_wd && (pool_fill_o >= PW'(NS + 1)));
    end

endmodule

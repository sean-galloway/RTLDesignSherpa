// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for mc_rec_rd_cam -- the record store's read CAM
// (memory-controllers MC-043, common-ip/docs/mc_record_store.md section 10).
//
// WHAT IS PROVED, against an independent shadow of the records built from the
// ports (its own age matrix, its own per-record burst count):
//   * SAME-ID ORDER (section 10 property 6): a burst never issues from a record
//     while an OLDER live record has its id. The environment issues ANY
//     column candidate (sch_col_ok_o) the CAM offers, so this proves the gate
//     the CAM computes, not a scheduler's restraint.
//   * CONSERVATION (property 1): a record issues exactly its `left` bursts, the
//     k-th at col0 + k x stride in its own bank and row; it pops (ev pop) on
//     the last one and STEPs on every other; the live set (sch_valid_o) is
//     exactly the shadow's.
//   * THE BURST'S RETURN METADATA: iss_skip = skip on the first burst else 0,
//     iss_keep = keep on the last burst else the last beat, iss_last = rlast on
//     the last burst only, iss_id = the record's id (the beat window and RLAST
//     placement as far as this block owns them; mc_rec_rd_return owns the R
//     side).
// Environment: records inserted whenever offered (any bank / row / col / id,
// left 1..3, any skip / keep, skip <= keep on a one-burst record); any column
// candidate issued in any cycle; the return ring's ready free. N = 4 records,
// 1-bit id: three records of one id are reachable, which the ungate rule needs.
`timescale 1ns / 1ps
module formal_rec_rd_cam #(
    parameter int N      = 4,
    parameter int NB     = 2,
    parameter int RW     = 2,
    parameter int CW     = 4,
    parameter int IW     = 1,
    parameter int BPB    = 2,
    parameter int STRIDE = 2,
    parameter int PTRW   = 2,
    parameter int BKW    = 1,
    parameter int BCW    = 1,
    parameter int LW     = 8,  // shipping width (REC_MAX_BURSTS 255)
    // MC-049: the CAM's TOT_SPLIT form (task prove_ts). AHEAD_EXACT then
    // proves the insert's ahead from r_ahead + r_left; TOT_EXACT proves the
    // total the insert reads (r_ahead + r_left; no stored r_tot is built)
    parameter bit TOT_SPLIT = 1'b0
) (
    input logic aclk,
    input logic aresetn
);
    // ---- free inputs ----
    (* anyseq *) logic            f_ins, f_iss, f_rdy, f_rlast;
    (* anyseq *) logic [BKW-1:0]  f_bank;
    (* anyseq *) logic [RW-1:0]   f_row;
    (* anyseq *) logic [CW-1:0]   f_col;
    (* anyseq *) logic [IW-1:0]   f_id;
    (* anyseq *) logic [1:0]      f_left;
    (* anyseq *) logic [BCW-1:0]  f_skip, f_keep;
    (* anyseq *) logic [PTRW-1:0] f_slot;

    logic                ins_ready, issue_ready, iss_valid, iss_last;
    logic [N-1:0]        sch_valid, sch_col_ok;
    logic [N*BKW-1:0]    sch_bank;
    logic [N*RW-1:0]     sch_row;
    logic [N*CW-1:0]     sch_col;
    logic [IW-1:0]       iss_id;
    logic [BCW-1:0]      iss_skip, iss_keep;
    logic                ev_ins, ev_pop, ev_step;
    logic [PTRW-1:0]     ev_ins_slot;

    wire w_iss_v = f_iss && sch_col_ok[f_slot];   // the scheduler issues a column candidate

    rec_rd_cam_fw #(
        .N(N), .NB(NB), .RW(RW), .CW(CW), .IW(IW), .BPB(BPB), .STRIDE(STRIDE),
        .TOT_SPLIT(TOT_SPLIT)
    ) dut (
        .aclk(aclk), .aresetn(aresetn),
        .ins_valid(f_ins), .ins_ready(ins_ready), .ins_bank(f_bank), .ins_row(f_row),
        .ins_col(f_col), .ins_id(f_id), .ins_left({7'd0, f_left}), .ins_skip(f_skip),
        .ins_keep(f_keep), .ins_rlast(f_rlast),
        .sch_valid(sch_valid), .sch_col_ok(sch_col_ok), .sch_bank(sch_bank),
        .sch_row(sch_row), .sch_col(sch_col),
        .issue_valid(w_iss_v), .issue_ready(issue_ready), .issue_slot(f_slot),
        .iss_valid(iss_valid), .iss_ready(f_rdy), .iss_id(iss_id), .iss_skip(iss_skip),
        .iss_keep(iss_keep), .iss_last(iss_last),
        .ev_ins(ev_ins), .ev_ins_slot(ev_ins_slot), .ev_pop(ev_pop), .ev_step(ev_step)
    );

    // a legal record: 1..3 bursts; a one-burst record keeps skip..keep
    always_comb assume(f_left != 2'd0);
    always_comb if (f_left == 2'd1) assume(f_skip <= f_keep);

    wire w_ins = f_ins && ins_ready;
    wire w_iss = w_iss_v && issue_ready;
    wire [PTRW-1:0] w_islot = ev_ins_slot;

    // ---- shadow records ----
    logic           s_live  [N];
    logic [N-1:0]   s_old   [N];          // [k][i]: k inserted before i (live k only)
    logic [IW-1:0]  s_id    [N];
    logic [BKW-1:0] s_bank  [N];
    logic [RW-1:0]  s_row   [N];
    logic [CW-1:0]  s_col0  [N];
    logic [1:0]     s_left  [N];
    logic [1:0]     s_k     [N];          // bursts issued
    logic [BCW-1:0] s_skip  [N], s_keep[N];
    logic           s_rlast [N];

    initial assume(!aresetn);
    always @(posedge aclk) begin
        if (!aresetn) begin
            for (int i = 0; i < N; i++) begin s_live[i] <= 0; s_old[i] <= '0; end
        end else begin
            if (w_iss) begin
                if (s_k[f_slot] + 2'd1 == s_left[f_slot]) s_live[f_slot] <= 0;
                s_k[f_slot] <= s_k[f_slot] + 2'd1;
            end
            if (w_ins) begin
                s_live[w_islot] <= 1;
                s_id[w_islot] <= f_id; s_bank[w_islot] <= f_bank; s_row[w_islot] <= f_row;
                s_col0[w_islot] <= f_col; s_left[w_islot] <= f_left; s_k[w_islot] <= 0;
                s_skip[w_islot] <= f_skip; s_keep[w_islot] <= f_keep; s_rlast[w_islot] <= f_rlast;
                for (int k = 0; k < N; k++) begin
                    s_old[k][w_islot] <= s_live[k] && !(w_iss && (f_slot == PTRW'(k))
                                         && (s_k[k] + 2'd1 == s_left[k]));
                    s_old[w_islot][k] <= 0;
                end
            end
        end
    end

    // ---- properties ----
    logic w_older_same;
    always_comb begin
        w_older_same = 0;
        for (int k = 0; k < N; k++)
            if (s_live[k] && (PTRW'(k) != f_slot) && (s_id[k] == s_id[f_slot]) && s_old[k][f_slot])
                w_older_same = 1;
    end
    wire        w_lastb = (s_k[f_slot] + 2'd1 == s_left[f_slot]);
    wire [CW-1:0] w_ecol = s_col0[f_slot] + CW'(s_k[f_slot]) * CW'(STRIDE);

    always @(posedge aclk) if (aresetn) begin
        // live set
        for (int i = 0; i < N; i++) assert (sch_valid[i] == s_live[i]);
        if (w_ins) assert (!s_live[w_islot]);
        // same-id order
        if (w_iss) assert (!w_older_same);
        // conservation + metadata
        if (w_iss) begin
            assert (s_live[f_slot]);
            assert (sch_col[f_slot*CW +: CW] == w_ecol);
            assert (sch_bank[f_slot*BKW +: BKW] == s_bank[f_slot]);
            assert (sch_row[f_slot*RW +: RW] == s_row[f_slot]);
            assert (ev_pop == w_lastb);
            assert (ev_step == !w_lastb);
            assert (iss_id == s_id[f_slot]);
            assert (iss_skip == ((s_k[f_slot] == 2'd0) ? s_skip[f_slot] : BCW'(0)));
            assert (iss_keep == (w_lastb ? s_keep[f_slot] : BCW'(BPB - 1)));
            assert (iss_last == (w_lastb && s_rlast[f_slot]));
        end else begin
            assert (!ev_pop && !ev_step);
        end
    end

    // COVER: a younger record of the other id issues while an older one is live
    // (the gate does not serialise different ids), and a record's third burst
    logic w_xpass;
    always_comb begin
        w_xpass = 0;
        for (int k = 0; k < N; k++)
            if (s_live[k] && (s_id[k] != s_id[f_slot]) && s_old[k][f_slot]) w_xpass = 1;
    end
    always @(posedge aclk) if (aresetn) begin
        cover (w_iss && w_xpass);
        cover (w_iss && (s_k[f_slot] == 2'd2));
    end
endmodule

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for mc_rec_rd_return -- the record store's read return
// (memory-controllers MC-043, common-ip/docs/mc_record_store.md section 10):
// a plain FIFO in issue order (ruling 2026-12-10), burst entries taken at
// issue, a block-RAM beat FIFO with its latency skid, and the R beat window.
//
// WHAT IS PROVED, against a shadow built from the ports:
//   * ORDER + BEAT WINDOW: every R beat is the next beat owed in ALLOCATION
//     (= issue) order -- bursts in the order they were allocated, each burst's
//     beats skip..keep and no other -- carrying that burst's data, id and the
//     beat's own resp. Data is a tag {burst sequence, beat}, so a dropped,
//     duplicated, reordered or out-of-window beat is visible at the port.
//   * RLAST: set on, and only on, beat `keep` of a burst allocated with
//     `last` (the AR's last burst).
//   * NO OVERFLOW: a legal DFI return is never refused (dfi_ret_ready_o is
//     high whenever a beat of an allocated burst is offered), so the beat
//     FIFO cannot fill on a reserved burst.
//   * CREDIT: alloc_ready_o is exactly "fewer than DEPTH bursts hold an
//     entry" (occ_o < DEPTH); occupancy never exceeds DEPTH and never falls
//     below the bursts that still owe R a beat; busy_o == (occ_o != 0).
//   * err_orphan_o never fires on a legal environment.
//   * PROGRESS: while a returned beat inside its burst's window is still owed
//     to R, R ready held high cannot see more than LIVE_L cycles in a row
//     without an R beat (catches a return that stops draining: a lost skid
//     credit, a stuck window).
// Environment: bursts allocated whenever offered with skip <= keep; the DFI
// returns allocated bursts in allocation order, beats back to back or
// stalled, never before the cycle after the allocation; resp per beat is a
// function of the tag; R ready is free. DEPTH 4, 2 beats a burst, 1-bit id,
// 8-bit data.
`timescale 1ns / 1ps
module formal_rec_rd_return #(
    parameter int DEPTH = 4,
    parameter int TW    = 2,
    parameter int IW    = 1,
    parameter int BPB   = 2,
    parameter int BCW   = 1,
    parameter int DW    = 8,
    parameter int SQW   = 3,        // burst sequence tag (unique among DEPTH live)
    parameter int LIVE_L = 8        // >= pipeline (4) + the drops ahead of a kept beat (2)
) (
    input logic aclk,
    input logic aresetn
);
    (* anyseq *) logic           f_alloc, f_last, f_ret, f_rrdy;
    (* anyseq *) logic [IW-1:0]  f_id;
    (* anyseq *) logic [BCW-1:0] f_skip, f_keep;

    logic           alloc_ready, ret_ready, r_valid, r_last, err_orphan, busy;
    logic [DW-1:0]  r_data;
    logic [1:0]     r_resp;
    logic [IW-1:0]  r_id;
    logic [TW:0]    occ;

    // a burst keeps at least one beat
    always_comb assume(f_skip <= f_keep);

    // ---- DFI return: allocation order, from one cycle after the allocation ----
    logic [SQW-1:0] s_seq;                         // next burst's tag
    logic [SQW-1:0] s_rq [DEPTH]; logic [TW:0] s_rq_n;   // allocated, return not finished
    logic [BCW-1:0] s_rqs [DEPTH], s_rqk [DEPTH];         // ... and each one's window
    logic           s_rq_new;                       // the youngest entry was allocated this cycle
    logic [BCW-1:0] s_rbeat;
    wire  w_alloc = f_alloc && alloc_ready;
    wire  w_retv  = f_ret && (s_rq_n > (s_rq_new ? 1 : 0));
    wire  w_ret   = w_retv && ret_ready;
    wire  [DW-1:0] w_rdata = DW'({s_rq[0], s_rbeat});
    function automatic [1:0] resp_of(input logic [DW-1:0] tag);
        resp_of = {tag[BCW], tag[0]};              // {seq bit 0, beat bit 0}
    endfunction

    mc_rec_rd_return #(
        .DEPTH(DEPTH), .AXI_DATA_WIDTH(DW), .AXI_BEATS_PER_BURST(BPB), .AXI_ID_WIDTH(IW)
    ) dut (
        .aclk(aclk), .aresetn(aresetn),
        .alloc_valid_i(f_alloc), .alloc_ready_o(alloc_ready),
        .alloc_id_i(f_id), .alloc_skip_i(f_skip), .alloc_keep_i(f_keep), .alloc_last_i(f_last),
        .dfi_ret_valid_i(w_retv), .dfi_ret_ready_o(ret_ready), .dfi_ret_data_i(w_rdata),
        .dfi_ret_resp_i(resp_of(w_rdata)), .dfi_ret_last_i(s_rbeat == BCW'(BPB - 1)),
        .r_valid_o(r_valid), .r_ready_i(f_rrdy), .r_data_o(r_data), .r_resp_o(r_resp),
        .r_id_o(r_id), .r_last_o(r_last),
        .occ_o(occ), .busy_o(busy), .err_orphan_o(err_orphan)
    );

    // ---- expectation: bursts in allocation order ----
    logic [SQW-1:0] e_seq  [DEPTH];
    logic [BCW-1:0] e_skip [DEPTH];
    logic [BCW-1:0] e_keep [DEPTH];
    logic           e_last [DEPTH];
    logic [IW-1:0]  e_id   [DEPTH];
    logic [TW:0]    e_n;
    logic [BCW-1:0] e_beat;                        // next beat of the head burst (0 = fresh)

    wire w_r = r_valid && f_rrdy;
    wire [BCW-1:0] w_cur = (e_beat == '0) ? e_skip[0] : e_beat;
    wire w_hdone = (w_cur == e_keep[0]);           // this beat finishes the head burst
    wire w_rq_pop = w_ret && (s_rbeat == BCW'(BPB - 1));
    wire w_epop = w_r && w_hdone;

    initial assume(!aresetn);
    always @(posedge aclk) begin
        if (!aresetn) begin
            s_seq <= 0; s_rq_n <= 0; s_rq_new <= 0; s_rbeat <= 0;
            e_n <= 0; e_beat <= 0;
        end else begin
            // DFI return queue
            s_rq_new <= w_alloc;
            if (w_ret) s_rbeat <= (s_rbeat == BCW'(BPB - 1)) ? '0 : s_rbeat + 1'b1;
            if (w_rq_pop) for (int i = 0; i < DEPTH-1; i++) begin
                s_rq [i] <= s_rq [i+1];
                s_rqs[i] <= s_rqs[i+1];
                s_rqk[i] <= s_rqk[i+1];
            end
            if (w_alloc) begin
                s_rq [s_rq_n - (w_rq_pop ? 1 : 0)] <= s_seq;
                s_rqs[s_rq_n - (w_rq_pop ? 1 : 0)] <= f_skip;
                s_rqk[s_rq_n - (w_rq_pop ? 1 : 0)] <= f_keep;
            end
            s_rq_n <= s_rq_n + (w_alloc ? 1 : 0) - (w_rq_pop ? 1 : 0);
            if (w_alloc) s_seq <= s_seq + 1'b1;
            // expectation (push after the shift: the later assignment wins)
            if (w_epop) for (int i = 0; i < DEPTH-1; i++) begin
                e_seq [i] <= e_seq [i+1];
                e_skip[i] <= e_skip[i+1];
                e_keep[i] <= e_keep[i+1];
                e_last[i] <= e_last[i+1];
                e_id  [i] <= e_id  [i+1];
            end
            if (w_alloc) begin
                e_seq [e_n - (w_epop ? 1 : 0)] <= s_seq;
                e_skip[e_n - (w_epop ? 1 : 0)] <= f_skip;
                e_keep[e_n - (w_epop ? 1 : 0)] <= f_keep;
                e_last[e_n - (w_epop ? 1 : 0)] <= f_last;
                e_id  [e_n - (w_epop ? 1 : 0)] <= f_id;
            end
            e_n <= e_n + (w_alloc ? 1 : 0) - (w_epop ? 1 : 0);
            if (w_r) e_beat <= w_hdone ? '0 : w_cur + 1'b1;
        end
    end

    // ---- progress: kept beats returned vs delivered ----
    // (the R side can finish a burst before its trailing dropped beats return,
    // so the DFI side keeps its own copy of each burst's window)
    wire           w_ret_kept = w_ret && (s_rbeat >= s_rqs[0]) && (s_rbeat <= s_rqk[0]);
    logic [4:0]    k_owe;                          // kept beats returned, not yet on R
    logic [3:0]    k_run;                          // R ready, kept beat owed, no R beat
    always @(posedge aclk)
        if (!aresetn) begin k_owe <= 0; k_run <= 0; end
        else begin
            k_owe <= k_owe + (w_ret_kept ? 1 : 0) - (w_r ? 1 : 0);
            k_run <= (f_rrdy && !r_valid && (k_owe != 0)) ? ((k_run == 4'hF) ? k_run : k_run + 1'b1) : '0;
        end

    always @(posedge aclk) if (aresetn) begin
        assert (!err_orphan);
        assert (k_run <= 4'(LIVE_L));
        // R: the next owed beat in allocation order
        if (r_valid) begin
            assert (e_n != 0);
            assert (r_data == DW'({e_seq[0], w_cur}));
            assert (r_id   == e_id[0]);
            assert (r_resp == resp_of(r_data));
            assert (r_last == (e_last[0] && w_hdone));
        end
        // no overflow: a legal return is always taken
        if (w_retv) assert (ret_ready);
        // credit
        assert (alloc_ready == (occ < (TW+1)'(DEPTH)));
        assert (occ <= (TW+1)'(DEPTH));
        assert (e_n <= occ);
        assert (s_rq_n <= occ);
        assert (busy == (occ != '0));
    end

    // COVERS: RLAST of an AR whose earlier burst already left R, on a burst
    // with a trailing drop; RLAST on a burst with a leading drop; the credit
    // full against an offered allocation; R streaming four beats back to back
    // across a burst boundary (the skid keeps one beat a cycle).
    logic e_mid;                                   // a non-last burst finished on R
    logic [2:0] c_run;                             // consecutive R beats
    logic       c_bnd;                             // ... and the run crossed a burst
    always @(posedge aclk)
        if (!aresetn) begin e_mid <= 0; c_run <= 0; c_bnd <= 0; end
        else begin
            if (w_epop) e_mid <= !e_last[0];
            c_run <= w_r ? ((c_run == 3'd7) ? c_run : c_run + 1'b1) : '0;
            c_bnd <= w_r ? (c_bnd || w_hdone) : 1'b0;
        end
    always @(posedge aclk) if (aresetn) begin
        cover (w_r && r_last && e_mid && (w_cur != BCW'(BPB - 1)));
        cover (w_r && r_last && (w_cur != '0) && (e_beat == '0) && (s_seq > 3));
        cover (!alloc_ready && f_alloc);
        cover (w_r && (c_run >= 3'd3) && c_bnd);
    end
endmodule

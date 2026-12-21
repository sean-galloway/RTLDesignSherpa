// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for mc_rd_return_ring_id -- the read-return buffer released
// in order PER AXI ID (pumice TASK-063 round 6).
//
// WHAT IS PROVED, against an independent shadow model built from the ports:
//   * PER-ID ORDER: the reads of one id leave in exactly their allocation
//     (AR) order. Each read carries its allocation sequence number in the
//     metadata's len field, which the ring treats as an opaque payload, so
//     the drained order is observable at the port.
//   * NO EARLY RELEASE: a read leaves only after its DFI return completed.
// Environment: allocations whenever the ring is ready, a 1-bit id; any
// allocated, unissued ticket may issue, in any order (the scheduler's
// reordering); DFI returns in issue order, one beat per read (BEATS = 1, the
// Nexys A7 geometry); arbitrary drain backpressure. No read combining.
// COVER: reads of the two ids leave out of AR order (the property is not
// vacuous: the ring does reorder across ids).
`timescale 1ns / 1ps
module formal_rd_return_ring_id #(
    parameter int DEPTH = 4,
    parameter int TW    = 2,
    parameter int IW    = 1,
    parameter int META_W = 3 + 16 + IW   // the intake's order word
) (
    input logic aclk,
    input logic aresetn
);
    // ---- free inputs ----
    (* anyseq *) logic          f_alloc, f_issue, f_ret, f_drdy;
    (* anyseq *) logic [IW-1:0] f_id;
    (* anyseq *) logic [TW-1:0] f_itk;
    (* anyseq *) logic [7:0]    f_data;

    logic alloc_ready, issue_ready, ret_ready, drain_valid, drain_last;
    logic [TW-1:0] alloc_ticket;
    logic [META_W-1:0] drain_meta;
    logic [7:0] drain_data;

    // ---- shadow model ----
    logic [7:0]    s_seq;                       // next allocation sequence number
    logic          s_live  [DEPTH];             // allocated, not drained
    logic          s_iss   [DEPTH];             // issued
    logic          s_ret   [DEPTH];             // returned
    logic [7:0]    s_sq    [DEPTH];
    logic [IW-1:0] s_idv   [DEPTH];
    logic [7:0]    s_next  [2];                 // per id: the sequence number expected to drain next
    logic [7:0]    s_first [2];                 // per id: allocations seen (to know the first)
    logic [3:0]    s_inflight;                  // issued, not returned
    logic [TW-1:0] s_iq [DEPTH]; logic [TW:0] s_iq_n;   // issue order, for the return

    wire w_alloc = f_alloc && alloc_ready;
    wire w_issue = f_issue && issue_ready && s_live[f_itk] && !s_iss[f_itk];
    wire w_ret   = f_ret && (s_iq_n != 0);
    wire w_drain = drain_valid && f_drdy;

    // alloc meta = {agg 0, last 1, src 0, skip = ~sequence number,
    //               len = sequence number, id}
    wire [META_W-1:0] w_meta = {1'b0, 1'b1, 1'b0, ~s_seq, s_seq, f_id};

    mc_rd_return_ring_id #(
        .DEPTH(DEPTH), .AXI_DATA_WIDTH(8), .AXI_BEATS_PER_BURST(1), .AXI_ID_WIDTH(IW), .META_W(META_W)
    ) dut (
        .aclk(aclk), .aresetn(aresetn),
        .alloc_valid_i(f_alloc), .alloc_ready_o(alloc_ready), .alloc_ticket_o(alloc_ticket),
        .alloc_merge_i(1'b0), .alloc_src_i('0), .alloc_meta_i(w_meta),
        .issue_valid_i(w_issue), .issue_ready_o(issue_ready), .issue_ticket_i(f_itk),
        .dfi_ret_valid_i(w_ret), .dfi_ret_ready_o(ret_ready), .dfi_ret_data_i(f_data),
        .dfi_ret_resp_i(2'b00), .dfi_ret_last_i(1'b1),
        .drain_valid_o(drain_valid), .drain_ready_i(f_drdy), .drain_data_o(drain_data),
        .drain_resp_o(), .drain_last_o(drain_last), .drain_meta_o(drain_meta),
        .occ_o(), .busy_o(), .err_orphan_o()
    );

    wire [IW-1:0] d_id  = drain_meta[IW-1:0];
    wire [7:0]    d_seq = drain_meta[IW +: 8];

    initial assume(!aresetn);
    always @(posedge aclk) begin
        if (!aresetn) begin
            s_seq <= 0; s_iq_n <= 0;
            s_next[0] <= 0; s_next[1] <= 0;
            for (int i = 0; i < DEPTH; i++) begin s_live[i] <= 0; s_iss[i] <= 0; s_ret[i] <= 0; end
        end else begin
            if (w_alloc) begin
                s_live[alloc_ticket] <= 1; s_iss[alloc_ticket] <= 0; s_ret[alloc_ticket] <= 0;
                s_sq[alloc_ticket] <= s_seq; s_idv[alloc_ticket] <= f_id;
                s_seq <= s_seq + 1;
            end
            if (w_issue) s_iss[f_itk] <= 1;
            // the issue queue: push on issue, pop on return
            if (w_issue && !(w_ret && ret_ready)) begin s_iq[s_iq_n[TW-1:0]] <= f_itk; s_iq_n <= s_iq_n + 1; end
            else if (!w_issue && (w_ret && ret_ready)) begin
                for (int i = 0; i < DEPTH-1; i++) s_iq[i] <= s_iq[i+1];
                s_iq_n <= s_iq_n - 1;
            end else if (w_issue && (w_ret && ret_ready)) begin
                for (int i = 0; i < DEPTH-1; i++) s_iq[i] <= s_iq[i+1];
                s_iq[s_iq_n[TW-1:0] - 1] <= f_itk;
            end
            if (w_ret && ret_ready) s_ret[s_iq[0]] <= 1;
            if (w_drain) s_next[d_id] <= d_seq + 1;   // checked below: d_seq is the oldest of its id
        end
    end

    // per id, the oldest live read's sequence number (shadow)
    logic [7:0] w_oldest [2]; logic w_has [2];
    logic       w_ret_of_drained;
    always_comb begin
        for (int d = 0; d < 2; d++) begin w_has[d] = 0; w_oldest[d] = 0; end
        w_ret_of_drained = 0;
        for (int i = 0; i < DEPTH; i++) begin
            if (s_live[i] && (!w_has[s_idv[i]] || ((s_sq[i] - s_seq) < (w_oldest[s_idv[i]] - s_seq)))) begin
                w_has[s_idv[i]] = 1; w_oldest[s_idv[i]] = s_sq[i];
            end
            if (s_live[i] && s_sq[i] == d_seq && s_idv[i] == d_id && s_ret[i]) w_ret_of_drained = 1;
        end
    end
    // a drained read leaves the shadow
    always @(posedge aclk)
        if (aresetn && w_drain)
            for (int i = 0; i < DEPTH; i++)
                if (s_live[i] && s_sq[i] == d_seq && s_idv[i] == d_id) s_live[i] <= 0;

    always @(posedge aclk) if (aresetn) begin
        if (w_drain) begin
            assert (w_has[d_id] && (d_seq == w_oldest[d_id]));   // PER-ID ORDER
            assert (w_ret_of_drained);                          // NO EARLY RELEASE
            assert (drain_meta == {3'b010, ~d_seq, d_seq, d_id});  // the whole order word comes back
        end
    end

    // COVER: a younger read of one id leaves while an older read of the other id is still live
    logic w_xorder;
    always_comb begin
        w_xorder = 0;
        for (int i = 0; i < DEPTH; i++)
            if (s_live[i] && (s_idv[i] != d_id) && ((s_sq[i] - s_seq) < (d_seq - s_seq))) w_xorder = 1;
    end
    always @(posedge aclk) if (aresetn) cover (w_drain && w_xorder);
endmodule

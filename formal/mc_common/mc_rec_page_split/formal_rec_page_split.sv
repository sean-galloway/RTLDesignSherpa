// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for mc_rec_page_split -- the record intakes' page-split
// arithmetic (memory-controllers MC-043, common-ip/docs/mc_record_store.md
// sections 1, 2.3, 2.4 and section 10 property 2, "Split").
//
// Two instances of the DUT:
//   u_any   driven by a FREE (addr, rem, bank_lsb) every cycle: the per-record
//           rules hold for every input the intakes can present.
//   u_walk  driven by a walk over one transfer {A0, L} (anyconst), exactly as
//           the intakes walk it: the next record starts at the previous one's
//           end, with the beats still owed. This adds the TILING rules.
//
// WHAT IS PROVED (against byte arithmetic with variable shifts, not the
// DUT's one-hot constant slices):
//   * a record is 1..rem beats, inside ONE page chunk (constant (bank,row)),
//     and is maximal: a non-final record ends on its chunk's last beat;
//   * last_o exactly when the record holds the transfer's last beat (RLAST /
//     the AW's last record ride it);
//   * burst_addr is the record's first DRAM burst, burst-ALIGNED, skip the
//     index of the first requested beat in it, keep the index of the last
//     requested beat of the last burst, left the bursts covered (1..256 and
//     never more than a chunk holds): the beat-aligned, burst-UNALIGNED start
//     of BUG-010 included;
//   * nrec_o = the chunks spanned from this record to the transfer end;
//   * TILING: the walk's records cover exactly A0 .. A0 + L beats - 1, each
//     beat once, in order, in exactly nrec(first) records, the last flagged.
// Geometry: 2-byte beats (BEAT_BO 1), 4 beats per DRAM burst, device word
// 2 bytes (BYTE_OFFSET_WIDTH 1), COL_WIDTH 4: a page is 32 B = 16 beats =
// 4 bursts, so a 256-beat transfer spans up to 17 records. bank_lsb is free
// over 0..31 above the mapper's rule (chunk >= one DRAM burst: bank_lsb >= 2);
// values above COL_WIDTH clamp to the page. A 12-bit address space is one
// 4 KB window, so "no wrap" is the AXI 4 KB rule.
// Tasks: `prove` is the free instance alone under abc pdr (unbounded; it is
// combinational). `prove_bmc` adds the walk: a walk ends in at most 17
// records and then holds still, so every reachable walk state lies within
// 19 steps of reset and BMC depth 20 covers them all (pdr did not converge on
// the walk in 10 minutes).
`timescale 1ns / 1ps
module formal_rec_page_split #(
    parameter bit F_WALK = 1'b1,    // 0: the free instance only (the unbounded task)
    // F_CAP: the record length cap in DRAM bursts (MC-043 width ruling;
    // mc_rec_page_split MAX_BURSTS). 0 = none. A cap below the page (4
    // bursts here) and not a power of 2 (3) exercises the cut.
    parameter int F_CAP  = 0
) (
    input logic aclk,
    input logic aresetn
);
    localparam int AW   = 12;
    localparam int CW   = 4;
    localparam int BOW  = 1;
    localparam int BO   = 1;     // log2 beat bytes
    localparam int BPB  = 4;     // beats per DRAM burst
    localparam int LB   = 2;
    localparam int BUB  = 8;     // DRAM burst bytes
    localparam int LEFT_W = 7;   // (2*4-2+256)/4 = 65 -> 7 bits

    // ---------------------------------------------------------------- u_any
    (* anyseq *)   logic [AW-1:0] a_addr;
    (* anyseq *)   logic [8:0]    a_rem;
    (* anyconst *) logic [4:0]    blsb;

    always_comb begin
        assume (blsb >= 5'd2);
        assume (a_addr[0] == 1'b0);                     // AXI-beat aligned
        assume (a_rem >= 9'd1 && a_rem <= 9'd256);
        assume ({1'b0, a_addr} + ({4'b0, a_rem} << BO) <= 13'h1000);  // 4 KB
    end

    logic [AW-1:0]     a_baddr;
    logic [LB-1:0]     a_skip, a_keep;
    logic [LEFT_W-1:0] a_left;
    logic [8:0]        a_beats, a_nrec;
    logic              a_last;

    mc_rec_page_split #(
        .AXI_ADDR_WIDTH(AW), .COL_WIDTH(CW), .BYTE_OFFSET_WIDTH(BOW),
        .BEAT_BO(BO), .AXI_BEATS_PER_BURST(BPB), .MAX_BURSTS(F_CAP)
    ) u_any (
        .bank_lsb_i(blsb), .addr_i(a_addr), .rem_i(a_rem),
        .burst_addr_o(a_baddr), .skip_o(a_skip), .keep_o(a_keep), .left_o(a_left),
        .beats_o(a_beats), .last_o(a_last), .nrec_o(a_nrec)
    );

    // chunk = 2^(min(bank_lsb, CW) + BOW) bytes
    wire [4:0]  kc   = (blsb > 5'(CW)) ? 5'(CW) : blsb;
    wire [4:0]  csh  = kc + 5'(BOW);

    rec_chk #(.AW(AW), .LB(LB), .LEFT_W(LEFT_W), .BO(BO), .BUB(BUB), .CAP(F_CAP)) c_any (
        .en(1'b1), .addr(a_addr), .rem(a_rem), .baddr(a_baddr), .skip(a_skip),
        .keep(a_keep), .left(a_left), .beats(a_beats), .last(a_last), .nrec(a_nrec), .sh(csh));

    // --------------------------------------------------------------- u_walk
    (* anyconst *) logic [AW-1:0] A0;
    (* anyconst *) logic [8:0]    L;
    always_comb begin
        assume (A0[0] == 1'b0);
        assume (L >= 9'd1 && L <= 9'd256);
        assume ({1'b0, A0} + ({4'b0, L} << BO) <= 13'h1000);
    end

    logic [AW-1:0] r_addr;     // next record's start
    logic [8:0]    r_rem;      // beats still owed
    logic [8:0]    r_cov;      // beats covered so far
    logic [8:0]    r_k;        // records so far
    logic [8:0]    r_nrec0;    // nrec of the first record
    logic          r_done;

    logic [AW-1:0]     w_baddr;
    logic [LB-1:0]     w_skip, w_keep;
    logic [LEFT_W-1:0] w_left;
    logic [8:0]        w_beats, w_nrec;
    logic              w_last;

    mc_rec_page_split #(
        .AXI_ADDR_WIDTH(AW), .COL_WIDTH(CW), .BYTE_OFFSET_WIDTH(BOW),
        .BEAT_BO(BO), .AXI_BEATS_PER_BURST(BPB), .MAX_BURSTS(F_CAP)
    ) u_walk (
        .bank_lsb_i(blsb), .addr_i(r_addr), .rem_i(r_rem),
        .burst_addr_o(w_baddr), .skip_o(w_skip), .keep_o(w_keep), .left_o(w_left),
        .beats_o(w_beats), .last_o(w_last), .nrec_o(w_nrec)
    );

    rec_chk #(.AW(AW), .LB(LB), .LEFT_W(LEFT_W), .BO(BO), .BUB(BUB), .CAP(F_CAP)) c_walk (
        .en(F_WALK && aresetn && !r_done), .addr(r_addr), .rem(r_rem), .baddr(w_baddr), .skip(w_skip),
        .keep(w_keep), .left(w_left), .beats(w_beats), .last(w_last), .nrec(w_nrec), .sh(csh));

    initial assume (!aresetn);
    always @(posedge aclk) begin
        if (!aresetn) begin
            r_addr <= A0; r_rem <= L; r_cov <= 9'd0; r_k <= 9'd0; r_nrec0 <= 9'd0; r_done <= 1'b0;
        end else if (!r_done) begin
            r_addr <= r_addr + (AW'(w_beats) << BO);
            r_rem  <= r_rem - w_beats;
            r_cov  <= r_cov + w_beats;
            r_k    <= r_k + 9'd1;
            if (r_k == 9'd0) r_nrec0 <= w_nrec;
            r_done <= w_last;
        end
    end

    always @(posedge aclk) if (F_WALK && aresetn) begin
        // the walk's invariant: what is covered is exactly A0 .. r_addr - 1
        assert ({4'b0, r_cov} + {4'b0, r_rem} == {4'b0, L});
        assert (r_addr == AW'({1'b0, A0} + ({4'b0, r_cov} << BO)));   // wraps only at the 4 KB end, when done
        if (!r_done) begin
            assert (r_rem != 9'd0);
            if (r_k != 9'd0 && F_CAP == 0) assert (w_nrec == r_nrec0 - r_k);
        end else begin
            assert (r_cov == L);                       // exactly tiled
            if (F_CAP == 0) assert (r_k == r_nrec0);   // in nrec(first) records
            else            assert (r_k >= r_nrec0);   // a cap only adds records
        end
    end

    // COVERS: a burst-unaligned start whose first record is cut by a chunk
    // end (BUG-010 class at a page cross); a 256-beat transfer completing;
    // an interleaved chunk (bank_lsb below COL_WIDTH) cutting a record.
    always @(posedge aclk) if (F_WALK && aresetn) begin
        cover (!r_done && r_k == 9'd0 && w_skip != 0 && !w_last && w_keep == 2'd3);
        if (F_CAP == 0) cover (r_done && L == 9'd256 && r_k == 9'd17);
        // a cap cuts a record inside its chunk (neither the chunk end nor the transfer end)
        if (F_CAP != 0) cover (!r_done && !w_last && (w_left == LEFT_W'(F_CAP)) && blsb >= 5'd4
                               && (((({1'b0, r_addr} + ({4'b0, w_beats} << BO)) & 13'h1F)) != 13'd0));
        cover (!r_done && r_k == 9'd2 && blsb == 5'd2 && !w_last);
        cover (r_done && r_k == 9'd3 && A0[2:1] != 2'd0 && blsb >= 5'd4);
    end
endmodule

// The byte arithmetic of one record (13-bit, so the 4 KB end is representable),
// one assertion per rule so a failure names the rule.
module rec_chk #(
    parameter int AW = 12, parameter int LB = 2, parameter int LEFT_W = 7,
    parameter int BO = 1, parameter int BUB = 8, parameter int CAP = 0
) (
    input logic              en,
    input logic [AW-1:0]     addr,
    input logic [8:0]        rem,
    input logic [AW-1:0]     baddr,
    input logic [LB-1:0]     skip,
    input logic [LB-1:0]     keep,
    input logic [LEFT_W-1:0] left,
    input logic [8:0]        beats,
    input logic              last,
    input logic [8:0]        nrec,
    input logic [4:0]        sh
);
    wire [12:0] s      = {1'b0, addr};
    wire [12:0] e      = s + ({4'b0, beats} << BO) - 13'd1;   // record's last byte
    wire [12:0] eall   = s + ({4'b0, rem}   << BO) - 13'd1;   // transfer's last byte
    wire [12:0] cbytes = 13'd1 << sh;
    wire [12:0] bmask  = 13'(BUB - 1);
    always_comb if (en) begin
        assert (beats >= 9'd1 && beats <= rem);                         // 1..rem beats
        assert ((s >> sh) == (e >> sh));                                // one chunk
        assert (last == (beats == rem));                                // last = holds the last beat
        // maximal: ends the chunk, or (under a cap) holds CAP bursts
        assert (last || (((e + 13'd1) & (cbytes - 13'd1)) == 13'd0)
                     || ((CAP != 0) && ({6'b0, left} == 13'(CAP))));
        assert ({1'b0, baddr} == (s & ~bmask));                          // burst-aligned
        assert ({11'b0, skip} == ((s & bmask) >> BO));                   // skip
        assert ({11'b0, keep} == ((e & bmask) >> BO));                   // keep
        assert ({6'b0, left} == ((e >> 3) - (s >> 3) + 13'd1));          // bursts covered
        assert (left >= 7'd1 && {6'b0, left} <= (cbytes >> 3));          // 1..bursts per chunk
        assert ({4'b0, nrec} == ((eall >> sh) - (s >> sh) + 13'd1));     // chunks spanned
        // CAP: no record exceeds the length cap (MC-043 width ruling)
        if (CAP != 0) assert ({6'b0, left} <= 13'(CAP));
    end
endmodule

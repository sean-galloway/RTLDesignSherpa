// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_rec_page_split
// Purpose: The page-split arithmetic of the MC-043 record intakes
//          (common-ip/docs/mc_record_store.md sections 1, 2.3, 2.4). Given the
//          next requested beat of an INCR transfer and the beats still to
//          cover, it describes the record that starts there: the part of the
//          transfer inside one page chunk, the span over which the address
//          map's (bank, row) is constant, 2^min(bank_lsb, COL_WIDTH) device
//          words (mc_addr_mapper layout [col_lo(bank_lsb) | bank | col_hi |
//          row]). Row-major (bank_lsb == COL_WIDTH): the chunk is the page.
//
//          Outputs, per record:
//            burst_addr_o  the record's first DRAM burst, burst-ALIGNED (the
//                          column the store issues; BUG-010 was a beat-aligned
//                          column that straddled two DRAM bursts)
//            skip_o        index of the first requested beat in that burst
//            keep_o        index of the last requested beat in the last burst
//            left_o        DRAM bursts the record covers
//            beats_o       requested beats in the record
//            last_o        the record ends the transfer
//            nrec_o        chunks spanned from here to the transfer end, this
//                          one included: the records still to come when no
//                          length cap applies (MAX_BURSTS 0). Under a cap a
//                          chunk may hold more than one record and nrec_o
//                          undercounts; no intake reads it (the write CAM
//                          counts an AW's records itself)
//
//          Combinational. Every shift by the quasi-static bank_lsb CSR is a
//          constant slice per legal position under a one-hot select, as in
//          mc_addr_mapper (vault/handbook/design/variable-part-select-is-a-shifter.md).
//
// Parameters:
//   - AXI_ADDR_WIDTH, COL_WIDTH, BYTE_OFFSET_WIDTH: as mc_addr_mapper
//   - BEAT_BO: log2(AXI beat bytes)
//   - AXI_BEATS_PER_BURST: AXI beats per DRAM burst, a power of 2
//   - MAX_BURSTS: the record length cap, DRAM bursts (MC-043, the Micro
//     Architect's width ruling 2026-12-11): a record ends at its chunk end OR
//     after MAX_BURSTS bursts, whichever comes first, so a legal AXI burst
//     longer than the cap is cut into more records. 0 = no cap (the page /
//     chunk rule alone). Any value >= 1; not a power of 2 is fine (the cap
//     counts from the record's first burst, not from an aligned boundary).
// Notes:
//   - Software keeps log2(DRAM burst words) <= bank_lsb, so a DRAM burst never
//     spans two chunks (the mapper's own rule). Below that the outputs are
//     undefined.
//   - addr_i must be AXI-beat aligned; rem_i is 1..256.

`timescale 1ns / 1ps

module mc_rec_page_split #(
    parameter int AXI_ADDR_WIDTH      = 32,
    parameter int COL_WIDTH           = 10,
    parameter int BYTE_OFFSET_WIDTH   = 3,
    parameter int BEAT_BO             = 3,
    parameter int AXI_BEATS_PER_BURST = 4,
    parameter int MAX_BURSTS          = 0,
    // Derived
    parameter int AW     = AXI_ADDR_WIDTH,
    parameter int ABW    = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1,
    parameter int MAXB0  = (2 * AXI_BEATS_PER_BURST - 2 + 256) / AXI_BEATS_PER_BURST,
    parameter int MAXB   = ((MAX_BURSTS > 0) && (MAX_BURSTS < MAXB0)) ? MAX_BURSTS : MAXB0,
    parameter int LEFT_W = $clog2(MAXB + 1)
) (
    input  logic [4:0]        bank_lsb_i,
    input  logic [AW-1:0]     addr_i,
    input  logic [8:0]        rem_i,
    output logic [AW-1:0]     burst_addr_o,
    output logic [ABW-1:0]    skip_o,
    output logic [ABW-1:0]    keep_o,
    output logic [LEFT_W-1:0] left_o,
    output logic [8:0]        beats_o,
    output logic              last_o,
    output logic [8:0]        nrec_o
);

    localparam int CW    = COL_WIDTH;
    localparam int LB    = $clog2(AXI_BEATS_PER_BURST);      // 0 at one beat per burst
    localparam int BUBO  = BEAT_BO + LB;                      // log2(DRAM burst bytes)
    // beat index inside the largest chunk (the page), and one more bit for
    // the "beats to the chunk end" count, never less than the 9-bit rem
    localparam int OFFW  = (CW + BYTE_OFFSET_WIDTH > BEAT_BO) ? (CW + BYTE_OFFSET_WIDTH - BEAT_BO) : 1;
    localparam int CNTW  = (OFFW + 1 > 10) ? (OFFW + 1) : 10;

    // ---- the chunk geometry for the clamped bank_lsb, one-hot selected ------
    logic [5:0] w_blsb;
    always_comb w_blsb = ({1'b0, bank_lsb_i} > 6'(CW)) ? 6'(CW) : {1'b0, bank_lsb_i};

    logic [CNTW-1:0] w_off;       // beat index of addr_i inside its chunk
    logic [CNTW-1:0] w_to_end;    // beats from addr_i to the chunk end
    logic [8:0]      w_nrec;      // chunks spanned by the rem_i beats from addr_i

    logic [CNTW-1:0] w_span_all;  // off + rem - 1: the last beat's index from the chunk base
    assign w_span_all = w_off + CNTW'(rem_i) - CNTW'(1);

    logic [CW:0]     w_sel;
    logic [CNTW-1:0] w_off_at   [CW+1];
    logic [CNTW-1:0] w_end_at   [CW+1];
    logic [8:0]      w_nrec_at  [CW+1];
    for (genvar k = 0; k <= CW; k++) begin : g_pos
        // chunk = 2^(k + BYTE_OFFSET_WIDTH) bytes = 2^CBK beats
        localparam int CBK = (k + BYTE_OFFSET_WIDTH > BEAT_BO) ? (k + BYTE_OFFSET_WIDTH - BEAT_BO) : 0;
        logic [CNTW-1:0] w_beat_idx;
        assign w_beat_idx    = CNTW'(addr_i >> BEAT_BO);
        assign w_sel[k]      = (w_blsb == 6'(k));
        assign w_off_at[k]   = w_sel[k] ? (w_beat_idx & ((CNTW'(1) << CBK) - CNTW'(1))) : '0;
        assign w_end_at[k]   = w_sel[k] ? ((CNTW'(1) << CBK) - (w_beat_idx & ((CNTW'(1) << CBK) - CNTW'(1)))) : '0;
        assign w_nrec_at[k]  = w_sel[k] ? 9'((w_span_all >> CBK) + CNTW'(1)) : '0;
    end

    // One block per output: w_nrec depends on w_off through w_span_all, and a
    // shared block would be one scheduling node -- a false loop to Verilator
    // (vault/handbook/design/always-comb-block-fusion.md).
    always_comb begin
        w_off = '0;
        for (int k = 0; k <= CW; k++) w_off |= w_off_at[k];
    end
    always_comb begin
        w_to_end = '0;
        for (int k = 0; k <= CW; k++) w_to_end |= w_end_at[k];
    end
    always_comb begin
        w_nrec = '0;
        for (int k = 0; k <= CW; k++) w_nrec |= w_nrec_at[k];
    end

    // ---- the record --------------------------------------------------------
    logic            w_last;
    logic [8:0]      w_beats;
    logic [9:0]      w_span;      // skip + beats - 1: last beat index from the burst base
    logic [ABW-1:0]  w_skip;

    // the length cap: beats from addr_i to the end of the record's
    // MAX_BURSTS-th burst (counted from the burst holding addr_i)
    logic [CNTW-1:0] w_to_cap, w_to_stop;
    generate if ((MAX_BURSTS > 0) && (MAX_BURSTS < MAXB0)) begin : g_cap
        assign w_to_cap  = CNTW'(MAX_BURSTS * AXI_BEATS_PER_BURST) - CNTW'(w_skip);
        assign w_to_stop = (w_to_cap < w_to_end) ? w_to_cap : w_to_end;
    end else begin : g_no_cap
        assign w_to_cap  = '0;
        assign w_to_stop = w_to_end;
        wire _unused_cap = &{1'b0, w_to_cap};
    end endgenerate
    assign w_last  = (CNTW'(rem_i) <= w_to_stop);
    assign w_beats = w_last ? rem_i : 9'(w_to_stop);

    generate if (LB > 0) begin : g_multi
        assign w_skip = addr_i[BUBO-1:BEAT_BO];
        assign keep_o = w_span[LB-1:0];
    end else begin : g_single
        assign w_skip = '0;
        assign keep_o = '0;
    end endgenerate

    assign w_span = 10'(w_skip) + 10'(w_beats) - 10'd1;

    assign burst_addr_o = {addr_i[AW-1:BUBO], {BUBO{1'b0}}};
    assign skip_o       = w_skip;
    assign left_o       = LEFT_W'((w_span >> LB) + 10'd1);
    assign beats_o      = w_beats;
    assign last_o       = w_last;
    assign nrec_o       = w_nrec;

endmodule : mc_rec_page_split

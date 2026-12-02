// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: basalt_pkg
// Purpose: basalt's own constants and the burst-shape helpers every unit
//   shares: the access class (PRD D7 / MAS 2.1), the verdict codes the
//   lookup hands the read table, and the per-beat word index of a burst
//   that lies inside one line. The bus and the line are the family's,
//   64 bits and 64 bytes (HAS Table 5.1), so a line is 8 beats and the
//   helpers fix the beat and offset widths at 3 and 6.
//
// Documentation: projects/components/cache-ip/basalt-wb-l2/docs/basalt_mas/basalt_mas_index.md
// Subsystem: basalt (cache-ip)
//
// Author: sean galloway
// Created: 2026-12-02

package basalt_pkg;

    localparam int BASALT_BEAT_W = 3;   // 8 beats of 8 bytes per line
    localparam int BASALT_OFF_W  = 6;   // 64-byte line

    // ------------------------------------------------------------------
    // Access class (MAS Table 2.1, as built):
    //   LINE  write-back with an allocate bit, a whole line (a write: every
    //         strobe set) -- allocates on a miss
    //   PART  modifiable, inside one line, full-width INCR or WRAP -- served
    //         from (merged into) a held line, passed through on a miss
    //   EP    everything that completes at the end point: Device
    //         (AxCACHE[1] clear), and every shape that is not one full-width
    //         line-contained burst (narrow, FIXED, line-crossing). Each line
    //         it touches is evicted first, then the burst goes to memory
    //         whole.
    // ------------------------------------------------------------------
    typedef enum logic [1:0] {
        BASALT_CL_LINE = 2'd0,
        BASALT_CL_PART = 2'd1,
        BASALT_CL_EP   = 2'd2
    } basalt_cls_t;

    // Read-table verdicts (the lookup's answer for one read entry)
    typedef enum logic [1:0] {
        BASALT_RV_WAIT = 2'd0,   // park on the wait vector
        BASALT_RV_HIT  = 2'd1,   // a hit job into the entry's hit buffer
        BASALT_RV_FILL = 2'd2,   // an MSHR fills the line; beats forwarded
        BASALT_RV_PASS = 2'd3    // the pass-through read slot serves it
    } basalt_rv_t;

    // ------------------------------------------------------------------
    // MonBus event classes (PktTypePerf, PROTOCOL_CORE) -- PRD D9, MAS 4.1.
    // Codes 0x30 and up: amber's l1_monlite uses 0x00-0x09, jet's monlite
    // 0x10-0x16 and onyx 0x20-0x27, so one tally profile holds all four.
    // cfg_perf_mask indexes code[3:0].
    // ------------------------------------------------------------------
    typedef enum logic [7:0] {
        BASALT_EV_RD_HIT    = 8'h30,   // read HIT:      [25:0] line | [39:32] read-table entry
        BASALT_EV_RD_MISS   = 8'h31,   // read ALLOC:    line | [39:32] MSHR
        BASALT_EV_WR_ALLOC  = 8'h32,   // write ALLOC:   line
        BASALT_EV_WR_MERGE  = 8'h33,   // write HIT:     line | [39:32] beats | [40] whole line (LINE)
        BASALT_EV_PASS      = 8'h34,   // PASS or TAKE:  line | [32] write | [33] end point (walked)
        BASALT_EV_EVICT     = 8'h35,   // walk eviction: line | [32] dirty | [33] by the write slot
        BASALT_EV_FILL      = 8'h36,   // fill AR taken: line | [39:32] ARID
        BASALT_EV_VICTIM    = 8'h37,   // drain BRESP:   line
        BASALT_EV_VICT_ERR  = 8'h38,   // ... not OKAY:  line | [33:32] BRESP
        BASALT_EV_MSHR_FULL = 8'h39,   // wait, no MSHR: line
        BASALT_EV_VICT_FULL = 8'h3A    // wait, no victim entry: line
    } basalt_event_t;

    // house monitor ids: amber 0x00A0, the transport observers 0x00A1,
    // jet 0x00A2, onyx 0x00A3; basalt is 0x00A4
    localparam logic [15:0] BASALT_AGENT_ID = 16'h00A4;
    localparam logic [7:0]  BASALT_UNIT_ID  = 8'h01;

    localparam logic [1:0] BASALT_BURST_FIXED = 2'b00;
    localparam logic [1:0] BASALT_BURST_INCR  = 2'b01;
    localparam logic [1:0] BASALT_BURST_WRAP  = 2'b10;

    localparam logic [1:0] BASALT_RESP_OKAY   = 2'b00;
    localparam logic [1:0] BASALT_RESP_EXOKAY = 2'b01;

    // A full-width burst that stays inside one line: INCR that ends at or
    // before the line's last beat, or WRAP of 2, 4 or 8 beats (whose wrap
    // block lies inside the line). WRAP of 16 full-width beats spans two
    // lines and is not regular.
    function automatic logic f_regular(input logic [BASALT_OFF_W-1:0] off,
                                       input logic [7:0]              len,
                                       input logic [2:0]              size,
                                       input logic [1:0]              burst);
        logic [8:0] last_word;
        last_word = 9'(off[BASALT_OFF_W-1 -: BASALT_BEAT_W]) + 9'(len);
        if (size != 3'd3)
            return 1'b0;
        if (burst == BASALT_BURST_INCR)
            return (last_word <= 9'd7);
        if (burst == BASALT_BURST_WRAP)
            return (len == 8'd1) || (len == 8'd3) || (len == 8'd7);
        return 1'b0;
    endfunction

    // a regular burst of 8 beats covers the whole line (INCR from beat 0,
    // or WRAP 8 from any beat)
    function automatic logic f_whole(input logic [BASALT_OFF_W-1:0] off,
                                     input logic [7:0]              len,
                                     input logic [2:0]              size,
                                     input logic [1:0]              burst);
        return f_regular(off, len, size, burst) && (len == 8'd7);
    endfunction

    // write-back with an allocate bit (PRD D7): [1] and [0] set, [3:2] not 0
    function automatic logic f_wb_alloc(input logic [3:0] cache);
        return cache[1] && cache[0] && (cache[3] || cache[2]);
    endfunction

    // the wrap mask of a regular burst: the beat bits that advance
    function automatic logic [BASALT_BEAT_W-1:0] f_mask(input logic [7:0] len,
                                                        input logic [1:0] burst);
        return (burst == BASALT_BURST_WRAP) ? len[BASALT_BEAT_W-1:0] : 3'b111;
    endfunction

    // the line word of beat k of a regular burst starting at word `start`
    function automatic logic [BASALT_BEAT_W-1:0] f_word(input logic [BASALT_BEAT_W-1:0] start,
                                                        input logic [BASALT_BEAT_W-1:0] mask,
                                                        input logic [BASALT_BEAT_W-1:0] k);
        logic [BASALT_BEAT_W-1:0] nxt;
        nxt = start + k;
        return (start & ~mask) | (nxt & mask);
    endfunction

    // first and last line a burst touches, for a 32-bit address (HAS
    // Table 5.1). INCR may not cross 4 KB, so hi >= lo always.
    localparam int BASALT_AW     = 32;
    localparam int BASALT_LINE_W = BASALT_AW - BASALT_OFF_W;
    function automatic logic [2*BASALT_LINE_W-1:0] f_span(input logic [BASALT_AW-1:0] addr,
                                                          input logic [7:0]           len,
                                                          input logic [2:0]           size,
                                                          input logic [1:0]           burst);
        logic [BASALT_AW-1:0] blk, base, last;
        blk = (32'(len) + 32'd1) << size;
        if (burst == BASALT_BURST_FIXED) begin
            base = addr;
            last = addr;
        end else if (burst == BASALT_BURST_WRAP) begin
            base = addr & ~(blk - BASALT_AW'(1));
            last = base + blk - BASALT_AW'(1);
        end else begin
            base = addr & ~((BASALT_AW'(1) << size) - BASALT_AW'(1));
            last = base + blk - BASALT_AW'(1);
        end
        return {base[BASALT_AW-1:BASALT_OFF_W], last[BASALT_AW-1:BASALT_OFF_W]};
    endfunction

endpackage : basalt_pkg

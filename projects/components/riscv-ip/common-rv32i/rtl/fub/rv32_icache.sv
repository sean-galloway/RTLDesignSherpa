// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: rv32_icache
// Purpose: peregrine's instruction cache (PRD §4.5, P9): direct-mapped,
//          read-only, blocking, one AXI4 read master.  This is the slot a
//          cache-ip I$ would replace; it carries no dirty state, no
//          coherence and no snoop port.
//
//          Fetch contract (the core's registered-read imem contract):
//          - The PC after this edge is fetch_addr_next_nw, or fetch_addr
//            when hold is high; fetch_rdata is the word at fetch_addr (the
//            PC) in the next cycle.
//          - stall is high whenever fetch_rdata is not the word at
//            fetch_addr: a miss, a refill, the replay cycle after a refill,
//            and an invalidate.  The core holds (its mem_wait, the hold
//            input) while stalled.
//          - Hit test on the registered PC: its set's valid bit (flops)
//            and a tag read one edge earlier with the data (TASK-001 stage
//            7), so the hit is a compare of two flops and the tag RAM's
//            read is off the stall -> mem_wait -> pipeline-enable path.
//          - Read timing (TASK-001 stage 7): the data, word-select and tag
//            registers read at fetch_addr_next_nw (the next PC as if the
//            core were not held) with hold (the core's mem_wait) as their
//            enable: a held core keeps the PC, and the registers keep the
//            PC's word.  The one exception is a refill, which writes under
//            a held output: the replay cycle reads at fetch_addr (the PC)
//            unconditionally.  mem_wait thus reaches the RAMs only as an
//            enable, not through the address.
//
//          FETCH_W = 2 (gyrfalcon's fetch pair, its PRD G12): fetch_rdata
//          is the 8-byte-aligned pair holding fetch_addr, slot 0 the word
//          at {fetch_addr[31:3], 3'b000}.  A pair never crosses a beat
//          (AXI_DW must be 64) or a line, so the hit test, the refill, the
//          fault and the invalidate are FETCH_W = 1's unchanged; only the
//          word select goes.  Which slots are live is the fetch unit's
//          business.
//
//          PC_FREE = 1 (gyrfalcon's per-port stalls, its TASK-001 stage 5):
//          the core does not hold while the cache stalls.  Its PC keeps the
//          fetch address when nothing is taken and moves on a redirect, so
//          the PC after an edge is always fetch_addr_next_nw (hold is the
//          core's own, mem_wait-style, hold).  The read registers then read
//          at fetch_addr_next_nw every unheld cycle, the replay cycle
//          included: if the PC moves during the replay, the next hit test is
//          against the new PC's tag, not the refilled line's.  A read in the
//          last beat's cycle returns the old tag and is replaced by the
//          replay's.  PC_FREE = 0 is peregrine's contract, unchanged.
//
//          Miss: one INCR burst of the whole line from its first beat
//          (LINE_BYTES / (AXI_DW/8) beats, no critical-word-first), each
//          beat written to the data RAM; the last beat writes the tag and
//          sets valid; one replay cycle re-reads the PC's word; then the
//          hit test passes.
//
//          Invalidate (fence.i, PRD P10): inv_req is a level; it is taken
//          when no refill is in flight.  That cycle clears every valid bit
//          and pulses inv_ack.  It wins over a miss starting the same cycle.
//
//          Fetch fault (TASK-005, the instruction access fault): a refill
//          with any R beat answered SLVERR / DECERR (RRESP[1]) does not
//          install the line (the beats land in the data RAM, so the set's
//          valid bit is cleared: the line it held was overwritten) and
//          ends in S_FAULT instead of the replay.
//          S_FAULT presents fetch_fault with stall low for every fetch from
//          the failed line, held or not, so the core takes the faulted
//          fetch into IF/ID whenever it is ready, and a sequential fetch
//          behind it in the same line faults without another refill.  The
//          fault is a property of that one refill: the first fetch outside
//          the line (one stall cycle) or an invalidate returns to S_IDLE,
//          and a later fetch from the line refills it again.  fetch_rdata
//          is not meaningful with fetch_fault (the core discards it).
//
// Documentation: projects/components/riscv-ip/peregrine-rv32im/PRD.md
// Subsystem: riscv-ip/common-rv32i
//
// Author: sean galloway
// Created: 2026-11-24
//
// Parameters:
//   - FETCH_W: words per fetch, 1 (default; peregrine, the logic is the
//     pre-move peregrine_icache's) or 2 (the pair, above; AXI_DW = 64).
//   - SIZE_BYTES: capacity, a power of two (PRD P9: 4096).
//   - LINE_BYTES: line size, a power of two, >= AXI_DW/8 (PRD P9: 64).
//   - AXI_DW: fabric data width, 32 or 64.
//   - AXI_IW: AXI id width; the I$ always uses id 0.
//   - PC_FREE: 0 (default; peregrine, the core holds on stall) or 1 (the
//     core's PC moves while the cache stalls; above).
//
// Notes:
//   - The data and tag RAMs have no reset; the valid bits do, and a hit
//     reads a tag only under its valid bit.
//   - An error R beat (RRESP[1]) fails the refill (fetch fault, above);
//     RRESP[0] is not read.
//
// Related Modules:
//   - peregrine_top (fetch side, fence.i sequence)
//   - rv32_axi4_arb (the refill master is its port 0)
//   - gyrfalcon's front end, FETCH_W = 2 (gyrfalcon-rv32ima TASK-001)
//
// Test:
//   - projects/components/riscv-ip/peregrine-rv32im/dv/tests/test_rv32_icache.py

`timescale 1ns / 1ps

`include "reset_defs.svh"

module rv32_icache #(
    parameter int FETCH_W    = 1,
    parameter int SIZE_BYTES = 4096,
    parameter int LINE_BYTES = 64,
    parameter int AXI_DW     = 64,
    parameter int AXI_IW     = 4,
    parameter bit PC_FREE    = 1'b0
) (
    input  logic                clk,
    input  logic                rst_n,
    // Fetch side
    input  logic [31:0]         fetch_addr,       // the PC (registered in the core)
    input  logic [31:0]         fetch_addr_next_nw, // the next PC if not held
    input  logic                hold,             // the core holds (mem_wait)
    output logic [FETCH_W-1:0][31:0] fetch_rdata,
    output logic                fetch_fault,      // the fetch's refill failed (TASK-005)
    output logic                stall,
    // Invalidate (fence.i)
    input  logic                inv_req,
    output logic                inv_ack,
    // AXI4 read master (refill)
    output logic [AXI_IW-1:0]   m_axi_arid,
    output logic [31:0]         m_axi_araddr,
    output logic [7:0]          m_axi_arlen,
    output logic [2:0]          m_axi_arsize,
    output logic [1:0]          m_axi_arburst,
    output logic                m_axi_arvalid,
    input  logic                m_axi_arready,
    input  logic [AXI_IW-1:0]   m_axi_rid,
    input  logic [AXI_DW-1:0]   m_axi_rdata,
    input  logic [1:0]          m_axi_rresp,
    input  logic                m_axi_rlast,
    input  logic                m_axi_rvalid,
    output logic                m_axi_rready
);

    localparam int BEAT_BYTES  = AXI_DW / 8;
    localparam int SETS        = SIZE_BYTES / LINE_BYTES;
    localparam int BEATS       = LINE_BYTES / BEAT_BYTES;
    localparam int OFF_W       = $clog2(LINE_BYTES);
    localparam int IDX_W       = $clog2(SETS);
    localparam int BEAT_W      = (BEATS > 1) ? $clog2(BEATS) : 1;
    localparam int BOFF_W      = $clog2(BEAT_BYTES);
    localparam int TAG_W       = 32 - OFF_W - IDX_W;
    localparam int RAM_AW      = IDX_W + BEAT_W;
    localparam int WORDS_BEAT  = BEAT_BYTES / 4;
    localparam int WSEL_W      = (WORDS_BEAT > 1) ? $clog2(WORDS_BEAT) : 1;
    localparam logic [1:0] BURST_INCR = 2'b01;

    initial begin
        if ((SIZE_BYTES & (SIZE_BYTES - 1)) != 0)
            $error("rv32_icache: SIZE_BYTES must be a power of two");
        if ((LINE_BYTES & (LINE_BYTES - 1)) != 0 || LINE_BYTES < BEAT_BYTES)
            $error("rv32_icache: LINE_BYTES must be a power of two >= AXI_DW/8");
        if (AXI_DW != 32 && AXI_DW != 64)
            $error("rv32_icache: AXI_DW must be 32 or 64");
        if (FETCH_W != 1 && !(FETCH_W == 2 && AXI_DW == 64))
            $error("rv32_icache: FETCH_W must be 1, or 2 with AXI_DW = 64");
    end

    typedef enum logic [2:0] {
        S_IDLE   = 3'd0,
        S_AR     = 3'd1,
        S_FILL   = 3'd2,
        S_REPLAY = 3'd3,
        S_FAULT  = 3'd4     // the last refill failed (TASK-005)
    } state_e;

    state_e r_state, w_state_d;
    logic   w_replay;
    assign  w_replay = (r_state == S_REPLAY);

    // -----------------------------------------------------------------
    // Storage
    // -----------------------------------------------------------------
    (* ram_style = "block" *)
    logic [AXI_DW-1:0] r_data [1 << RAM_AW];
    (* ram_style = "distributed" *)
    /* synthesis ramstyle = "MLAB" */
    logic [TAG_W-1:0]  r_tag  [SETS];
    logic [SETS-1:0]   r_valid;

    // -----------------------------------------------------------------
    // Hit test on the registered PC
    // -----------------------------------------------------------------
    logic [IDX_W-1:0] w_idx;
    logic [TAG_W-1:0] w_tag;
    logic             w_hit;
    logic [31:0]      w_rd_pc;        // the read address of the read registers
    logic             w_rd_en;        // their enable
    logic [IDX_W-1:0] w_idx_next;
    logic [TAG_W-1:0] r_tag_q;        // r_tag[PC's set], read with the data

    assign w_idx      = fetch_addr[OFF_W +: IDX_W];
    assign w_tag      = fetch_addr[31 -: TAG_W];
    assign w_hit      = (r_state == S_IDLE) & r_valid[w_idx] & (r_tag_q == w_tag);

    logic w_inv_take;
    logic w_miss_start;
    logic w_fault_line;     // S_FAULT, and the PC is in the failed line
    logic [IDX_W-1:0]  r_fill_idx;   // the refill's line (sequencer below)
    logic [TAG_W-1:0]  r_fill_tag;

    // Both compares are of flops (the PC and the refill's line registers),
    // like the hit's.
    assign w_fault_line = (r_state == S_FAULT) &
                          (fetch_addr[31:OFF_W] == {r_fill_tag, r_fill_idx});
    assign w_inv_take   = ((r_state == S_IDLE) | (r_state == S_FAULT)) & inv_req;
    assign w_miss_start = (r_state == S_IDLE) & ~inv_req & ~w_hit;

    assign stall       = ~(w_hit | w_fault_line) | w_inv_take;
    assign fetch_fault = w_fault_line & ~w_inv_take;   // only with stall low
    assign inv_ack     = w_inv_take;

    // -----------------------------------------------------------------
    // Refill sequencer
    // -----------------------------------------------------------------
    logic [BEAT_W-1:0] r_fill_beat;
    logic              r_fill_err;     // a beat of this refill was an error
    logic              w_beat;
    logic              w_fill_bad;     // the refill ending now failed

    assign w_beat     = (r_state == S_FILL) & m_axi_rvalid;
    assign w_fill_bad = r_fill_err | m_axi_rresp[1];

    always_comb begin
        w_state_d = r_state;
        unique case (r_state)
            S_IDLE:   if (w_miss_start)                 w_state_d = S_AR;
            S_AR:     if (m_axi_arready)                w_state_d = S_FILL;
            S_FILL:   if (w_beat && m_axi_rlast)        w_state_d = w_fill_bad ? S_FAULT
                                                                                : S_REPLAY;
            S_REPLAY:                                   w_state_d = S_IDLE;
            // leave on an invalidate, or once the fetch is outside the line
            S_FAULT:  if (inv_req || !w_fault_line)     w_state_d = S_IDLE;
            default:                                    w_state_d = S_IDLE;
        endcase
    end

    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_state     <= S_IDLE;
            r_valid     <= '0;
            r_fill_idx  <= '0;
            r_fill_tag  <= '0;
            r_fill_beat <= '0;
            r_fill_err  <= 1'b0;
        end else begin
            r_state <= w_state_d;
            if (w_inv_take) begin
                r_valid <= '0;
            end else if (w_beat && m_axi_rlast) begin
                // a failed refill also clears the set: its beats have
                // already overwritten whatever line the set held
                r_valid[r_fill_idx] <= ~w_fill_bad;
            end
            if (w_miss_start) begin
                r_fill_idx  <= w_idx;
                r_fill_tag  <= w_tag;
                r_fill_beat <= '0;
                r_fill_err  <= 1'b0;
            end else if (w_beat) begin
                r_fill_beat <= r_fill_beat + 1'b1;
                if (m_axi_rresp[1]) r_fill_err <= 1'b1;
            end
        end
    )

    // The tag is written with the last beat, together with its valid bit.
    // Its read (with the data's, below) happens only while the core is not
    // held, or in the replay cycle, after the write: never in the last
    // beat's cycle, when the core is held for the refill.
    if (PC_FREE) begin : g_pc_free
        assign w_rd_pc = hold ? fetch_addr : fetch_addr_next_nw;
        assign w_rd_en = 1'b1;
        logic w_unused_free;
        assign w_unused_free = &{1'b0, w_replay};   // read at the next PC regardless
    end else begin : g_pc_held
        assign w_rd_pc = w_replay ? fetch_addr : fetch_addr_next_nw;
        assign w_rd_en = ~hold | w_replay;
    end
    assign w_idx_next = w_rd_pc[OFF_W +: IDX_W];

    always_ff @(posedge clk) begin
        if (w_beat && m_axi_rlast) begin
            r_tag[r_fill_idx] <= r_fill_tag;
        end
        if (w_rd_en) begin
            r_tag_q <= r_tag[w_idx_next];
        end
    end

    // -----------------------------------------------------------------
    // Data RAM: one write port (refill), one sync read port (fetch)
    // -----------------------------------------------------------------
    logic [RAM_AW-1:0] w_wr_addr;
    logic [RAM_AW-1:0] w_rd_addr;
    logic [AXI_DW-1:0] r_rd_beat;
    logic [WSEL_W-1:0] r_rd_wsel;

    assign w_wr_addr = {r_fill_idx, r_fill_beat};
    if (BEATS > 1) begin : g_rd_beats
        assign w_rd_addr = {w_rd_pc[OFF_W +: IDX_W], w_rd_pc[BOFF_W +: BEAT_W]};
    end else begin : g_rd_one
        assign w_rd_addr = {w_rd_pc[OFF_W +: IDX_W], 1'b0};
    end

    always_ff @(posedge clk) begin
        if (w_beat) begin
            r_data[w_wr_addr] <= m_axi_rdata;
        end
        if (w_rd_en) begin
            r_rd_beat <= r_data[w_rd_addr];
        end
    end

    if (FETCH_W == 2) begin : g_pair
        // the beat is the pair: no word select (PC bit 2 is not read)
        assign r_rd_wsel   = '0;
        assign fetch_rdata = r_rd_beat;
        logic w_unused_pair;
        assign w_unused_pair = &{1'b0, w_rd_pc[2]};
    end else if (WORDS_BEAT > 1) begin : g_wsel
        always_ff @(posedge clk) begin
            if (w_rd_en) begin
                r_rd_wsel <= w_rd_pc[2 +: WSEL_W];
            end
        end
        assign fetch_rdata = r_rd_beat[r_rd_wsel * 32 +: 32];
    end else begin : g_nowsel
        assign r_rd_wsel   = '0;
        assign fetch_rdata = r_rd_beat[31:0];
    end

    // -----------------------------------------------------------------
    // AXI4 read master
    // -----------------------------------------------------------------
    assign m_axi_arid    = '0;
    assign m_axi_araddr  = {r_fill_tag, r_fill_idx, {OFF_W{1'b0}}};
    assign m_axi_arlen   = 8'(BEATS - 1);
    assign m_axi_arsize  = 3'($clog2(BEAT_BYTES));
    assign m_axi_arburst = BURST_INCR;
    assign m_axi_arvalid = (r_state == S_AR);
    assign m_axi_rready  = (r_state == S_FILL);

    // Unused: the id (one outstanding burst), the response code (see the
    // header), the PC's low bits.
    logic w_unused;
    assign w_unused = &{1'b0, m_axi_rid, m_axi_rresp[0], fetch_addr[1:0], r_rd_wsel,
                        w_rd_pc[1:0]};

endmodule : rv32_icache

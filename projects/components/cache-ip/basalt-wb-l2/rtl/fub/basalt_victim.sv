// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: basalt_victim
// Purpose: basalt's victim buffer and master write side (MAS 2.7): dirty
//   lines reserved at the verdict that evicts them, copied out of the data
//   array through port B in reservation order, drained oldest first, and
//   released at memory's BRESP; the pass-through write shares the one
//   burst sequencer.
//
// Documentation: projects/components/cache-ip/basalt-wb-l2/docs/basalt_mas/ch02_blocks/07_victim_master_write.md
// Subsystem: basalt (cache-ip)
//
// Author: sean galloway
// Created: 2026-12-02
//==============================================================================
// Module: basalt_victim
//==============================================================================
// Description:
//   Reserve (rsv_*): the controller names a free entry (vic_busy_o clear)
//   and the line, set and way; the entry owns the line (T5) until its
//   release. A ring of entry indices keeps reservation order: the copy
//   engine reads the head-of-uncopied entry's 8 beats through port B (the
//   way select rides the capture cycle), and the sequencer drains the
//   head-of-copied entry. Drains and the pass-through write alternate
//   when both wait. Every burst is AW then its W beats; responses are
//   collected by ID with BREADY high, so up to V drains and the pass
//   write are outstanding (AWID = entry for a drain, V for the pass
//   write). A drain answered with an error is released and reported
//   (ev_vict_err_o), never retried (Chinnakonda §10.13.4).
//   Drain attributes: AWCACHE 1111, AWPROT 000, the rest zero, INCR,
//   full width (MAS 3.2).
// Parameters:
//   V      -- victim entries (VICTIM_DEPTH), 1 to 8
//   AW, IW, UW, DW -- AXI widths (DW = 64); IW must hold V
//   SET_W, WAY_W   -- array geometry
//==============================================================================

`include "reset_defs.svh"

module basalt_victim
    import basalt_pkg::*;
#(
    parameter int V     = 2,
    parameter int AW    = 32,
    parameter int IW    = 8,
    parameter int UW    = 1,
    parameter int DW    = 64,
    parameter int SET_W = 8,
    parameter int WAY_W = 3,
    localparam int VW     = (V > 1) ? $clog2(V) : 1,
    localparam int LINE_W = AW - BASALT_OFF_W,
    localparam int BW     = BASALT_BEAT_W,
    localparam int SW     = DW / 8
) (
    input  logic                 clk,
    input  logic                 rst_n,

    // reserve
    input  logic                 rsv_valid,
    input  logic [VW-1:0]        rsv_idx,
    input  logic [LINE_W-1:0]    rsv_line,
    input  logic [SET_W-1:0]     rsv_set,
    input  logic [WAY_W-1:0]     rsv_way,
    output logic [V-1:0]         vic_busy_o,
    output logic [V-1:0]         vic_copied_o,
    // the entry the copy engine is reading and how many of its beats were
    // presented on port B before this cycle (0 to 8; basalt TASK-004): an
    // allocating write into the victim's way may write any beat below it
    output logic [VW-1:0]        vic_rd_e_o,
    output logic [BW:0]          vic_rd_n_o,
    // the copy engine has nothing reserved ahead (TASK-007): a line reserved
    // this cycle is presented from the next cycle on, beat k at +1+k
    output logic                 vic_cp_idle_o,
    output logic [LINE_W-1:0]    vic_line_o [V],
    output logic [SET_W-1:0]     vic_set_o  [V],
    output logic [WAY_W-1:0]     vic_way_o  [V],

    // data-array port B (registered read)
    output logic [SET_W+BW-1:0]  b_addr,
    output logic [WAY_W-1:0]     b_way,
    input  logic [DW-1:0]        b_rdata,

    // pass-through write: AW fields held while pw_valid, then the W stream
    input  logic                 pw_valid,
    input  logic [AW-1:0]        pw_addr,
    input  logic [7:0]           pw_len,
    input  logic [2:0]           pw_size,
    input  logic [1:0]           pw_burst,
    input  logic [3:0]           pw_cache,
    input  logic [2:0]           pw_prot,
    input  logic [3:0]           pw_qos,
    input  logic [3:0]           pw_region,
    input  logic [UW-1:0]        pw_user,
    output logic                 pw_take,      // the AW is being presented: W follows
    input  logic                 pw_wvalid,
    input  logic [DW-1:0]        pw_wdata,
    input  logic [SW-1:0]        pw_wstrb,
    input  logic                 pw_wlast,
    output logic                 pw_wready,
    output logic                 pw_bvalid,    // one-cycle: memory's BRESP for the pass write
    output logic [1:0]           pw_bresp,

    // master write side (axi4_master_wr's fub port)
    output logic [IW-1:0]        m_awid,
    output logic [AW-1:0]        m_awaddr,
    output logic [7:0]           m_awlen,
    output logic [2:0]           m_awsize,
    output logic [1:0]           m_awburst,
    output logic                 m_awlock,
    output logic [3:0]           m_awcache,
    output logic [2:0]           m_awprot,
    output logic [3:0]           m_awqos,
    output logic [3:0]           m_awregion,
    output logic [UW-1:0]        m_awuser,
    output logic                 m_awvalid,
    input  logic                 m_awready,
    output logic [DW-1:0]        m_wdata,
    output logic [SW-1:0]        m_wstrb,
    output logic                 m_wlast,
    output logic [UW-1:0]        m_wuser,
    output logic                 m_wvalid,
    input  logic                 m_wready,
    input  logic [IW-1:0]        m_bid,
    input  logic [1:0]           m_bresp,
    input  logic                 m_bvalid,
    output logic                 m_bready,

    // events
    output logic                 ev_drain_o,     // a drain's BRESP
    output logic                 ev_vict_err_o,  // ... not OKAY
    output logic [LINE_W-1:0]    ev_line_o,
    output logic [1:0]           ev_bresp_o,
    output logic                 ev_aw_o         // an AW handshake (memory write burst)
);

    logic [V-1:0]      r_busy, r_copied;
    logic [LINE_W-1:0] r_line [V];
    logic [SET_W-1:0]  r_set  [V];
    logic [WAY_W-1:0]  r_way  [V];

    // reservation-order ring: [wr, cp) waiting for the copy, [cp, dr) copied.
    // r_cpp, the copy engine's read pointer, passes an entry when its beat 7
    // is presented, a cycle before r_cp (at that beat's capture), so the
    // next line's beat 0 goes out in the capture cycle: 8 cycles a line, not
    // 9 (basalt TASK-004)
    localparam int PW = VW + 1;
    logic [VW-1:0] r_ring [V];
    logic [PW-1:0] r_wr, r_cp, r_dr, r_cpp;
    function automatic logic [PW-1:0] f_inc(input logic [PW-1:0] p);
        return (32'(p[VW-1:0]) == V - 1) ? {~p[PW-1], VW'(0)} : p + PW'(1);
    endfunction
    wire w_copy_pend  = (r_cpp != r_wr);
    wire w_drain_pend = (r_dr != r_cp);
    wire [VW-1:0] w_cp_e = r_ring[r_cpp[VW-1:0]];
    wire [VW-1:0] w_dr_e = r_ring[r_dr[VW-1:0]];

    assign vic_busy_o    = r_busy;
    assign vic_cp_idle_o = !w_copy_pend;
    assign vic_copied_o = r_copied;
    for (genvar v = 0; v < V; v++) begin : gen_line
        assign vic_line_o[v] = r_line[v];
        assign vic_set_o[v]  = r_set[v];
        assign vic_way_o[v]  = r_way[v];
    end

    // ------------------------------------------------------------------
    // Copy engine: beat k presented at t, captured at t + 1
    // ------------------------------------------------------------------
    logic          r_ce_act;
    logic [BW-1:0] r_ce_k;
    logic          r_ce_cap;
    logic [VW-1:0] r_ce_cap_e;
    logic [BW-1:0] r_ce_cap_k;
    // present beats 0..7 of the read pointer's entry, back to back across
    // lines: the read pointer advances as beat 7 goes out
    wire           w_ce_go    = w_copy_pend;
    assign b_addr = {r_set[w_cp_e], r_ce_act ? r_ce_k : BW'(0)};
    assign b_way  = r_way[r_ce_cap_e];
    // beats 0 .. r_ce_k-1 of the entry went out on earlier cycles; in the
    // capture cycle after beat 7 all 8 have (r_copied follows a cycle later)
    assign vic_rd_e_o = r_ce_act ? w_cp_e : r_ce_cap_e;
    assign vic_rd_n_o = r_ce_act ? {1'b0, r_ce_k}
                      : (r_ce_cap && (r_ce_cap_k == BW'(7))) ? (BW+1)'(8) : '0;

`ifdef XILINX
    (* ram_style = "distributed" *)
`endif
    logic [DW-1:0] vram [(1 << VW) * 8];
    always_ff @(posedge clk) begin
        if (r_ce_cap)
            vram[{r_ce_cap_e, r_ce_cap_k}] <= b_rdata;
    end

    // ------------------------------------------------------------------
    // Sequencer: an AW stage and a W stage with one burst queued between
    // (basalt TASK-004). The next burst's AW goes out while the current
    // burst's W beats run, so drains stream at 8 cycles a line, W in AW
    // order. r_sq is the AW stage (IDLE / AW); r_wq_* the W queue: [0] the
    // burst whose beats are on W, [1] the one after it.
    // ------------------------------------------------------------------
    typedef enum logic [1:0] {SQ_IDLE = 2'd0, SQ_AW = 2'd1} sq_t;
    sq_t           r_sq;
    logic          r_sq_pass;      // the AW stage's burst is the pass write
    logic [VW-1:0] r_sq_e;
    logic          r_sq_turn;      // 1: the pass write goes first next tie
    logic [1:0]    r_wq_v;
    logic [1:0]    r_wq_pass;
    logic [VW-1:0] r_wq_e [2];
    logic [BW-1:0] r_w_k;          // the W stage's beat

    wire w_pick_pass = pw_valid && (!w_drain_pend || r_sq_turn);
    wire w_pick_vic  = w_drain_pend && !w_pick_pass;

    // an AW is offered only when the W queue has a free place for it
    assign m_awvalid  = (r_sq == SQ_AW) && !r_wq_v[1];
    assign m_awid     = r_sq_pass ? IW'(V) : IW'(r_sq_e);
    assign m_awaddr   = r_sq_pass ? pw_addr   : {r_line[r_sq_e], BASALT_OFF_W'(0)};
    assign m_awlen    = r_sq_pass ? pw_len    : 8'd7;
    assign m_awsize   = r_sq_pass ? pw_size   : 3'd3;
    assign m_awburst  = r_sq_pass ? pw_burst  : BASALT_BURST_INCR;
    assign m_awlock   = 1'b0;
    assign m_awcache  = r_sq_pass ? pw_cache  : 4'b1111;
    assign m_awprot   = r_sq_pass ? pw_prot   : 3'b000;
    assign m_awqos    = r_sq_pass ? pw_qos    : 4'b0000;
    assign m_awregion = r_sq_pass ? pw_region : 4'b0000;
    assign m_awuser   = r_sq_pass ? pw_user   : '0;
    wire   w_aw_hs    = m_awvalid && m_awready;
    assign pw_take    = w_aw_hs && r_sq_pass;

    assign m_wvalid  = r_wq_v[0] && (r_wq_pass[0] ? pw_wvalid : 1'b1);
    assign m_wdata   = r_wq_pass[0] ? pw_wdata : vram[{r_wq_e[0], r_w_k}];
    assign m_wstrb   = r_wq_pass[0] ? pw_wstrb : '1;
    assign m_wlast   = r_wq_pass[0] ? pw_wlast : (r_w_k == BW'(7));
    assign m_wuser   = '0;
    assign pw_wready = r_wq_v[0] && r_wq_pass[0] && m_wready;
    wire   w_w_hs    = m_wvalid && m_wready;
    wire   w_w_done  = w_w_hs && m_wlast;

    assign m_bready  = 1'b1;
    wire   w_b_vic   = m_bvalid && (32'(m_bid) < V);
    assign pw_bvalid = m_bvalid && (m_bid == IW'(V));
    assign pw_bresp  = (m_bresp == BASALT_RESP_EXOKAY) ? BASALT_RESP_OKAY : m_bresp;
    assign ev_drain_o    = w_b_vic;
    assign ev_vict_err_o = w_b_vic && (m_bresp != BASALT_RESP_OKAY);
    assign ev_line_o     = r_line[m_bid[VW-1:0]];
    assign ev_bresp_o    = m_bresp;
    assign ev_aw_o       = m_awvalid && m_awready;

    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_busy     <= '0;
            r_copied   <= '0;
            r_wr       <= '0;
            r_cp       <= '0;
            r_cpp      <= '0;
            r_dr       <= '0;
            r_ce_act   <= 1'b0;
            r_ce_k     <= '0;
            r_ce_cap   <= 1'b0;
            r_ce_cap_e <= '0;
            r_ce_cap_k <= '0;
            r_sq       <= SQ_IDLE;
            r_sq_pass  <= 1'b0;
            r_sq_e     <= '0;
            r_sq_turn  <= 1'b0;
            r_wq_v     <= '0;
            r_wq_pass  <= '0;
            r_wq_e     <= '{default: '0};
            r_w_k      <= '0;
        end else begin
            if (rsv_valid) begin
                r_busy[rsv_idx]   <= 1'b1;
                r_copied[rsv_idx] <= 1'b0;
                r_wr              <= f_inc(r_wr);
            end

            // copy
            r_ce_cap <= w_ce_go;
            if (w_ce_go) begin
                r_ce_cap_e <= w_cp_e;
                r_ce_cap_k <= r_ce_act ? r_ce_k : '0;
                r_ce_act   <= !(r_ce_act && (r_ce_k == BW'(7)));
                r_ce_k     <= (r_ce_act ? r_ce_k : '0) + BW'(1);
                if (r_ce_act && (r_ce_k == BW'(7)))
                    r_cpp <= f_inc(r_cpp);
            end
            if (r_ce_cap && (r_ce_cap_k == BW'(7))) begin
                r_copied[r_ce_cap_e] <= 1'b1;
                r_cp                 <= f_inc(r_cp);
            end

            // AW stage: pick the next burst when the stage is empty
            if (r_sq == SQ_IDLE) begin
                if (w_pick_pass || w_pick_vic) begin
                    r_sq      <= SQ_AW;
                    r_sq_pass <= w_pick_pass;
                    r_sq_e    <= w_dr_e;
                    if (pw_valid && w_drain_pend)
                        r_sq_turn <= !w_pick_pass;
                    if (w_pick_vic)
                        r_dr <= f_inc(r_dr);
                end
            end else if (w_aw_hs) begin
                r_sq <= SQ_IDLE;
            end

            // W queue: the AW'd burst joins behind the one on W (if any);
            // the head leaves at its WLAST
            if (w_w_hs)
                r_w_k <= w_w_done ? '0 : r_w_k + BW'(1);
            if (w_w_done) begin
                // shift: [1] -> [0]; an AW this cycle lands in [0] or [1]
                r_wq_v[0]    <= r_wq_v[1] || w_aw_hs;
                r_wq_pass[0] <= r_wq_v[1] ? r_wq_pass[1] : r_sq_pass;
                r_wq_e[0]    <= r_wq_v[1] ? r_wq_e[1]    : r_sq_e;
                r_wq_v[1]    <= r_wq_v[1] && w_aw_hs;
                r_wq_pass[1] <= r_sq_pass;
                r_wq_e[1]    <= r_sq_e;
            end else if (w_aw_hs) begin
                if (!r_wq_v[0]) begin
                    r_wq_v[0]    <= 1'b1;
                    r_wq_pass[0] <= r_sq_pass;
                    r_wq_e[0]    <= r_sq_e;
                end else begin
                    r_wq_v[1]    <= 1'b1;
                    r_wq_pass[1] <= r_sq_pass;
                    r_wq_e[1]    <= r_sq_e;
                end
            end

            if (w_b_vic)
                r_busy[m_bid[VW-1:0]] <= 1'b0;
        end
    )

    always_ff @(posedge clk) begin
        if (rsv_valid) begin
            r_line[rsv_idx]          <= rsv_line;
            r_set[rsv_idx]           <= rsv_set;
            r_way[rsv_idx]           <= rsv_way;
            r_ring[r_wr[VW-1:0]]     <= rsv_idx;
        end
    end

endmodule : basalt_victim

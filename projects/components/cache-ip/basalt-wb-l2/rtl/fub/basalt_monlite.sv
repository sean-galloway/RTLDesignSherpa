// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: basalt_monlite
// Purpose:
//   Drop-and-count MonBus observer for basalt (PRD D9, MAS 4.1; basalt
//   TASK-001 step 2). Taps basalt_ctrl's verdict, fill and drain events and
//   emits one 128-bit house-format MonBus packet per event. The observer
//   drives nothing in the measured path: a packet the monbus will not take
//   is dropped and counted, never backpressured. The idiom is onyx_monlite's
//   (two-deep holders per class, round-robin drain, an output queue, the
//   drop report).
//
// Documentation: projects/components/cache-ip/basalt-wb-l2/docs/basalt_mas/ch04_monbus_observation/01_event_map.md
// Subsystem: basalt (cache-ip)
//
// Author: sean galloway
// Created: 2026-12-02
//==============================================================================
// Module: basalt_monlite
//==============================================================================
// Description:
//   Event classes (basalt_pkg, codes 0x30-0x3A; the class index is the
//   code's low nibble). Every payload carries the line in [LINE_W-1:0]:
//     RD_HIT     [39:32] read-table entry
//     RD_MISS    [39:32] MSHR
//     WR_ALLOC   -
//     WR_MERGE   [39:32] beats | [40] whole line (a LINE write hit)
//     PASS       [32] write | [33] end point (TAKE: walked, then whole)
//     EVICT      [32] dirty | [33] by the write slot (else the read slot)
//     FILL       [39:32] ARID
//     VICTIM     -
//     VICT_ERR   [33:32] BRESP
//     MSHR_FULL  -
//     VICT_FULL  -
//   The verdict classes are exclusive (one verdict a cycle); FILL and the
//   drain classes can land with a verdict, so each class has a two-deep
//   holder, and only a class firing into its own full holder loses an
//   event. Drops accumulate in an 8-bit saturating count, re-emitted as
//   PktTypeError / AMBER_EV_DROPPED when nothing waits.
//
//   Masks (the ocelus layers; enables 1 = on, masks bit set = drop):
//     cfg_mon_enable, cfg_perf_enable, cfg_error_enable,
//     cfg_pkt_mask[type], cfg_perf_mask[code[3:0]], cfg_error_mask[code[3:0]]
//   and the content filter: an inclusive address window on the event's
//   line base (disabled = everything; the drop report is never windowed).
//   A masked or filtered event enters no holder and is not counted lost.
//
//   USE_MONITOR=0 ties the observer off (house gen_no_monitor idiom).
// Parameters:
//   ADDR_WIDTH; AGENT_ID / UNIT_ID (basalt_pkg defaults); DROP_CODE (the
//   shared amber drop code); OUT_DEPTH, a power of two >= 2.
//==============================================================================
`timescale 1ns / 1ps
`include "reset_defs.svh"

module basalt_monlite
    import basalt_pkg::*;
    import l1_pkg::*;
    import ocelus_common_pkg::*;
#(
    parameter int          ADDR_WIDTH  = 32,
    parameter logic [15:0] AGENT_ID    = BASALT_AGENT_ID,
    parameter logic [7:0]  UNIT_ID     = BASALT_UNIT_ID,
    parameter logic [7:0]  DROP_CODE   = 8'(AMBER_EV_DROPPED),
    parameter bit          USE_MONITOR = 1'b1,
    parameter int          OUT_DEPTH   = 16,
    localparam int LINE_W = ADDR_WIDTH - BASALT_OFF_W
)(
    input  logic                        clk,
    input  logic                        rst_n,

    // ---- basalt_ctrl taps: the verdict (one a cycle) ----
    input  logic                        evt_rd_hit_i,
    input  logic                        evt_rd_miss_i,
    input  logic                        evt_wr_alloc_i,
    input  logic                        evt_wr_hit_i,      // any write HIT
    input  logic                        evt_pass_i,        // PASS or TAKE
    input  logic                        evt_evict_i,
    input  logic                        evt_mshr_full_i,
    input  logic                        evt_vict_full_i,
    input  logic [LINE_W-1:0]           evt_line_i,
    input  logic [7:0]                  evt_aux_i,         // entry / MSHR / beats
    input  logic                        evt_whole_i,
    input  logic                        evt_write_i,
    input  logic                        evt_ep_i,
    input  logic                        evt_dirty_i,
    // ---- fills and drains ----
    input  logic                        evt_fill_i,
    input  logic [LINE_W-1:0]           evt_fill_line_i,
    input  logic [7:0]                  evt_fill_id_i,
    input  logic                        evt_drain_i,
    input  logic                        evt_vict_err_i,
    input  logic [LINE_W-1:0]           evt_vic_line_i,
    input  logic [1:0]                  evt_vic_bresp_i,

    // ---- configuration ----
    input  logic                        cfg_mon_enable,
    input  logic                        cfg_perf_enable,
    input  logic                        cfg_error_enable,
    input  logic [15:0]                 cfg_pkt_mask,
    input  logic [15:0]                 cfg_perf_mask,
    input  logic [15:0]                 cfg_error_mask,
    input  logic                        cfg_addr_win_enable,
    input  logic [ADDR_WIDTH-1:0]       cfg_addr_win_low,
    input  logic [ADDR_WIDTH-1:0]       cfg_addr_win_high,

    input  monbus_timestamp_t           i_mon_time,

    output logic                        monbus_valid,
    input  logic                        monbus_ready,
    output monitor_packet_t             monbus_packet,
    output monbus_timestamp_t           monbus_timestamp,

    output logic [7:0]                  dropped_count
);

    initial begin
        if ((OUT_DEPTH & (OUT_DEPTH - 1)) != 0 || OUT_DEPTH < 2)
            $error("basalt_monlite: OUT_DEPTH must be a power of two >= 2");
    end

    // ------------------------------------------------------------------
    // Input stage: every tap registered, so the verdict's paths and this
    // observer's window compare, holders and drop count are separate
    // ------------------------------------------------------------------
    logic              r_rd_hit, r_rd_miss, r_wr_alloc, r_wr_hit, r_pass, r_evict,
                       r_mshr_full, r_vict_full, r_fill, r_drain, r_vict_err;
    logic [LINE_W-1:0] r_line, r_fill_line, r_vic_line;
    logic [7:0]        r_aux, r_fill_id;
    logic              r_whole, r_write, r_ep, r_dirty;
    logic [1:0]        r_vic_bresp;
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_rd_hit <= 1'b0; r_rd_miss <= 1'b0; r_wr_alloc <= 1'b0; r_wr_hit <= 1'b0;
            r_pass <= 1'b0; r_evict <= 1'b0; r_mshr_full <= 1'b0; r_vict_full <= 1'b0;
            r_fill <= 1'b0; r_drain <= 1'b0; r_vict_err <= 1'b0;
        end else begin
            r_rd_hit <= evt_rd_hit_i; r_rd_miss <= evt_rd_miss_i; r_wr_alloc <= evt_wr_alloc_i;
            r_wr_hit <= evt_wr_hit_i; r_pass <= evt_pass_i; r_evict <= evt_evict_i;
            r_mshr_full <= evt_mshr_full_i; r_vict_full <= evt_vict_full_i;
            r_fill <= evt_fill_i; r_drain <= evt_drain_i; r_vict_err <= evt_vict_err_i;
        end
    )
    always_ff @(posedge clk) begin
        r_line      <= evt_line_i;
        r_aux       <= evt_aux_i;
        r_whole     <= evt_whole_i;
        r_write     <= evt_write_i;
        r_ep        <= evt_ep_i;
        r_dirty     <= evt_dirty_i;
        r_fill_line <= evt_fill_line_i;
        r_fill_id   <= evt_fill_id_i;
        r_vic_line  <= evt_vic_line_i;
        r_vic_bresp <= evt_vic_bresp_i;
    end

    function automatic logic in_win(input logic [LINE_W-1:0] ln);
        logic [ADDR_WIDTH-1:0] a;
        a = {ln, BASALT_OFF_W'(0)};
        return !cfg_addr_win_enable || ((a >= cfg_addr_win_low) && (a <= cfg_addr_win_high));
    endfunction

    // ------------------------------------------------------------------
    // Classes: index = code[3:0]
    // ------------------------------------------------------------------
    localparam int N_CL = 11;
    localparam int CL_W = $clog2(N_CL);
    logic [63:0] c_data [N_CL];
    logic        c_raw  [N_CL];
    logic        c_win  [N_CL];
    logic        c_fire [N_CL];

    wire w_perf_on = cfg_mon_enable && cfg_perf_enable && !cfg_pkt_mask[PktTypePerf];
    wire w_err_on  = cfg_mon_enable && cfg_error_enable && !cfg_pkt_mask[PktTypeError]
                     && !cfg_error_mask[DROP_CODE[3:0]];

    always_comb begin
        logic [63:0] ln, fl, vl;
        ln = 64'(r_line);
        fl = 64'(r_fill_line);
        vl = 64'(r_vic_line);
        c_data[0]  = ln | (64'(r_aux) << 32);                                   // RD_HIT
        c_data[1]  = ln | (64'(r_aux) << 32);                                   // RD_MISS
        c_data[2]  = ln;                                                        // WR_ALLOC
        c_data[3]  = ln | (64'(r_aux) << 32) | (64'(r_whole) << 40);            // WR_MERGE
        c_data[4]  = ln | (64'(r_write) << 32) | (64'(r_ep) << 33);             // PASS
        c_data[5]  = ln | (64'(r_dirty) << 32) | (64'(r_write) << 33);          // EVICT
        c_data[6]  = fl | (64'(r_fill_id) << 32);                               // FILL
        c_data[7]  = vl;                                                        // VICTIM
        c_data[8]  = vl | (64'(r_vic_bresp) << 32);                             // VICT_ERR
        c_data[9]  = ln;                                                        // MSHR_FULL
        c_data[10] = ln;                                                        // VICT_FULL
        c_raw[0] = r_rd_hit;    c_raw[1] = r_rd_miss;  c_raw[2] = r_wr_alloc;
        c_raw[3] = r_wr_hit;    c_raw[4] = r_pass;     c_raw[5] = r_evict;
        c_raw[6] = r_fill;      c_raw[7] = r_drain;    c_raw[8] = r_vict_err;
        c_raw[9] = r_mshr_full; c_raw[10] = r_vict_full;
        for (int c = 0; c < N_CL; c++)
            c_win[c] = in_win(r_line);
        c_win[6] = in_win(r_fill_line);
        c_win[7] = in_win(r_vic_line);
        c_win[8] = in_win(r_vic_line);
        for (int c = 0; c < N_CL; c++)
            c_fire[c] = c_raw[c] && w_perf_on && !cfg_perf_mask[c] && c_win[c];
    end

    // ------------------------------------------------------------------
    // Per-class holders, two deep; round-robin drain
    // ------------------------------------------------------------------
    logic [1:0]      h_cnt [N_CL];
    logic [63:0]     h_d0  [N_CL];
    logic [63:0]     h_d1  [N_CL];
    logic [CL_W-1:0] r_pick_rr;

    logic            w_pick_vld;
    logic [CL_W-1:0] w_pick;
    always_comb begin
        w_pick_vld = 1'b0;
        w_pick     = '0;
        for (int k = N_CL - 1; k >= 0; k--) begin
            automatic int c = (32'(r_pick_rr) + k) % N_CL;
            if (h_cnt[c] != 2'd0) begin
                w_pick_vld = 1'b1;
                w_pick     = CL_W'(c);
            end
        end
    end

    logic       w_take;
    logic [3:0] w_lost;
    always_comb begin
        w_lost = '0;
        for (int c = 0; c < N_CL; c++)
            if (c_fire[c] && (h_cnt[c] == 2'd2) && !(w_take && (w_pick == CL_W'(c))))
                w_lost = w_lost + 4'd1;
    end

    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_pick_rr <= '0;
            for (int c = 0; c < N_CL; c++) begin
                h_cnt[c] <= '0;
                h_d0[c]  <= '0;
                h_d1[c]  <= '0;
            end
        end else begin
            for (int c = 0; c < N_CL; c++) begin
                automatic logic pop  = w_take && (w_pick == CL_W'(c));
                automatic logic push = c_fire[c] && ((h_cnt[c] != 2'd2) || pop);
                if (pop) h_d0[c] <= h_d1[c];
                if (push) begin
                    if ((h_cnt[c] - 2'(pop)) == 2'd0) h_d0[c] <= c_data[c];
                    else                              h_d1[c] <= c_data[c];
                end
                h_cnt[c] <= h_cnt[c] + 2'(push) - 2'(pop);
            end
            if (w_take) r_pick_rr <= CL_W'((32'(w_pick) + 1) % N_CL);
        end
    )

    // ------------------------------------------------------------------
    // Output queue: one write a cycle, the picked head or the drop report
    // ------------------------------------------------------------------
    localparam int QW  = MONBUS_PKT_WIDTH + MONBUS_TS_WIDTH;
    localparam int OQW = $clog2(OUT_DEPTH);

    logic [QW-1:0] fifo_wdata, fifo_rdata;
    logic          fifo_wr_valid, fifo_wr_ready, fifo_rd_valid, fifo_rd_ready;
    logic [OQW:0]  fifo_count;

    gaxi_fifo_sync #(.DATA_WIDTH(QW), .DEPTH(OUT_DEPTH)) u_out_q (
        .axi_aclk    (clk),
        .axi_aresetn (rst_n),
        .wr_valid    (fifo_wr_valid),
        .wr_ready    (fifo_wr_ready),
        .wr_data     (fifo_wdata),
        .rd_ready    (fifo_rd_ready),
        .count       (fifo_count),
        .rd_valid    (fifo_rd_valid),
        .rd_data     (fifo_rdata)
    );

    logic [OQW:0] r_eff_q;
    wire          w_q_empty = (r_eff_q == '0);
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) r_eff_q <= '0;
        else r_eff_q <= r_eff_q + (OQW+1)'(fifo_wr_valid) - (OQW+1)'(fifo_rd_valid && fifo_rd_ready);
    )

    assign w_take = w_pick_vld && fifo_wr_ready;

    // The cycle's losses are registered (r_lost) and added a cycle later
    // (basalt ISSUE-004: the pick, the per-class lost test and their sum
    // reached the drop count's enable at 75 MHz on the Artix-7 -1). A report
    // waits until no loss is in flight in r_lost; a loss in the report's own
    // cycle lands in r_lost and starts the next count, so none is missed.
    // The count saturates at 0xFF from any value (the sum is taken in 9
    // bits: from 0xF5..0xFD a cycle losing up to 11 events used to wrap).
    logic [7:0] r_dropped;
    logic [3:0] r_lost;
    wire  [8:0] w_drop_sum = 9'(r_dropped) + 9'(r_lost);
    wire w_drop_rpt = w_err_on && (r_dropped != 8'd0) && (r_lost == 4'd0) && !w_pick_vld && w_q_empty
                      && fifo_wr_ready;
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_dropped <= 8'd0;
            r_lost    <= 4'd0;
        end else begin
            r_lost <= w_lost;
            if (w_drop_rpt)          r_dropped <= 8'd0;
            else if (w_drop_sum[8])  r_dropped <= 8'hFF;
            else                     r_dropped <= w_drop_sum[7:0];
        end
    )

    monitor_packet_t w_out_pkt;
    assign w_out_pkt = w_pick_vld
        ? create_monitor_packet(PktTypePerf, PROTOCOL_CORE, {4'h3, 4'(w_pick)}, 9'd0, UNIT_ID, AGENT_ID, h_d0[w_pick])
        : create_monitor_packet(PktTypeError, PROTOCOL_CORE, DROP_CODE, 9'd0, UNIT_ID, AGENT_ID, 64'(r_dropped));
    assign fifo_wr_valid = w_take || w_drop_rpt;
    assign fifo_wdata    = {i_mon_time, w_out_pkt};

    /* verilator lint_off UNUSEDSIGNAL */
    wire w_unused = |fifo_count;
    /* verilator lint_on UNUSEDSIGNAL */

    if (USE_MONITOR) begin : gen_monitor
        assign monbus_valid     = fifo_rd_valid;
        assign monbus_packet    = fifo_rdata[MONBUS_PKT_WIDTH-1:0];
        assign monbus_timestamp = fifo_rdata[QW-1:MONBUS_PKT_WIDTH];
        assign fifo_rd_ready    = monbus_ready;
        assign dropped_count    = r_dropped;
    end else begin : gen_no_monitor
        assign monbus_valid     = 1'b0;
        assign monbus_packet    = '0;
        assign monbus_timestamp = '0;
        assign fifo_rd_ready    = 1'b0;
        assign dropped_count    = 8'd0;
    end

endmodule : basalt_monlite

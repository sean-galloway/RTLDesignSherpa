// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: l1_mon_group_queue
// Purpose:
//   The cycle-group output engine for the cache-ip drop-and-count MonBus
//   observers (l1_monlite and jet_prime_monlite with GROUP_QUEUE=1). Every
//   cycle in which any event class fires is ONE queue entry: the fire mask,
//   each class's payload and the cycle's timestamp. A single write per
//   cycle takes every co-firing class at once, so the intake never loses
//   an event while the queue has room; the head entry is serialized one
//   packet a cycle onto the MonBus, classes in priority order (index 0
//   first, the order the two-intake engine takes them).
//
// Documentation: projects/components/cache-ip/jet-prime-mesi-l1/docs/delta/07_observer_path.md
// Subsystem: cache-ip common-ip
//
// Author: sean galloway
// Created: 2026-12-05

`timescale 1ns / 1ps

`include "reset_defs.svh"
`include "fifo_defs.svh"

//==============================================================================
// Module: l1_mon_group_queue
//==============================================================================
// Description:
//   Why groups and not a packet queue: the observers' classes co-fire (on
//   jet-prime's reference rig, cache 0 on r128k_we64 at depth 16 fired
//   two or more classes in 9,334 of 125,093 cycles in l1_monlite and
//   8,334 in jet_prime_monlite). The two-intake engine writes two events a
//   cycle at most and the second only when its deferral register is
//   free, so 256 (l1) and 3,026 (j7) events a run were lost with the
//   queue not full. A group is one write however many classes fire.
//
//   Storage: each class's payload is stored at its declared width
//   (EV_W[i], the class's event_data is right-aligned and zero above it,
//   so the zero-extended read-back is the same 64 bits) -- the entry is
//   {timestamp, report flag, report count, fire mask, payloads}, kept in
//   gaxi_fifo_sync's distributed memory with the mux read. DEPTH entries
//   are DEPTH busy cycles, not DEPTH packets.
//
//   Serializer: r_done marks the head entry's classes already sent; the
//   lowest index still pending goes into the registered output this cycle
//   (w_out_load: the output is empty or the consumer takes it) and the
//   entry pops with its last class. One packet a cycle per busy cycle,
//   no bubble between entries.
//
//   Loss: a cycle that fires into a full queue loses all of its events
//   (lost_n = the cycle's fire count); otherwise nothing is lost. The
//   parent keeps the lost-event count and asks for the drop report with
//   rpt_push, which it may raise only in a cycle with no class firing and
//   the engine drained (drained = queue and output empty); the report is
//   an entry of its own (report flag set, empty mask) carrying rpt_count.
//
//------------------------------------------------------------------------------
// Parameters:
//------------------------------------------------------------------------------
//   N_CAND:
//     Description: number of event classes, 1..15
//     Type: int
//   EV_W:
//     Description: per-class payload width, one byte per class, class i at
//       [8*i +: 8], each 1..64; bits of ev_data[i] at or above it must be 0
//     Type: logic [8*N_CAND-1:0]
//   DEPTH:
//     Description: queue depth in busy cycles, a power of two >= 2
//     Type: int
//   EV_PTYPE / EV_CODE:
//     Description: each class's packet type (4 bits) and event code (8
//       bits), class i at [4*i +: 4] / [8*i +: 8]. Parameters, not ports:
//       a queued entry is turned into its packet cycles after it fired,
//       and the type and code must be the class's, not whatever the
//       parent drives at drain time
//     Type: logic [4*N_CAND-1:0] / logic [8*N_CAND-1:0]
//   AGENT_ID / UNIT_ID / DROP_CODE / PROTOCOL:
//     Description: the parent observer's packet identity and report code
//     Type: logic / protocol_type_t
//
//------------------------------------------------------------------------------
// Notes:
//   - The queue never stalls the parent and the parent never stalls the
//     observed design: a full queue loses the cycle's events and says so.
//   - No reset on the storage (house memory idiom); the pointers, r_done
//     and the output register reset.
//
//------------------------------------------------------------------------------
// Related Modules:
//   - Instantiated by: l1_monlite, jet_prime_monlite (GROUP_QUEUE=1)
//   - Queue: gaxi_fifo_sync u_grp_q
//   - Package: ocelus_common_pkg
//
//------------------------------------------------------------------------------
// Test:
//   Units: common-ip/dv/tests/test_l1_monlite.py and
//     jet-prime-mesi-l1/dv/tests/test_jet_prime_monlite.py, the gq / gq32
//     cells (model: common-ip/dv/tbclasses/mon_group_queue_model.py)
//   System: projects/fpga-systems/Genesys2/cache-ip/ref/dv/tests/test_ref_harness_axil.py
//     (observer_exact_test: zero loss in both jet-prime caches' observers)
//   Formal: formal/common-ip/l1_mon_group_queue
//
//==============================================================================

module l1_mon_group_queue
    import ocelus_common_pkg::*;
#(
    parameter int                  N_CAND    = 10,
    parameter logic [8*N_CAND-1:0] EV_W      = {N_CAND{8'd64}},
    // per-class packet type and event code, class i at [4*i +: 4] /
    // [8*i +: 8]: constants of the class, so the packet a drained entry
    // becomes cannot depend on anything the parent drives after the cycle
    // the class fired
    parameter logic [4*N_CAND-1:0] EV_PTYPE  = {N_CAND{4'(PktTypePerf)}},
    parameter logic [8*N_CAND-1:0] EV_CODE   = {N_CAND{8'h00}},
    parameter int                  DEPTH     = 32,
    parameter logic [15:0]         AGENT_ID  = 16'h00A0,
    parameter logic [7:0]          UNIT_ID   = 8'h01,
    parameter logic [7:0]          DROP_CODE = 8'h00,
    parameter protocol_type_t      PROTOCOL  = PROTOCOL_CORE,
    localparam int                 IW        = $clog2(N_CAND)
                                               + ((N_CAND == 1) ? 1 : 0)
)(
    input  logic                   clk,
    input  logic                   rst_n,

    // ---- this cycle's events (the parent's candidate table) ----
    input  logic [N_CAND-1:0]      ev_fire,
    input  logic [63:0]            ev_data  [N_CAND],
    input  monbus_timestamp_t      i_mon_time,

    // ---- drop report request (parent's drop-and-count) ----
    input  logic                   rpt_push,
    input  logic [7:0]             rpt_count,

    // ---- status ----
    output logic [3:0]             lost_n,
    output logic                   drained,

    // ---- monitor bus ----
    output logic                   monbus_valid,
    input  logic                   monbus_ready,
    output monitor_packet_t        monbus_packet,
    output monbus_timestamp_t      monbus_timestamp
);

    // ------------------------------------------------------------------
    // Payload layout: class i at [EV_OFF(i) +: EV_W(i)]
    // ------------------------------------------------------------------
    function automatic int f_w(input int i);
        return int'(EV_W[8*i +: 8]);
    endfunction

    function automatic int f_off(input int i);
        int o;
        o = 0;
        for (int k = 0; k < i; k++) begin
            o = o + f_w(k);
        end
        return o;
    endfunction

    localparam int PW = f_off(N_CAND);                // payload bits
    // entry: {ts[63:0], rpt, rpt_count[7:0], mask[N_CAND], payload[PW]}
    localparam int GW = MONBUS_TS_WIDTH + 1 + 8 + N_CAND + PW;
    localparam int AW = $clog2(DEPTH);

    initial begin
        if (N_CAND < 1 || N_CAND > 15)
            $error("l1_mon_group_queue: N_CAND must be 1..15");
        if ((DEPTH & (DEPTH - 1)) != 0 || DEPTH < 2)
            $error("l1_mon_group_queue: DEPTH must be a power of two >= 2");
        for (int i = 0; i < N_CAND; i++) begin
            if (f_w(i) < 1 || f_w(i) > 64)
                $error("l1_mon_group_queue: EV_W[%0d] must be 1..64", i);
        end
    end

    // ------------------------------------------------------------------
    // Intake: one write per busy cycle
    // ------------------------------------------------------------------
    logic [PW-1:0]  w_pay;
    always_comb begin
        w_pay = '0;
        for (int i = 0; i < N_CAND; i++) begin
            for (int b = 0; b < 64; b++) begin
                if (b < f_w(i)) begin
                    w_pay[f_off(i) + b] = ev_data[i][b];
                end
            end
        end
    end

    logic [3:0]     w_fire_n;
    always_comb begin
        w_fire_n = 4'd0;
        for (int i = 0; i < N_CAND; i++) begin
            w_fire_n = w_fire_n + 4'(ev_fire[i]);
        end
    end

    logic           w_q_wr_valid, w_q_wr_ready;
    logic [GW-1:0]  w_q_wr_data;
    logic           w_q_rd_valid, w_q_rd_ready;
    logic [GW-1:0]  w_q_rd_data;
    logic [AW:0]    w_q_count;

    wire  w_any = |ev_fire;

    assign w_q_wr_valid = (w_any & w_q_wr_ready) | rpt_push;
    assign w_q_wr_data  = {i_mon_time, rpt_push, rpt_count, ev_fire, w_pay};
    assign lost_n     = (w_any & ~w_q_wr_ready) ? w_fire_n : 4'd0;

    gaxi_fifo_sync #(
        .MEM_STYLE  (FIFO_SRL),
        .DATA_WIDTH (GW),
        .DEPTH      (DEPTH)
    ) u_grp_q (
        .axi_aclk    (clk),
        .axi_aresetn (rst_n),
        .wr_valid    (w_q_wr_valid),
        .wr_ready    (w_q_wr_ready),
        .wr_data     (w_q_wr_data),
        .rd_ready    (w_q_rd_ready),
        .count       (w_q_count),
        .rd_valid    (w_q_rd_valid),
        .rd_data     (w_q_rd_data)
    );

    // ------------------------------------------------------------------
    // Serializer: the head entry's lowest pending class each cycle
    // ------------------------------------------------------------------
    monbus_timestamp_t  w_h_ts;
    logic               w_h_rpt;
    logic [7:0]         w_h_cnt;
    logic [N_CAND-1:0]  w_h_mask;
    logic [PW-1:0]      w_h_pay;

    assign w_h_ts   = w_q_rd_data[GW-1 -: MONBUS_TS_WIDTH];
    assign w_h_rpt  = w_q_rd_data[PW + N_CAND + 8];
    assign w_h_cnt  = w_q_rd_data[PW + N_CAND +: 8];
    assign w_h_mask = w_q_rd_data[PW +: N_CAND];
    assign w_h_pay  = w_q_rd_data[PW-1:0];

    logic [N_CAND-1:0]  r_done;
    logic               r_out_valid;
    monitor_packet_t    r_out_pkt;
    monbus_timestamp_t  r_out_ts;

    wire [N_CAND-1:0]   w_rem = w_h_mask & ~r_done;

    // lowest set bit of w_rem (index 0 is the highest priority)
    logic [IW-1:0]      w_pick;
    always_comb begin
        w_pick = '0;
        for (int i = N_CAND - 1; i >= 0; i--) begin
            if (w_rem[i]) begin
                w_pick = IW'(i);
            end
        end
    end

    wire [N_CAND-1:0]   w_pick_oh = N_CAND'(1) << w_pick;
    wire                w_last    = w_h_rpt | ((w_rem & ~w_pick_oh) == '0);
    wire                w_out_load = ~r_out_valid | monbus_ready;
    wire                w_emit    = w_q_rd_valid & w_out_load;

    assign w_q_rd_ready = w_emit & w_last;

    // the picked class's 64-bit event_data, zero-extended from its field
    logic [63:0]        w_pick_data;
    always_comb begin
        w_pick_data = '0;
        for (int i = 0; i < N_CAND; i++) begin
            if (w_pick == IW'(i)) begin
                for (int b = 0; b < 64; b++) begin
                    if (b < f_w(i)) begin
                        w_pick_data[b] = w_h_pay[f_off(i) + b];
                    end
                end
            end
        end
    end

    monitor_packet_t    w_pkt;
    assign w_pkt = w_h_rpt
        ? create_monitor_packet(PktTypeError, PROTOCOL, DROP_CODE, 9'd0,
                                UNIT_ID, AGENT_ID, 64'(w_h_cnt))
        : create_monitor_packet(EV_PTYPE[4*w_pick +: 4], PROTOCOL,
                                EV_CODE[8*w_pick +: 8], 9'd0, UNIT_ID,
                                AGENT_ID, w_pick_data);

    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_done      <= '0;
            r_out_valid <= 1'b0;
        end else begin
            if (w_emit) begin
                r_done      <= w_last ? '0 : (r_done | w_pick_oh);
                r_out_valid <= 1'b1;
            end else if (monbus_ready) begin
                r_out_valid <= 1'b0;
            end
        end
    )

    // output payload: loaded only with a beat, no reset needed
    always_ff @(posedge clk) begin
        if (w_emit) begin
            r_out_pkt <= w_pkt;
            r_out_ts  <= w_h_ts;
        end
    end

    assign drained          = ~w_q_rd_valid & ~r_out_valid;
    assign monbus_valid     = r_out_valid;
    assign monbus_packet    = r_out_pkt;
    assign monbus_timestamp = r_out_ts;

    /* verilator lint_off UNUSEDSIGNAL */
    logic unused_q;
    assign unused_q = &{1'b0, w_q_count};
    /* verilator lint_on UNUSEDSIGNAL */

endmodule : l1_mon_group_queue

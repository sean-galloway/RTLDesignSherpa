// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_age_perf_counters
// Purpose: Pool-age performance counters for the per-bank FIFO store
//          (memory-controllers MC-058; the Micro Architect, 2026-12-26): how
//          often more than one queue head sits at age 0, and how often the
//          pick retires out of age order. Live counters that the same snap
//          pulse as mc_perf_counters (PERF_CTRL.snap) copies into read-only
//          shadows and clears, in the same cycle. A core instances it behind
//          its <PRODUCT>_PERF_CNT parameter beside mc_perf_counters.
//
//          The store's age rule gives every entry a distinct age while
//          retirements go oldest first, so exactly one head is at age 0. Each
//          retirement of a head that is not at age 0 leaves the entry at 0
//          where it is and can bring the entry at 1 down beside it. These
//          counters measure that.
//
//          Input: mc_bank_fifo_store.age_evt_o (mc_age_evt_t), one register
//          behind the store's own cycle:
//            ret      a retirement (a bank-queue pop)
//            ret_at0  the popped head's age-0 flag was up
//            heads0   queue heads at age 0, both directions (0 .. 2 * NUM_BANKS)
//
//          Counters (live -> shadow on snap_i; every one saturates):
//            ret         retirements
//            ret_ooo     retirements of a head NOT at age 0 while another head
//                        WAS at age 0: the pick passed over the oldest class
//                        (out of age order)
//            ret_none0   retirements while NO head was at age 0 (see below)
//            ret_h2_0    retirements of a queue whose SECOND record (head2)
//                        was at age 0 too: the queue keeps an aged head
//            cyc_h2_0    cycles with one or more second records at age 0
//                        (two entries of one queue at age 0)
//            ret_tie     retirements of a head at age 0 while two or more
//                        heads were at age 0 (the order among them is the
//                        pick's rotation, not the age)
//            cyc_any0    cycles with one or more heads at age 0
//            cyc_multi0  cycles with two or more heads at age 0
//            heads0_max  most heads at age 0 in any cycle
//
//          Queue depth (the Micro Architect, 2026-12-26), to size the bank
//          queues per direction from what a run actually used:
//            wq_depth_max / rq_depth_max   the deepest any write / read bank
//                        queue got in the window
//            wq_over / rq_over   pushes into a queue that already held
//                        wr_thresh_i / rd_thresh_i entries or more: the
//                        pushes a queue of that depth would have refused
//                        (PERF_QDEPTH_CFG, reset 8 and 8)
//
//          SNAP, as mc_perf_counters: in the snap cycle every shadow takes
//          its live value and every live counter takes this cycle's
//          increment, so no event is lost or counted twice. The events arrive
//          one cycle late, so this block's window edges sit one cycle after
//          mc_perf_counters' command counters; a count does not care.
//
//          ret = (retirements of a head at age 0) + ret_ooo + ret_none0.
//
//          ret_none0. The store's retirement strobe is registered, so the
//          ages step one cycle after a pop. A retirement in the very next
//          cycle sees the flags of before the step: the pool's oldest entry
//          still shows age 1 and no head is flagged. Back-to-back columns
//          (tCCD is one controller cycle at DFI rate 2) put most streaming
//          retirements here. The pick had no age class to honour in that
//          cycle, so these are neither in nor out of order by the flags.
//
// Notes:
//   - No FSM. Every counter is a saturating accumulator with one load term.
//   - Widths are mc_age_perf_stat_t's (mc_common_pkg).

`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_age_perf_counters
    import mc_common_pkg::*;
(
    input  logic               aclk,
    input  logic               aresetn,

    // PERF_CTRL.snap (single-cycle pulse)
    input  logic               snap_i,

    // PERF_QDEPTH_CFG: the queue depth under test, per direction
    input  logic [7:0]         wr_thresh_i,
    input  logic [7:0]         rd_thresh_i,

    // the store's pool-age events (mc_bank_fifo_store.age_evt_o)
    input  mc_age_evt_t        evt_i,

    // shadows (PERF_AGE_* read-only fields)
    output mc_age_perf_stat_t  stat_o
);

    localparam int CNT_W = 32;

    // ---- saturating accumulate: acc + inc, held at all-ones -------------
    function automatic logic [CNT_W-1:0] f_sat(input logic [CNT_W-1:0] acc,
                                               input logic             inc);
        return ((&acc) || !inc) ? acc : acc + CNT_W'(1);
    endfunction

    // ---- event classes ---------------------------------------------------
    logic w_any0, w_multi0, w_ret, w_ooo, w_none0, w_tie, w_rh2, w_ch2;
    assign w_rh2    = evt_i.ret && evt_i.ret_h2_at0;
    assign w_ch2    = evt_i.h2_any0;
    assign w_any0   = (evt_i.heads0 != '0);
    assign w_multi0 = (evt_i.heads0 > 6'd1);
    assign w_ret    = evt_i.ret;
    assign w_ooo    = evt_i.ret && !evt_i.ret_at0 && w_any0;
    assign w_none0  = evt_i.ret && !w_any0;
    assign w_tie    = evt_i.ret && evt_i.ret_at0 && w_multi0;
    logic w_wover, w_rover;
    assign w_wover  = evt_i.wq_push && (8'(evt_i.wq_push_depth) >= wr_thresh_i);
    assign w_rover  = evt_i.rq_push && (8'(evt_i.rq_push_depth) >= rd_thresh_i);

    // ---- live counters ---------------------------------------------------
    logic [CNT_W-1:0] r_ret, r_ooo, r_none0, r_tie, r_any0, r_multi0, r_rh2, r_ch2;
    logic [7:0]       r_max;
    logic [7:0]       w_max_base;
    assign w_max_base = snap_i ? 8'd0 : r_max;
    logic [CNT_W-1:0] r_wover, r_rover;
    logic [7:0]       r_wqd_max, r_rqd_max, w_wqd_base, w_rqd_base;
    assign w_wqd_base = snap_i ? 8'd0 : r_wqd_max;
    assign w_rqd_base = snap_i ? 8'd0 : r_rqd_max;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_ret    <= '0;
            r_ooo    <= '0;
            r_none0  <= '0;
            r_tie    <= '0;
            r_any0   <= '0;
            r_multi0 <= '0;
            r_rh2    <= '0;
            r_ch2    <= '0;
            r_max    <= '0;
            r_wover  <= '0;
            r_rover  <= '0;
            r_wqd_max <= '0;
            r_rqd_max <= '0;
        end else begin
            r_wover  <= f_sat(snap_i ? '0 : r_wover, w_wover);
            r_rover  <= f_sat(snap_i ? '0 : r_rover, w_rover);
            r_wqd_max <= (8'(evt_i.wq_depth) > w_wqd_base) ? 8'(evt_i.wq_depth) : w_wqd_base;
            r_rqd_max <= (8'(evt_i.rq_depth) > w_rqd_base) ? 8'(evt_i.rq_depth) : w_rqd_base;
            r_ret    <= f_sat(snap_i ? '0 : r_ret,    w_ret);
            r_ooo    <= f_sat(snap_i ? '0 : r_ooo,    w_ooo);
            r_none0  <= f_sat(snap_i ? '0 : r_none0,  w_none0);
            r_tie    <= f_sat(snap_i ? '0 : r_tie,    w_tie);
            r_any0   <= f_sat(snap_i ? '0 : r_any0,   w_any0);
            r_multi0 <= f_sat(snap_i ? '0 : r_multi0, w_multi0);
            r_rh2    <= f_sat(snap_i ? '0 : r_rh2,    w_rh2);
            r_ch2    <= f_sat(snap_i ? '0 : r_ch2,    w_ch2);
            r_max    <= (8'(evt_i.heads0) > w_max_base) ? 8'(evt_i.heads0) : w_max_base;
        end
    )

    // ---- shadows ---------------------------------------------------------
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            stat_o <= '0;
        end else if (snap_i) begin
            stat_o.ret        <= r_ret;
            stat_o.ret_ooo    <= r_ooo;
            stat_o.ret_none0  <= r_none0;
            stat_o.ret_tie    <= r_tie;
            stat_o.cyc_any0   <= r_any0;
            stat_o.cyc_multi0 <= r_multi0;
            stat_o.ret_h2_0   <= r_rh2;
            stat_o.cyc_h2_0   <= r_ch2;
            stat_o.heads0_max <= r_max;
            stat_o.wq_depth_max <= r_wqd_max;
            stat_o.rq_depth_max <= r_rqd_max;
            stat_o.wq_over      <= r_wover;
            stat_o.rq_over      <= r_rover;
        end
    )

endmodule : mc_age_perf_counters

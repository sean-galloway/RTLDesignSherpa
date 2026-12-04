// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: basalt_counters
// Purpose: basalt's exact event counters (PRD D9, MAS 4.2), kept whether
//   or not the MonBus observer is built (the onyx_counters precedent), so
//   the DRAM-traffic claim is two counted numbers, not an estimate.
//
// Documentation: projects/components/cache-ip/basalt-wb-l2/docs/basalt_mas/ch04_monbus_observation/02_counters.md
// Subsystem: basalt (cache-ip)
//
// Author: sean galloway
// Created: 2026-12-02
//==============================================================================
// Module: basalt_counters
//==============================================================================
// Parameters:
//   M -- MSHR_COUNT (the occupancy vector's width)
// Notes:
//   - 32-bit counters wrap; occupancy sum is MSHRs busy summed per cycle.
//   - clear_i zeroes every counter in one cycle.
//==============================================================================

`include "reset_defs.svh"

module basalt_counters #(
    parameter int M = 8
) (
    input  logic          clk,
    input  logic          rst_n,
    input  logic          clear_i,

    input  logic          ev_rd_hit_i,
    input  logic          ev_rd_miss_i,
    input  logic          ev_wr_alloc_i,
    input  logic          ev_wr_hit_i,
    input  logic          ev_wr_merge_i,
    input  logic          ev_pass_rd_i,
    input  logic          ev_pass_wr_i,
    input  logic          ev_evict_i,
    input  logic          ev_mem_rd_i,
    input  logic          ev_mem_wr_i,
    input  logic          ev_mshr_full_i,
    input  logic          ev_vict_full_i,
    input  logic          ev_fallback_i,
    input  logic          ev_vict_err_i,
    input  logic [M-1:0]  mshr_busy_i,

    output logic [31:0]   cnt_rd_hit,
    output logic [31:0]   cnt_rd_miss,
    output logic [31:0]   cnt_wr_alloc,
    output logic [31:0]   cnt_wr_hit,
    output logic [31:0]   cnt_wr_merge,
    output logic [31:0]   cnt_pass_rd,
    output logic [31:0]   cnt_pass_wr,
    output logic [31:0]   cnt_evict_dev,
    output logic [31:0]   cnt_mem_rd,
    output logic [31:0]   cnt_mem_wr,
    output logic [31:0]   cnt_mshr_full,
    output logic [31:0]   cnt_vict_full,
    output logic [31:0]   cnt_repl_fallback,
    output logic [31:0]   cnt_vict_err,
    output logic [31:0]   cnt_mshr_occ_sum,
    output logic [31:0]   cnt_mshr_occ_max
);

    localparam int NE = 14;
    // the events, registered before they count (basalt ISSUE-004: the
    // verdict's strobes reached the counters' enables at 75 MHz on the
    // Artix-7 -1); a count lands one cycle after its event
    logic [NE-1:0] w_ev, r_ev;
    assign w_ev = {ev_vict_err_i, ev_fallback_i, ev_vict_full_i, ev_mshr_full_i,
                   ev_mem_wr_i, ev_mem_rd_i, ev_evict_i, ev_pass_wr_i, ev_pass_rd_i,
                   ev_wr_merge_i, ev_wr_hit_i, ev_wr_alloc_i, ev_rd_miss_i, ev_rd_hit_i};

    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) r_ev <= '0;
        else                      r_ev <= clear_i ? '0 : w_ev;
    )

    logic [31:0] r_cnt [NE];
    logic [31:0] r_occ_sum, r_occ_max;

    logic [31:0] w_occ;
    always_comb begin
        w_occ = '0;
        for (int m = 0; m < M; m++)
            w_occ = w_occ + 32'(mshr_busy_i[m]);
    end

    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            for (int i = 0; i < NE; i++) r_cnt[i] <= '0;
            r_occ_sum <= '0;
            r_occ_max <= '0;
        end else if (clear_i) begin
            for (int i = 0; i < NE; i++) r_cnt[i] <= '0;
            r_occ_sum <= '0;
            r_occ_max <= '0;
        end else begin
            for (int i = 0; i < NE; i++)
                if (r_ev[i]) r_cnt[i] <= r_cnt[i] + 32'd1;
            r_occ_sum <= r_occ_sum + w_occ;
            if (w_occ > r_occ_max) r_occ_max <= w_occ;
        end
    )

    assign cnt_rd_hit        = r_cnt[0];
    assign cnt_rd_miss       = r_cnt[1];
    assign cnt_wr_alloc      = r_cnt[2];
    assign cnt_wr_hit        = r_cnt[3];
    assign cnt_wr_merge      = r_cnt[4];
    assign cnt_pass_rd       = r_cnt[5];
    assign cnt_pass_wr       = r_cnt[6];
    assign cnt_evict_dev     = r_cnt[7];
    assign cnt_mem_rd        = r_cnt[8];
    assign cnt_mem_wr        = r_cnt[9];
    assign cnt_mshr_full     = r_cnt[10];
    assign cnt_vict_full     = r_cnt[11];
    assign cnt_repl_fallback = r_cnt[12];
    assign cnt_vict_err      = r_cnt[13];
    assign cnt_mshr_occ_sum  = r_occ_sum;
    assign cnt_mshr_occ_max  = r_occ_max;

endmodule : basalt_counters

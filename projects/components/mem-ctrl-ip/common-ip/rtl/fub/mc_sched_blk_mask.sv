// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_sched_blk_mask
// Purpose: The MC-037 streak block applied to the records the BANK_PICK core
//          reads: a blocked slot's record reads not-valid, in the head and
//          head2 records AND in every lookup lane. Moved out of
//          mc_scheduler_plane (g_streak_cap) so the block and the pick core
//          can be proved together (formal/mc_common/mc_cmd_arb_bank, task
//          blk_lane).
//          memory-controllers BUG-009 follow-up (Micro Architect 2026-12-08):
//          the lanes (wr_lu_i / rd_lu_i) reached mc_cmd_arb_bank unmasked on
//          a lagged store with CAM_LOOKUP, so a streak-blocked entry could
//          win as the lane's row-hit candidate. The lanes now take the same
//          mask as the heads.
// Parameters:
//   - NUM_BANKS, NUM_ENTRIES: the store's geometry
//   - APPLY: 1 = mask (a lagged store); 0 = pass through (a HEAD_EXACT store
//            leaves the blocked entries out itself)
// Notes:
//   - Purely combinational; blk masks are the plane's registers.
`timescale 1ns / 1ps

module mc_sched_blk_mask
    import mc_common_pkg::*;
#(
    parameter int NUM_BANKS   = 8,
    parameter int NUM_ENTRIES = 8,
    parameter bit APPLY       = 1'b1,
    localparam int PTRW = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1
)(
    input  logic [NUM_ENTRIES-1:0]                   wr_blk_i,
    input  logic [NUM_ENTRIES-1:0]                   rd_blk_i,
    input  mc_head_rec_t [NUM_BANKS-1:0]             wr_head_i,
    input  mc_head_rec_t [NUM_BANKS-1:0]             wr_head2_i,
    input  mc_head_rec_t [NUM_BANKS-1:0]             rd_head_i,
    input  mc_head_rec_t [NUM_BANKS-1:0]             rd_head2_i,
    input  mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] wr_lu_i,
    input  mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] rd_lu_i,
    output mc_head_rec_t [NUM_BANKS-1:0]             wr_head_o,
    output mc_head_rec_t [NUM_BANKS-1:0]             wr_head2_o,
    output mc_head_rec_t [NUM_BANKS-1:0]             rd_head_o,
    output mc_head_rec_t [NUM_BANKS-1:0]             rd_head2_o,
    output mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] wr_lu_o,
    output mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] rd_lu_o
);
    always_comb begin
        wr_head_o = wr_head_i; wr_head2_o = wr_head2_i;
        rd_head_o = rd_head_i; rd_head2_o = rd_head2_i;
        wr_lu_o   = wr_lu_i;   rd_lu_o    = rd_lu_i;
        if (APPLY) for (int b = 0; b < NUM_BANKS; b++) begin
            if (wr_blk_i[PTRW'(wr_head_i[b].slot)])  wr_head_o[b].vld  = 1'b0;
            if (wr_blk_i[PTRW'(wr_head2_i[b].slot)]) wr_head2_o[b].vld = 1'b0;
            if (rd_blk_i[PTRW'(rd_head_i[b].slot)])  rd_head_o[b].vld  = 1'b0;
            if (rd_blk_i[PTRW'(rd_head2_i[b].slot)]) rd_head2_o[b].vld = 1'b0;
            for (int k = 0; k < MC_LU_N; k++) begin
                if (wr_blk_i[PTRW'(wr_lu_i[k][b].slot)]) wr_lu_o[k][b].vld = 1'b0;
                if (rd_blk_i[PTRW'(rd_lu_i[k][b].slot)]) rd_lu_o[k][b].vld = 1'b0;
            end
        end
    end
endmodule : mc_sched_blk_mask

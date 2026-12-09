// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: mc_perf_counters_tb_top
// Purpose: cocotb wrapper for the mc_perf_counters fub test. The block only
//          OBSERVES handshakes, so each observed channel is exposed here as a
//          valid / ready / payload set the RDS-DV GAXI master and slave can
//          drive from both sides:
//            cmd_*  the release FIFO's output (fire = cmd_valid && cmd_ready)
//            pk_*   the pick (pick_i.vld = pk_valid && pk_ready; the row-lane
//                   bits ride the same handshake here)
//            iss_*  the read issue (rd_issue_i = iss_valid && iss_ready)
//            ar_*   AXI AR (arvalid / arready; ar_id is carried, unread)
//            r_*    AXI R  (rvalid / rready / rid / rlast)
//          The read-head records (hd_*, and the 2nd records h2_*) are flat
//          per-bank vectors the test drives directly, as are the per-slot
//          rows, the bank image and the snap pulse.
// Parameters: as mc_perf_counters.

`timescale 1ns / 1ps

module mc_perf_counters_tb_top
    import mc_common_pkg::*;
#(
    parameter int NUM_BANKS    = 8,
    parameter int ROW_WIDTH    = 14,
    parameter int NUM_ENTRIES  = 8,
    parameter int AXI_ID_WIDTH = 4,
    parameter bit R_PER_ID     = 1'b0,
    parameter bit HEAD_LAG     = 1'b1,
    parameter int CNT_W        = 32,
    parameter int WIDE_W       = 48,
    parameter int OCC_W        = 16,
    parameter int BKW          = $clog2(NUM_BANKS),
    parameter int SLOTW        = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1
) (
    input  logic                             aclk,
    input  logic                             aresetn,
    input  logic                             snap,

    input  logic                             cmd_valid,
    input  logic                             cmd_ready,
    input  logic [4:0]                       cmd_op,
    input  logic                             cmd_ap,
    input  logic                             cmd_act2,
    input  logic                             cmd_pre2,

    input  logic                             pk_valid,
    input  logic                             pk_ready,
    input  logic [4:0]                       pk_op,
    input  logic [BKW-1:0]                   pk_bank,
    input  logic [ROW_WIDTH-1:0]             pk_row,
    input  logic                             pk_ap,
    input  logic                             pk_act2,
    input  logic                             pk_pre2,
    input  logic [BKW-1:0]                   pk_bank2,
    input  logic [ROW_WIDTH-1:0]             pk_row2,

    input  logic                             iss_valid,
    input  logic                             iss_ready,
    input  logic [SLOTW-1:0]                 iss_slot,

    input  logic [NUM_BANKS-1:0]             hd_vld,
    input  logic [NUM_BANKS-1:0]             hd_hit,
    input  logic [NUM_BANKS*SLOTW-1:0]       hd_slot,
    input  logic [NUM_BANKS-1:0]             h2_vld,
    input  logic [NUM_BANKS-1:0]             h2_hit,
    input  logic [NUM_BANKS*SLOTW-1:0]       h2_slot,
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0] slot_row,
    input  logic [NUM_BANKS-1:0]             bank_open,

    input  logic                             ar_valid,
    input  logic                             ar_ready,
    input  logic [AXI_ID_WIDTH-1:0]          ar_id,
    input  logic                             r_valid,
    input  logic                             r_ready,
    input  logic [AXI_ID_WIDTH-1:0]          r_id,
    input  logic                             r_last,

    output logic [WIDE_W-1:0]                cycles,
    output logic [CNT_W-1:0]                 cmd_rd,
    output logic [CNT_W-1:0]                 cmd_rda,
    output logic [CNT_W-1:0]                 cmd_wr,
    output logic [CNT_W-1:0]                 cmd_wra,
    output logic [CNT_W-1:0]                 cmd_act,
    output logic [CNT_W-1:0]                 cmd_pre,
    output logic [CNT_W-1:0]                 row_hit,
    output logic [CNT_W-1:0]                 row_empty,
    output logic [CNT_W-1:0]                 row_conflict,
    output logic [CNT_W-1:0]                 ar_stall,
    output logic [WIDE_W-1:0]                rdq_occ_sum,
    output logic [OCC_W-1:0]                 rdq_occ_max,
    output logic [WIDE_W-1:0]                rd_lat_sum,
    output logic [CNT_W-1:0]                 rd_lat_cnt
);

    mc_head_rec_t [NUM_BANKS-1:0] w_head, w_head2;
    mc_pick_evt_t                 w_pick;
    always_comb begin
        for (int b = 0; b < NUM_BANKS; b++) begin
            w_head[b]       = '0;
            w_head[b].vld   = hd_vld[b];
            w_head[b].hit   = hd_hit[b];
            w_head[b].slot  = MC_HEAD_SLOT_W'(hd_slot[b*SLOTW +: SLOTW]);
            w_head2[b]      = '0;
            w_head2[b].vld  = h2_vld[b];
            w_head2[b].hit  = h2_hit[b];
            w_head2[b].slot = MC_HEAD_SLOT_W'(h2_slot[b*SLOTW +: SLOTW]);
        end
        w_pick       = '0;
        w_pick.vld   = pk_valid && pk_ready;
        w_pick.op    = dram_op_e'(pk_op);
        w_pick.ap    = pk_ap;
        w_pick.bank  = MC_HEAD_BANK_W'(pk_bank);
        w_pick.row   = MC_HEAD_ROW_W'(pk_row);
        w_pick.act2  = pk_valid && pk_ready && pk_act2;
        w_pick.pre2  = pk_valid && pk_ready && pk_pre2;
        w_pick.bank2 = MC_HEAD_BANK_W'(pk_bank2);
        w_pick.row2  = MC_HEAD_ROW_W'(pk_row2);
    end

    wire _unused_ar_id = &{1'b0, ar_id};

    mc_perf_counters #(
        .NUM_BANKS    (NUM_BANKS),
        .ROW_WIDTH    (ROW_WIDTH),
        .NUM_ENTRIES  (NUM_ENTRIES),
        .AXI_ID_WIDTH (AXI_ID_WIDTH),
        .R_PER_ID     (R_PER_ID),
        .HEAD_LAG     (HEAD_LAG),
        .CNT_W        (CNT_W),
        .WIDE_W       (WIDE_W),
        .OCC_W        (OCC_W)
    ) u_dut (
        .aclk          (aclk),
        .aresetn       (aresetn),
        .snap_i        (snap),
        .cmd_fire_i    (cmd_valid && cmd_ready),
        .cmd_op_i      (dram_op_e'(cmd_op)),
        .cmd_ap_i      (cmd_ap),
        .cmd2_act_i    (cmd_act2),
        .cmd2_pre_i    (cmd_pre2),
        .pick_i        (w_pick),
        .rd_head_i     (w_head),
        .rd_head2_i    (w_head2),
        .rd_slot_row_i (slot_row),
        .rd_issue_i    (iss_valid && iss_ready),
        .rd_issue_slot_i(iss_slot),
        .bank_open_i   (bank_open),
        .arvalid_i     (ar_valid),
        .arready_i     (ar_ready),
        .rvalid_i      (r_valid),
        .rready_i      (r_ready),
        .rlast_i       (r_last),
        .rid_i         (r_id),
        .cycles_o      (cycles),
        .cmd_rd_o      (cmd_rd),
        .cmd_rda_o     (cmd_rda),
        .cmd_wr_o      (cmd_wr),
        .cmd_wra_o     (cmd_wra),
        .cmd_act_o     (cmd_act),
        .cmd_pre_o     (cmd_pre),
        .row_hit_o     (row_hit),
        .row_empty_o   (row_empty),
        .row_conflict_o(row_conflict),
        .ar_stall_o    (ar_stall),
        .rdq_occ_sum_o (rdq_occ_sum),
        .rdq_occ_max_o (rdq_occ_max),
        .rd_lat_sum_o  (rd_lat_sum),
        .rd_lat_cnt_o  (rd_lat_cnt)
    );

endmodule : mc_perf_counters_tb_top

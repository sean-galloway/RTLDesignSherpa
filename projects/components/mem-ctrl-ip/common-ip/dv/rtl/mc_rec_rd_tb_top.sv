// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: mc_rec_rd_tb_top
// Purpose: FUB test wrapper for the record store's read side (memory-controllers
//          MC-043 package 3): mc_rec_rd_cam (the record read CAM with the
//          same-id issue gate) feeding mc_rec_rd_return (tickets and metadata
//          at issue, the beat window on R).
//
//          The wrapper only flattens: the record struct becomes one pin per
//          field (ins_* for a GAXI master), the event struct one pin per
//          field, and R a valid / ready / payload set (r_* for a GAXI slave).
//          The testbench plays the scheduler (issue_valid / issue_slot, from
//          the CAM's per-entry vectors) and the DFI read return.
`timescale 1ns / 1ps

module mc_rec_rd_tb_top
    import mc_common_pkg::*;
    import mc_rec_pkg::*;
#(
    parameter int NUM_ENTRIES         = 16,
    parameter int NUM_BANKS           = 8,
    parameter int ROW_WIDTH           = 14,
    parameter int COL_WIDTH           = 10,
    parameter int AXI_ID_WIDTH        = 4,
    parameter int AXI_DATA_WIDTH      = 32,
    parameter int AXI_BEATS_PER_BURST = 4,
    parameter int COL_STRIDE          = 8,
    parameter int RD_RET_DEPTH        = 32,
    parameter bit ISS_REG             = 1'b0,   // MC-048: the CAM's registered issue
    parameter bit TOT_SPLIT           = 1'b0,   // MC-049: the same-id total as ahead + left
    parameter int AGE_WIDTH           = 16,     // the CAM's age counter (narrow = a short wrap for the aging test)
    parameter int IW   = AXI_ID_WIDTH,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int PTRW = $clog2(NUM_ENTRIES),
    parameter int BCW  = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1,
    parameter int LW   = MC_REC_LEFT_W,
    parameter int OCW  = $clog2(RD_RET_DEPTH + 1)
) (
    input  logic                                aclk,
    input  logic                                aresetn,

    // ---- record insert (GAXI master "ins") ----
    input  logic                                ins_valid,
    output logic                                ins_ready,
    input  logic [BKW-1:0]                      ins_bank,
    input  logic [ROW_WIDTH-1:0]                ins_row,
    input  logic [COL_WIDTH-1:0]                ins_col,
    input  logic [IW-1:0]                       ins_id,
    input  logic [3:0]                          ins_qos,
    input  logic [LW-1:0]                       ins_left,
    input  logic [BCW-1:0]                      ins_skip,
    input  logic [BCW-1:0]                      ins_keep,
    input  logic                                ins_rlast,

    // ---- per-entry vectors ----
    output logic [NUM_ENTRIES-1:0]              sch_valid,
    output logic [NUM_ENTRIES-1:0]              sch_col_ok,
    output logic [NUM_ENTRIES-1:0]              sch_sid,
    output logic [NUM_ENTRIES-1:0]              sch_more,
    output logic [NUM_ENTRIES*BKW-1:0]          sch_bank,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0]    sch_row,
    output logic [NUM_ENTRIES*COL_WIDTH-1:0]    sch_col,
    output logic [NUM_ENTRIES*IW-1:0]           sch_id,
    output logic [NUM_ENTRIES*LW-1:0]           sch_left,
    output logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  sch_older,
    input  logic [7:0]                          age_thresh,
    output logic [NUM_ENTRIES-1:0]              sch_age_exceed,

    // ---- the scheduler's column issue ----
    input  logic                                issue_valid,
    output logic                                issue_ready,
    input  logic [PTRW-1:0]                     issue_slot,

    // ---- events, flattened ----
    output logic                                ev_ins,
    output logic [PTRW-1:0]                     ev_ins_slot,
    output logic [BKW-1:0]                      ev_ins_bank,
    output logic                                ev_pop,
    output logic [PTRW-1:0]                     ev_pop_slot,
    output logic                                ev_step,
    output logic [PTRW-1:0]                     ev_step_slot,
    output logic [BKW-1:0]                      ev_step_bank,
    output logic                                ev_rsync,
    output logic                                ev_alloc,
    output logic [PTRW-1:0]                     ev_alloc_slot,
    output logic                                ev_free,
    output logic [BKW-1:0]                      ev_free_bank,

    // ---- DFI read return (issue order) ----
    input  logic                                dfi_ret_valid,
    output logic                                dfi_ret_ready,
    input  logic [AXI_DATA_WIDTH-1:0]           dfi_ret_data,
    input  logic [1:0]                          dfi_ret_resp,
    input  logic                                dfi_ret_last,

    // ---- R (GAXI slave "r") ----
    output logic                                r_valid,
    input  logic                                r_ready,
    output logic [AXI_DATA_WIDTH-1:0]           r_data,
    output logic [1:0]                          r_resp,
    output logic [IW-1:0]                       r_id,
    output logic                                r_last,

    output logic [OCW-1:0]                      occ,
    output logic                                busy,
    output logic                                err_orphan
);

    mc_rec_rd_t rec;
    always_comb begin
        rec       = '0;
        rec.bank  = MC_REC_BANK_W'(ins_bank);
        rec.row   = MC_REC_ROW_W'(ins_row);
        rec.col   = MC_REC_COL_W'(ins_col);
        rec.id    = MC_REC_ID_W'(ins_id);
        rec.qos   = ins_qos;
        rec.left  = ins_left;
        rec.skip  = MC_REC_BEAT_W'(ins_skip);
        rec.keep  = MC_REC_BEAT_W'(ins_keep);
        rec.rlast = ins_rlast;
    end

    logic           w_iss_valid, w_iss_ready, w_iss_last;
    logic [IW-1:0]  w_iss_id;
    logic [BCW-1:0] w_iss_skip, w_iss_keep;
    mc_rec_ev_t     w_ev;
    logic           w_cam_busy, w_ret_busy;

    mc_rec_rd_cam #(
        .NUM_ENTRIES        (NUM_ENTRIES),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .AXI_ID_WIDTH       (AXI_ID_WIDTH),
        .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
        .COL_STRIDE         (COL_STRIDE),
        .ISS_REG            (ISS_REG),
        .TOT_SPLIT          (TOT_SPLIT),
        .AGE_WIDTH          (AGE_WIDTH)
    ) u_cam (
        .aclk             (aclk),
        .aresetn          (aresetn),
        .ins_valid_i      (ins_valid),
        .ins_ready_o      (ins_ready),
        .ins_rec_i        (rec),
        .sch_valid_o      (sch_valid),
        .sch_col_ok_o     (sch_col_ok),
        .sch_sid_o        (sch_sid),
        .sch_more_o       (sch_more),
        .sch_bank_o       (sch_bank),
        .sch_row_o        (sch_row),
        .sch_col_o        (sch_col),
        .sch_id_o         (sch_id),
        .sch_left_o       (sch_left),
        .sch_older_o      (sch_older),
        .age_thresh_i     (age_thresh),
        .sch_age_exceed_o (sch_age_exceed), .sch_old_o (),
        .sch_qos_o        (),
        .issue_valid_i    (issue_valid),
        .issue_ready_o    (issue_ready),
        .issue_slot_i     (issue_slot),
        .iss_valid_o      (w_iss_valid),
        .iss_ready_i      (w_iss_ready),
        .iss_id_o         (w_iss_id),
        .iss_skip_o       (w_iss_skip),
        .iss_keep_o       (w_iss_keep),
        .iss_last_o       (w_iss_last),
        .iss_mlast_o      (),
        .ev_o             (w_ev),
        .busy_o           (w_cam_busy),
        .sch_gsoon_o(),
        .sch_colok_nx_o(),
        .sch_gsoon_nx_o(),
        .ins_gated_o(),
        .sch_colok_iss_o(),
        .sch_gsoon_iss_o(),
        .ins_gated_iss_o(),
        // early request hints: exercised by the pick bench and formal mc_rec_pick
        .sch_gp1_nx_o(), .sch_gp2_nx_o(), .sch_gp1_iss_o(), .sch_gp2_iss_o(), .sch_pred_oh_o(), .sch_pred2_oh_o(), .sch_oldest_o()
    );

    mc_rec_rd_return #(
        .DEPTH              (RD_RET_DEPTH),
        .AXI_DATA_WIDTH     (AXI_DATA_WIDTH),
        .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
        .AXI_ID_WIDTH       (AXI_ID_WIDTH)
    ) u_ret (
        .aclk            (aclk),
        .aresetn         (aresetn),
        .alloc_valid_i   (w_iss_valid),
        .alloc_ready_o   (w_iss_ready),
        .alloc_id_i      (w_iss_id),
        .alloc_skip_i    (w_iss_skip),
        .alloc_keep_i    (w_iss_keep),
        .alloc_last_i    (w_iss_last),
        .dfi_ret_valid_i (dfi_ret_valid),
        .dfi_ret_ready_o (dfi_ret_ready),
        .dfi_ret_data_i  (dfi_ret_data),
        .dfi_ret_resp_i  (dfi_ret_resp),
        .dfi_ret_last_i  (dfi_ret_last),
        .r_valid_o       (r_valid),
        .r_ready_i       (r_ready),
        .r_data_o        (r_data),
        .r_resp_o        (r_resp),
        .r_id_o          (r_id),
        .r_last_o        (r_last),
        .occ_o           (occ),
        .busy_o          (w_ret_busy),
        .err_orphan_o    (err_orphan)
    );

    assign busy          = w_cam_busy || w_ret_busy;
    assign ev_ins        = w_ev.base.ins;
    assign ev_ins_slot   = PTRW'(w_ev.base.ins_slot);
    assign ev_ins_bank   = BKW'(w_ev.base.ins_bank);
    assign ev_pop        = w_ev.base.pop;
    assign ev_pop_slot   = PTRW'(w_ev.base.pop_slot);
    assign ev_step       = w_ev.step;
    assign ev_step_slot  = PTRW'(w_ev.step_slot);
    assign ev_step_bank  = BKW'(w_ev.step_bank);
    assign ev_rsync      = w_ev.base.rsync;
    assign ev_alloc      = w_ev.base.alloc;
    assign ev_alloc_slot = PTRW'(w_ev.base.alloc_slot);
    assign ev_free       = w_ev.base.free;
    assign ev_free_bank  = BKW'(w_ev.base.free_bank);

endmodule : mc_rec_rd_tb_top

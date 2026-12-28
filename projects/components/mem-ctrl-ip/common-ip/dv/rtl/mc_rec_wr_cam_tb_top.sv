// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: mc_rec_wr_cam_tb_top
// Purpose: cocotb wrapper for the mc_rec_wr_cam fub test (memory-controllers
//          MC-043 package 2). It exposes the record CAM's typed ports as flat
//          pins the RDS-DV GAXI BFMs can drive and watch:
//            ins_*   the record insert (mc_rec_pkg::mc_rec_wr_t, one pin per
//                    field), driven by a GAXI master
//            wd_*    the W beats (data, strobe), GAXI master
//            cm_*    the drain to DFI (data, strobe, burst last), GAXI slave
//            b_*     the B release (id, record count), GAXI slave
//          The commit port and age threshold are driven by the test's own
//          scheduler model (the choice depends on the CAM's vectors).
//          ev_*    the record-store events (mc_rec_pkg::mc_rec_ev_t), flat.
//          hr_*    an mc_bank_head_records HEAD_EXACT instance fed from the
//                  CAM's vectors and ev.base, so the test checks the events
//                  against the consumer they exist for: per bank the head
//                  record's vld / slot / behind_same_row.
// Parameters: as mc_rec_wr_cam.

`timescale 1ns / 1ps

module mc_rec_wr_cam_tb_top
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
    parameter int MAX_BURSTS          = 256,
    parameter int N_SRAM_SLOTS        = 16,
    parameter int WR_DRAIN_AHEAD      = 2,
    parameter int BKW   = $clog2(NUM_BANKS),
    parameter int PTRW  = $clog2(NUM_ENTRIES),
    parameter int SW    = AXI_DATA_WIDTH / 8,
    parameter int LW    = $clog2(MAX_BURSTS + 1),
    parameter int BTW   = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1,
    parameter int PW    = $clog2(NUM_ENTRIES * MAX_BURSTS + N_SRAM_SLOTS) + 1
) (
    input  logic                              aclk,
    input  logic                              aresetn,

    input  logic                              ins_valid,
    output logic                              ins_ready,
    input  logic [BKW-1:0]                    ins_bank,
    input  logic [ROW_WIDTH-1:0]              ins_row,
    input  logic [COL_WIDTH-1:0]              ins_col,
    input  logic [AXI_ID_WIDTH-1:0]           ins_id,
    input  logic [3:0]                        ins_qos,
    input  logic [LW-1:0]                     ins_left,
    input  logic [BTW-1:0]                    ins_skip,
    input  logic [BTW-1:0]                    ins_keep,
    input  logic                              ins_first,
    input  logic                              ins_last,

    input  logic                              wd_valid,
    output logic                              wd_ready,
    input  logic [AXI_DATA_WIDTH-1:0]         wd_data,
    input  logic [SW-1:0]                     wd_strb,

    output logic [NUM_ENTRIES-1:0]            sch_valid,
    output logic [NUM_ENTRIES-1:0]            sch_pend,
    output logic [NUM_ENTRIES*BKW-1:0]        sch_bank,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0]  sch_row,
    output logic [NUM_ENTRIES*COL_WIDTH-1:0]  sch_col,
    output logic [NUM_ENTRIES*NUM_ENTRIES-1:0] sch_older,
    input  logic [7:0]                        age_thresh,
    output logic [NUM_ENTRIES-1:0]            sch_age_exceed,
    output logic [NUM_ENTRIES*4-1:0]          sch_qos,
    output logic [NUM_ENTRIES*LW-1:0]         sch_left,
    output logic [NUM_ENTRIES-1:0]            sch_more,

    input  logic                              commit_valid,
    input  logic [PTRW-1:0]                   commit_slot,
    output logic                              commit_ready,
    output logic                              commit_ready_now,

    output logic                              cm_valid,
    input  logic                              cm_ready,
    output logic [AXI_DATA_WIDTH-1:0]         cm_data,
    output logic [SW-1:0]                     cm_strb,
    output logic                              cm_last,

    output logic                              b_valid,
    input  logic                              b_ready,
    output logic [AXI_ID_WIDTH-1:0]           b_id,
    output logic [LW-1:0]                     b_nrec,

    output logic                              ev_ins,
    output logic [7:0]                        ev_ins_slot,
    output logic [3:0]                        ev_ins_bank,
    output logic                              ev_pop,
    output logic [7:0]                        ev_pop_slot,
    output logic                              ev_rsync,
    output logic [3:0]                        ev_rsync_bank,
    output logic                              ev_alloc,
    output logic [7:0]                        ev_alloc_slot,
    output logic                              ev_free,
    output logic [3:0]                        ev_free_bank,
    output logic                              ev_step,
    output logic [7:0]                        ev_step_slot,

    output logic [PW-1:0]                     pool_head,
    output logic [PW-1:0]                     pool_fill,
    output logic [PW-1:0]                     pool_alloc,
    output logic                              busy,
    output logic [NUM_ENTRIES-1:0]            sch_drop,

    // the exact head records, per bank (flat)
    output logic [NUM_BANKS-1:0]              hr_vld,
    output logic [NUM_BANKS*8-1:0]            hr_slot,
    output logic [NUM_BANKS-1:0]              hr_bsr
);

    mc_rec_wr_t w_rec;
    always_comb begin
        w_rec       = '0;
        w_rec.bank  = MC_REC_BANK_W'(ins_bank);
        w_rec.row   = MC_REC_ROW_W'(ins_row);
        w_rec.col   = MC_REC_COL_W'(ins_col);
        w_rec.id    = MC_REC_ID_W'(ins_id);
        w_rec.qos   = ins_qos;
        w_rec.left  = MC_REC_LEFT_W'(ins_left);
        w_rec.skip  = MC_REC_BEAT_W'(ins_skip);
        w_rec.keep  = MC_REC_BEAT_W'(ins_keep);
        w_rec.first = ins_first;
        w_rec.last  = ins_last;
    end

    mc_rec_ev_t w_ev;

    // The axi4-plane's padder in front of the CAM, as mc_axi4_plane builds it
    // (Micro Architect ruling 2026-12-27: the plane pads, the store never
    // does). The test drives the host's unpadded beats on wd_*.
    logic                      w_pd_valid, w_pd_ready, w_pd_room;
    logic [AXI_DATA_WIDTH-1:0] w_pd_data;
    logic [SW-1:0]             w_pd_strb;
    mc_rec_wr_pad #(
        .AXI_DATA_WIDTH     (AXI_DATA_WIDTH),
        .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
        .Q_DEPTH            (64)
    ) u_pad (
        .aclk       (aclk),
        .aresetn    (aresetn),
        .rec_push_i (ins_valid && ins_ready),
        .rec_room_o (w_pd_room),
        .rec_left_i (w_rec.left),
        .rec_skip_i (BTW'(w_rec.skip)),
        .rec_keep_i (BTW'(w_rec.keep)),
        .wd_valid_i (wd_valid),
        .wd_ready_o (wd_ready),
        .wd_data_i  (wd_data),
        .wd_strb_i  (wd_strb),
        .wd_valid_o (w_pd_valid),
        .wd_ready_i (w_pd_ready),
        .wd_data_o  (w_pd_data),
        .wd_strb_o  (w_pd_strb),
        .wd_last_o  (),
        .busy_o     ()
    );
    wire _unused_pad = &{1'b0, w_pd_room};

    mc_rec_wr_cam #(
        .NUM_ENTRIES        (NUM_ENTRIES),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .AXI_ID_WIDTH       (AXI_ID_WIDTH),
        .AXI_DATA_WIDTH     (AXI_DATA_WIDTH),
        .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
        .COL_STRIDE         (COL_STRIDE),
        .MAX_BURSTS         (MAX_BURSTS),
        .KW                 (LW),           // b_nrec is LW wide here
        .N_SRAM_SLOTS       (N_SRAM_SLOTS),
        .WR_DRAIN_AHEAD     (WR_DRAIN_AHEAD)
    ) u_dut (
        .aclk               (aclk),
        .aresetn            (aresetn),
        .ins_valid_i        (ins_valid),
        .ins_ready_o        (ins_ready),
        .ins_rec_i          (w_rec),
        .wd_valid_i         (w_pd_valid),
        .wd_ready_o         (w_pd_ready),
        .wd_data_i          (w_pd_data),
        .wd_strb_i          (w_pd_strb),
        .sch_valid_o        (sch_valid),
        .sch_pend_o         (sch_pend),
        .sch_lgt1_o         (), .sch_lgt2_o (), .sch_lgt3_o (),
        .sch_bank_o         (sch_bank),
        .sch_row_o          (sch_row),
        .sch_col_o          (sch_col),
        .sch_older_o        (sch_older),
        .age_thresh_i       (age_thresh),
        .sch_age_exceed_o   (sch_age_exceed), .sch_old_o (),
        .sch_qos_o          (sch_qos),
        .sch_left_o         (sch_left),
        .sch_more_o         (sch_more),
        .sch_drop_o         (sch_drop),
        .commit_valid_i     (commit_valid),
        .commit_slot_i      (commit_slot),
        .commit_ready_o     (commit_ready),
        .commit_ready_now_o (commit_ready_now),
        .cm_rd_valid_o      (cm_valid),
        .cm_rd_ready_i      (cm_ready),
        .cm_rd_data_o       (cm_data),
        .cm_rd_strb_o       (cm_strb),
        .cm_rd_last_o       (cm_last),
        .commit_done_valid_o(b_valid),
        .commit_done_ready_i(b_ready),
        .commit_done_id_o   (b_id),
        .commit_done_nrec_o (b_nrec),
        .ev_o               (w_ev),
        .pool_head_o        (pool_head),
        .pool_fill_o        (pool_fill),
        .pool_alloc_o       (pool_alloc),
        .busy_o             (busy)
    );

    assign ev_ins        = w_ev.base.ins;
    assign ev_ins_slot   = w_ev.base.ins_slot;
    assign ev_ins_bank   = w_ev.base.ins_bank;
    assign ev_pop        = w_ev.base.pop;
    assign ev_pop_slot   = w_ev.base.pop_slot;
    assign ev_rsync      = w_ev.base.rsync;
    assign ev_rsync_bank = w_ev.base.rsync_bank;
    assign ev_alloc      = w_ev.base.alloc;
    assign ev_alloc_slot = w_ev.base.alloc_slot;
    assign ev_free       = w_ev.base.free;
    assign ev_free_bank  = w_ev.base.free_bank;
    assign ev_step       = w_ev.step;
    assign ev_step_slot  = w_ev.step_slot;

    // ---- the exact head records the events exist for ----------------------
    mc_head_rec_t [NUM_BANKS-1:0] w_head, w_head2;
    mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] w_lu;
    logic [NUM_BANKS-1:0][$clog2(NUM_ENTRIES+1)-1:0] w_cnt;

    mc_bank_head_records #(
        .NUM_ENTRIES (NUM_ENTRIES),
        .NUM_BANKS   (NUM_BANKS),
        .ROW_WIDTH   (ROW_WIDTH),
        .HEAD_EXACT  (1'b1),
        .RECORD      (1'b1),
        .LEFT_W      (LW)
    ) u_hr (
        .clk              (aclk),
        .rst_n            (aresetn),
        .sch_valid_i      (sch_valid),
        .sch_pend_i       (sch_pend),
        .sch_bank_i       (sch_bank),
        .sch_row_i        (sch_row),
        .sch_older_i      (sch_older),
        .sch_age_exceed_i (sch_age_exceed),
        .bank_row_active_i('0),
        .bank_open_row_i  ('0),
        .ev_i             (w_ev.base),
        .blk_i            ('0),
        .blk_act_i        (1'b0),
        .blk_chg_i        (1'b0),
        // RECORD (MC-043 timing round 1): the commit as one strobe, split
        // in the records; a step into pending leaves the rank (sch_drop)
        .step_i           (w_ev.step),
        .step_slot_i      (w_ev.step_slot),
        .sch_col_ok_i     ('1),
        .sch_left_i       (sch_left),
        .ins_left_i       ('0),
        .iss_i            (commit_valid && commit_ready_now),
        .sch_drop_i       (sch_drop),
        .head_o           (w_head),
        .head2_o          (w_head2),
        .lu_o             (w_lu),
        .cnt_o            (w_cnt),
        .iss_oh_o         ()
    );

    always_comb
        for (int b = 0; b < NUM_BANKS; b++) begin
            hr_vld[b]          = w_head[b].vld;
            hr_slot[b*8 +: 8]  = w_head[b].slot;
            hr_bsr[b]          = w_head[b].behind_same_row;
        end

    wire _unused = &{1'b0, w_head2, w_lu, w_cnt, w_ev.step_bank, w_ev.base.ins_row,
                     w_ev.base.alloc_bank, w_ev.base.alloc_row};

endmodule : mc_rec_wr_cam_tb_top

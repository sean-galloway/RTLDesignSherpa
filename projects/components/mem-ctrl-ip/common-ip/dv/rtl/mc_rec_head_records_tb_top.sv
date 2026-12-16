// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Module: mc_rec_head_records_tb_top
// Purpose: cocotb wrapper for the record-store head records (memory-controllers
//          MC-043 package 4): the REAL record CAMs (mc_rec_rd_cam,
//          mc_rec_wr_cam) each feeding an mc_bank_head_records with
//          HEAD_EXACT, CAM_LOOKUP (MC_LU_ROW_HIT) and RECORD on. The test
//          drives inserts, W beats, issues / commits (STEP and pop), a row
//          image and an emulated MC-037 streak block, and checks the
//          registered records against the CAM flops of the cycle after.
//          Records are flattened per field so the Python model needs no
//          struct packing: index (dir*3 + rec)*NUM_BANKS + bank, dir 0 = rd,
//          1 = wr; rec 0 = head, 1 = head2, 2 = the row-hit lane.
`timescale 1ns / 1ps

module mc_rec_head_records_tb_top
    import mc_common_pkg::*;
    import mc_rec_pkg::*;
#(
    parameter int NUM_ENTRIES = 16,
    parameter int NUM_BANKS   = 8,
    parameter int ROW_WIDTH   = 14,
    parameter int COL_WIDTH   = 10,
    parameter int IW          = 4,
    parameter int BEATS       = 2,       // AXI beats per DRAM burst
    parameter int DW          = 32,
    parameter int MAX_BURSTS  = 256,
    parameter int N_SLOTS     = 8,       // write pool slots
    parameter int SW   = DW / 8,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int PTRW = $clog2(NUM_ENTRIES),
    parameter int LW   = MC_REC_LEFT_W,
    parameter int NR   = 3
) (
    input  logic                              clk,
    input  logic                              rst_n,
    // read record insert
    input  logic                              ar_valid,
    output logic                              ar_ready,
    input  logic [BKW-1:0]                    ar_bank,
    input  logic [ROW_WIDTH-1:0]              ar_row,
    input  logic [COL_WIDTH-1:0]              ar_col,
    input  logic [IW-1:0]                     ar_id,
    input  logic [LW-1:0]                     ar_left,
    // write record insert + W
    input  logic                              aw_valid,
    output logic                              aw_ready,
    input  logic [BKW-1:0]                    aw_bank,
    input  logic [ROW_WIDTH-1:0]              aw_row,
    input  logic [COL_WIDTH-1:0]              aw_col,
    input  logic [IW-1:0]                     aw_id,
    input  logic [LW-1:0]                     aw_left,
    input  logic                              wd_valid,
    output logic                              wd_ready,
    // scheduler side
    input  logic [7:0]                        age_thresh,
    input  logic                              issue_valid,
    input  logic [PTRW-1:0]                   issue_slot,
    input  logic                              iss_ready,
    output logic                              issue_ready,
    input  logic                              commit_valid,
    input  logic [PTRW-1:0]                   commit_slot,
    output logic                              commit_ready_now,
    input  logic                              cm_ready,
    input  logic [NUM_BANKS-1:0]              row_active,
    input  logic [NUM_BANKS*ROW_WIDTH-1:0]    open_row,
    input  logic [NUM_ENTRIES-1:0]            wr_blk,
    input  logic [NUM_ENTRIES-1:0]            rd_blk,
    input  logic                              blk_act,
    input  logic                              blk_chg,
    // per-entry vectors
    output logic [NUM_ENTRIES-1:0]              rd_valid,
    output logic [NUM_ENTRIES-1:0]              rd_colok,
    output logic [NUM_ENTRIES*BKW-1:0]          rd_bank,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0]    rd_row,
    output logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  rd_older,
    output logic [NUM_ENTRIES-1:0]              rd_agex,
    output logic [NUM_ENTRIES*LW-1:0]           rd_left,
    output logic [NUM_ENTRIES-1:0]              wr_valid,
    output logic [NUM_ENTRIES-1:0]              wr_pend,
    output logic [NUM_ENTRIES*BKW-1:0]          wr_bank,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0]    wr_row,
    output logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  wr_older,
    output logic [NUM_ENTRIES-1:0]              wr_agex,
    output logic [NUM_ENTRIES*LW-1:0]           wr_left,
    // events of this cycle (the next edge)
    output logic                              rd_step,
    output logic                              wr_step,
    output logic                              wr_rsync,
    output logic [3:0]                        wr_rsync_bank,
    output logic                              wr_ins,
    // records
    output logic [2*NR*NUM_BANKS-1:0]                rec_vld,
    output logic [2*NR*NUM_BANKS*MC_HEAD_SLOT_W-1:0] rec_slot,
    output logic [2*NR*NUM_BANKS-1:0]                rec_bempty,
    output logic [2*NR*NUM_BANKS-1:0]                rec_bsr,
    output logic [2*NR*NUM_BANKS-1:0]                rec_age,
    output logic [2*NR*NUM_BANKS-1:0]                rec_hit,
    // the RECORD fields (MC-043 timing round 1: post-edge, exact)
    output logic [2*NR*NUM_BANKS-1:0]                rec_gated,
    output logic [2*NR*NUM_BANKS-1:0]                rec_more,
    output logic [2*NR*NUM_BANKS-1:0]                rec_more2,
    output logic [2*NR*NUM_BANKS-1:0]                rec_gsoon,
    output logic [NUM_ENTRIES-1:0]                   rd_gsoon,
    output logic [NUM_ENTRIES-1:0]                   wr_drop
);

    // ---------------------------------------------------------------- read
    mc_rec_rd_t w_ar;
    always_comb begin
        w_ar      = '0;
        w_ar.bank = MC_REC_BANK_W'(ar_bank);
        w_ar.row  = MC_REC_ROW_W'(ar_row);
        w_ar.col  = MC_REC_COL_W'(ar_col);
        w_ar.id   = MC_REC_ID_W'(ar_id);
        w_ar.left = ar_left;
        w_ar.keep = MC_REC_BEAT_W'(BEATS - 1);
        w_ar.rlast = 1'b1;
    end
    mc_rec_ev_t w_rev, w_wev;
    logic [NUM_ENTRIES-1:0] w_rd_sid, w_rd_more;
    logic                   w_iss_valid;
    logic [NUM_ENTRIES-1:0] w_rd_colok_nx, w_rd_gsoon_nx, w_rd_colok_iss, w_rd_gsoon_iss;
    logic                   w_rd_ins_gated, w_rd_ins_gated_iss;

    mc_rec_rd_cam #(
        .NUM_ENTRIES(NUM_ENTRIES), .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH),
        .COL_WIDTH(COL_WIDTH), .AXI_ID_WIDTH(IW), .AXI_BEATS_PER_BURST(BEATS),
        .COL_STRIDE(BEATS)
    ) u_rd (
        .aclk(clk), .aresetn(rst_n),
        .ins_valid_i(ar_valid), .ins_ready_o(ar_ready), .ins_rec_i(w_ar),
        .sch_valid_o(rd_valid), .sch_col_ok_o(rd_colok), .sch_sid_o(w_rd_sid),
        .sch_more_o(w_rd_more), .sch_bank_o(rd_bank), .sch_row_o(rd_row),
        .sch_col_o(), .sch_id_o(), .sch_left_o(rd_left), .sch_older_o(rd_older),
        .age_thresh_i(age_thresh), .sch_age_exceed_o(rd_agex), .sch_old_o(), .sch_qos_o(),
        .issue_valid_i(issue_valid), .issue_ready_o(issue_ready), .issue_slot_i(issue_slot),
        .iss_valid_o(w_iss_valid), .iss_ready_i(iss_ready), .iss_id_o(), .iss_skip_o(),
        .iss_keep_o(), .iss_last_o(), .iss_mlast_o(), .ev_o(w_rev), .busy_o(),
        .sch_gsoon_o(rd_gsoon), .sch_colok_nx_o(w_rd_colok_nx),
        .sch_gsoon_nx_o(w_rd_gsoon_nx), .ins_gated_o(w_rd_ins_gated),
        .sch_colok_iss_o(w_rd_colok_iss), .sch_gsoon_iss_o(w_rd_gsoon_iss),
        .ins_gated_iss_o(w_rd_ins_gated_iss),
        // early request hints: exercised by the pick bench and formal mc_rec_pick
        .sch_gp1_nx_o(), .sch_gp2_nx_o(), .sch_gp1_iss_o(), .sch_gp2_iss_o(), .sch_pred_oh_o(), .sch_pred2_oh_o(), .sch_oldest_o()
    );

    // --------------------------------------------------------------- write
    mc_rec_wr_t w_aw;
    always_comb begin
        w_aw       = '0;
        w_aw.bank  = MC_REC_BANK_W'(aw_bank);
        w_aw.row   = MC_REC_ROW_W'(aw_row);
        w_aw.col   = MC_REC_COL_W'(aw_col);
        w_aw.id    = MC_REC_ID_W'(aw_id);
        w_aw.left  = aw_left;
        w_aw.keep  = MC_REC_BEAT_W'(BEATS - 1);
        w_aw.first = 1'b1;
        w_aw.last  = 1'b1;
    end
    localparam int WLW = $clog2(MAX_BURSTS + 1);
    logic [NUM_ENTRIES*WLW-1:0] w_wr_left;
    logic [NUM_ENTRIES-1:0]     w_wr_more;

    mc_rec_wr_cam #(
        .NUM_ENTRIES(NUM_ENTRIES), .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH),
        .COL_WIDTH(COL_WIDTH), .AXI_ID_WIDTH(IW), .AXI_DATA_WIDTH(DW),
        .AXI_BEATS_PER_BURST(BEATS), .COL_STRIDE(BEATS), .MAX_BURSTS(MAX_BURSTS),
        .N_SRAM_SLOTS(N_SLOTS)
    ) u_wr (
        .aclk(clk), .aresetn(rst_n),
        .ins_valid_i(aw_valid), .ins_ready_o(aw_ready), .ins_rec_i(w_aw),
        .wd_valid_i(wd_valid), .wd_ready_o(wd_ready), .wd_data_i('0), .wd_strb_i('1),
        .sch_valid_o(wr_valid), .sch_pend_o(wr_pend), .sch_lgt1_o(), .sch_lgt2_o(), .sch_lgt3_o(), .sch_bank_o(wr_bank),
        .sch_row_o(wr_row), .sch_col_o(), .sch_older_o(wr_older),
        .age_thresh_i(age_thresh), .sch_age_exceed_o(wr_agex), .sch_old_o(), .sch_qos_o(),
        .sch_left_o(w_wr_left), .sch_more_o(w_wr_more), .sch_drop_o(wr_drop),
        .commit_valid_i(commit_valid), .commit_slot_i(commit_slot),
        .commit_ready_o(), .commit_ready_now_o(commit_ready_now),
        .cm_rd_valid_o(), .cm_rd_ready_i(cm_ready), .cm_rd_data_o(), .cm_rd_strb_o(),
        .cm_rd_last_o(), .commit_done_valid_o(), .commit_done_ready_i(1'b1),
        .commit_done_id_o(), .commit_done_nrec_o(), .ev_o(w_wev),
        .pool_head_o(), .pool_fill_o(), .pool_alloc_o(), .busy_o()
    );
    always_comb
        for (int i = 0; i < NUM_ENTRIES; i++)
            wr_left[i*LW +: LW] = LW'(w_wr_left[i*WLW +: WLW]);

    assign rd_step       = w_rev.step;
    assign wr_step       = w_wev.step;
    assign wr_rsync      = w_wev.base.rsync;
    assign wr_rsync_bank = w_wev.base.rsync_bank;
    assign wr_ins        = w_wev.base.ins;

    // ---------------------------------------------------- the head records
    localparam logic [MC_LU_N-1:0] LU = MC_LU_N'(1) << MC_LU_ROW_HIT;
    mc_head_rec_t [NUM_BANKS-1:0] w_rh, w_rh2, w_wh, w_wh2;
    mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] w_rlu, w_wlu;

    mc_bank_head_records #(
        .NUM_ENTRIES(NUM_ENTRIES), .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH),
        .HEAD_EXACT(1'b1), .CAM_LOOKUP(LU), .RECORD(1'b1), .LEFT_W(LW)
    ) u_rd_hr (
        .clk(clk), .rst_n(rst_n),
        .sch_valid_i(rd_valid), .sch_pend_i('0), .sch_bank_i(rd_bank), .sch_row_i(rd_row),
        .sch_older_i(rd_older), .sch_age_exceed_i(rd_agex),
        .bank_row_active_i(row_active), .bank_open_row_i(open_row),
        .ev_i(w_rev.base), .blk_i(rd_blk), .blk_act_i(blk_act), .blk_chg_i(blk_chg),
        .step_i(w_rev.step), .step_slot_i(w_rev.step_slot),
        .sch_col_ok_i(rd_colok), .sch_left_i(rd_left),
        .ins_left_i(ar_left),
        .iss_i(issue_valid && issue_ready), .sch_drop_i('0),
        .sch_colok_nx_i(w_rd_colok_nx), .sch_gsoon_nx_i(w_rd_gsoon_nx),
        .ins_gated_i(w_rd_ins_gated), .sch_colok_iss_i(w_rd_colok_iss),
        .sch_gsoon_iss_i(w_rd_gsoon_iss), .ins_gated_iss_i(w_rd_ins_gated_iss),
        .head_o(w_rh), .head2_o(w_rh2), .lu_o(w_rlu), .cnt_o(), .iss_oh_o()
    );
    mc_bank_head_records #(
        .NUM_ENTRIES(NUM_ENTRIES), .NUM_BANKS(NUM_BANKS), .ROW_WIDTH(ROW_WIDTH),
        .HEAD_EXACT(1'b1), .CAM_LOOKUP(LU), .RECORD(1'b1), .LEFT_W(LW)
    ) u_wr_hr (
        .clk(clk), .rst_n(rst_n),
        .sch_valid_i(wr_valid), .sch_pend_i(wr_pend), .sch_bank_i(wr_bank), .sch_row_i(wr_row),
        .sch_older_i(wr_older), .sch_age_exceed_i(wr_agex),
        .bank_row_active_i(row_active), .bank_open_row_i(open_row),
        .ev_i(w_wev.base), .blk_i(wr_blk), .blk_act_i(blk_act), .blk_chg_i(blk_chg),
        .step_i(w_wev.step), .step_slot_i(w_wev.step_slot),
        .sch_col_ok_i('1), .sch_left_i(wr_left),
        .ins_left_i('0),
        .iss_i(commit_valid && commit_ready_now), .sch_drop_i(wr_drop),
        .sch_colok_nx_i('1), .sch_gsoon_nx_i('0), .ins_gated_i(1'b0),
        .head_o(w_wh), .head2_o(w_wh2), .lu_o(w_wlu), .cnt_o(), .iss_oh_o()
    );

    always_comb begin
        for (int b = 0; b < NUM_BANKS; b++) begin
            for (int d = 0; d < 2; d++) begin
                for (int r = 0; r < NR; r++) begin
                    automatic int k = (d * NR + r) * NUM_BANKS + b;
                    automatic mc_head_rec_t h;
                    case ({d[0], 2'(r)})
                        3'b000: begin h = w_rh[b];  end
                        3'b001: begin h = w_rh2[b]; end
                        3'b010: begin h = w_rlu[MC_LU_ROW_HIT][b]; end
                        3'b100: begin h = w_wh[b];  end
                        3'b101: begin h = w_wh2[b]; end
                        default: begin h = w_wlu[MC_LU_ROW_HIT][b]; end
                    endcase
                    rec_vld[k]    = h.vld;
                    rec_slot[k*MC_HEAD_SLOT_W +: MC_HEAD_SLOT_W] = h.slot;
                    rec_bempty[k] = h.behind_empty;
                    rec_bsr[k]    = h.behind_same_row;
                    rec_age[k]    = h.age_exceed;
                    rec_hit[k]    = h.hit;
                    rec_gated[k]  = h.gated;
                    rec_more[k]   = h.more;
                    rec_more2[k]  = h.more2;
                    rec_gsoon[k]  = h.gsoon;
                end
            end
        end
    end

    wire _unused = &{1'b0, w_rd_sid, w_rd_more, w_iss_valid, w_wr_more, w_rev, w_wev};

endmodule : mc_rec_head_records_tb_top

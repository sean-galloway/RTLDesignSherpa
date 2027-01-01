// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_store_sched_planes_tb_top
// Description: The shared macro bench of memory-controllers MC-063 Part 3:
//          one controller's storage-plane feeding mc_scheduler_plane, the
//          plane bound as that controller's core binds it. One file for
//          every controller; the compile selects the controller with one
//          define, which selects its scheduler settings file:
//
//            +define+MC_BENCH_PUMICE    pumice_sched_cfg.svh    mc_store_cam
//            +define+MC_BENCH_SCORIA    scoria_sched_cfg.svh    mc_store_cam
//            +define+MC_BENCH_ANDESITE  andesite_sched_cfg.svh  mc_store_cam
//            +define+MC_BENCH_GRANITE   granite_sched_cfg.svh   mc_store_bank_fifo
//            +define+MC_BENCH_GABBRO    gabbro_sched_cfg.svh    mc_store_bank_fifo
//            +define+MC_BENCH_DIORITE   diorite_sched_cfg.svh   mc_store_bank_fifo
//
//          Every POLICY parameter X of mc_scheduler_plane is bound .X(CFG_X)
//          (the per-controller test_<rock>_sched_binding holds that this
//          instance and the core's bind the same settings). Geometry, the
//          store kind and the store's own parameters are this module's
//          parameters, set by the test to the controller's values. The
//          run-time inputs a core takes from a register whose reset is a
//          setting are tied to the setting here (fast release, streak cap,
//          read priority, the adaptive switch, the knob latch's input).
//
//   record drivers (TB) -> store -> head records / vectors -> mc_scheduler_plane
//   mc_scheduler_plane -> commit / issue -> store ; -> command stream (TB)
//   store -> write data drain (TB), read return entries (TB, ring stand-in)
//
// Parameters:
//   - STORE_KIND: 0 = mc_store_cam, 1 = mc_store_bank_fifo
//   - NUM_BANKS, NUM_BG, ROW_WIDTH, COL_WIDTH, AXI_ID_WIDTH: geometry
//   - BURST_WORDS: data beats per DRAM burst; COL_STRIDE: columns per burst
//   - CMD_DELAY: the plane's command release delay (a core's CMD_DELAY_EFF)
//   - CAM_BANK_CNT: mc_store_cam BANK_CNT; FIFO_*: mc_store_bank_fifo's
//     parameters as granite_core / gabbro_core set them
// Notes:
//   - No assertions here: every checker is in the Python testbench
//     (common-ip/dv/tbclasses/mc_store_sched_planes_tb.py).
//   - Init is external (HAS_INIT_SEQUENCER 0, as every core): the TB raises
//     init_done_i. Refresh is the plane's own controller (HAS_REFRESH_CTRL 1).
//   - The read return ring is a stand-in: a ticket counter with RD_RET_DEPTH
//     entries, freed by ring_free_i (one pulse per returned burst).
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_store_sched_planes_tb_top
    import mc_common_pkg::*;
    import mc_rec_pkg::*;
#(
    // the controller's scheduler settings (CFG_*)
`ifdef MC_BENCH_PUMICE
`include "pumice_sched_cfg.svh"
`elsif MC_BENCH_SCORIA
`include "scoria_sched_cfg.svh"
`elsif MC_BENCH_ANDESITE
`include "andesite_sched_cfg.svh"
`elsif MC_BENCH_GRANITE
`include "granite_sched_cfg.svh"
`elsif MC_BENCH_GABBRO
`include "gabbro_sched_cfg.svh"
`elsif MC_BENCH_DIORITE
`include "diorite_sched_cfg.svh"
`endif
    parameter int STORE_KIND     = 0,
    parameter int NUM_BANKS      = 8,
    parameter int NUM_BG         = 1,
    parameter int ROW_WIDTH      = 14,
    parameter int COL_WIDTH      = 10,
    parameter int AXI_ID_WIDTH   = 8,
    parameter int DW             = 64,
    parameter int BURST_WORDS    = 2,
    parameter int COL_STRIDE     = 4,
    parameter int CMD_DELAY      = 9,
    parameter int AGE_WIDTH      = 16,
    parameter int RD_RET_DEPTH   = 32,
    parameter int REC_MAX_BURSTS = 255,
    parameter bit CAM_BANK_CNT   = 1'b1,
    parameter int FIFO_BANK_CAP_MIXED    = 6,
    parameter bit FIFO_HEAD2_EN          = 1'b1,
    parameter bit FIFO_HAS_AGE           = 1'b1,
    parameter int FIFO_WR_DATA_BUF_WORDS = 16,
    parameter bit FIFO_HEAD_BYPASS       = 1'b1,
    parameter bit FIFO_AR_DIRECT         = 1'b1,
    parameter bit FIFO_POP_REG           = 1'b0,
    // the bank FIFO store's per-queue depth, as the controller's core binds
    // it: 0 = the pool size (granite), 8 on gabbro (MC-065)
    parameter int FIFO_BANK_FIFO_DEPTH   = 0,
    // the plane built with its ZQ port (HAS_ZQ), as scoria_core builds it; 0 =
    // the bench as every suite but test_mc_sched_knob_latch_zqcs builds it
    parameter bit BENCH_HAS_ZQ           = 1'b0,
    // derived
    parameter int NUM_ENTRIES = CFG_NUM_ENTRIES,
    parameter int IW      = AXI_ID_WIDTH,
    parameter int SW      = DW / 8,
    parameter int BKW     = $clog2(NUM_BANKS),
    parameter int PTRW    = $clog2(NUM_ENTRIES),
    parameter int RTW     = $clog2(RD_RET_DEPTH),
    parameter int BCW     = (BURST_WORDS > 1) ? $clog2(BURST_WORDS) : 1,
    parameter int BGW_EFF = (NUM_BG > 1) ? $clog2(NUM_BG) : 1,
    parameter int LW      = MC_REC_LEFT_W
) (
    input  logic                 aclk,
    input  logic                 aresetn,

    // ---- run-time configuration (the TB holds these stable) ----
    input  logic                 init_done_i,
    input  logic [2:0]           memtype_i,
    input  logic [1:0]           page_policy_i,
    input  logic [2:0]           page_mode_i,
    input  logic [7:0]           page_tr_init_i,
    input  logic [7:0]           sched_age_thresh_i,
    input  logic [7:0]           sched_wr_high_wm_i,
    input  logic [7:0]           sched_wr_low_wm_i,
    input  logic [7:0]           sched_wr_batch_max_i,
    input  logic                 dual_issue_run_i,   // the row lane's run-time enable (ANDed with CFG_DUAL_ISSUE)
    input  logic [7:0]           t_rcd_i,
    input  logic [7:0]           t_rp_i,
    input  logic [7:0]           t_rp_ap_rd_i,
    input  logic [7:0]           t_rp_ap_wr_i,
    input  logic [7:0]           t_ras_i,
    input  logic [7:0]           t_rc_i,
    input  logic [7:0]           t_wr_i,
    input  logic [7:0]           t_rtp_i,
    input  logic [7:0]           t_faw_i,
    input  logic [7:0]           t_rrd_i,
    input  logic [7:0]           t_wtr_i,
    input  logic [7:0]           t_rtw_i,
    input  logic [7:0]           t_ccd_i,
    input  logic [7:0]           t_ccd_l_i,
    input  logic [7:0]           t_rrd_l_i,
    input  logic [15:0]          t_refi_i,
    input  logic [15:0]          t_rfc_i,
    // ---- ZQCS (BENCH_HAS_ZQ 1; held low otherwise) ----
    input  logic                 zq_req_i,       // held until zq_grant
    output logic                 zq_grant,
    input  logic [15:0]          t_zqcs_i,
    // ---- the knob latch (test_mc_sched_knob_latch) ----
    // knob_wr_burst_ovr_en_i 0: the latch's inputs are the settings, as every
    // other test has them. 1: its write-burst input is knob_wr_burst_ovr_i.
    input  logic                 knob_wr_burst_ovr_en_i,
    input  logic [7:0]           knob_wr_burst_ovr_i,
    output logic [7:0]           knob_wr_burst_lat,   // the write-burst value the plane runs on
    output logic                 pick_accept,         // a command accepted from the pick core
    output logic [4:0]           pick_accept_op,
    output logic                 sch_demand,          // any store entry valid or pending

    // ---- write record (one per page chunk of an AW) ----
    input  logic                 aw_valid,
    output logic                 aw_ready,
    input  logic [BKW-1:0]       aw_bank,
    input  logic [ROW_WIDTH-1:0] aw_row,
    input  logic [COL_WIDTH-1:0] aw_col,
    input  logic [IW-1:0]        aw_id,
    input  logic [LW-1:0]        aw_left,
    input  logic                 aw_first,
    input  logic                 aw_last,
    // ---- write data, whole DRAM bursts ----
    input  logic                 wd_valid,
    output logic                 wd_ready,
    input  logic [DW-1:0]        wd_data,
    input  logic                 wd_last,
    // ---- write completion, one per AW ----
    output logic                 wdone_valid,
    input  logic                 wdone_ready,
    output logic [IW-1:0]        wdone_id,
    // ---- read record ----
    input  logic                 ar_valid,
    output logic                 ar_ready,
    input  logic [BKW-1:0]       ar_bank,
    input  logic [ROW_WIDTH-1:0] ar_row,
    input  logic [COL_WIDTH-1:0] ar_col,
    input  logic [IW-1:0]        ar_id,
    input  logic [LW-1:0]        ar_left,
    input  logic                 ar_rlast,
    // ---- read return entry (one per DRAM burst) and the ring stand-in ----
    output logic                 rda_valid,
    input  logic                 rda_ready,      // the TB's acceptance
    output logic                 rda_fire,       // taken this cycle (TB acceptance AND ring room)
    output logic [IW-1:0]        rda_id,
    output logic                 rda_last,
    output logic [RTW-1:0]       rda_ticket,     // the ticket this entry takes
    input  logic                 ring_free_i,    // one burst returned: its entry frees
    output logic                 rd_iss_valid,   // mc_store_bank_fifo: a burst's read issued
    output logic [RTW-1:0]       rd_iss_ticket,

    // ---- store <-> plane taps ----
    output logic                 wr_commit_valid,
    output logic                 wr_commit_ready_now,
    output logic [PTRW-1:0]      wr_commit_slot,
    output logic                 rd_issue_valid,
    output logic                 rd_issue_ready,
    output logic [PTRW-1:0]      rd_issue_slot,

    // ---- write data drain (to the DFI side) ----
    output logic                 cm_valid,
    input  logic                 cm_ready,
    output logic [DW-1:0]        cm_data,
    output logic                 cm_last,

    // ---- the command stream ----
    output logic                 cmd_valid,
    input  logic                 cmd_ready,
    output logic [4:0]           cmd_op,
    output logic [BKW-1:0]       cmd_bank,
    output logic [BGW_EFF-1:0]   cmd_bg,
    output logic [ROW_WIDTH-1:0] cmd_row,
    output logic [COL_WIDTH-1:0] cmd_col,
    output logic                 cmd_ap,
    output logic                 cmd2_act,
    output logic                 cmd2_pre,
    output logic [BKW-1:0]       cmd2_bank,
    output logic [ROW_WIDTH-1:0] cmd2_row,

    output logic [NUM_BANKS-1:0] bank_row_active,
    output logic                 sched_busy,
    output logic                 store_busy
);

`ifndef MC_BENCH_PUMICE
`ifndef MC_BENCH_SCORIA
`ifndef MC_BENCH_ANDESITE
`ifndef MC_BENCH_GRANITE
`ifndef MC_BENCH_GABBRO
`ifndef MC_BENCH_DIORITE
    $error("mc_store_sched_planes_tb_top: define one of MC_BENCH_PUMICE / SCORIA / ANDESITE / GRANITE / GABBRO / DIORITE");
`endif
`endif
`endif
`endif
`endif
`endif

    // ======================================================================
    // Records, as mc_axi4_plane presents them: whole bursts (skip 0, keep top)
    // ======================================================================
    mc_rec_wr_t w_aw_rec;
    mc_rec_rd_t w_ar_rec;
    always_comb begin
        w_aw_rec       = '0;
        w_aw_rec.bank  = MC_REC_BANK_W'(aw_bank);
        w_aw_rec.row   = MC_REC_ROW_W'(aw_row);
        w_aw_rec.col   = MC_REC_COL_W'(aw_col);
        w_aw_rec.id    = MC_REC_ID_W'(aw_id);
        w_aw_rec.left  = aw_left;
        w_aw_rec.keep  = MC_REC_BEAT_W'(BURST_WORDS - 1);
        w_aw_rec.first = aw_first;
        w_aw_rec.last  = aw_last;
        w_ar_rec       = '0;
        w_ar_rec.bank  = MC_REC_BANK_W'(ar_bank);
        w_ar_rec.row   = MC_REC_ROW_W'(ar_row);
        w_ar_rec.col   = MC_REC_COL_W'(ar_col);
        w_ar_rec.id    = MC_REC_ID_W'(ar_id);
        w_ar_rec.left  = ar_left;
        w_ar_rec.keep  = MC_REC_BEAT_W'(BURST_WORDS - 1);
        w_ar_rec.rlast = ar_rlast;
    end

    // ======================================================================
    // Read return ring stand-in: RD_RET_DEPTH tickets in allocation order
    // ======================================================================
    logic [RTW-1:0] r_tk_wr;
    logic [RTW:0]   r_tk_cnt;
    logic           w_ring_room, w_rda_ready;
    assign w_ring_room = (r_tk_cnt != (RTW+1)'(RD_RET_DEPTH));
    assign w_rda_ready = rda_ready && w_ring_room;
    assign rda_fire    = rda_valid && w_rda_ready;
    assign rda_ticket  = r_tk_wr;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_tk_wr  <= '0;
            r_tk_cnt <= '0;
        end else begin
            if (rda_fire) r_tk_wr <= r_tk_wr + RTW'(1);
            r_tk_cnt <= r_tk_cnt + (RTW+1)'(rda_fire) - (RTW+1)'(ring_free_i);
        end
    )

    // ======================================================================
    // Store <-> plane nets (the cores' names)
    // ======================================================================
    logic [NUM_ENTRIES-1:0]             w_wr_sch_v,     w_rd_sch_v;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_pend;
    logic [NUM_ENTRIES*BKW-1:0]         w_wr_sch_bank,  w_rd_sch_bank;
    logic [NUM_ENTRIES*ROW_WIDTH-1:0]   w_wr_sch_row,   w_rd_sch_row;
    logic [NUM_ENTRIES*COL_WIDTH-1:0]   w_wr_sch_col,   w_rd_sch_col;
    logic [NUM_ENTRIES*NUM_ENTRIES-1:0] w_wr_sch_older, w_rd_sch_older;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_agex,  w_rd_sch_agex;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_old,   w_rd_sch_old;
    logic [NUM_ENTRIES*4-1:0]           w_wr_sch_qos,   w_rd_sch_qos;
    logic [NUM_ENTRIES-1:0][MC_HX_W-1:0] w_rd_slot_x,   w_wr_slot_x;
    logic [IW-1:0]                      w_rd_push_id,   w_wr_push_id;
    mc_head_rec_t [NUM_BANKS-1:0]       w_wr_head, w_wr_head2, w_rd_head, w_rd_head2;
    mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] w_wr_lu, w_rd_lu;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_blk, w_rd_sch_blk, w_rd_opening;
    logic                               w_sch_blk_act, w_sch_blk_chg;
    logic [NUM_BANKS-1:0]               w_sch_blk_chg_rd_bank, w_sch_blk_chg_wr_bank, w_ins_hold;
    logic [0:0][NUM_BANKS-1:0]                w_bank_row_active;
    logic [0:0][NUM_BANKS-1:0][ROW_WIDTH-1:0] w_bank_open_row;
    logic                               w_wr_commit_rdy;
    logic                               w_wr_cmt_cand, w_rd_iss_cand, w_cand_second;
    logic [BKW-1:0]                     w_cand_bank;
    dram_op_e                           w_cmd_op;

    assign bank_row_active = w_bank_row_active[0];
    assign cmd_op          = 5'(w_cmd_op);

    // the knob latch's view (test_mc_sched_knob_latch): the stores' demand as
    // the plane sees it, the commands its pick core has accepted, and the
    // write-burst value it runs on (the latch's output where the latch is built)
    dram_op_e                           w_pick_accept_op;
    assign sch_demand        = (|w_rd_sch_v) || (|w_wr_sch_v) || (|w_wr_sch_pend);
    assign pick_accept_op    = 5'(w_pick_accept_op);
    assign knob_wr_burst_lat = u_sched_plane.w_wr_burst;

    // ======================================================================
    // The controller's storage-plane
    // ======================================================================
    generate if (STORE_KIND == 0) begin : g_store_cam
        // as pumice_core / scoria_core / andesite_core bind mc_store_cam
        mc_store_cam #(
            .AXI_ID_WIDTH       (IW),
            .AXI_DATA_WIDTH     (DW),
            .NUM_BANKS          (NUM_BANKS),
            .ROW_WIDTH          (ROW_WIDTH),
            .COL_WIDTH          (COL_WIDTH),
            .AXI_BEATS_PER_BURST(BURST_WORDS),
            .COL_STRIDE         (COL_STRIDE),
            .NUM_ENTRIES        (NUM_ENTRIES),
            .REC_MAX_BURSTS     (REC_MAX_BURSTS),
            .FAIR_OLD_AGE       (CFG_REC_FAIR_AGE),
            .N_SRAM_SLOTS       (NUM_ENTRIES),
            .AGE_WIDTH          (AGE_WIDTH),
            .CAM_LOOKUP         (MC_LU_N'(CFG_CAM_LOOKUP)),
            .BANK_CNT           (CAM_BANK_CNT),
            .ISS_FROM_BANK      (1'b1),
            .AGG_DEPTH          (0)
        ) u_store (
            .aclk               (aclk),
            .aresetn            (aresetn),
            .aw_rec_valid_i     (aw_valid),
            .aw_rec_ready_o     (aw_ready),
            .aw_rec_i           (w_aw_rec),
            .wd_valid_i         (wd_valid),
            .wd_ready_o         (wd_ready),
            .wd_data_i          (wd_data),
            .wd_strb_i          ({SW{1'b1}}),
            .wd_last_i          (wd_last),
            .wr_done_valid_o    (wdone_valid),
            .wr_done_ready_i    (wdone_ready),
            .wr_done_id_o       (wdone_id),
            .ar_rec_valid_i     (ar_valid),
            .ar_rec_ready_o     (ar_ready),
            .ar_rec_i           (w_ar_rec),
            .ar_rec_mlast_i     ('0),
            .rd_alloc_valid_o   (rda_valid),
            .rd_alloc_ready_i   (w_rda_ready),
            .rd_alloc_id_o      (rda_id),
            .rd_alloc_skip_o    (),
            .rd_alloc_keep_o    (),
            .rd_alloc_last_o    (rda_last),
            .rd_alloc_mlast_o   (),
            .wr_live_o          (),
            .rd_live_o          (),
            .sched_age_thresh_i (sched_age_thresh_i),
            .wr_sch_valid_o     (w_wr_sch_v),
            .wr_sch_pend_o      (w_wr_sch_pend),
            .wr_sch_bank_o      (w_wr_sch_bank),
            .wr_sch_row_o       (w_wr_sch_row),
            .wr_sch_col_o       (w_wr_sch_col),
            .wr_sch_older_o     (w_wr_sch_older),
            .wr_sch_age_exceed_o(w_wr_sch_agex),
            .wr_sch_old_o       (w_wr_sch_old),
            .wr_sch_qos_o       (w_wr_sch_qos),
            .rd_sch_valid_o     (w_rd_sch_v),
            .rd_sch_bank_o      (w_rd_sch_bank),
            .rd_sch_row_o       (w_rd_sch_row),
            .rd_sch_col_o       (w_rd_sch_col),
            .rd_sch_older_o     (w_rd_sch_older),
            .rd_sch_age_exceed_o(w_rd_sch_agex),
            .rd_sch_old_o       (w_rd_sch_old),
            .rd_sch_qos_o       (w_rd_sch_qos),
            .rd_slot_x_o        (w_rd_slot_x),
            .wr_slot_x_o        (w_wr_slot_x),
            .rd_push_id_o       (w_rd_push_id),
            .wr_push_id_o       (w_wr_push_id),
            .bank_row_active_i  (w_bank_row_active[0]),
            .bank_open_row_i    (w_bank_open_row[0]),
            .wr_head_o          (w_wr_head),
            .wr_head2_o         (w_wr_head2),
            .rd_head_o          (w_rd_head),
            .rd_head2_o         (w_rd_head2),
            .wr_lu_o            (w_wr_lu),
            .rd_lu_o            (w_rd_lu),
            .wr_bank_cnt_o      (),
            .rd_bank_cnt_o      (),
            .wr_sch_blk_i       (w_wr_sch_blk),
            .rd_sch_blk_i       (w_rd_sch_blk),
            .sch_blk_act_i      (w_sch_blk_act),
            .sch_blk_chg_i      (w_sch_blk_chg),
            .rd_opening_i       (w_rd_opening),
            .sch_blk_chg_rd_bank_i (w_sch_blk_chg_rd_bank),
            .sch_blk_chg_wr_bank_i (w_sch_blk_chg_wr_bank),
            .ins_hold_o         (w_ins_hold),
            .iss_bank_i         (w_cand_bank),
            .wr_commit_valid_i  (wr_commit_valid),
            .wr_commit_slot_i   (wr_commit_slot),
            .wr_commit_ready_o  (w_wr_commit_rdy),
            .wr_commit_ready_now_o(wr_commit_ready_now),
            .rd_issue_valid_i   (rd_issue_valid),
            .rd_issue_slot_i    (rd_issue_slot),
            .rd_issue_ready_o   (rd_issue_ready),
            .wr_cm_rd_valid_o   (cm_valid),
            .wr_cm_rd_ready_i   (cm_ready),
            .wr_cm_rd_data_o    (cm_data),
            .wr_cm_rd_strb_o    (),
            .wr_cm_rd_last_o    (cm_last),
            .ev_aw_stall_o      (),
            .ev_ar_stall_o      (),
            .busy_o             (store_busy)
        );
        assign rd_iss_valid  = 1'b0;   // the CAM store takes its return entry at issue
        assign rd_iss_ticket = '0;
        wire _unused_cam = &{1'b0, w_wr_cmt_cand, w_rd_iss_cand, w_cand_second};
    end else begin : g_store_fifo
        // as granite_core / gabbro_core bind mc_store_bank_fifo
        mc_store_bank_fifo #(
            .NUM_QUEUES         (0),
            .NUM_ENTRIES        (NUM_ENTRIES),
            .BANK_FIFO_DEPTH    (FIFO_BANK_FIFO_DEPTH),
            .HEAD2_EN           (FIFO_HEAD2_EN),
            .BANK_CAP_MIXED     (FIFO_BANK_CAP_MIXED),
            .HAS_AGE            (FIFO_HAS_AGE),
            .COL_STRIDE         (COL_STRIDE),
            .AXI_ID_WIDTH       (IW),
            .AXI_DATA_WIDTH     (DW),
            .NUM_RANKS          (1),
            .NUM_BANKS          (NUM_BANKS),
            .ROW_WIDTH          (ROW_WIDTH),
            .COL_WIDTH          (COL_WIDTH),
            .AXI_BEATS_PER_BURST(BURST_WORDS),
            .RD_RET_DEPTH       (RD_RET_DEPTH),
            .WR_DATA_BUF_WORDS  (FIFO_WR_DATA_BUF_WORDS),
            .HEAD_BYPASS        (FIFO_HEAD_BYPASS),
            .AR_DIRECT          (FIFO_AR_DIRECT),
            .POP_REG            (FIFO_POP_REG)
        ) u_store (
            .aclk               (aclk),
            .aresetn            (aresetn),
            .aw_rec_valid_i     (aw_valid),
            .aw_rec_ready_o     (aw_ready),
            .aw_rec_i           (w_aw_rec),
            .wd_valid_i         (wd_valid),
            .wd_ready_o         (wd_ready),
            .wd_data_i          (wd_data),
            .wd_strb_i          ({SW{1'b1}}),
            .wd_last_i          (wd_last),
            .wr_done_valid_o    (wdone_valid),
            .wr_done_ready_i    (wdone_ready),
            .wr_done_id_o       (wdone_id),
            .ar_rec_valid_i     (ar_valid),
            .ar_rec_ready_o     (ar_ready),
            .ar_rec_i           (w_ar_rec),
            .rd_alloc_valid_o   (rda_valid),
            .rd_alloc_ready_i   (w_rda_ready),
            .rd_alloc_id_o      (rda_id),
            .rd_alloc_skip_o    (),
            .rd_alloc_keep_o    (),
            .rd_alloc_last_o    (rda_last),
            .rd_alloc_lane_o    (),
            .rd_alloc_ticket_i  (r_tk_wr),
            .rd_iss_valid_o     (rd_iss_valid),
            .rd_iss_ready_i     (1'b1),
            .rd_iss_ticket_o    (rd_iss_ticket),
            .sched_age_thresh_i (sched_age_thresh_i),
            .wr_commit_valid_i  (wr_commit_valid),
            .wr_commit_ready_o  (w_wr_commit_rdy),
            .wr_commit_ready_now_o (wr_commit_ready_now),
            .wr_commit_slot_i   (wr_commit_slot),
            .rd_issue_valid_i   (rd_issue_valid),
            .rd_issue_ready_o   (rd_issue_ready),
            .rd_issue_slot_i    (rd_issue_slot),
            .wr_commit_cand_i   (w_wr_cmt_cand),
            .rd_issue_cand_i    (w_rd_iss_cand),
            .cand_bank_i        (w_cand_bank),
            .cand_second_i      (w_cand_second),
            .bank_row_active_i  (w_bank_row_active[0]),
            .bank_open_row_i    (w_bank_open_row[0]),
            .wr_head_o          (w_wr_head),
            .wr_head2_o         (w_wr_head2),
            .rd_head_o          (w_rd_head),
            .rd_head2_o         (w_rd_head2),
            .wr_sch_row_o       (w_wr_sch_row),
            .wr_sch_col_o       (w_wr_sch_col),
            .rd_sch_row_o       (w_rd_sch_row),
            .rd_sch_col_o       (w_rd_sch_col),
            .wr_cm_rd_valid_o   (cm_valid),
            .wr_cm_rd_ready_i   (cm_ready),
            .wr_cm_rd_data_o    (cm_data),
            .wr_cm_rd_strb_o    (),
            .wr_cm_rd_last_o    (cm_last),
            .ev_aw_stall_o      (),
            .ev_ar_stall_o      (),
            .age_evt_o          (),
            .busy_o             (store_busy)
        );
        // the per-entry vectors and the record store's facts do not exist on
        // this store (granite_core / gabbro_core tie them the same way)
        assign w_wr_sch_v     = '0;
        assign w_wr_sch_pend  = '0;
        assign w_wr_sch_bank  = '0;
        assign w_wr_sch_older = '0;
        assign w_wr_sch_agex  = '0;
        assign w_wr_sch_old   = '1;
        assign w_wr_sch_qos   = '0;
        assign w_rd_sch_v     = '0;
        assign w_rd_sch_bank  = '0;
        assign w_rd_sch_older = '0;
        assign w_rd_sch_agex  = '0;
        assign w_rd_sch_old   = '1;
        assign w_rd_sch_qos   = '0;
        assign w_rd_slot_x    = '0;
        assign w_wr_slot_x    = '0;
        assign w_rd_push_id   = '0;
        assign w_wr_push_id   = '0;
        assign w_wr_lu        = '0;
        assign w_rd_lu        = '0;
        assign w_ins_hold     = '0;
        wire _unused_fifo = &{1'b0, w_wr_sch_blk, w_rd_sch_blk, w_rd_opening, w_sch_blk_act,
                              w_sch_blk_chg, w_sch_blk_chg_rd_bank, w_sch_blk_chg_wr_bank};
    end endgenerate

    // ======================================================================
    // The knob latch's input: the settings, so the latch holds what the
    // parameters give (read only at CFG_RUNTIME_POLICY_KNOBS 1)
    // ======================================================================
    mc_sched_knobs_t w_knobs;
    always_comb begin
        w_knobs                   = '0;
        w_knobs.close_on_drain    = CFG_CLOSE_ON_DRAIN;
        w_knobs.prepick_ap_last   = CFG_PREPICK_AP_LAST;
        w_knobs.ap_next_row_early = CFG_AP_NEXT_ROW_EARLY;
        w_knobs.ap_guard_same_row = CFG_AP_GUARD_SAME_ROW;
        w_knobs.pre_early         = CFG_PRE_EARLY;
        w_knobs.ap_on_conflict    = CFG_AP_ON_CONFLICT;
        w_knobs.ap_drain_open     = CFG_FR_AP_DRAIN_OPEN;
        w_knobs.anre_lane         = CFG_FR_ANRE_LANE;
        w_knobs.ref_early         = CFG_FR_REF_EARLY;
        w_knobs.pre_hold_hit      = CFG_FR_PRE_HOLD_HIT;
        w_knobs.rd_prio           = CFG_FR_RD_PRIO;
        w_knobs.rd_prio_wr_starve = 12'(CFG_FR_WR_STARVE);
        w_knobs.rd_prio_wr_burst  = 8'(CFG_FR_WR_BURST);
        w_knobs.rd_prio_idle      = 8'(CFG_FR_DIR_IDLE);
        w_knobs.ap_drain_armed    = CFG_BANK_AP_DRAIN_ARMED;
        w_knobs.ap_sibling_hold   = CFG_BANK_AP_SIBLING_HOLD;
        w_knobs.row_fire_stale    = CFG_BANK_ROW_FIRE_STALE;
        w_knobs.dir_owns_rows     = CFG_DIR_OWNS_ROWS;
        w_knobs.dir_hold_idle     = 8'(CFG_DIR_HOLD_IDLE);
        w_knobs.pp_open_drain_arm = CFG_PP_OPEN_DRAIN_ARM;
    end

    // ======================================================================
    // mc_scheduler_plane, bound as the cores bind it
    // ======================================================================
    mc_scheduler_plane #(
        // geometry and wiring (bound by the bench as a core does)
        .NUM_RANKS     (1),
        .NUM_BANKS     (NUM_BANKS),
        .NUM_BG        (NUM_BG),
        .ROW_WIDTH     (ROW_WIDTH),
        .COL_WIDTH     (COL_WIDTH),
        .AXI_ID_WIDTH  (IW),
        .AGE_WIDTH     (AGE_WIDTH),
        .CMD_DELAY     (CMD_DELAY),
        .HAS_ZQ        (BENCH_HAS_ZQ),
        .HAS_INIT_SEQUENCER(1'b0),
        .HAS_MODE_REGISTER (1'b0),
        .HAS_REFRESH_CTRL  (1'b1),
        .MAINT_EXTRA_WIDTH(1),
        .HAS_CMD_HISTORY(1'b0),
        .REF_HAS_POSTPONE(1'b0),
        .REF_HAS_PULLIN  (1'b0),
        .REF_HAS_REFPB   (1'b0),
        .REF_HAS_DRAIN_BURST(1'b0),
        // policy: one CFG_* setting per parameter, in the settings file's order
        // ---- store contract and pick core ----
        .NUM_ENTRIES            (CFG_NUM_ENTRIES),
        .SCHED_CORE             (CFG_SCHED_CORE),
        .HEAD_EXACT             (CFG_HEAD_EXACT),
        .CAM_LOOKUP             (CFG_CAM_LOOKUP),
        .REC_LOCK               (CFG_REC_LOCK),
        .GATED_ROW              (CFG_GATED_ROW),
        // ---- row lane and command release ----
        .DUAL_ISSUE             (CFG_DUAL_ISSUE),
        .FAST_RD_RELEASE        (CFG_FAST_RD_RELEASE),
        .FAST_REARM_SPAN        (CFG_FAST_REARM_SPAN),
        // ---- pick core, BANK_PICK ----
        .CLOSE_ON_DRAIN         (CFG_CLOSE_ON_DRAIN),
        .BANK_AP_DRAIN_ARMED    (CFG_BANK_AP_DRAIN_ARMED),
        .BANK_DRAIN_CLOSE_ARMED (CFG_BANK_DRAIN_CLOSE_ARMED),
        .BANK_AP_SIBLING_HOLD   (CFG_BANK_AP_SIBLING_HOLD),
        .BANK_ROW_FIRE_STALE    (CFG_BANK_ROW_FIRE_STALE),
        .LANE_AGED              (CFG_LANE_AGED),
        .PRE_COURTESY_AGED      (CFG_PRE_COURTESY_AGED),
        .RESTART_QUIESCE        (CFG_RESTART_QUIESCE),
        // ---- bus direction, BANK_PICK ----
        .HAS_RD_PRIO            (CFG_HAS_RD_PRIO),
        .RD_PRIO_EN             (CFG_RD_PRIO_EN),
        .WR_STARVE              (CFG_WR_STARVE),
        .WR_BURST               (CFG_WR_BURST),
        .DIR_OWNS_ROWS          (CFG_DIR_OWNS_ROWS),
        .DIR_HOLD_IDLE          (CFG_DIR_HOLD_IDLE),
        .DIR_ADAPT              (CFG_DIR_ADAPT),
        // ---- streak cap and record fairness ----
        .HAS_STREAK_CAP         (CFG_HAS_STREAK_CAP),
        .STREAK_COL_N           (CFG_STREAK_COL_N),
        // ---- page policy ----
        .HAS_PAGE_POLICY        (CFG_HAS_PAGE_POLICY),
        .PP_TIMEOUT_CLOSE       (CFG_PP_TIMEOUT_CLOSE),
        .PP_TELEMETRY           (CFG_PP_TELEMETRY),
        .PP_OPEN_DRAIN_ARM      (CFG_PP_OPEN_DRAIN_ARM),
        .DEMAND_PIPE            (CFG_DEMAND_PIPE),
        // ---- timers and statistics ----
        .BANK_TW                (CFG_BANK_TW),
        .BANK_EVT_REG           (CFG_BANK_EVT_REG),
        .HAS_STALL_STATS        (CFG_HAS_STALL_STATS),
        // ---- run-time knob latch ----
        .RUNTIME_POLICY_KNOBS   (CFG_RUNTIME_POLICY_KNOBS),
        // ---- per-entry core only (not built at SCHED_CORE = BANK_PICK) ----
        .RUNTIME_PICK_MODES     (CFG_RUNTIME_PICK_MODES),
        .PREPICK_AP_LAST        (CFG_PREPICK_AP_LAST),
        .AP_NEXT_ROW_EARLY      (CFG_AP_NEXT_ROW_EARLY),
        .AP_GUARD_SAME_ROW      (CFG_AP_GUARD_SAME_ROW),
        .PRE_EARLY              (CFG_PRE_EARLY),
        .AP_ON_CONFLICT         (CFG_AP_ON_CONFLICT),
        .FR_AP_DRAIN_OPEN       (CFG_FR_AP_DRAIN_OPEN),
        .FR_ANRE_LANE           (CFG_FR_ANRE_LANE),
        .FR_REF_EARLY           (CFG_FR_REF_EARLY),
        .FR_PRE_HOLD_HIT        (CFG_FR_PRE_HOLD_HIT),
        .FR_FAST_CLASSIFY       (CFG_FR_FAST_CLASSIFY),
        .FR_RD_PRIO             (CFG_FR_RD_PRIO),
        .FR_WR_STARVE           (CFG_FR_WR_STARVE),
        .FR_WR_BURST            (CFG_FR_WR_BURST),
        .FR_DIR_IDLE            (CFG_FR_DIR_IDLE),
        .ROW_HIT_HELD           (CFG_ROW_HIT_HELD)
    ) u_sched_plane (
        .aclk               (aclk),
        .aresetn            (aresetn),
        .page_policy_i      (page_policy_e'(page_policy_i)),
        .dual_issue_en_i    (CFG_DUAL_ISSUE && dual_issue_run_i),
        .fast_rd_en_i       (CFG_FAST_RD_RELEASE),
        .fast_rearm_span_i  (CFG_FAST_REARM_SPAN),
        .knobs_i            (w_knobs),
        .restart_quiesce_en_i(CFG_RESTART_QUIESCE),
        .fair_en_i          (CFG_HAS_STREAK_CAP),
        .fair_cap_i         (8'(CFG_FAIR_CAP)),
        .rd_push_id_i       (w_rd_push_id),
        .wr_push_id_i       (w_wr_push_id),
        .sched_order_mode_i (2'd0),
        .sched_row_sel_i    (2'd0),
        .sched_col_sel_i    (2'd0),
        .sched_access_pref_i(2'd0),
        .sched_wr_high_wm_i (sched_wr_high_wm_i),
        .sched_wr_batch_max_i(sched_wr_batch_max_i),
        .sched_wr_low_wm_i  (sched_wr_low_wm_i),
        .sched_rd_prio_en_i (CFG_HAS_RD_PRIO && CFG_RD_PRIO_EN),
        .sched_wr_starve_i  (12'(CFG_WR_STARVE)),
        .sched_wr_burst_i   (knob_wr_burst_ovr_en_i ? knob_wr_burst_ovr_i : 8'(CFG_WR_BURST)),
        .sched_prio_sub_i   (2'd0),
        .sched_qos_en_i     (1'b0),
        .page_mode_i        (page_mode_i),
        .page_tr_init_i     (page_tr_init_i),
        .ap_mode_en_i       (1'b0),
        .ap_close_i         ('0),
        .timeout_pre_req_i  (1'b0),
        .timeout_pre_bank_i ('0),
        .stall_bp_o         (),
        .stall_refresh_o    (),
        .stall_turnaround_o (),
        .stall_tccd_o       (),
        .stall_actlimit_o   (),
        .stall_banktimer_o  (),
        .stall_noreq_o      (),
        .stall_zq_o         (),
        .stat_page_hit_o    (),
        .stat_row_hit_o     (),
        .stat_page_miss_o   (),
        .stat_page_empty_o  (),
        .stat_act_o         (),
        .stat_pre_o         (),
        .stat_ref_o         (),
        .stat_ref_busy_o    (),
        .memtype_i          (memtype_e'(memtype_i)),
        .t_rcd_i            (t_rcd_i),
        .t_rp_i             (t_rp_i),
        .t_rp_ap_rd_i       (t_rp_ap_rd_i),
        .t_rp_ap_wr_i       (t_rp_ap_wr_i),
        .t_ras_i            (t_ras_i),
        .t_rc_i             (t_rc_i),
        .t_wr_i             (t_wr_i),
        .t_rtp_i            (t_rtp_i),
        .t_faw_i            (t_faw_i),
        .t_rrd_i            (t_rrd_i),
        .t_wtr_i            (t_wtr_i),
        .t_rtw_i            (t_rtw_i),
        .t_ccd_i            (t_ccd_i),
        .t_ccd_l_i          (t_ccd_l_i),
        .t_ccd_s_i          (t_ccd_i),
        .t_rrd_l_i          (t_rrd_l_i),
        .t_rrd_s_i          (t_rrd_i),
        .t_init_wait_i      (16'd0),
        .t_dll_wait_i       (16'd0),
        .t_mrd_wait_i       (8'd0),
        .t_rp_wait_i        (8'd0),
        .t_rfc_wait_i       (8'd0),
        .mr0_i              (16'd0),
        .mr1_i              (16'd0),
        .mr2_i              (16'd0),
        .mr3_i              (16'd0),
        .init_restart_i     (1'b0),
        .init_done_i        (init_done_i),
        .init_cmd_valid_i   (1'b0),
        .init_cmd_op_i      (OP_NOP),
        .init_cmd_bank_i    ('0),
        .init_cmd_row_i     ('0),
        .dfi_init_start_o   (),
        .dfi_init_complete_i(1'b0),
        .init_done_o        (),
        .cl_o               (),
        .cwl_o              (),
        .bl_o               (),
        .t_refi_i           (t_refi_i),
        .refi_reload_i      (1'b0),
        .t_rfc_i            (t_rfc_i),
        .refresh_burst_i    (4'd1),
        .ref_postpone_i     (4'd0),
        .ref_pullin_i       (4'd0),
        .ref_mode_i         (2'd0),
        .ref_trefi_pb_i     (t_refi_i),
        .ref_trfc_pb_i      (t_rfc_i[7:0]),
        .refresh_req_i      (1'b0),
        .refresh_drain_i    (1'b0),
        .refresh_kind_i     (1'b0),
        .refresh_bank_i     ('0),
        .refresh_grant_o    (),
        .zq_req_i           (BENCH_HAS_ZQ && zq_req_i),
        .zq_grant_o         (zq_grant),
        .t_zqcs_i           (BENCH_HAS_ZQ ? t_zqcs_i : 16'd0),
        .maint_req_i        (1'b0),
        .maint_grant_o      (),
        .maint_op_i         (OP_NOP),
        .maint_bank_i       ('0),
        .maint_row_i        ('0),
        .maint_col_i        ('0),
        .maint_extra_i      ('0),
        .maint_busy_i       (1'b0),
        .maint_hold_i       (1'b0),
        .wr_sch_valid_i     (w_wr_sch_v),
        .wr_sch_bank_i      (w_wr_sch_bank),
        .wr_sch_row_i       (w_wr_sch_row),
        .wr_sch_col_i       (w_wr_sch_col),
        .wr_sch_older_i     (w_wr_sch_older),
        .wr_sch_pend_i      (w_wr_sch_pend),
        .wr_sch_age_exceed_i(w_wr_sch_agex),
        .wr_sch_qos_i       (w_wr_sch_qos),
        .wr_sch_head_rel_i  (16'd0),
        .wr_commit_ready_i  (w_wr_commit_rdy),
        .wr_commit_ready_now_i (wr_commit_ready_now),
        .wr_commit_valid_o  (wr_commit_valid),
        .wr_commit_slot_o   (wr_commit_slot),
        .rd_sch_valid_i     (w_rd_sch_v),
        .rd_sch_bank_i      (w_rd_sch_bank),
        .rd_sch_row_i       (w_rd_sch_row),
        .rd_sch_col_i       (w_rd_sch_col),
        .rd_sch_older_i     (w_rd_sch_older),
        .rd_sch_pend_i      ('0),
        .rd_sch_age_exceed_i(w_rd_sch_agex),
        .rd_sch_old_i       (w_rd_sch_old),
        .wr_sch_old_i       (w_wr_sch_old),
        .rd_sch_qos_i       (w_rd_sch_qos),
        .rd_sch_head_rel_i  (16'd0),
        .rd_push_bank_i     ('0),
        .rd_push_row_i      ('0),
        .wr_push_bank_i     ('0),
        .wr_push_row_i      ('0),
        .wr_head_i          (w_wr_head),
        .wr_head2_i         (w_wr_head2),
        .rd_head_i          (w_rd_head),
        .rd_head2_i         (w_rd_head2),
        .wr_lu_i            (w_wr_lu),
        .rd_lu_i            (w_rd_lu),
        .dir_adapt_en_i     (CFG_DIR_ADAPT),
        .dir_wr_hi_i        (6'(CFG_DIR_WR_HI)),
        .dir_wr_lo_i        (6'(CFG_DIR_WR_LO)),
        .dir_idle_i         (8'(CFG_DIR_IDLE)),
        .dir_starve_i       (12'(CFG_DIR_STARVE)),
        .dir_close_i        (4'd0),
        .dir_close_excl_i   (1'b0),
        .rd_slot_x_i        (w_rd_slot_x),
        .wr_slot_x_i        (w_wr_slot_x),
        .wr_sch_blk_o       (w_wr_sch_blk),
        .rd_sch_blk_o       (w_rd_sch_blk),
        .sch_blk_act_o      (w_sch_blk_act),
        .sch_blk_chg_o      (w_sch_blk_chg),
        .sch_blk_chg_rd_bank_o (w_sch_blk_chg_rd_bank),
        .sch_blk_chg_wr_bank_o (w_sch_blk_chg_wr_bank),
        .ins_hold_i         (w_ins_hold),
        .rd_issue_ready_i   (rd_issue_ready),
        .rd_issue_valid_o   (rd_issue_valid),
        .rd_issue_slot_o    (rd_issue_slot),
        .rd_opening_o       (w_rd_opening),
        .wr_commit_cand_o   (w_wr_cmt_cand),
        .rd_issue_cand_o    (w_rd_iss_cand),
        .cand_bank_o        (w_cand_bank),
        .cand_second_o      (w_cand_second),
        .rd_ret_busy_i      (1'b0),
        .cmd_valid_o        (cmd_valid),
        .cmd_ready_i        (cmd_ready),
        .cmd_op_o           (w_cmd_op),
        .cmd_rank_o         (),
        .cmd_bank_o         (cmd_bank),
        .cmd_bg_o           (cmd_bg),
        .cmd_row_o          (cmd_row),
        .cmd_col_o          (cmd_col),
        .cmd_ap_o           (cmd_ap),
        .cmd_extra_o        (),
        .cmd2_act_o         (cmd2_act),
        .cmd2_pre_o         (cmd2_pre),
        .cmd2_bank_o        (cmd2_bank),
        .cmd2_row_o         (cmd2_row),
        .bank_row_active_o  (w_bank_row_active),
        .bank_open_row_o    (w_bank_open_row),
        .busy_o             (sched_busy),
        .cmd_accept_o       (pick_accept),
        .cmd_accept_op_o    (w_pick_accept_op),
        .pick_evt_o         (),
        .dbg_dir_flip_o     (),
        .dbg_dir_o          (),
        .dbg_dir_cause_o    (),
        .dbg_dir_batch_o    (),
        .dbg_ref_pending_o  (),
        .dbg_accept_to_pre_o()
    );

endmodule : mc_store_sched_planes_tb_top

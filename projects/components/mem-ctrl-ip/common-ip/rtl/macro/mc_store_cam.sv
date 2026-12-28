// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_store_cam
// Description: The record CAM storage-plane (pumice, scoria, andesite;
//          MC-060 moved the last two, 2026-12-27). One of the two approved
//          storage-planes; the other is mc_store_bank_fifo. It is the store
//          half of the former mc_axi4_rec_plane (memory-controllers MC-043,
//          design common-ip/docs/mc_record_store.md), cut out unchanged on
//          2026-12-27 when the single mc_axi4_plane took the AXI4 half.
//
//   records (mc_axi4_plane) -> record registers -> mc_rec_wr_cam / mc_rec_rd_cam
//   W beats, whole DRAM bursts (padded by the axi4-plane) -> mc_rec_wr_cam
//   both CAMs -> mc_bank_head_records (HEAD_EXACT, RECORD) -> head / head2 /
//                lookup lanes / per-bank counts and the per-slot facts for
//                the pick core's record lock (mc_common_pkg MC_HX_*)
//   read issue -> rd_alloc_* : one return entry per DRAM burst, taken at
//                issue (the axi4-plane's return is a FIFO in issue order;
//                the CAM's same-id issue gate makes that AR order per id)
//
// Parameters: as the former mc_axi4_rec_plane, less the host-port ones.
//   - AGG_DEPTH: only whether the axi4-plane builds the aggregation CAM
//     (> 0: the read records carry a member mask)
// Notes:
//   - The store never pads: every W beat arrives, zero strobes included.
//   - rd_iss_* (the return ring's issue notify) is not driven by this store:
//     it needs RD_RETURN_RING = 0 on the axi4-plane.
//   - Documentation: common-ip/docs/mc_record_store.md

`include "reset_defs.svh"

module mc_store_cam
    import mc_common_pkg::*;
    import mc_rec_pkg::*;
#(
    parameter int AXI_ID_WIDTH        = 8,
    parameter int AXI_DATA_WIDTH      = 64,
    parameter int NUM_BANKS           = 8,
    parameter int ROW_WIDTH           = 14,
    parameter int COL_WIDTH           = 10,
    parameter int AXI_BEATS_PER_BURST = 4,
    parameter int COL_STRIDE          = 8,
    parameter int NUM_ENTRIES         = 16,
    parameter int N_SRAM_SLOTS        = 16,
    parameter int AGE_WIDTH           = 16,
    parameter logic [MC_LU_N-1:0] CAM_LOOKUP = MC_LU_N'(1) << MC_LU_ROW_HIT,
    parameter bit BANK_CNT            = 1'b1,
    // ISS_FROM_BANK (MC-043 timing round 4): the head records and the read
    // CAM take the issuing record from the pick core's winner bank
    // (iss_bank_i) and the registered head records, not from the issue slot
    // -- for a plane driven by mc_cmd_arb_bank REC_LOCK (pumice_core). 0 =
    // decode the issue slot (any scheduler, e.g. the formal harness's).
    parameter bit ISS_FROM_BANK       = 1'b0,

    // REC_MAX_BURSTS (MC-043 width ruling, 2026-12-11): the longest record in
    // DRAM bursts. The intakes cut a longer transfer into more records
    // (mc_rec_page_split MAX_BURSTS), so any legal AXI burst works; it sizes
    // every record left counter (LW) and the read CAM's bursts-ahead
    // counters. 255 = the longest burst the pumice host side can issue at the
    // shipping geometry (8-bit burst_len on the char generators, one AXI beat
    // per DRAM burst); 256 = no cap.
    parameter int REC_MAX_BURSTS = 255,
    // MC-043 fairness age gate: the CAMs' "in the store >= FAIR_OLD_AGE
    // cycles" flags (a power of 2; 0 = off)
    parameter int FAIR_OLD_AGE   = 0,
    // MC-044 aggregation CAM (common-ip/docs/mc_agg_cam.md): entries per
    // direction in front of the intakes (PRD range 2..8, 4); 0 = not built,
    // and the plane is exactly the MC-043 plane.
    parameter int AGG_DEPTH      = 0,
    // RD_ISS_PIPE (memory-controllers MC-048, design
    // common-ip/docs/mc_record_store.md section 13): one pipeline stage on the
    // read issue's way into the record store (mc_rec_rd_cam ISS_REG). The read
    // CAM's same-id counters take each issue a cycle after the scheduler's
    // fire, the gate's compares become registers loaded at the fire, and
    // every other CAM load takes the issuing entry from this plane's one-hot
    // (w_rd_iss_oh, from flops) instead of decoding the late issue slot. The
    // CAM's outputs, the head records and the scheduler are unchanged cycle
    // for cycle. A build parameter, not a CSR: a runtime select would keep
    // the combinational path in the netlist. 0 = the MC-043 plane, wire for
    // wire.
    parameter bit RD_ISS_PIPE    = 1'b0,
    // HR_ISS_OH / HR_GS_REG (memory-controllers MC-049, design
    // common-ip/docs/mc_record_store.md section 14): stages inside the head
    // records' formation (mc_bank_head_records ISS_OH_REG / GS_HIT_REG).
    // HR_ISS_OH: the issuing entry from registered per-entry head / lane
    // flags (exact, cycle-identical; needs ISS_FROM_BANK). HR_GS_REG: the
    // gate-soon hint's row-hit guard on a registered hit (a hint only).
    parameter bit HR_ISS_OH      = 1'b1,
    parameter bit HR_GS_REG      = 1'b1,
    // HR_INS_TOT (MC-049): the read CAM's same-id total as r_ahead + r_left
    // from flops (mc_rec_rd_cam TOT_SPLIT): the insert's add leaves the path
    // after its youngest-record select. Exact.
    parameter bit HR_INS_TOT     = 1'b1,
    // Derived
    parameter int IW   = AXI_ID_WIDTH,
    parameter int DW   = AXI_DATA_WIDTH,
    parameter int SW   = AXI_DATA_WIDTH / 8,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int PTRW = $clog2(NUM_ENTRIES),
    parameter int CNTW = $clog2(NUM_ENTRIES + 1),
    parameter int LW   = $clog2(REC_MAX_BURSTS + 1),
    parameter int BCW  = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1

) (
    input  logic                     aclk,
    input  logic                     aresetn,

    //=========================================================================
    // Record interface from mc_axi4_plane (the same for every storage-plane)
    //=========================================================================
    input  logic                     aw_rec_valid_i,
    output logic                     aw_rec_ready_o,
    input  mc_rec_wr_t               aw_rec_i,
    input  logic                     wd_valid_i,      // whole DRAM bursts, padded
    output logic                     wd_ready_o,
    input  logic [DW-1:0]            wd_data_i,
    input  logic [SW-1:0]            wd_strb_i,
    input  logic                     wd_last_i,       // last beat of a burst (unused: the CAM counts)
    output logic                     wr_done_valid_o, // one per AW, AW order
    input  logic                     wr_done_ready_i,
    output logic [IW-1:0]            wr_done_id_o,
    input  logic                     ar_rec_valid_i,
    output logic                     ar_rec_ready_o,
    input  mc_rec_rd_t               ar_rec_i,
    input  logic [AXI_BEATS_PER_BURST-1:0] ar_rec_mlast_i,
    // read return entry, one per DRAM burst, taken at issue
    output logic                     rd_alloc_valid_o,
    input  logic                     rd_alloc_ready_i,
    output logic [IW-1:0]            rd_alloc_id_o,
    output logic [BCW-1:0]           rd_alloc_skip_o,
    output logic [BCW-1:0]           rd_alloc_keep_o,
    output logic                     rd_alloc_last_o,
    output logic [AXI_BEATS_PER_BURST-1:0] rd_alloc_mlast_o,
    // live records per direction (the axi4-plane's aggregation backlog)
    output logic [CNTW-1:0]          wr_live_o,
    output logic [CNTW-1:0]          rd_live_o,

    //=========================================================================
    // Scheduler contract: per-slot vectors (registered fields)
    //=========================================================================
    input  logic [7:0]                          sched_age_thresh_i,
    output logic [NUM_ENTRIES-1:0]              wr_sch_valid_o,   // next burst's data in
    output logic [NUM_ENTRIES-1:0]              wr_sch_pend_o,    // bursts left, data not in
    output logic [NUM_ENTRIES*BKW-1:0]          wr_sch_bank_o,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0]    wr_sch_row_o,
    output logic [NUM_ENTRIES*COL_WIDTH-1:0]    wr_sch_col_o,     // the next burst's column
    output logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  wr_sch_older_o,
    output logic [NUM_ENTRIES-1:0]              wr_sch_age_exceed_o,
    output logic [NUM_ENTRIES-1:0]              wr_sch_old_o,     // FAIR_OLD_AGE (age gate)
    output logic [NUM_ENTRIES*4-1:0]            wr_sch_qos_o,
    output logic [NUM_ENTRIES-1:0]              rd_sch_valid_o,   // live: a row candidate
    output logic [NUM_ENTRIES*BKW-1:0]          rd_sch_bank_o,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0]    rd_sch_row_o,
    output logic [NUM_ENTRIES*COL_WIDTH-1:0]    rd_sch_col_o,
    output logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  rd_sch_older_o,
    output logic [NUM_ENTRIES-1:0]              rd_sch_age_exceed_o,
    output logic [NUM_ENTRIES-1:0]              rd_sch_old_o,     // FAIR_OLD_AGE (age gate)
    output logic [NUM_ENTRIES*4-1:0]            rd_sch_qos_o,
    // the record lock's per-slot facts (mc_common_pkg MC_HX_*), from flops
    output logic [NUM_ENTRIES-1:0][MC_HX_W-1:0] rd_slot_x_o,
    output logic [NUM_ENTRIES-1:0][MC_HX_W-1:0] wr_slot_x_o,
    // the id of the record each CAM is offered this cycle (streak cap)
    output logic [IW-1:0]                       rd_push_id_o,
    output logic [IW-1:0]                       wr_push_id_o,

    //=========================================================================
    // Scheduler contract: per-bank head records
    //=========================================================================
    input  logic [NUM_BANKS-1:0]                bank_row_active_i,
    input  logic [NUM_BANKS*ROW_WIDTH-1:0]      bank_open_row_i,
    output mc_head_rec_t [NUM_BANKS-1:0]        wr_head_o,
    output mc_head_rec_t [NUM_BANKS-1:0]        wr_head2_o,
    output mc_head_rec_t [NUM_BANKS-1:0]        rd_head_o,
    output mc_head_rec_t [NUM_BANKS-1:0]        rd_head2_o,
    output mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] wr_lu_o,
    output mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] rd_lu_o,
    output logic [NUM_BANKS-1:0][CNTW-1:0]      wr_bank_cnt_o,
    output logic [NUM_BANKS-1:0][CNTW-1:0]      rd_bank_cnt_o,
    // the scheduler plane's MC-037 streak block (registers), applied by the
    // exact records
    input  logic [NUM_ENTRIES-1:0]              wr_sch_blk_i,
    input  logic [NUM_ENTRIES-1:0]              rd_sch_blk_i,
    input  logic                                sch_blk_act_i,
    input  logic                                sch_blk_chg_i,
    input  wire logic [NUM_ENTRIES-1:0]         rd_opening_i = '0,   // MC-043: the pick core's rows-being-opened (read slots)
    // MC-043 B2: the banks the block change resyncs, per direction
    input  wire logic [NUM_BANKS-1:0]           sch_blk_chg_rd_bank_i = '1,
    input  wire logic [NUM_BANKS-1:0]           sch_blk_chg_wr_bank_i = '1,
    // MC-043 B1: per bank, a request for the bank's open row waits at the
    // record insert (registered from the insert registers and the row image)
    output logic [NUM_BANKS-1:0]                ins_hold_o,
    // the pick core's winner bank (mc_scheduler_plane cand_bank_o, a flop):
    // the head records derive the issuing record from it (MC-043 timing
    // round 4, mc_bank_head_records iss_bank_i)
    input  wire logic [BKW-1:0]                 iss_bank_i = '0,

    //=========================================================================
    // Scheduler -> CAMs: one burst per issue
    //=========================================================================
    input  logic                                wr_commit_valid_i,
    input  logic [PTRW-1:0]                     wr_commit_slot_i,
    output logic                                wr_commit_ready_o,
    output logic                                wr_commit_ready_now_o,
    input  logic                                rd_issue_valid_i,
    input  logic [PTRW-1:0]                     rd_issue_slot_i,
    output logic                                rd_issue_ready_o,   // return FIFO room (an entry per burst)
    //=========================================================================
    // Write data drain -> DFI
    //=========================================================================
    output logic                                wr_cm_rd_valid_o,
    input  logic                                wr_cm_rd_ready_i,
    output logic [DW-1:0]                       wr_cm_rd_data_o,
    output logic [SW-1:0]                       wr_cm_rd_strb_o,
    output logic                                wr_cm_rd_last_o,

    //=========================================================================
    // Observability
    //=========================================================================
    output logic                                ev_aw_stall_o,     // a write record waits for a CAM slot / B entry
    output logic                                ev_ar_stall_o,     // a read record waits for a CAM slot
    output logic                                busy_o
);

    assign wr_live_o = CNTW'($countones(wr_sch_valid_o | wr_sch_pend_o));
    assign rd_live_o = CNTW'($countones(rd_sch_valid_o));

    generate if ((REC_MAX_BURSTS < 1) || (REC_MAX_BURSTS > 256)) begin : g_bad_cap
        $error("mc_store_cam: REC_MAX_BURSTS must be 1..256");
    end endgenerate
    generate if ((LW < $clog2(REC_MAX_BURSTS + 1)) || (LW > MC_REC_LEFT_W)) begin : g_bad_lw
        $error("mc_store_cam: LW cannot hold a REC_MAX_BURSTS-burst record");
    end endgenerate

    // ======================================================================
    // Write side: intake -> CAM, B back
    // ======================================================================
    logic        w_aw_rec_valid, w_aw_rec_ready;
    mc_rec_wr_t  w_aw_rec;
    logic        w_wrc_busy;

    // ---- intake -> CAM record register (MC-043 timing round 1) --------------
    // A forward register slice on each direction's record: the intake's page
    // split and address map (combinational from the AXI skid head) end at a
    // flop instead of running into the CAM's insert and the head records'
    // insert / allocation compares. Full rate (one record per cycle: the
    // upstream ready is "empty, or the CAM takes it now"); +1 cycle from an
    // AR / AW to its first record in the CAM.
    // c24: two deep. While the CAM has no free entry, the record behind the
    // offered one waits here too, where the write head records can count it
    // as demand for its row (pins1_*): the same-row record that keeps a row
    // open was otherwise still in the intake when its row's last column
    // decided its auto-precharge.
    logic        r_aw_rec_valid, r_aw_rec1_valid;
    mc_rec_wr_t  r_aw_rec, r_aw_rec1;
    logic        w_awr_pop, w_awr_push;
    assign aw_rec_ready_o    = !r_aw_rec1_valid || w_aw_rec_ready;
    assign w_aw_rec_valid = r_aw_rec_valid;
    assign w_aw_rec       = r_aw_rec;
    assign w_awr_pop      = r_aw_rec_valid && w_aw_rec_ready;
    assign w_awr_push     = aw_rec_valid_i && aw_rec_ready_o;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_aw_rec_valid  <= 1'b0;
            r_aw_rec1_valid <= 1'b0;
        end else begin
            if (r_aw_rec1_valid) begin
                if (w_awr_pop) r_aw_rec1_valid <= w_awr_push;   // rec1 moves up; a push refills it
            end else if (r_aw_rec_valid) begin
                if (w_awr_push && !w_awr_pop) r_aw_rec1_valid <= 1'b1;
                if (w_awr_pop && !w_awr_push) r_aw_rec_valid  <= 1'b0;
            end else begin
                r_aw_rec_valid <= w_awr_push;
            end
        end
    )
    always_ff @(posedge aclk) begin
        if (r_aw_rec1_valid) begin
            if (w_awr_pop) begin
                r_aw_rec <= r_aw_rec1;
                if (w_awr_push) r_aw_rec1 <= aw_rec_i;
            end
        end else if (r_aw_rec_valid) begin
            if (w_awr_push && w_awr_pop)  r_aw_rec  <= aw_rec_i;
            if (w_awr_push && !w_awr_pop) r_aw_rec1 <= aw_rec_i;
        end else if (w_awr_push) begin
            r_aw_rec <= aw_rec_i;
        end
    end

    mc_rec_ev_t                 w_wr_ev, w_rd_ev;
    logic [NUM_ENTRIES-1:0]     w_wr_drop;
    logic [NUM_ENTRIES-1:0]     w_rd_colok_nx, w_rd_gsoon_nx, w_rd_colok_iss, w_rd_gsoon_iss;
    logic                       w_rd_ins_gated, w_rd_ins_gated_iss;
    logic [NUM_ENTRIES-1:0]     w_rd_iss_oh;
    logic [NUM_ENTRIES-1:0]     w_rd_iss_oh_hr;   // HR_ISS_OH: u_rd_heads' own
    logic [NUM_ENTRIES*LW-1:0]  w_wr_left, w_rd_left;
    logic [NUM_ENTRIES-1:0]     w_wr_lgt1, w_wr_lgt2, w_wr_lgt3;   // write CAM left > 1/2/3 flops
    logic [NUM_ENTRIES-1:0]     w_rd_col_ok;
    logic [NUM_ENTRIES-1:0]     w_rd_gsoon;     // gated reads whose gate opens soon (hint)
    logic [NUM_ENTRIES-1:0]     w_rd_oldest;    // the oldest live read record (first-come tie-break)
    // early request (same-id chains): the read CAM's hints and the records each waits on
    logic [NUM_ENTRIES-1:0]     w_rd_gp1_nx, w_rd_gp2_nx, w_rd_gp1_iss, w_rd_gp2_iss;
    logic [NUM_ENTRIES-1:0][NUM_ENTRIES-1:0] w_rd_pred_oh, w_rd_pred2_oh;

    mc_rec_wr_cam #(
        .NUM_ENTRIES        (NUM_ENTRIES),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .AXI_ID_WIDTH       (IW),
        .AXI_DATA_WIDTH     (DW),
        .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
        .COL_STRIDE         (COL_STRIDE),
        .MAX_BURSTS         (REC_MAX_BURSTS),
        .AGE_WIDTH          (AGE_WIDTH),
        .OLD_AGE            (FAIR_OLD_AGE),
        .N_SRAM_SLOTS       (N_SRAM_SLOTS)
    ) u_wr_cam (
        .aclk               (aclk),
        .aresetn            (aresetn),
        .ins_valid_i        (w_aw_rec_valid),
        .ins_ready_o        (w_aw_rec_ready),
        .ins_rec_i          (w_aw_rec),
        .wd_valid_i         (wd_valid_i),
        .wd_ready_o         (wd_ready_o),
        .wd_data_i          (wd_data_i),
        .wd_strb_i          (wd_strb_i),
        .sch_valid_o        (wr_sch_valid_o),
        .sch_pend_o         (wr_sch_pend_o),
        .sch_lgt1_o         (w_wr_lgt1),
        .sch_lgt2_o         (w_wr_lgt2),
        .sch_lgt3_o         (w_wr_lgt3),
        .sch_bank_o         (wr_sch_bank_o),
        .sch_row_o          (wr_sch_row_o),
        .sch_col_o          (wr_sch_col_o),
        .sch_older_o        (wr_sch_older_o),
        .age_thresh_i       (sched_age_thresh_i),
        .sch_age_exceed_o   (wr_sch_age_exceed_o),
        .sch_old_o          (wr_sch_old_o),
        .sch_qos_o          (wr_sch_qos_o),
        .sch_left_o         (w_wr_left),
        .sch_more_o         (),
        .sch_drop_o         (w_wr_drop),
        .commit_valid_i     (wr_commit_valid_i),
        .commit_slot_i      (wr_commit_slot_i),
        .commit_ready_o     (wr_commit_ready_o),
        .commit_ready_now_o (wr_commit_ready_now_o),
        .cm_rd_valid_o      (wr_cm_rd_valid_o),
        .cm_rd_ready_i      (wr_cm_rd_ready_i),
        .cm_rd_data_o       (wr_cm_rd_data_o),
        .cm_rd_strb_o       (wr_cm_rd_strb_o),
        .cm_rd_last_o       (wr_cm_rd_last_o),
        .commit_done_valid_o(wr_done_valid_o),
        .commit_done_ready_i(wr_done_ready_i),
        .commit_done_id_o   (wr_done_id_o),
        .commit_done_nrec_o (),
        .ev_o               (w_wr_ev),
        .pool_head_o        (),
        .pool_fill_o        (),
        .pool_alloc_o       (),
        .busy_o             (w_wrc_busy)
    );
    // ======================================================================
    // Read side: intake -> CAM -> return FIFO (entry at issue) -> intake R
    // ======================================================================
    logic        w_ar_rec_valid, w_ar_rec_ready;
    mc_rec_rd_t  w_ar_rec;
    logic        w_rdc_busy;
    // the read record register (see the write side's)
    logic        r_ar_rec_valid;
    mc_rec_rd_t  r_ar_rec;
    // MC-044: the record's member mask (0 unless AGG_DEPTH > 0)
    logic [AXI_BEATS_PER_BURST-1:0] r_ar_mlast;
    assign ar_rec_ready_o    = !r_ar_rec_valid || w_ar_rec_ready;
    assign w_ar_rec_valid = r_ar_rec_valid;
    assign w_ar_rec       = r_ar_rec;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_ar_rec_valid <= 1'b0;
        else if (ar_rec_ready_o)       r_ar_rec_valid <= ar_rec_valid_i;
    )
    always_ff @(posedge aclk)
        if (ar_rec_ready_o && ar_rec_valid_i) begin
            r_ar_rec   <= ar_rec_i;
            r_ar_mlast <= ar_rec_mlast_i;
        end

    mc_rec_rd_cam #(
        .NUM_ENTRIES        (NUM_ENTRIES),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .AXI_ID_WIDTH       (IW),
        .AGE_WIDTH          (AGE_WIDTH),
        .OLD_AGE            (FAIR_OLD_AGE),
        .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
        .COL_STRIDE         (COL_STRIDE),
        .LW                 (LW),
        .ISS_OH             (ISS_FROM_BANK),
        .HAS_MLAST          (AGG_DEPTH > 0),
        .ISS_REG            (RD_ISS_PIPE),
        .TOT_SPLIT          (HR_INS_TOT)
    ) u_rd_cam (
        .aclk            (aclk),
        .aresetn         (aresetn),
        .ins_valid_i     (w_ar_rec_valid),
        .ins_ready_o     (w_ar_rec_ready),
        .ins_rec_i       (w_ar_rec),
        .ins_mlast_i     (r_ar_mlast),
        .sch_valid_o     (rd_sch_valid_o),
        .sch_col_ok_o    (w_rd_col_ok),
        .sch_gsoon_o     (w_rd_gsoon),
        .sch_oldest_o    (w_rd_oldest),
        .sch_colok_nx_o  (w_rd_colok_nx),
        .sch_gsoon_nx_o  (w_rd_gsoon_nx),
        .ins_gated_o     (w_rd_ins_gated),
        .sch_colok_iss_o (w_rd_colok_iss),
        .sch_gsoon_iss_o (w_rd_gsoon_iss),
        .ins_gated_iss_o (w_rd_ins_gated_iss),
        .sch_gp1_nx_o    (w_rd_gp1_nx),
        .sch_gp2_nx_o    (w_rd_gp2_nx),
        .sch_gp1_iss_o   (w_rd_gp1_iss),
        .sch_gp2_iss_o   (w_rd_gp2_iss),
        .sch_pred_oh_o   (w_rd_pred_oh),
        .sch_pred2_oh_o  (w_rd_pred2_oh),
        .iss_oh_i        (w_rd_iss_oh),
        .sch_sid_o       (),
        .sch_more_o      (),
        .sch_bank_o      (rd_sch_bank_o),
        .sch_row_o       (rd_sch_row_o),
        .sch_col_o       (rd_sch_col_o),
        .sch_id_o        (),
        .sch_left_o      (w_rd_left),
        .sch_older_o     (rd_sch_older_o),
        .age_thresh_i    (sched_age_thresh_i),
        .sch_age_exceed_o(rd_sch_age_exceed_o),
        .sch_old_o       (rd_sch_old_o),
        .sch_qos_o       (rd_sch_qos_o),
        .issue_valid_i   (rd_issue_valid_i),
        .issue_ready_o   (rd_issue_ready_o),
        .issue_slot_i    (rd_issue_slot_i),
        .iss_valid_o     (rd_alloc_valid_o),
        .iss_ready_i     (rd_alloc_ready_i),
        .iss_id_o        (rd_alloc_id_o),
        .iss_skip_o      (rd_alloc_skip_o),
        .iss_keep_o      (rd_alloc_keep_o),
        .iss_last_o      (rd_alloc_last_o),
        .iss_mlast_o     (rd_alloc_mlast_o),
        .ev_o            (w_rd_ev),
        .busy_o          (w_rdc_busy)
    );

    // ======================================================================
    // The record lock's per-slot facts (flops of the CAMs)
    // ======================================================================
    always_comb begin
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            rd_slot_x_o[i]              = '0;
            rd_slot_x_o[i][MC_HX_MORE]  = w_rd_left[i*LW +: LW] > LW'(1);
            rd_slot_x_o[i][MC_HX_MORE2] = w_rd_left[i*LW +: LW] > LW'(2);
            rd_slot_x_o[i][MC_HX_COLOK] = w_rd_col_ok[i];
            rd_slot_x_o[i][MC_HX_GSOON] = w_rd_gsoon[i];
            rd_slot_x_o[i][MC_HX_OLDEST] = w_rd_oldest[i];
            wr_slot_x_o[i]              = '0;
            wr_slot_x_o[i][MC_HX_MORE]  = w_wr_left[i*LW +: LW] > LW'(1);
            wr_slot_x_o[i][MC_HX_MORE2] = w_wr_left[i*LW +: LW] > LW'(2);
            wr_slot_x_o[i][MC_HX_COLOK] = 1'b1;
        end
    end

    assign rd_push_id_o = w_ar_rec.id[IW-1:0];

    // ======================================================================
    // The read record that issues if the core fires (MC-043 timing round 4)
    // ======================================================================
    // The pick core's candidate for the winner bank's read pair, from the
    // registered head records (mc_cmd_arb_bank w_cand on an exact store with
    // REC_LOCK: the row-hit lane record when valid and the head is neither
    // an ungated row hit nor age-exceeded, else the head; the same rule as
    // mc_bank_head_records ISS_FROM_BANK). One-hot by slot, for the read
    // CAM's *_iss precomputes (ISS_OH): flops and the winner bank only.
    always_comb
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            automatic logic [BKW-1:0] bk = rd_sch_bank_o[i*BKW +: BKW];
            automatic logic           ls = CAM_LOOKUP[MC_LU_ROW_HIT] && rd_lu_o[MC_LU_ROW_HIT][bk].vld
                                        && !(rd_head_o[bk].vld && ((rd_head_o[bk].hit && !rd_head_o[bk].gated)
                                                                   || rd_head_o[bk].age_exceed));
            automatic mc_head_rec_t   c  = ls ? rd_lu_o[MC_LU_ROW_HIT][bk] : rd_head_o[bk];
            w_rd_iss_oh[i] = (HR_ISS_OH && ISS_FROM_BANK) ? w_rd_iss_oh_hr[i]
                           : ((bk == iss_bank_i) && c.vld && (c.slot == MC_HEAD_SLOT_W'(i)));
        end
`ifndef SYNTHESIS
`ifndef FORMAL
    always @(posedge aclk)
        if (aresetn && ISS_FROM_BANK && rd_issue_valid_i && rd_issue_ready_o)
            assert (w_rd_iss_oh == (NUM_ENTRIES'(1) << rd_issue_slot_i))
              else $error("mc_store_cam @%0t: read issue of slot %0d, derived entry %b (bank %0d)",
                          $time, rd_issue_slot_i, w_rd_iss_oh, iss_bank_i);
`endif
`endif
    assign wr_push_id_o = w_aw_rec.id[IW-1:0];

    // ======================================================================
    // Exact per-bank head records over the record CAMs (STEP event)
    // ======================================================================
    mc_bank_head_records #(
        .NUM_ENTRIES (NUM_ENTRIES),
        .NUM_BANKS   (NUM_BANKS),
        .ROW_WIDTH   (ROW_WIDTH),
        .HEAD_EXACT  (1'b1),
        .CAM_LOOKUP  (CAM_LOOKUP),
        .BANK_CNT    (BANK_CNT),
        .RECORD      (1'b1),
        .LEFT_W      (LW),
        .LEFT_FLAGS  (1'b1),
        .ISS_FROM_BANK(ISS_FROM_BANK),
        .ISS_OH_REG  (HR_ISS_OH && ISS_FROM_BANK)
    ) u_wr_heads (
        .clk              (aclk),
        .rst_n            (aresetn),
        .sch_valid_i      (wr_sch_valid_o),
        .sch_pend_i       (wr_sch_pend_o),
        .sch_lgt1_i       (w_wr_lgt1),
        .sch_lgt2_i       (w_wr_lgt2),
        .sch_lgt3_i       (w_wr_lgt3),
        .sch_bank_i       (wr_sch_bank_o),
        .sch_row_i        (wr_sch_row_o),
        .sch_older_i      (wr_sch_older_o),
        .sch_age_exceed_i (wr_sch_age_exceed_o),
        .bank_row_active_i(bank_row_active_i),
        .bank_open_row_i  (bank_open_row_i),
        .ev_i             (w_wr_ev.base),
        .blk_i            (wr_sch_blk_i),
        .blk_act_i        (sch_blk_act_i),
        .blk_chg_i        (sch_blk_chg_i),
        .blk_chg_bank_i   (sch_blk_chg_wr_bank_i),
        .step_i           (w_wr_ev.step),
        .step_slot_i      (w_wr_ev.step_slot),
        .sch_col_ok_i     ('1),
        .sch_left_i       (w_wr_left),
        .ins_left_i       ('0),          // a write ins is a pending record returning: its own left is read
        // close-on-drain on records: a PENDING write record (admitted, its
        // next burst's data not in yet) and this cycle's admission DO hold a
        // same-row AP back (BUG-027, as the per-burst CAM). The fix round
        // (round 11 cause 1) had narrowed both to '0; the records of a
        // bank whose only work is one row then read "drained" for the ~3
        // cycles each AW waits for its data, and the last schedulable column
        // took the AP: close_page half_threads thr4 paid 139 AP closes + 140
        // re-ACTs over 1,024 writes, 1,279 write cycles against 1,072 (MC-043
        // close_page half-burst group). An admitted record is known demand
        // for the row; where the bank's next column goes to another row
        // instead, the row lane's PRE closes it.
        .sch_bsr_pend_i   ('1),
        .alloc_bsr_i      (1'b1),
        .pins_vld_i       (r_aw_rec_valid),             // c23: the record register (a flop)
        .pins_bank_i      (BKW'(r_aw_rec.bank)),
        .pins_row_i       (ROW_WIDTH'(r_aw_rec.row)),
        .pins1_vld_i      (r_aw_rec1_valid),            // c24: the record behind it
        .pins1_bank_i     (BKW'(r_aw_rec1.bank)),
        .pins1_row_i      (ROW_WIDTH'(r_aw_rec1.row)),
        .iss_i            (wr_commit_valid_i && wr_commit_ready_now_o),
        .sch_drop_i       (w_wr_drop),
        .sch_colok_nx_i   ('1),
        .sch_gsoon_nx_i   ('0),
        .ins_gated_i      (1'b0),
        .sch_colok_iss_i  ('1),
        .sch_gsoon_iss_i  ('0),
        .ins_gated_iss_i  (1'b0),
        .iss_bank_i       (iss_bank_i),
        .head_o           (wr_head_o),
        .head2_o          (wr_head2_o),
        .lu_o             (wr_lu_o),
        .cnt_o            (wr_bank_cnt_o),
        .iss_oh_o         ()
    );

    mc_bank_head_records #(
        .NUM_ENTRIES (NUM_ENTRIES),
        .NUM_BANKS   (NUM_BANKS),
        .ROW_WIDTH   (ROW_WIDTH),
        .HEAD_EXACT  (1'b1),
        .CAM_LOOKUP  (CAM_LOOKUP),
        .BANK_CNT    (BANK_CNT),
        .RECORD      (1'b1),
        .LEFT_W      (LW),
        .ISS_FROM_BANK(ISS_FROM_BANK),
        .ISS_OH_REG  (HR_ISS_OH && ISS_FROM_BANK),
        .GS_HIT_REG  (HR_GS_REG)
    ) u_rd_heads (
        .clk              (aclk),
        .rst_n            (aresetn),
        .sch_valid_i      (rd_sch_valid_o),
        .sch_pend_i       ('0),          // a read record is schedulable from insert
        .sch_bank_i       (rd_sch_bank_o),
        .sch_row_i        (rd_sch_row_o),
        .sch_older_i      (rd_sch_older_o),
        .sch_age_exceed_i (rd_sch_age_exceed_o),
        .bank_row_active_i(bank_row_active_i),
        .bank_open_row_i  (bank_open_row_i),
        .ev_i             (w_rd_ev.base),
        .blk_i            (rd_sch_blk_i),
        .blk_act_i        (sch_blk_act_i),
        .blk_chg_i        (sch_blk_chg_i),
        .blk_chg_bank_i   (sch_blk_chg_rd_bank_i),
        .step_i           (w_rd_ev.step),
        .step_slot_i      (w_rd_ev.step_slot),
        .sch_col_ok_i     (w_rd_col_ok),
        .sch_left_i       (w_rd_left),
        .ins_left_i       (LW'(w_ar_rec.left)),
        .iss_i            (rd_issue_valid_i && rd_issue_ready_o),
        .sch_drop_i       ('0),          // a read record never goes pending
        .sch_colok_nx_i   (w_rd_colok_nx),
        .sch_gsoon_nx_i   ('0),           // the hint rides sch_gp1 (row-hit guarded)
        .ins_gated_i      (w_rd_ins_gated),
        .sch_colok_iss_i  (w_rd_colok_iss),
        .sch_gsoon_iss_i  ('0),   // the hint rides sch_gp1 (row-hit guarded)
        .sch_gp1_nx_i     (w_rd_gp1_nx),
        .sch_opening_i    (rd_opening_i),
        .sch_gp2_nx_i     (w_rd_gp2_nx),
        .sch_gp1_iss_i    (w_rd_gp1_iss),
        .sch_gp2_iss_i    (w_rd_gp2_iss),
        .sch_pred_oh_i    (w_rd_pred_oh),
        .sch_pred2_oh_i   (w_rd_pred2_oh),
        .ins_gated_iss_i  (w_rd_ins_gated_iss),
        .iss_bank_i       (iss_bank_i),
        .head_o           (rd_head_o),
        .head2_o          (rd_head2_o),
        .lu_o             (rd_lu_o),
        .cnt_o            (rd_bank_cnt_o),
        .iss_oh_o         (w_rd_iss_oh_hr)
    );

    // ======================================================================
    // Observability
    // ======================================================================
    assign ev_aw_stall_o  = w_aw_rec_valid && !w_aw_rec_ready;
    assign ev_ar_stall_o  = w_ar_rec_valid && !w_ar_rec_ready;
    assign busy_o = w_wrc_busy || w_rdc_busy || r_aw_rec_valid || r_aw_rec1_valid || r_ar_rec_valid;

    wire _unused = &{1'b0, w_wr_ev.step_bank, w_rd_ev.step_bank, wd_last_i};

    // ---- MC-043 B1: a request for a bank's open row REFUSED at the insert ----
    // (the CAM full) while a streak-cap batch holds the store's records back
    // (sch_blk_act_i): the request is late only because of the batch. A
    // request merely passing the insert register shows in behind_same_row
    // a cycle later and must not hold the row (multigen / windows mixed)
    // (the insert registers r_ar_rec / r_aw_rec and the row image, all flops;
    // registered once more so nothing here reaches the pick core's AP term)
    // Only the OFFERED write record (r_aw_rec) is checked, not r_aw_rec1
    // behind it (c24), on purpose: this hold names a request the insert
    // REFUSED while a batch holds the store back, and only the offered record
    // is refused; r_aw_rec1 is queued, not refused. Row demand from both is
    // counted elsewhere -- the write head records' behind_same_row (pins_* /
    // pins1_*) -- which keeps a row open for its last column's AP decision;
    // this term instead lifts the row's streak-cap block, and widening it to
    // a queued record would hold rows for requests that are merely passing
    // (the multigen / windows mixed loss noted above).
    logic [NUM_BANKS-1:0] r_ins_hold;
    logic [NUM_BANKS-1:0] w_ins_hold;
    always_comb
        for (int b = 0; b < NUM_BANKS; b++)
            w_ins_hold[b] = bank_row_active_i[b] && sch_blk_act_i
                && ((r_ar_rec_valid && !w_ar_rec_ready && (int'(r_ar_rec.bank) == b)
                     && (ROW_WIDTH'(r_ar_rec.row) == bank_open_row_i[b*ROW_WIDTH +: ROW_WIDTH]))
                 || (r_aw_rec_valid && !w_aw_rec_ready && (int'(r_aw_rec.bank) == b)
                     && (ROW_WIDTH'(r_aw_rec.row) == bank_open_row_i[b*ROW_WIDTH +: ROW_WIDTH])));
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_ins_hold <= '0;
        else                        r_ins_hold <= w_ins_hold;
    )
    assign ins_hold_o = r_ins_hold;

endmodule : mc_store_cam

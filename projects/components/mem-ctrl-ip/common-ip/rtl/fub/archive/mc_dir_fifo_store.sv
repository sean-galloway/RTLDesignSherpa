// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_dir_fifo_store
// Purpose: aplite's storage plane (memory-controllers MC-051, the DDR2 budget
//          flavor; docs/aplite_uarch_proposal.md, ruled 2026-12-23): ONE
//          in-order queue per direction, with the same ports and the same
//          plane contract as mc_bank_fifo_store, so the scheduler plane's
//          BANK_PICK core runs on it unchanged.
//
//          Each direction is a ring of NUM_ENTRIES positions, and a position
//          IS the slot the pick commits / issues by. Everything leaves in ring
//          order: write data fills in AW order, commits take the head, the
//          drain fetches committed entries in commit order, and Bs leave in
//          drain order, which is AW order. So there is no free-slot search, no
//          fill-order FIFO, no drain queue and no B release queue: pointers
//          into the ring replace all four (mc_bank_fifo_store has them because
//          its sixteen bank queues let commits leave in any order).
//
//          Write ring pointers, oldest to youngest (each PTRW+1 bits, the MSB
//          a wrap bit):
//              r_wd  drain : the next committed entry to fetch (frees it)
//              r_wc  commit: the head, the next entry the pick may commit
//              r_wf  fill  : the next admitted entry to receive W beats
//              r_wt  tail  : the next free position (AW admit)
//          with r_wd <= r_wc <= r_wf <= r_wt in ring order. Read ring:
//              r_ri  issue : the head
//              r_rt  tail
//
//          The records (mc_head_rec_t) are EXACT: formed from the post-edge
//          ring (this cycle's commit / issue / fill already applied) and
//          registered, so the pick (mc_cmd_arb_bank EXACT_REC, which GATED_ROW
//          sets) has no pop shadow. That is what makes a bank switch cheap in
//          an in-order queue: the entry behind the head is shown as a gated
//          record with gsoon (its gate opens soon) whenever it is the very
//          next entry, so the pick decodes its column ahead and the column
//          fires in the cycle after the head's, when the exact record shows
//          it as the head. Without it a bank switch cost about six cycles
//          (record, then decode, then request, after the pop), and the char
//          suite measured 0.588x granite (MC-051 step 2, 2026-12-23). The
//          records:
//            - head, at the head entry's bank: a write once its data has
//              landed, a read at once.
//            - head2, at the same bank: the entry behind the head when it is
//              in the head's bank (unread by an EXACT_REC pick; kept for the
//              plane contract).
//            - the bank-prepare register (prep_win_i != 0): the first entry
//              within prep_win_i positions behind the head whose bank is not
//              the head's, shown at its bank with `gated` set: a ROW candidate
//              only (ACT / PRE), never a column (mc_cmd_arb_bank GATED_ROW);
//              `gsoon` when it is the entry right behind the head (and, for a
//              write, filled): the pick may decode its column, not fire it.
//              An entry whose row is already open shows a gated hit, which
//              the pick takes as nothing to do, and still takes the
//              register's turn (the model's la_max 1 rule, MC-051 step 1).
//          At most three records per direction are valid, all others 0.
//
//          The model (references/ramulator2, aplite controller, lane 3,
//          lookahead 4, la_max 1) priced this at 0.880x granite at pool 16
//          and 0.854x at 8 (MC-051, 2026-12-22).
//
//          Combining (MERGE_EN), the pool age and the CAM lookups do not
//          exist here: one in-order queue has nothing to combine out of order
//          and nothing older than its head.

`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_dir_fifo_store
    import mc_common_pkg::*;
#(
    parameter int NUM_ENTRIES        = 8,   // ring positions per direction; a power of two >= 2
    parameter bit HEAD2_EN           = 1'b1,// 0 = no second record (head2 outputs constant 0)
    parameter int PREP_WIN_MAX       = 4,   // positions behind the head the bank-prepare register can reach (1..NUM_ENTRIES-1)
    parameter int AXI_ID_WIDTH       = 8,
    parameter int AXI_DATA_WIDTH     = 64,
    parameter int NUM_RANKS          = 1,
    parameter int NUM_BANKS          = 8,
    parameter int ROW_WIDTH          = 14,
    parameter int COL_WIDTH          = 10,
    parameter int AXI_BEATS_PER_BURST = 4,
    parameter int RD_RET_DEPTH       = 32,
    parameter int B_FIFO_DEPTH       = 0,   // Bs owed to the host; 0 = NUM_ENTRIES. Reserved at AW admission, so the drain never waits on it
    parameter logic [MC_LU_N-1:0] CAM_LOOKUP = '0,

    // Derived
    parameter int IW   = AXI_ID_WIDTH,
    parameter int DW   = AXI_DATA_WIDTH,
    parameter int SW   = AXI_DATA_WIDTH / 8,
    parameter int BKW  = $clog2(NUM_BANKS),
    parameter int PTRW = $clog2(NUM_ENTRIES),
    parameter int RTW  = $clog2(RD_RET_DEPTH)
) (
    input  logic                     aclk,
    input  logic                     aresetn,

    // bank-prepare window (CSR, aplite's ARM_DIST): 0 = no prepare register
    input  logic [2:0]               prep_win_i,

    // WR descriptor push from mc_axi4_plane
    input  logic                aw_push_valid_i,
    output logic                aw_push_ready_o,
    input  logic [BKW-1:0]      aw_push_bank_i,
    input  logic [ROW_WIDTH-1:0]aw_push_row_i,
    input  logic [COL_WIDTH-1:0]aw_push_col_i,
    input  logic [IW-1:0]       aw_push_id_i,
    input  logic [3:0]          aw_push_qos_i,
    input  logic                aw_push_agg_i,
    input  logic                aw_push_last_i,

    // WR data from mc_axi4_plane
    input  logic                wd_valid_i,
    output logic                wd_ready_o,
    input  logic [DW-1:0]       wd_data_i,
    input  logic [SW-1:0]       wd_strb_i,
    input  logic                wd_last_i,

    // WR done back to mc_axi4_plane (B response trigger), in AW order
    output logic                wr_done_valid_o,
    input  logic                wr_done_ready_i,
    output logic [IW-1:0]       wr_done_id_o,

    // RD snarf probe (tied off)
    input  logic                snarf_probe_valid_i,
    input  logic [BKW-1:0]      snarf_probe_bank_i,
    input  logic [ROW_WIDTH-1:0]snarf_probe_row_i,
    input  logic [COL_WIDTH-1:0]snarf_probe_col_i,
    input  logic [IW-1:0]       snarf_probe_id_i,
    input  logic [7:0]          snarf_probe_len_i,
    output logic                snarf_hit_o,
    input  logic                snarf_accept_i,
    output logic                snarf_rd_valid_o,
    input  logic                snarf_rd_ready_i,
    output logic [DW-1:0]       snarf_rd_data_o,
    output logic                snarf_rd_last_o,

    // RD descriptor push from mc_axi4_plane
    input  logic                ar_push_valid_i,
    output logic                ar_push_ready_o,
    input  logic [BKW-1:0]      ar_push_bank_i,
    input  logic [ROW_WIDTH-1:0]ar_push_row_i,
    input  logic [COL_WIDTH-1:0]ar_push_col_i,
    input  logic [IW-1:0]       ar_push_id_i,
    input  logic [3:0]          ar_push_qos_i,

    // Return-ring allocation / issue handshake with mc_axi4_plane
    input  logic                rt_alloc_ready_i,
    input  logic [RTW-1:0]      rt_alloc_ticket_i,
    input  logic                rd_iss_ready_i,
    output logic                rd_iss_valid_o,
    output logic [RTW-1:0]      rd_iss_ticket_o,
    output logic                rd_cam_ins_ready_o,

    // Scheduler commit / issue
    input  logic [7:0]          sched_age_thresh_i,
    input  logic                wr_commit_valid_i,
    output logic                wr_commit_ready_o,
    output logic                wr_commit_ready_now_o,
    input  logic [PTRW-1:0]     wr_commit_slot_i,
    input  logic                rd_issue_valid_i,
    output logic                rd_issue_ready_o,
    input  logic [PTRW-1:0]     rd_issue_slot_i,
    input  logic                wr_commit_cand_i,
    input  logic                rd_issue_cand_i,
    input  logic [BKW-1:0]      cand_bank_i,
    input  logic                cand_second_i,

    // The scheduler's registered row image, for the records' hit flag
    input  logic [NUM_BANKS-1:0]           bank_row_active_i,
    input  logic [NUM_BANKS*ROW_WIDTH-1:0] bank_open_row_i,

    // The plane contract: registered per-bank records
    output mc_head_rec_t [NUM_BANKS-1:0]   wr_head_o,
    output mc_head_rec_t [NUM_BANKS-1:0]   wr_head2_o,
    output mc_head_rec_t [NUM_BANKS-1:0]   rd_head_o,
    output mc_head_rec_t [NUM_BANKS-1:0]   rd_head2_o,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0] wr_sch_row_o,
    output logic [NUM_ENTRIES*COL_WIDTH-1:0] wr_sch_col_o,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0] rd_sch_row_o,
    output logic [NUM_ENTRIES*COL_WIDTH-1:0] rd_sch_col_o,

    // WR commit data to DFI plane
    output logic                wr_cm_rd_valid_o,
    input  logic                wr_cm_rd_ready_i,
    output logic [DW-1:0]       wr_cm_rd_data_o,
    output logic [SW-1:0]       wr_cm_rd_strb_o,
    output logic                wr_cm_rd_last_o,

    output logic                busy_o,

    // combining: none in this store (port compatibility)
    output logic                ar_merge_o,
    output logic [RTW-1:0]      ar_merge_ticket_o,
    output logic [31:0]         stat_wr_merge_o,
    output logic [31:0]         stat_rd_merge_o
);

    generate
        if (CAM_LOOKUP != '0) begin : g_bad_cam_lookup
            $error("mc_dir_fifo_store: CAM_LOOKUP must be 0 -- the in-order queues hold no CAM to look up");
        end
        if ((NUM_ENTRIES < 2) || ((1 << PTRW) != NUM_ENTRIES)) begin : g_bad_depth
            $error("mc_dir_fifo_store: NUM_ENTRIES must be a power of two >= 2 (ring pointers)");
        end
        if ((PREP_WIN_MAX < 1) || (PREP_WIN_MAX > NUM_ENTRIES - 1) || (PREP_WIN_MAX > 7)) begin : g_bad_win
            $error("mc_dir_fifo_store: PREP_WIN_MAX must be 1..min(NUM_ENTRIES-1, 7)");
        end
    endgenerate

    localparam int PW   = PTRW + 1;     // ring pointer with its wrap bit
    localparam int BCW  = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1;
    localparam int SRW  = DW + SW;

    function automatic logic [PTRW-1:0] idx(input logic [PW-1:0] p, input int off);
        return PTRW'(int'(p[PTRW-1:0]) + off);
    endfunction

    // ======================================================================
    // WR ring
    // ======================================================================
    logic [PW-1:0]        r_wt, r_wf, r_wc, r_wd;
    logic [BKW-1:0]       r_wr_bank [NUM_ENTRIES];
    logic [ROW_WIDTH-1:0] r_wr_row  [NUM_ENTRIES];
    logic [COL_WIDTH-1:0] r_wr_col  [NUM_ENTRIES];
    logic [IW-1:0]        r_wr_id   [NUM_ENTRIES];
    logic                 r_wr_last [NUM_ENTRIES];
    logic [BCW-1:0]       r_wbc;    // beat within the filling entry

    logic w_aw_take, w_wd_fire, w_fill_done, w_wr_commit_fire;

    // occupancies in ring order: admitted, unfilled-or-filled, uncommitted
    localparam int BQD = (B_FIFO_DEPTH == 0) ? NUM_ENTRIES : B_FIFO_DEPTH;
    localparam int BOW = $clog2(BQD + 1);
    logic [BOW-1:0] r_b_owed;   // Bs reserved (host-last AW admitted) and not yet taken by the host
    logic [PW-1:0] w_w_live;
    assign w_w_live = r_wt - r_wd;   // positions in use (admit .. drain)
    // the records' view is POST-EDGE (exact): this cycle's fill applied here,
    // this cycle's commit in dir_records (two record sets, the fire last)
    logic [PW-1:0] w_wf_n;
    assign w_wf_n   = r_wf + (w_fill_done ? PW'(1) : PW'(0));
    // A B is reserved when its AW is admitted, never at the drain: a write
    // beat held behind a full B FIFO is a WRITE command already at the DFI
    // without its data (granite b_stall: 1,034 cycles held with BREADY low,
    // a tWR / AP / ACT violation at the DRAM, MC-051 step 2, 2026-12-23).
    // The gate is on the count alone, not on this AW's last flag: ready must
    // not depend on the payload it is about to take.
    assign aw_push_ready_o = (w_w_live != PW'(NUM_ENTRIES)) && (r_b_owed != BOW'(BQD));
    assign w_aw_take       = aw_push_valid_i && aw_push_ready_o;
    assign wd_ready_o      = (r_wf != r_wt);
    assign w_wd_fire       = wd_valid_i && wd_ready_o;
    assign w_fill_done     = w_wd_fire && (wd_last_i || (r_wbc == BCW'(AXI_BEATS_PER_BURST - 1)));

    // Commit is structural (registers only): the committed entry stays in its
    // ring position until the drain fetches it, so there is always room.
    assign wr_commit_ready_o     = 1'b1;
    assign wr_commit_ready_now_o = 1'b1;
    assign w_wr_commit_fire      = wr_commit_valid_i;

    // Tags: reset-free, written at admit only (MC-005: RAM inference)
    always_ff @(posedge aclk) begin
        if (w_aw_take) begin
            r_wr_bank[r_wt[PTRW-1:0]] <= aw_push_bank_i;
            r_wr_row [r_wt[PTRW-1:0]] <= aw_push_row_i;
            r_wr_col [r_wt[PTRW-1:0]] <= aw_push_col_i;
            r_wr_id  [r_wt[PTRW-1:0]] <= aw_push_id_i;
            r_wr_last[r_wt[PTRW-1:0]] <= aw_push_last_i;
        end
    end

    // ======================================================================
    // WR drain: fetch engine + 2-deep skid, as mc_bank_fifo_store, fed from
    // the ring between r_wd and r_wc
    // ======================================================================
    (* ram_style = "block" *)
    logic [SRW-1:0]  r_mem [NUM_ENTRIES*AXI_BEATS_PER_BURST];
    logic [SRW-1:0]  r_rd_q;
    localparam int SKID_DEPTH = 2;
    logic [SRW-1:0]  r_sk_data  [SKID_DEPTH];
    logic            r_sk_blast [SKID_DEPTH];
    logic            r_sk_slast [SKID_DEPTH];
    logic [IW-1:0]   r_sk_id    [SKID_DEPTH];
    logic            r_sk_rd, r_sk_wr;
    logic [1:0]      r_sk_cnt;
    logic [1:0]      r_credits;
    logic            r_if_valid, r_if_blast, r_if_slast;
    logic [IW-1:0]   r_if_id;
    logic [BCW-1:0]  r_cm_fbeat;

    logic            w_dq_vld;
    logic [PTRW-1:0] w_dq_slot;
    assign w_dq_vld  = (r_wd != r_wc);
    assign w_dq_slot = r_wd[PTRW-1:0];

    logic            w_hd_vld, w_hd_blast, w_hd_slast, w_cm_fire, w_done1;
    logic            w_b_wr_ready, w_b_rd_valid;
    assign w_hd_vld   = (r_sk_cnt != 2'd0);
    assign w_hd_blast = r_sk_blast[r_sk_rd];
    assign w_hd_slast = r_sk_slast[r_sk_rd];
    // A host-burst-last beat's B has a FIFO slot reserved at admission
    // (r_b_owed), so the beat never waits on it.
    assign wr_cm_rd_valid_o = w_hd_vld;
    assign wr_cm_rd_data_o  = r_sk_data[r_sk_rd][DW-1:0];
    assign wr_cm_rd_strb_o  = r_sk_data[r_sk_rd][SRW-1:DW];
    assign wr_cm_rd_last_o  = w_hd_blast;
    assign w_cm_fire        = wr_cm_rd_valid_o && wr_cm_rd_ready_i;
    assign w_done1          = w_cm_fire && w_hd_blast && w_hd_slast;

    logic w_room, w_fetch, w_fetch_last;
    logic [31:0] w_cm_idx, w_fill_idx;
    assign w_room       = (r_credits != 2'd0) || w_cm_fire;
    assign w_fetch      = w_room && w_dq_vld;
    assign w_fetch_last = w_fetch && (r_cm_fbeat == BCW'(AXI_BEATS_PER_BURST - 1));
    assign w_cm_idx     = 32'(w_dq_slot) * 32'(AXI_BEATS_PER_BURST) + 32'(r_cm_fbeat);
    assign w_fill_idx   = 32'(r_wf[PTRW-1:0]) * 32'(AXI_BEATS_PER_BURST) + 32'(r_wbc);

    always_ff @(posedge aclk) begin
        if (w_wd_fire) r_mem[w_fill_idx] <= {wd_strb_i, wd_data_i};
        if (w_fetch)   r_rd_q            <= r_mem[w_cm_idx];
    end
    // in-flight and skid tags: reset-free, qualified by r_if_valid / r_sk_cnt
    always_ff @(posedge aclk) begin
        if (w_fetch) begin
            r_if_blast <= (r_cm_fbeat == BCW'(AXI_BEATS_PER_BURST - 1));
            r_if_slast <= r_wr_last[w_dq_slot];
            r_if_id    <= r_wr_id  [w_dq_slot];
        end
        if (r_if_valid) begin
            r_sk_data [r_sk_wr] <= r_rd_q;
            r_sk_blast[r_sk_wr] <= r_if_blast;
            r_sk_slast[r_sk_wr] <= r_if_slast;
            r_sk_id   [r_sk_wr] <= r_if_id;
        end
    end

    `ALWAYS_FF_RST(aclk, aresetn, begin
        if (`RST_ASSERTED(aresetn)) begin
            r_wt       <= '0;
            r_wf       <= '0;
            r_wc       <= '0;
            r_wd       <= '0;
            r_wbc      <= '0;
            r_cm_fbeat <= '0;
            r_if_valid <= 1'b0;
            r_sk_rd    <= 1'b0;
            r_sk_wr    <= 1'b0;
            r_sk_cnt   <= 2'd0;
            r_credits  <= 2'(SKID_DEPTH);
        end else begin
            if (w_aw_take)        r_wt <= r_wt + 1'b1;
            if (w_wr_commit_fire) r_wc <= r_wc + 1'b1;
            if (w_wd_fire) begin
                if (w_fill_done) begin
                    r_wf  <= r_wf + 1'b1;
                    r_wbc <= '0;
                end else begin
                    r_wbc <= r_wbc + 1'b1;
                end
            end
            r_if_valid <= w_fetch;
            if (w_fetch) r_cm_fbeat <= w_fetch_last ? '0 : r_cm_fbeat + 1'b1;
            if (w_fetch_last) r_wd <= r_wd + 1'b1;
            if (r_if_valid) r_sk_wr <= r_sk_wr + 1'b1;
            if (w_cm_fire)  r_sk_rd <= r_sk_rd + 1'b1;
            r_sk_cnt  <= r_sk_cnt  + (r_if_valid ? 2'd1 : 2'd0) - (w_cm_fire ? 2'd1 : 2'd0);
            r_credits <= r_credits - (w_fetch    ? 2'd1 : 2'd0) + (w_cm_fire ? 2'd1 : 2'd0);
        end
    end)

    // Bs in drain order (== AW order: commits are in ring order)
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_b_owed <= '0;
        else r_b_owed <= r_b_owed + ((w_aw_take && aw_push_last_i) ? BOW'(1) : BOW'(0))
                                  - ((w_b_rd_valid && wr_done_ready_i) ? BOW'(1) : BOW'(0));
    )
    // w_b_wr_ready is 1 at every push by the reservation: unread here
    gaxi_fifo_sync #(.DATA_WIDTH(IW), .DEPTH(BQD)) u_b_fifo (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (w_done1),
        .wr_ready   (w_b_wr_ready),
        .wr_data    (r_sk_id[r_sk_rd]),
        .rd_ready   (wr_done_ready_i),
        .count      (),
        .rd_valid   (w_b_rd_valid),
        .rd_data    (wr_done_id_o)
    );
    assign wr_done_valid_o = w_b_rd_valid;

    // ======================================================================
    // RD ring
    // ======================================================================
    logic [PW-1:0]        r_rt, r_ri;
    logic [BKW-1:0]       r_rd_bank   [NUM_ENTRIES];
    logic [ROW_WIDTH-1:0] r_rd_row    [NUM_ENTRIES];
    logic [COL_WIDTH-1:0] r_rd_col    [NUM_ENTRIES];
    logic [RTW-1:0]       r_rd_ticket [NUM_ENTRIES];
    logic [PW-1:0]        w_r_live;
    logic                 w_ar_take, w_rd_issue_fire;
    assign w_r_live           = r_rt - r_ri;
    assign rd_cam_ins_ready_o = (w_r_live != PW'(NUM_ENTRIES));
    assign ar_push_ready_o    = rd_cam_ins_ready_o && rt_alloc_ready_i;
    assign w_ar_take          = ar_push_valid_i && ar_push_ready_o;
    assign rd_issue_ready_o   = rd_iss_ready_i;
    assign w_rd_issue_fire    = rd_issue_valid_i && rd_issue_ready_o;
    assign rd_iss_valid_o     = w_rd_issue_fire;
    assign rd_iss_ticket_o    = r_rd_ticket[rd_issue_slot_i];

    always_ff @(posedge aclk) begin
        if (w_ar_take) begin
            r_rd_bank  [r_rt[PTRW-1:0]] <= ar_push_bank_i;
            r_rd_row   [r_rt[PTRW-1:0]] <= ar_push_row_i;
            r_rd_col   [r_rt[PTRW-1:0]] <= ar_push_col_i;
            r_rd_ticket[r_rt[PTRW-1:0]] <= rt_alloc_ticket_i;
        end
    end
    `ALWAYS_FF_RST(aclk, aresetn, begin
        if (`RST_ASSERTED(aresetn)) begin
            r_rt <= '0;
            r_ri <= '0;
        end else begin
            if (w_ar_take)       r_rt <= r_rt + 1'b1;
            if (w_rd_issue_fire) r_ri <= r_ri + 1'b1;
        end
    end)

    // ======================================================================
    // Records, registered at the edge
    // ======================================================================
    always_comb begin
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            wr_sch_row_o[i*ROW_WIDTH +: ROW_WIDTH] = r_wr_row[i];
            wr_sch_col_o[i*COL_WIDTH +: COL_WIDTH] = r_wr_col[i];
            rd_sch_row_o[i*ROW_WIDTH +: ROW_WIDTH] = r_rd_row[i];
            rd_sch_col_o[i*COL_WIDTH +: COL_WIDTH] = r_rd_col[i];
        end
    end

    logic [2:0] w_win;
    assign w_win = (int'(prep_win_i) > PREP_WIN_MAX) ? 3'(PREP_WIN_MAX) : prep_win_i;

    // The records are EXACT (post-edge: this cycle's commit / issue
    // applied), and that commit comes late from the pick. So nothing is read
    // through the post-edge head: the entries at offsets 0..KN-1 from the
    // REGISTERED head are read once, each with its own row-hit (which does
    // not depend on which entry is the head), and two record sets are built
    // from them, for "no commit this cycle" (offsets 0..) and "commit"
    // (offsets 1..); the late fire selects between them last. Reading
    // through the post-edge head put the pick's logic in front of every
    // ring mux and compare: 19 levels from r_win_pair to wr_head_o[hit]
    // (-2.947 ns at 75 MHz) in a compact form, and 6,302 LUT in the parallel
    // one (MC-051 step 2, 2026-12-24).
    localparam int KN = PREP_WIN_MAX + 2;   // offsets 0..PREP_WIN_MAX+1

    // One record set, compact: the head, head2 (at the head's bank) and the
    // bank-prepare record, before they are decoded onto the per-bank record
    // array. The late fire selects between two of these (about 30 bits)
    // rather than between two decoded arrays (16 records): the decoded form
    // met 75 MHz with +2.78 ns but cost 6,819 LUT.
    typedef struct packed {
        logic                      hv;     // the queue is not empty
        logic [BKW-1:0]            hb;     // the head's bank
        logic                      h_vld;
        logic [MC_HEAD_SLOT_W-1:0] h_slot;
        logic                      h_hit;
        logic                      h_be;
        logic                      h_bsr;
        logic                      s_vld;  // head2
        logic [MC_HEAD_SLOT_W-1:0] s_slot;
        logic                      s_hit;
        logic                      s_be;
        logic                      s_bsr;
        logic                      p_vld;  // bank-prepare record
        logic [BKW-1:0]            pb;
        logic [MC_HEAD_SLOT_W-1:0] p_slot;
        logic                      p_hit;
        logic                      p_gsoon;
    } dir_rec_t;

    // e_*[k] is the entry k positions behind the head (hslot), its bank and
    // row only: the row-hit (an open-row read and a compare) is formed for
    // the two slots a set shows, after it has chosen them. live =
    // admitted entries from the head, sched = of those, how many are
    // schedulable (writes: filled); bsr = behind_same_row of the head.
    function automatic dir_rec_t recs_from(
        input  logic [PW-1:0]        hslot,
        input  logic [PW-1:0]        live,
        input  logic [PW-1:0]        sched,
        input  logic [BKW-1:0]       e_bank [KN],
        input  logic [ROW_WIDTH-1:0] e_row  [KN],
        input  logic                 bsr,
        input  logic [2:0]           win
    );
        dir_rec_t c;
        logic [BKW-1:0] b0;
        c  = '0;
        b0 = e_bank[0];
        c.hv     = (live != '0);
        c.hb     = b0;
        // head
        c.h_vld  = c.hv && (sched != '0);
        c.h_slot = MC_HEAD_SLOT_W'(idx(hslot, 0));
        // h_hit / p_hit: filled in by dir_records, for the chosen slots only
        // behind_empty is about the NEXT entry only (is it outside this
        // bank): the pick's COL -> COL speculation reads it under GATED_ROW
        // as "the pair's next record is the entry behind", which the
        // whole-queue behind_same_row alone does not say (that form hung a
        // half_oct cell, the speculation's old failure).
        c.h_be   = c.h_vld && !((sched > PW'(1)) && (e_bank[1] == b0));
        c.h_bsr  = c.h_vld && bsr;
        // head2: the next entry, when it is in the head's bank
        c.s_vld  = c.hv && HEAD2_EN && (sched > PW'(1)) && (e_bank[1] == b0);
        c.s_slot = MC_HEAD_SLOT_W'(idx(hslot, 1));
        c.s_hit  = (e_row[1] == e_row[0]);
        c.s_be   = !((sched > PW'(2)) && (e_bank[2] == b0));
        c.s_bsr  = (live > PW'(2)) && (e_bank[2] == b0) && (e_row[2] == e_row[1]);
        // bank-prepare register: the first entry in the window outside the
        // head's bank, as a row-only (gated) record at its bank
        for (int k = PREP_WIN_MAX; k >= 1; k--) begin
            if (c.hv && (k <= int'(win)) && (live > PW'(k)) && (e_bank[k] != b0)) begin
                c.p_vld   = 1'b1;
                c.pb      = e_bank[k];
                c.p_slot  = MC_HEAD_SLOT_W'(idx(hslot, k));
                // the very next entry, schedulable: it is the head the cycle
                // after the head's column
                c.p_gsoon = (k == 1) && (sched > PW'(1));
            end
        end
        return c;
    endfunction

    // An entry's row-hit against the scheduler's registered row image
    function automatic logic hit_at(
        input  logic [MC_HEAD_SLOT_W-1:0]      slot,
        input  logic [BKW-1:0]                 bank [NUM_ENTRIES],
        input  logic [ROW_WIDTH-1:0]           row  [NUM_ENTRIES],
        input  logic [NUM_BANKS-1:0]           ract,
        input  logic [NUM_BANKS*ROW_WIDTH-1:0] orow
    );
        logic [BKW-1:0] b;
        b = bank[slot[PTRW-1:0]];
        return ract[b] && (row[slot[PTRW-1:0]] == orow[b*ROW_WIDTH +: ROW_WIDTH]);
    endfunction

    // One direction: offsets read through the registered head, both compact
    // record sets, the late fire, then one decode.
    function automatic void dir_records(
        input  logic [PW-1:0]        head,     // registered
        input  logic                 fire,     // this cycle's commit / issue (late)
        input  logic [PW-1:0]        live,     // admitted from the registered head
        input  logic [PW-1:0]        sched,    // schedulable from the registered head
        input  logic [BKW-1:0]       bank [NUM_ENTRIES],
        input  logic [ROW_WIDTH-1:0] row  [NUM_ENTRIES],
        input  logic [NUM_BANKS-1:0] ract,
        input  logic [NUM_BANKS*ROW_WIDTH-1:0] orow,
        input  logic [2:0]           win,
        output mc_head_rec_t [NUM_BANKS-1:0] h1,
        output mc_head_rec_t [NUM_BANKS-1:0] h2
    );
        logic [BKW-1:0]       e_bank  [KN];
        logic [ROW_WIDTH-1:0] e_row   [KN];
        logic [BKW-1:0]       e1_bank [KN];
        logic [ROW_WIDTH-1:0] e1_row  [KN];
        logic [PTRW-1:0]      off;
        logic                 bsr0, bsr1;
        logic [PW-1:0]        live1, sched1;
        dir_rec_t             c, c0, c1;
        for (int k = 0; k < KN; k++) begin
            e_bank[k] = bank[idx(head, k)];
            e_row[k]  = row [idx(head, k)];
        end
        // the commit set's offsets: one further on (the last is never read:
        // the window reaches PREP_WIN_MAX)
        for (int k = 0; k < KN; k++) begin
            e1_bank[k] = e_bank[(k + 1 < KN) ? k + 1 : KN - 1];
            e1_row[k]  = e_row [(k + 1 < KN) ? k + 1 : KN - 1];
        end
        live1  = (live  != '0) ? live  - PW'(1) : '0;
        sched1 = (sched != '0) ? sched - PW'(1) : '0;
        // behind_same_row over the WHOLE queue: the package's definition
        // ("a younger entry of this bank with the same row exists behind
        // this one"), the auto-precharge term. Threads interleaved in one
        // queue put a burst's other half several positions back (half_pair
        // at two threads: A-lo B-lo A-hi B-hi); a next-entry-only flag let
        // A-lo auto-precharge under close-page and A-hi paid an ACT (0.22x
        // granite, MC-051 step 2, 2026-12-23). Each ring position compares
        // itself in place with either head, rather than being read through
        // the head at every offset.
        bsr0 = 1'b0;
        bsr1 = 1'b0;
        for (int j = 0; j < NUM_ENTRIES; j++) begin
            off = PTRW'(j) - head[PTRW-1:0];
            if ((off != '0) && (PW'(off) < live) && (bank[j] == e_bank[0]) && (row[j] == e_row[0]))
                bsr0 = 1'b1;
            if ((off > PTRW'(1)) && (PW'(off) < live) && (bank[j] == e_bank[1]) && (row[j] == e_row[1]))
                bsr1 = 1'b1;
        end
        c0 = recs_from(head,          live,  sched,  e_bank,  e_row,  bsr0, win);
        c1 = recs_from(head + PW'(1), live1, sched1, e1_bank, e1_row, bsr1, win);
        // the row-hits of the four slots shown (computing one per offset,
        // six per direction, was most of the store's logic)
        c0.h_hit = hit_at(c0.h_slot, bank, row, ract, orow);
        c0.p_hit = hit_at(c0.p_slot, bank, row, ract, orow);
        c1.h_hit = hit_at(c1.h_slot, bank, row, ract, orow);
        c1.p_hit = hit_at(c1.p_slot, bank, row, ract, orow);
        c = fire ? c1 : c0;
        // decode onto the per-bank record array, once
        h1 = '0;
        h2 = '0;
        if (c.hv) begin
            h1[c.hb].vld             = c.h_vld;
            h1[c.hb].slot            = c.h_slot;
            h1[c.hb].hit             = c.h_hit;
            h1[c.hb].behind_empty    = c.h_be;
            h1[c.hb].behind_same_row = c.h_bsr;
        end
        if (c.s_vld) begin
            h2[c.hb].vld             = 1'b1;
            h2[c.hb].slot            = c.s_slot;
            h2[c.hb].hit             = c.s_hit;
            h2[c.hb].behind_empty    = c.s_be;
            h2[c.hb].behind_same_row = c.s_bsr;
        end
        if (c.p_vld) begin
            h1[c.pb].vld          = 1'b1;
            h1[c.pb].gated        = 1'b1;
            h1[c.pb].slot         = c.p_slot;
            h1[c.pb].hit          = c.p_hit;
            h1[c.pb].behind_empty = 1'b1;
            h1[c.pb].gsoon        = c.p_gsoon;
        end
    endfunction

    logic [PW-1:0] w_w_adm0, w_w_fil0;
    assign w_w_adm0 = r_wt   - r_wc;   // admitted, from the registered head
    assign w_w_fil0 = w_wf_n - r_wc;   // filled (this cycle's fill applied)

    mc_head_rec_t [NUM_BANKS-1:0] w_wr_head, w_wr_head2, w_rd_head, w_rd_head2;
    always_comb begin
        dir_records(r_wc, w_wr_commit_fire, w_w_adm0, w_w_fil0, r_wr_bank, r_wr_row,
                    bank_row_active_i, bank_open_row_i, w_win, w_wr_head, w_wr_head2);
        dir_records(r_ri, w_rd_issue_fire, w_r_live, w_r_live, r_rd_bank, r_rd_row,
                    bank_row_active_i, bank_open_row_i, w_win, w_rd_head, w_rd_head2);
    end

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            wr_head_o  <= '0;
            wr_head2_o <= '0;
            rd_head_o  <= '0;
            rd_head2_o <= '0;
        end else begin
            wr_head_o  <= w_wr_head;
            wr_head2_o <= w_wr_head2;
            rd_head_o  <= w_rd_head;
            rd_head2_o <= w_rd_head2;
        end
    )

    // ======================================================================
    // Tied off: snarf, combining
    // ======================================================================
    assign snarf_hit_o       = 1'b0;
    assign snarf_rd_valid_o  = 1'b0;
    assign snarf_rd_data_o   = '0;
    assign snarf_rd_last_o   = 1'b0;
    assign ar_merge_o        = 1'b0;
    assign ar_merge_ticket_o = '0;
    assign stat_wr_merge_o   = '0;
    assign stat_rd_merge_o   = '0;

    assign busy_o = (w_w_live != '0) || (w_r_live != '0) || w_hd_vld || r_if_valid || w_b_rd_valid;

    wire _unused = &{1'b0, snarf_probe_valid_i, snarf_probe_bank_i, snarf_probe_row_i,
                     snarf_probe_col_i, snarf_probe_id_i, snarf_probe_len_i,
                     snarf_accept_i, snarf_rd_ready_i, aw_push_qos_i, aw_push_agg_i,
                     ar_push_qos_i, ar_push_id_i, sched_age_thresh_i, wr_commit_slot_i,
                     wr_commit_cand_i, rd_issue_cand_i, cand_bank_i, cand_second_i};

endmodule : mc_dir_fifo_store

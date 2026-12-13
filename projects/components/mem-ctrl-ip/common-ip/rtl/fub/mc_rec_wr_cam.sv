// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_rec_wr_cam
// Purpose: The record store's write CAM (memory-controllers MC-043, design
//          common-ip/docs/mc_record_store.md sections 1, 3 and 4). One entry
//          per RECORD: the part of one AXI AW that falls in one page chunk,
//          up to MAX_BURSTS DRAM bursts long. Its write data lives in a
//          CIRCULAR pool of N_SRAM_SLOTS burst-sized slots, filled in AW
//          order and reclaimed in order. The pooled CAM store's sibling of
//          mc_wr_data_cam (which granite, gabbro and scoria keep unchanged).
//
// The record (mc_rec_pkg mc_rec_wr_t, from the record intake):
//   {bank, row, col, id, qos, left, skip, keep, first, last}. The entry keeps
//   {bank, row, qos, age, r_older} for its life and steps two fields at each
//   issue: col (the NEXT burst's column, += COL_STRIDE) and left (bursts not
//   yet issued). It adds wpos, the W stream position of its next burst, and
//   bpos, its AW's B release-queue entry.
//
// The W stream (section 3):
//   * Positions. r_walloc counts every burst admitted; an insert takes
//     wpos = r_walloc and adds its left (the spec's widx, "an adder at the
//     intake", kept here beside the stream it indexes, so the intake's record
//     carries no position). Burst k of a record is stream position wpos0 + k,
//     slot (wpos0 + k) mod N_SRAM_SLOTS. No per-record slot list, no search.
//   * Fill. Host W beats arrive in AW order; the fill writes the burst at
//     position r_wfill beat by beat, the record's beat window deciding which
//     beats are host beats and which are zero-strobe, zero-data filler: the
//     skip leading beats of its first burst and the beats after keep in its
//     last. r_wfill counts bursts fully written. W is back-pressured
//     (wd_ready low) when r_wfill - r_whead == N_SRAM_SLOTS; admission never
//     waits for a slot.
//   * Eligibility. A record is schedulable (sch_valid) when its next burst's
//     position is below r_wfill: that burst's data is in (the registered
//     count: a burst counts from the cycle after its last beat lands). Otherwise it is
//     pending (sch_pend), and the head records' behind_same_row still counts
//     it (BUG-027).
//   * Reclaim. A slot's done bit sets when its burst's last beat is read out
//     of the SRAM (fetch-last, as mc_wr_data_cam frees); the head r_whead
//     steps over done slots one per cycle, in order, clearing the bit.
//     Out-of-order issue across records leaves holes until the head passes:
//     capacity head-of-line blocking on W, never on commands, and never a
//     deadlock: the burst at the head is filled, and the record owning it has
//     issued every earlier burst of its own (they lie below the head), so it
//     is schedulable.
//
// Issue (the commit port): the scheduler commits a schedulable entry's next
// burst. The burst joins the drain queue {slot, rec_last, entry, bpos}; the
// record STEPS (col += COL_STRIDE, left -= 1, wpos += 1) and stays; on its
// last burst it leaves the schedulable set, and its entry is freed when that
// burst's fetch completes. Commit rate matching (WR_DRAIN_AHEAD,
// commit_ready_o / commit_ready_now_o) is mc_wr_data_cam's, unchanged.
//
// B (section 3): one B per AW, in AW order (B_AW_ORDER semantics, always on).
// The AW's first record takes a release-queue entry {id, k, cnt, closed};
// every record of the AW adds one to k and to cnt; the AW's last record sets
// closed; a record's completion (the last beat of its last burst consumed by
// the DFI side) takes one from cnt. The head entry leaves when closed and
// cnt == 0, carrying k (commit_done_nrec_o). B_Q_DEPTH entries (NUM_ENTRIES
// by default: at most one per live AW, plus AWs whose B the host has not yet
// taken); a FIRST record is admitted only with a free entry (the BUG-001
// rule: the bound is applied at admission, the drain never waits for B).
//
// Events (mc_rec_pkg mc_rec_ev_t, for mc_bank_head_records HEAD_EXACT): what
// the next edge does.
//   alloc / free : an entry is allocated (insert) / released (fetch-last of
//                  its last burst).
//   pop          : a commit of a record's LAST burst (it leaves the set).
//   step         : a commit of any other burst (the record stays). When the
//                  record's next burst is not filled yet, the record leaves
//                  the schedulable set for pending. The head records see
//                  that from sch_drop_o (per entry, from flops) and drop the
//                  record from the rank at the edge (MC-043 timing round 1;
//                  it was a step PLUS rsync on its bank).
//   ins          : a record becomes schedulable (its next burst's data is
//                  filled: r_wfill passed it) and no younger record of its
//                  bank is schedulable now.
//   rsync        : the same when one is (a record that went pending
//                  mid-stream comes back behind a younger one).
//   One record becomes schedulable per edge at most (lowest entry first).
//   Eligibility, promotion and every event above except pop / step are
//   formed from flops only: none waits on the scheduler's commit.
//
// Contract with the scheduler: commit_valid_i only for an entry with
// sch_valid_o set in that cycle; commit fires on commit_valid_i &&
// commit_ready_now_o.
//
// Not built (spec section 8): write merging, snarf, the per-entry lookup
// ports and oldest port of mc_wr_data_cam (the per-entry core retires).
//
// Documentation: projects/components/mem-ctrl-ip/common-ip/docs/mc_record_store.md
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_rec_wr_cam
    import mc_common_pkg::*;
    import mc_rec_pkg::*;
#(
    parameter int NUM_ENTRIES          = 16,  // records
    parameter int NUM_BANKS            = 8,
    parameter int ROW_WIDTH            = 14,
    parameter int COL_WIDTH            = 10,
    parameter int AXI_ID_WIDTH         = 8,
    parameter int AXI_DATA_WIDTH       = 64,
    parameter int AXI_BEATS_PER_BURST  = 4,   // AXI beats per DRAM burst
    parameter int COL_STRIDE           = 8,   // column step per burst (SUB_COL_STRIDE)
    parameter int MAX_BURSTS           = 256, // longest record, bursts
    parameter int AGE_WIDTH            = 16,
    // OLD_AGE (MC-043 fairness age gate, Micro Architect 2026-12-12): a
    // power of 2, or 0 = off. sch_old_o[i]: the record has been in the store
    // at least OLD_AGE cycles -- registered, sticky while the record lives
    // (the 16-bit age counter's wrap cannot clear it), cleared at its insert
    parameter int OLD_AGE              = 0,
    parameter int N_SRAM_SLOTS         = 16,  // burst slots in the pool, power of 2
    parameter int WR_DRAIN_AHEAD       = 2,
    parameter int B_Q_DEPTH            = NUM_ENTRIES,

    // Derived
    parameter int IW    = AXI_ID_WIDTH,
    parameter int DW    = AXI_DATA_WIDTH,
    parameter int SW    = AXI_DATA_WIDTH / 8,
    parameter int BKW   = $clog2(NUM_BANKS),
    parameter int PTRW  = $clog2(NUM_ENTRIES),
    parameter int LW    = $clog2(MAX_BURSTS + 1),
    // an AW's record count: up to one record per beat (256), whatever the
    // record length cap (MC-043 width ruling: LW follows the cap, k does not)
    parameter int KW    = $clog2(256 + 1),
    // stream positions: wide enough that (wpos - fill) keeps its sign over
    // the whole live window (alloc - head <= N_SRAM_SLOTS + NUM_ENTRIES x
    // MAX_BURSTS), plus the sign bit
    parameter int PW    = $clog2(NUM_ENTRIES * MAX_BURSTS + N_SRAM_SLOTS) + 1
) (
    input  logic                              aclk,
    input  logic                              aresetn,

    // ---- record insert (the record intake) ----
    input  logic                              ins_valid_i,
    output logic                              ins_ready_o,
    input  mc_rec_wr_t                        ins_rec_i,

    // ---- host W beats, AW order, unpadded ----
    input  logic                              wd_valid_i,
    output logic                              wd_ready_o,
    input  logic [DW-1:0]                     wd_data_i,
    input  logic [SW-1:0]                     wd_strb_i,

    // ---- per-entry scheduling vectors (registered fields) ----
    output logic [NUM_ENTRIES-1:0]              sch_valid_o,   // next burst's data in
    output logic [NUM_ENTRIES-1:0]              sch_pend_o,    // bursts left, next not filled
    // left > 1 / > 2 / > 3 as flops (the head records' more / more2 / bsr terms)
    output logic [NUM_ENTRIES-1:0]              sch_lgt1_o,
    output logic [NUM_ENTRIES-1:0]              sch_lgt2_o,
    output logic [NUM_ENTRIES-1:0]              sch_lgt3_o,
    output logic [NUM_ENTRIES*BKW-1:0]          sch_bank_o,
    output logic [NUM_ENTRIES*ROW_WIDTH-1:0]    sch_row_o,
    output logic [NUM_ENTRIES*COL_WIDTH-1:0]    sch_col_o,     // the next burst's column
    output logic [NUM_ENTRIES*NUM_ENTRIES-1:0]  sch_older_o,   // [i*N+j]: i older than j
    input  logic [7:0]                          age_thresh_i,
    output logic [NUM_ENTRIES-1:0]              sch_age_exceed_o,
    output logic [NUM_ENTRIES-1:0]              sch_old_o,      // OLD_AGE: in the store >= OLD_AGE cycles
    output logic [NUM_ENTRIES*4-1:0]            sch_qos_o,
    output logic [NUM_ENTRIES*LW-1:0]           sch_left_o,    // bursts not yet issued
    output logic [NUM_ENTRIES-1:0]              sch_more_o,    // left > 1 (no AP on this burst)
    // a commit of this entry's non-last burst leaves it pending (its next
    // burst's data is not in): mc_bank_head_records RECORD sch_drop_i. From
    // flops only (MC-043 timing round 1).
    output logic [NUM_ENTRIES-1:0]              sch_drop_o,

    // ---- commit (the scheduler's column issue) ----
    input  logic                              commit_valid_i,
    input  logic [PTRW-1:0]                   commit_slot_i,
    output logic                              commit_ready_o,
    output logic                              commit_ready_now_o,

    // ---- drain to the DFI write path ----
    output logic                              cm_rd_valid_o,
    input  logic                              cm_rd_ready_i,
    output logic [DW-1:0]                     cm_rd_data_o,
    output logic [SW-1:0]                     cm_rd_strb_o,
    output logic                              cm_rd_last_o,

    // ---- B release: one per AW, AW order ----
    output logic                              commit_done_valid_o,
    input  logic                              commit_done_ready_i,
    output logic [IW-1:0]                     commit_done_id_o,
    output logic [KW-1:0]                     commit_done_nrec_o,  // records of the AW (k)

    // ---- head-record events ----
    output mc_rec_ev_t                        ev_o,

    // ---- pool positions (observability: formal, tests, perf) ----
    output logic [PW-1:0]                     pool_head_o,   // oldest unreclaimed burst
    output logic [PW-1:0]                     pool_fill_o,   // bursts fully written
    output logic [PW-1:0]                     pool_alloc_o,  // bursts admitted

    output logic                              busy_o
);

    localparam int BPB   = AXI_BEATS_PER_BURST;
    localparam int BCW   = (BPB > 1) ? $clog2(BPB) : 1;
    localparam int SPTRW = $clog2(N_SRAM_SLOTS);
    localparam int RQW   = (B_Q_DEPTH > 1) ? $clog2(B_Q_DEPTH) : 1;
    localparam int BOW   = $clog2(B_Q_DEPTH + 1);
    localparam int RCW   = $clog2(NUM_ENTRIES + 1);   // live records of one AW
    localparam int DQ_DEPTH = 4;

    // ---- elaboration guards ------------------------------------------------
    generate
        if ((N_SRAM_SLOTS < 2) || ((N_SRAM_SLOTS & (N_SRAM_SLOTS - 1)) != 0)) begin : g_bad_slots
            $error("mc_rec_wr_cam: N_SRAM_SLOTS must be a power of 2, >= 2");
        end
        if ((NUM_ENTRIES & (NUM_ENTRIES - 1)) != 0 || NUM_ENTRIES < 2) begin : g_bad_ne
            $error("mc_rec_wr_cam: NUM_ENTRIES must be a power of 2, >= 2");
        end
        if ((BPB & (BPB - 1)) != 0) begin : g_bad_bpb
            $error("mc_rec_wr_cam: AXI_BEATS_PER_BURST must be a power of 2");
        end
        if ((NUM_BANKS > (1 << MC_REC_BANK_W)) || (ROW_WIDTH > MC_REC_ROW_W)
            || (COL_WIDTH > MC_REC_COL_W) || (IW > MC_REC_ID_W) || (LW > MC_REC_LEFT_W)
            || (BCW > MC_REC_BEAT_W) || (NUM_ENTRIES > (1 << MC_HEAD_SLOT_W))) begin : g_bad_w
            $error("mc_rec_wr_cam: a parameter exceeds its mc_rec_pkg / mc_common_pkg field");
        end
        if (WR_DRAIN_AHEAD > DQ_DEPTH) begin : g_bad_ahead
            $error("mc_rec_wr_cam: WR_DRAIN_AHEAD exceeds the drain queue");
        end
    endgenerate

    // ---- the record in, at this module's widths -----------------------------
    logic [BKW-1:0]       w_in_bank;
    logic [ROW_WIDTH-1:0] w_in_row;
    logic [COL_WIDTH-1:0] w_in_col;
    logic [IW-1:0]        w_in_id;
    logic [LW-1:0]        w_in_left;
    logic [BCW-1:0]       w_in_skip, w_in_keep;
    assign w_in_bank = BKW'(ins_rec_i.bank);
    assign w_in_row  = ROW_WIDTH'(ins_rec_i.row);
    assign w_in_col  = COL_WIDTH'(ins_rec_i.col);
    assign w_in_id   = IW'(ins_rec_i.id);
    assign w_in_left = LW'(ins_rec_i.left);
    assign w_in_skip = (BPB > 1) ? BCW'(ins_rec_i.skip) : '0;
    assign w_in_keep = (BPB > 1) ? BCW'(ins_rec_i.keep) : '0;

    // ---- entry state -------------------------------------------------------
    logic                    r_valid [NUM_ENTRIES];   // allocated (insert .. free)
    logic                    r_din   [NUM_ENTRIES];   // schedulable: next burst filled
    logic [BKW-1:0]          r_bank  [NUM_ENTRIES];
    logic [ROW_WIDTH-1:0]    r_row   [NUM_ENTRIES];
    logic [COL_WIDTH-1:0]    r_col   [NUM_ENTRIES];
    logic [3:0]              r_qos   [NUM_ENTRIES];
    logic [LW-1:0]           r_left  [NUM_ENTRIES];
    // r_left != 0 / r_left > 1 as flops, loaded with r_left (MC-043 routed
    // timing: the compares sat on the head records' behind_same_row path,
    // which counts pending records since the close_page fix)
    logic [NUM_ENTRIES-1:0]  r_lnz, r_lgt1, r_lgt2, r_lgt3;
    logic [PW-1:0]           r_wpos  [NUM_ENTRIES];
    logic [RQW-1:0]          r_bpos  [NUM_ENTRIES];
    logic [AGE_WIDTH-1:0]    r_age   [NUM_ENTRIES];
    logic [NUM_ENTRIES-1:0]  r_older [NUM_ENTRIES];   // [i][j]: i inserted before j
    logic [NUM_ENTRIES-1:0]  r_age_exceed;
    logic [NUM_ENTRIES-1:0]  r_old;             // OLD_AGE (see the parameter)
    logic [AGE_WIDTH-1:0]    r_age_ctr;

    // ---- stream positions ----------------------------------------------------
    logic [PW-1:0]           r_walloc, r_wfill, r_whead;
    logic [N_SRAM_SLOTS-1:0] r_sdone;                 // slot drained, not yet reclaimed

    // ---- B release queue -----------------------------------------------------
    logic [RQW-1:0]          r_rq_wr, r_rq_rd, r_rq_open;
    logic [BOW-1:0]          r_b_outst;
    logic                    r_aw_open;               // a record of an AW still to come
    logic [IW-1:0]           r_rq_id     [B_Q_DEPTH];
    logic [KW-1:0]           r_rq_k      [B_Q_DEPTH];
    logic [RCW-1:0]          r_rq_cnt    [B_Q_DEPTH];
    logic                    r_rq_closed [B_Q_DEPTH];

    function automatic logic [RQW-1:0] f_rq_inc(input logic [RQW-1:0] p);
        f_rq_inc = (p == RQW'(B_Q_DEPTH - 1)) ? '0 : p + 1'b1;
    endfunction

    // =========================================================================
    // Insert
    // =========================================================================
    logic            w_have_free;
    logic [PTRW-1:0] w_free_slot;
    always_comb begin
        w_have_free = 1'b0;
        w_free_slot = '0;
        for (int i = NUM_ENTRIES - 1; i >= 0; i--)
            if (!r_valid[i]) begin
                w_have_free = 1'b1;
                w_free_slot = PTRW'(i);
            end
    end

    logic w_fq_wr_ready, w_fq_rd_valid, w_fq_rd_ready;
    logic w_b_room, w_ins_fire, w_b_alloc, w_b_join;
    assign w_b_room    = (r_b_outst != BOW'(B_Q_DEPTH));
    // registered terms only: a record of an open AW joins its entry; the
    // first record of the next AW needs a free one
    assign ins_ready_o = w_have_free && w_fq_wr_ready && (r_aw_open || w_b_room);
    assign w_ins_fire  = ins_valid_i && ins_ready_o;
    assign w_b_alloc   = w_ins_fire && ins_rec_i.first;
    assign w_b_join    = w_ins_fire && !ins_rec_i.first;

    // fill queue: the beat window of each admitted record, AW order
    localparam int FQW = LW + 2 * BCW;
    logic [FQW-1:0] w_fq_rd_data;
    logic [LW-1:0]  w_fq_left;
    logic [BCW-1:0] w_fq_skip, w_fq_keep;
    gaxi_fifo_sync #(.DATA_WIDTH(FQW), .DEPTH(NUM_ENTRIES)) u_fill_q (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (w_ins_fire),
        .wr_ready   (w_fq_wr_ready),
        .wr_data    ({w_in_left, w_in_skip, w_in_keep}),
        .rd_ready   (w_fq_rd_ready),
        .count      (),
        .rd_valid   (w_fq_rd_valid),
        .rd_data    (w_fq_rd_data)
    );
    assign {w_fq_left, w_fq_skip, w_fq_keep} = w_fq_rd_data;

    // =========================================================================
    // Fill: the burst at stream position r_wfill, beat by beat
    // =========================================================================
    logic [BCW-1:0]  r_fbeat;
    logic [LW-1:0]   r_fburst;
    logic            w_room, w_f_first, w_f_lastb, w_f_pad, w_f_go, w_f_bl;
    logic [PW-1:0]   w_wfill_nx;
    logic [PW-1:0]   w_fill_used;
    assign w_fill_used = r_wfill - r_whead;
    assign w_room      = (w_fill_used != PW'(N_SRAM_SLOTS));
    assign w_f_first   = (r_fburst == '0);
    assign w_f_lastb   = (r_fburst == (w_fq_left - LW'(1)));
    assign w_f_pad     = (w_f_first && (r_fbeat < w_fq_skip))
                      || (w_f_lastb && (r_fbeat > w_fq_keep));
    assign w_f_go      = w_fq_rd_valid && w_room && (w_f_pad || wd_valid_i);
    assign wd_ready_o  = w_fq_rd_valid && w_room && !w_f_pad;
    assign w_f_bl      = (r_fbeat == BCW'(BPB - 1));
    assign w_fq_rd_ready = w_f_go && w_f_bl && w_f_lastb;
    assign w_wfill_nx  = r_wfill + ((w_f_go && w_f_bl) ? PW'(1) : PW'(0));

    logic [31:0] w_fill_idx;
    assign w_fill_idx = 32'(r_wfill[SPTRW-1:0]) * 32'(BPB) + 32'(r_fbeat);

    // =========================================================================
    // Commit (issue) and the drain queue
    // =========================================================================
    logic            w_dq_wr_ready, w_dq_rd_valid, w_dq_rd_ready, w_dq_pop;
    logic [PTRW:0]   r_dq_occ, w_dq_occ_next;
    logic            w_commit_fire;
    logic [PTRW-1:0] w_cs;
    assign w_cs = commit_slot_i;
    assign commit_ready_now_o = w_dq_wr_ready && (r_dq_occ < (PTRW+1)'(WR_DRAIN_AHEAD));
    assign w_commit_fire      = commit_valid_i && commit_ready_now_o;
    assign w_dq_pop           = w_dq_rd_valid && w_dq_rd_ready;
    assign w_dq_occ_next      = r_dq_occ + (w_commit_fire ? (PTRW+1)'(1) : (PTRW+1)'(0))
                                         - (w_dq_pop      ? (PTRW+1)'(1) : (PTRW+1)'(0));
    // decision-time predicate (mc_wr_data_cam): will a commit decided now be
    // accepted next cycle
    assign commit_ready_o     = w_dq_wr_ready && (w_dq_occ_next < (PTRW+1)'(WR_DRAIN_AHEAD));

    logic w_cm_last_burst;                 // the committed burst is its record's last
    assign w_cm_last_burst = (r_left[w_cs] == LW'(1));

    // drain item: {slot, record's last burst, entry, B entry}
    localparam int DQW = SPTRW + 1 + PTRW + RQW;
    logic [DQW-1:0]   w_dq_rd_data;
    logic [SPTRW-1:0] w_dq_sslot;
    logic             w_dq_rlast;
    logic [PTRW-1:0]  w_dq_entry;
    logic [RQW-1:0]   w_dq_bpos;
    gaxi_fifo_sync #(.DATA_WIDTH(DQW), .DEPTH(DQ_DEPTH)) u_drain_q (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (w_commit_fire),
        .wr_ready   (w_dq_wr_ready),
        .wr_data    ({r_wpos[w_cs][SPTRW-1:0], w_cm_last_burst, w_cs, r_bpos[w_cs]}),
        .rd_ready   (w_dq_rd_ready),
        .count      (),
        .rd_valid   (w_dq_rd_valid),
        .rd_data    (w_dq_rd_data)
    );
    assign {w_dq_sslot, w_dq_rlast, w_dq_entry, w_dq_bpos} = w_dq_rd_data;

    // =========================================================================
    // Next-state eligibility, promotion and the events
    // =========================================================================
    // MC-043 timing round 1: eligibility reads the REGISTERED fill count
    // (r_wfill), so it is formed from flops only and nothing here waits on
    // the scheduler's commit (it was 14 levels behind the fire, into the head
    // records). A burst whose last beat lands at edge E counts from the cycle
    // after E: one cycle later than the W handshake form.
    //   w_in_now  : the entry's next burst is filled
    //   w_in_step : the burst after it is filled (a commit keeps it schedulable)
    logic [NUM_ENTRIES-1:0] w_alloc_v, w_commit_v, w_in_now, w_in_step, w_stay;
    always_comb begin
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            automatic logic [PW-1:0] d0, d1;
            w_alloc_v[i]  = w_ins_fire && (w_free_slot == PTRW'(i));
            w_commit_v[i] = w_commit_fire && (w_cs == PTRW'(i));
            d0 = r_wpos[i] - r_wfill;
            d1 = (r_wpos[i] + PW'(1)) - r_wfill;
            w_in_now[i]  = d0[PW-1];                     // wpos < fill
            w_in_step[i] = d1[PW-1];                     // wpos + 1 < fill
            // a commit that is not the record's last, and its next burst is in
            w_stay[i] = w_commit_v[i] && (r_left[i] != LW'(1)) && w_in_step[i];
        end
    end

    logic w_step;
    assign w_step = w_commit_fire && !w_cm_last_burst;

    // promotion: one pending record whose next burst is filled, PIPELINED
    // (MC-043 timing round 2): chosen this cycle from flops (w_pc ->
    // r_pr_*), applied at the NEXT edge (r_din set, ev ins / rsync from the
    // r_pr_* flops), so neither the CAM's selection nor the head records'
    // insert waits on the other in one cycle. The chosen record stays
    // pending until then (only a schedulable record commits; a pending one
    // has bursts left, so it is never freed). It is the youngest
    // schedulable record of its bank (ins) unless a younger one is
    // schedulable now or is the promotion applied at this edge (rsync):
    // the set after the next edge can only be smaller, apart from this
    // record itself, so an ins is never wrong; a younger record that pops
    // or goes pending meanwhile can only turn an ins into an rsync (one
    // cycle of the bank not shown). A commit that goes pending raises no
    // event of its own (the head records drop it through sch_drop_o).
    // Latency: a pending record becomes schedulable two cycles after its
    // next burst's last W beat (the registered fill count, then this stage).
    logic [NUM_ENTRIES-1:0] w_pc, w_yng;
    logic                   w_pr_any, w_pr_young, w_pr_go;
    logic [PTRW-1:0]        w_pr_slot;
    logic                   r_pr_vld, r_pr_young;
    logic [PTRW-1:0]        r_pr_slot;
    logic [BKW-1:0]         r_pr_bank;
    logic [ROW_WIDTH-1:0]   r_pr_row;
    always_comb begin
        for (int i = 0; i < NUM_ENTRIES; i++)
            w_pc[i] = r_valid[i] && !r_din[i] && (r_left[i] != '0) && w_in_now[i]
                   && !(r_pr_vld && (r_pr_slot == PTRW'(i)));
        w_pr_any  = |w_pc;
        w_pr_slot = '0;
        for (int i = NUM_ENTRIES - 1; i >= 0; i--)
            if (w_pc[i]) w_pr_slot = PTRW'(i);
        // per entry, in parallel with the selection (MC-043 timing round 3):
        // "no younger record of my bank is schedulable now or promoted at
        // this edge"; the chosen entry's bit is the promotion's
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            w_yng[i] = 1'b1;
            for (int j = 0; j < NUM_ENTRIES; j++)
                if ((j != i) && r_valid[j]
                    && (r_din[j] || (r_pr_vld && (r_pr_slot == PTRW'(j))))
                    && (r_bank[j] == r_bank[i]) && r_older[i][j])
                    w_yng[i] = 1'b0;
        end
        w_pr_young = w_yng[w_pr_slot];
    end
    // the promotion applied at this edge (chosen last cycle)
    assign w_pr_go = r_pr_vld;

    // =========================================================================
    // Drain: 2-deep prefetch skid over the synchronous-read SRAM
    // (mc_wr_data_cam's commit stream, without the snarf stream)
    // =========================================================================
    localparam int SKID_DEPTH = 2;
    localparam int MW = DW + SW;                     // {strb, data} per beat
    (* ram_style = "block" *)
    logic [MW-1:0]   r_mem [N_SRAM_SLOTS*BPB];
    logic [MW-1:0]   r_rd_q;

    logic [MW-1:0]   r_sk_word  [SKID_DEPTH];
    logic            r_sk_blast [SKID_DEPTH];
    logic            r_sk_rlast [SKID_DEPTH];
    logic [RQW-1:0]  r_sk_bpos  [SKID_DEPTH];
    logic            r_sk_rd, r_sk_wr;
    logic [1:0]      r_sk_cnt, r_credits;
    logic            r_if_valid, r_if_blast, r_if_rlast;
    logic [RQW-1:0]  r_if_bpos;
    logic [BCW-1:0]  r_cm_fbeat;

    logic w_hd_vld, w_hd_blast, w_hd_rlast;
    logic [RQW-1:0] w_hd_bpos;
    logic [MW-1:0]  w_hd_word;
    assign w_hd_vld   = (r_sk_cnt != 2'd0);
    assign w_hd_word  = r_sk_word [r_sk_rd];
    assign w_hd_blast = r_sk_blast[r_sk_rd];
    assign w_hd_rlast = r_sk_rlast[r_sk_rd];
    assign w_hd_bpos  = r_sk_bpos [r_sk_rd];

    assign cm_rd_valid_o = w_hd_vld;
    assign cm_rd_data_o  = w_hd_word[DW-1:0];
    assign cm_rd_strb_o  = w_hd_word[DW +: SW];
    assign cm_rd_last_o  = w_hd_blast;

    logic w_cm_fire, w_room_sk, w_fetch, w_fetch_last, w_rec_done;
    logic [31:0] w_rd_idx;
    assign w_cm_fire    = cm_rd_valid_o && cm_rd_ready_i;
    assign w_room_sk    = (r_credits != 2'd0) || w_cm_fire;
    assign w_fetch      = w_room_sk && w_dq_rd_valid;
    assign w_fetch_last = w_fetch && (r_cm_fbeat == BCW'(BPB - 1));
    assign w_dq_rd_ready = w_fetch_last;
    assign w_rd_idx     = 32'(w_dq_sslot) * 32'(BPB) + 32'(r_cm_fbeat);
    // a record completes when the last beat of its last burst is consumed
    assign w_rec_done   = w_cm_fire && w_hd_blast && w_hd_rlast;

    // =========================================================================
    // Reclaim: the head steps over drained slots, in order
    // =========================================================================
    logic w_adv;
    assign w_adv = (r_whead != r_wfill) && r_sdone[r_whead[SPTRW-1:0]];

    // =========================================================================
    // B release
    // =========================================================================
    logic w_b_pop;
    assign commit_done_valid_o = (r_b_outst != '0) && r_rq_closed[r_rq_rd]
                              && (r_rq_cnt[r_rq_rd] == '0);
    assign commit_done_id_o    = r_rq_id[r_rq_rd];
    assign commit_done_nrec_o  = r_rq_k[r_rq_rd];
    assign w_b_pop             = commit_done_valid_o && commit_done_ready_i;

    // =========================================================================
    // Outputs: vectors, events, status
    // =========================================================================
    always_comb begin
        for (int i = 0; i < NUM_ENTRIES; i++) begin
            sch_valid_o[i]                        = r_valid[i] && r_din[i];
            sch_pend_o [i]                        = r_valid[i] && !r_din[i] && r_lnz[i];
            sch_more_o [i]                        = r_valid[i] && r_lgt1[i];
            sch_lgt1_o [i]                        = r_lgt1[i];
            sch_lgt2_o [i]                        = r_lgt2[i];
            sch_lgt3_o [i]                        = r_lgt3[i];
            sch_drop_o [i]                        = !w_in_step[i];
            sch_bank_o [i*BKW       +: BKW]       = r_bank[i];
            sch_row_o  [i*ROW_WIDTH +: ROW_WIDTH] = r_row[i];
            sch_col_o  [i*COL_WIDTH +: COL_WIDTH] = r_col[i];
            sch_left_o [i*LW        +: LW]        = r_left[i];
            sch_qos_o  [i*4         +: 4]         = r_qos[i];
            sch_older_o[i*NUM_ENTRIES +: NUM_ENTRIES] = r_older[i];
            sch_age_exceed_o[i] = r_valid[i] && r_din[i] && r_age_exceed[i];
            sch_old_o[i]        = r_valid[i] && r_old[i];
        end
    end

    always_comb begin
        ev_o                 = '0;
        ev_o.base.alloc      = w_ins_fire;
        ev_o.base.alloc_slot = MC_HEAD_SLOT_W'(w_free_slot);
        ev_o.base.alloc_bank = MC_HEAD_BANK_W'(w_in_bank);
        ev_o.base.alloc_row  = MC_HEAD_ROW_W'(w_in_row);
        ev_o.base.free       = w_fetch_last && w_dq_rlast;
        ev_o.base.free_bank  = MC_HEAD_BANK_W'(r_bank[w_dq_entry]);
        ev_o.base.pop        = w_commit_fire && w_cm_last_burst;
        ev_o.base.pop_slot   = MC_HEAD_SLOT_W'(w_cs);
        ev_o.step            = w_step;
        ev_o.step_slot       = MC_HEAD_SLOT_W'(w_cs);
        ev_o.step_bank       = MC_HEAD_BANK_W'(r_bank[w_cs]);
        ev_o.base.ins        = r_pr_vld && r_pr_young;
        ev_o.base.ins_slot   = MC_HEAD_SLOT_W'(r_pr_slot);
        ev_o.base.ins_bank   = MC_HEAD_BANK_W'(r_pr_bank);
        ev_o.base.ins_row    = MC_HEAD_ROW_W'(r_pr_row);
        ev_o.base.rsync      = r_pr_vld && !r_pr_young;
        ev_o.base.rsync_bank = MC_HEAD_BANK_W'(r_pr_bank);
    end

    assign pool_head_o  = r_whead;
    assign pool_fill_o  = r_wfill;
    assign pool_alloc_o = r_walloc;

    always_comb begin
        busy_o = w_fq_rd_valid || w_dq_rd_valid || w_hd_vld || r_if_valid
              || (r_b_outst != '0) || (r_whead != r_walloc);
        for (int i = 0; i < NUM_ENTRIES; i++)
            if (r_valid[i]) busy_o = 1'b1;
    end

    // =========================================================================
    // Sequential: reset-free record fields (written at insert, stepped at issue)
    // =========================================================================
    always_ff @(posedge aclk) begin
        if (w_ins_fire) begin
            r_bank[w_free_slot] <= w_in_bank;
            r_row [w_free_slot] <= w_in_row;
            r_qos [w_free_slot] <= ins_rec_i.qos;
            r_age [w_free_slot] <= r_age_ctr;
            r_bpos[w_free_slot] <= ins_rec_i.first ? r_rq_wr : r_rq_open;
        end
        if (w_b_alloc) r_rq_id[r_rq_wr] <= w_in_id;
        // the skid tail takes the in-flight beat
        if (r_if_valid) begin
            r_sk_word [r_sk_wr] <= r_rd_q;
            r_sk_blast[r_sk_wr] <= r_if_blast;
            r_sk_rlast[r_sk_wr] <= r_if_rlast;
            r_sk_bpos [r_sk_wr] <= r_if_bpos;
        end
    end

    // =========================================================================
    // Sequential: control
    // =========================================================================
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_age_ctr    <= '0;
            r_age_exceed <= '0;
            r_old        <= '0;
            r_pr_vld     <= 1'b0;
            r_pr_young   <= 1'b0;
            r_pr_slot    <= '0;
            r_pr_bank    <= '0;
            r_pr_row     <= '0;
            r_walloc     <= '0;
            r_wfill      <= '0;
            r_whead      <= '0;
            r_sdone      <= '0;
            r_fbeat      <= '0;
            r_fburst     <= '0;
            r_rq_wr      <= '0;
            r_rq_rd      <= '0;
            r_rq_open    <= '0;
            r_b_outst    <= '0;
            r_aw_open    <= 1'b0;
            r_dq_occ     <= '0;
            r_cm_fbeat   <= '0;
            r_sk_rd      <= 1'b0;
            r_sk_wr      <= 1'b0;
            r_sk_cnt     <= 2'd0;
            r_credits    <= 2'(SKID_DEPTH);
            r_if_valid   <= 1'b0;
            r_if_blast   <= 1'b0;
            r_if_rlast   <= 1'b0;
            r_if_bpos    <= '0;
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                r_valid[i] <= 1'b0;
                r_din[i]   <= 1'b0;
                r_older[i] <= '0;
                r_col[i]   <= '0;
                r_left[i]  <= '0;
                r_lnz[i]   <= 1'b0;
                r_lgt1[i]  <= 1'b0;
                r_lgt2[i]  <= 1'b0;
                r_lgt3[i]  <= 1'b0;
                r_wpos[i]  <= '0;
            end
            for (int q = 0; q < B_Q_DEPTH; q++) begin
                r_rq_k[q]      <= '0;
                r_rq_cnt[q]    <= '0;
                r_rq_closed[q] <= 1'b0;
            end
        end else begin
            r_age_ctr <= r_age_ctr + 1'b1;
            r_pr_vld   <= w_pr_any;
            r_pr_young <= w_pr_young;
            r_pr_slot  <= w_pr_slot;
            r_pr_bank  <= r_bank[w_pr_slot];
            r_pr_row   <= r_row[w_pr_slot];
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                automatic logic [AGE_WIDTH-1:0] rel = r_age_ctr - r_age[i];
                r_age_exceed[i] <= r_valid[i] && (age_thresh_i != 8'd0)
                                && (rel >= AGE_WIDTH'({age_thresh_i, 4'h0}));
                r_old[i] <= (OLD_AGE != 0) && r_valid[i]
                         && (r_old[i] || ((rel >> $clog2(OLD_AGE > 0 ? OLD_AGE : 1)) != '0));
            end

            // ---- entries ------------------------------------------------------
            for (int i = 0; i < NUM_ENTRIES; i++) begin
                if (w_alloc_v[i]) begin
                    r_valid[i] <= 1'b1;
                    r_din[i]   <= 1'b0;
                    r_col[i]   <= w_in_col;
                    r_left[i]  <= w_in_left;
                    r_lnz[i]   <= (w_in_left != '0);
                    r_lgt1[i]  <= (w_in_left > LW'(1));
                    r_lgt2[i]  <= (w_in_left > LW'(2));
                    r_lgt3[i]  <= (w_in_left > LW'(3));
                    r_wpos[i]  <= r_walloc;
                    r_age_exceed[i] <= 1'b0;
                end else if (w_commit_v[i]) begin
                    r_din[i]   <= w_stay[i];
                    r_col[i]   <= r_col[i] + COL_WIDTH'(COL_STRIDE);
                    r_left[i]  <= r_left[i] - LW'(1);
                    r_lnz[i]   <= (r_left[i] != LW'(1));
                    r_lgt1[i]  <= (r_left[i] > LW'(2));
                    r_lgt2[i]  <= (r_left[i] > LW'(3));
                    r_lgt3[i]  <= (r_left[i] > LW'(4));
                    r_wpos[i]  <= r_wpos[i] + PW'(1);
                end else if (w_pr_go && (r_pr_slot == PTRW'(i))) begin
                    r_din[i]   <= 1'b1;
                end
            end
            // age matrix: the inserted record is the youngest
            if (w_ins_fire)
                for (int j = 0; j < NUM_ENTRIES; j++) begin
                    r_older[w_free_slot][j] <= 1'b0;
                    if (j != int'(w_free_slot)) r_older[j][w_free_slot] <= 1'b1;
                end
            // free at the fetch of the record's last burst
            if (w_fetch_last && w_dq_rlast)
                r_valid[w_dq_entry] <= 1'b0;

            // ---- stream positions ---------------------------------------------
            if (w_ins_fire) r_walloc <= r_walloc + PW'(w_in_left);
            r_wfill <= w_wfill_nx;
            if (w_f_go) begin
                r_fbeat <= w_f_bl ? '0 : (r_fbeat + 1'b1);
                if (w_f_bl) r_fburst <= w_f_lastb ? '0 : (r_fburst + LW'(1));
            end
            if (w_adv) begin
                r_sdone[r_whead[SPTRW-1:0]] <= 1'b0;
                r_whead <= r_whead + PW'(1);
            end
            if (w_fetch_last) r_sdone[w_dq_sslot] <= 1'b1;

            // ---- B release queue ----------------------------------------------
            if (w_ins_fire) r_aw_open <= !ins_rec_i.last;
            if (w_b_alloc) begin
                r_rq_open <= r_rq_wr;
                r_rq_wr   <= f_rq_inc(r_rq_wr);
            end
            for (int q = 0; q < B_Q_DEPTH; q++) begin
                automatic logic alloc_q = w_b_alloc && (r_rq_wr   == RQW'(q));
                automatic logic join_q  = w_b_join  && (r_rq_open == RQW'(q));
                automatic logic dec_q   = w_rec_done && (w_hd_bpos == RQW'(q));
                if (alloc_q) begin
                    r_rq_k[q]      <= KW'(1);
                    r_rq_cnt[q]    <= RCW'(1);
                    r_rq_closed[q] <= ins_rec_i.last;
                end else begin
                    if (join_q) begin
                        r_rq_k[q] <= r_rq_k[q] + KW'(1);
                        if (ins_rec_i.last) r_rq_closed[q] <= 1'b1;
                    end
                    r_rq_cnt[q] <= r_rq_cnt[q] + (join_q ? RCW'(1) : RCW'(0))
                                               - (dec_q  ? RCW'(1) : RCW'(0));
                end
            end
            if (w_b_pop) r_rq_rd <= f_rq_inc(r_rq_rd);
            r_b_outst <= r_b_outst + (w_b_alloc ? BOW'(1) : BOW'(0))
                                   - (w_b_pop   ? BOW'(1) : BOW'(0));

            // ---- drain --------------------------------------------------------
            r_dq_occ   <= w_dq_occ_next;
            r_if_valid <= w_fetch;
            if (w_fetch) begin
                r_if_blast <= (r_cm_fbeat == BCW'(BPB - 1));
                r_if_rlast <= w_dq_rlast;
                r_if_bpos  <= w_dq_bpos;
                r_cm_fbeat <= (r_cm_fbeat == BCW'(BPB - 1)) ? '0 : (r_cm_fbeat + 1'b1);
            end
            if (r_if_valid) r_sk_wr <= r_sk_wr + 1'b1;
            if (w_cm_fire)  r_sk_rd <= r_sk_rd + 1'b1;
            r_sk_cnt  <= r_sk_cnt  + (r_if_valid ? 2'd1 : 2'd0) - (w_cm_fire ? 2'd1 : 2'd0);
            r_credits <= r_credits - (w_fetch    ? 2'd1 : 2'd0) + (w_cm_fire ? 2'd1 : 2'd0);
        end
    )

    // =========================================================================
    // Data storage: reset-free, one write port (fill), one registered read
    // port (drain). READ LATENCY IS EXACTLY ONE CYCLE: r_if_* is the matching
    // one-deep tag pipeline (see mc_wr_data_cam before deepening either).
    // A filler beat writes strobe 0 and data 0.
    // =========================================================================
    always_ff @(posedge aclk) begin
        if (w_f_go)  r_mem[w_fill_idx] <= w_f_pad ? '0 : {wd_strb_i, wd_data_i};
        if (w_fetch) r_rd_q <= r_mem[w_rd_idx];
    end

endmodule : mc_rec_wr_cam

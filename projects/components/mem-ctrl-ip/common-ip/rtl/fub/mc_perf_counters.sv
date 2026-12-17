// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_perf_counters
// Purpose: The mem-ctrl family's performance counters (Micro Architect,
//          2026-12-09; memory-controllers MC-042): live counters that a single
//          snap pulse copies into read-only shadows and clears, in the same
//          cycle. A product core instances it behind its <PRODUCT>_PERF_CNT
//          parameter; at 0 the core builds none of this and its PERF_*
//          registers read 0.
//
//          Counters (live -> shadow on snap_i; every one saturates):
//            cycles      48 b  cycles since the previous snap
//            cmd_rd      RD + RDA         cmd_rda   RDA only
//            cmd_wr      WR + WRA         cmd_wra   WRA only
//            cmd_act     ACT, both lanes
//            cmd_pre     PRE + PREA + every auto-precharge (RDA / WRA), both lanes
//            row_hit / row_empty / row_conflict   one per read column (below)
//            ar_stall    cycles with arvalid && !arready
//            rdq_occ_sum 48 b  sum over cycles of the read bursts outstanding
//            rdq_occ_max       max of the same
//            rd_lat_sum  48 b  sum over cycles of the read bursts with no R yet
//            rd_lat_cnt        AR handshakes
//
//          SNAP. In the snap cycle every shadow takes its live value (the
//          cycles BEFORE the snap cycle) and every live counter takes THIS
//          cycle's increment, so no event is lost or counted twice across a
//          snap. The cycle counter therefore reads exactly the snap-to-snap
//          distance. The two occupancy STATES (reads outstanding, reads with
//          no first R) are not counters: a snap does not touch them.
//          The row-outcome counters run two register stages behind the others
//          (timing; see ROW OUTCOME) and so take a two-cycle-delayed snap
//          (r_snap_q2): an event of cycle t still lands in the window that
//          holds cycle t, so every counter shares the same window edges. Their
//          shadows load two cycles after the others: a PERF_* read must come
//          4 or more aclk cycles after the PERF_CTRL.snap write (the PeakRDL
//          passthrough cpuif acks a read in its request cycle and never stalls,
//          so a back-to-back read could return the previous window's row
//          counters). Any APB/AXI-Lite or UART host path is far slower.
//
//          COMMANDS are counted on the scheduler's command stream where it
//          leaves the release FIFO for the DFI plane (cmd_fire_i), main lane
//          plus the DUAL_ISSUE row lane in the same word. Every command
//          accepted there reaches the DFI pins one to one (one sub-command per
//          column at N_SUBCMD = 1; see Notes). That stream trails the pick by
//          the release delay (CMD_DELAY while a write is in the line), which a
//          count does not care about and a classification does.
//
//          ROW OUTCOME, per read column, classified AT THE PICK (pick_i, the
//          plane's pick_evt_o: the command as the pick core fires it into the
//          release FIFO, and the row lane beside it), against the record the
//          pick core decodes in that same cycle (rd_head_i). Each read is
//          classified once, by the FIRST command that fires on its bank on its
//          behalf while it is that bank's read head:
//            its own column (rd_issue_i, slot rd_issue_slot_i)   -> hit
//            an ACT of its row                                   -> empty
//            a PRE of another open row (main / lane PRE, PREA on an open bank,
//              a WRA's auto-precharge) while the record's hit is 0 -> conflict
//          The record is the bank's read-head record, except in the cycle after
//          a read column on that bank: a lagged store (HEAD_LAG 1, every store
//          but the record store's exact head records, pumice and granite)
//          still shows the popped head
//          then, and the pick core decodes the 2nd record (its pop shadow), so
//          this block reads rd_head2_i for that bank in that cycle too.
//          One "classified" bit PER STORE SLOT (r_done): a row command sets the
//          head's slot, the slot's column clears it and counts a hit only if it
//          was clear. Per slot, not per bank, because a row-hit lookup lane
//          (CAM_LOOKUP on a CAM store) may issue a read past the head: the head's
//          classification stays with the head. hit + empty + conflict = cmd_rd
//          exactly whenever, at both snaps, no read is part-way (classified,
//          not yet issued) and the release FIFO is empty (hits count at the
//          pick, cmd_rd at the FIFO output up to CMD_DELAY later).
//          A PRE of the read's OWN open row (refresh, page timeout, the write
//          side) does not classify it: the read then takes an ACT of its row,
//          an empty. An ACT of another row does not classify it either: the
//          read then needs a PRE, a conflict. That is the pick's view, not the
//          DFI stream's (where the same PRE + ACT would read as a conflict).
//          PIPELINE: stage 0 registers the pick, the record each bank's head
//          is decoded from (head or 2nd), the bank image and the read issue,
//          so nothing here extends the pick core's fire cone (pick_i comes
//          straight off it: 16 levels into stage 1 before this register,
//          gabbro OOC); stage 1 registers, per bank, "a PRE / an ACT for the
//          head fired" with the head's slot (bank select, slot-row mux, row
//          compare); stage 2 reads r_done, counts and updates it, the popcount
//          and the saturating adds behind the stage-1 register. Stage 1 reads
//          the slot rows a cycle after the pick: a slot that is a bank's head
//          at the pick is live, so its row has not changed.
//
//          READ LATENCY (Little's law). r_nofirst counts read bursts that have
//          had their AR handshake and no R beat yet; rd_lat_sum adds it every
//          cycle and rd_lat_cnt counts AR handshakes, so with every read of a
//          window complete, sum / cnt = mean cycles from AR handshake to the
//          first R handshake. The sum does not care which read a first beat
//          belongs to, so R need not be in AR order; it needs only that a
//          burst's first beat is recognisable: R_PER_ID = 0 assumes bursts do
//          not interleave on R (the AR-order return ring: gabbro);
//          R_PER_ID = 1 tracks a mid-burst bit per AXI id (the record store's
//          return FIFO, pumice and granite since MC-045: bursts of different
//          ids interleave, one id's do not).
//
// Parameters:
//   NUM_BANKS    banks (rank 0), 2..16
//   ROW_WIDTH    row address width, 1..18 (mc_pick_evt_t)
//   NUM_ENTRIES  read store slots (the record's slot field and rd_issue_slot_i
//                index them; rd_slot_row_i carries their rows), 1..256
//   AXI_ID_WIDTH AXI id width (R_PER_ID tracking)
//   R_PER_ID     0 = R bursts never interleave; 1 = interleave across ids
//   ROW_CLASS_EN 1 = the row-outcome counters; 0 = they read 0 (a core with
//                no BANK_PICK head records: the per-entry FR-FCFS core)
//   HEAD_LAG     1 = the records lag the store by a cycle (the pick core's pop
//                shadow); 0 = exact records (mc_bank_head_records HEAD_EXACT)
//   CNT_W        width of the plain counters, 16..32
//   WIDE_W       width of cycles / rdq_occ_sum / rd_lat_sum, 33..63
//   OCC_W        width of the occupancy states and rdq_occ_max, 4..16
//
// Notes:
//   - No FSM. Every counter is a saturating accumulator with one load term.
//   - N_SUBCMD > 1 packs n sub-columns per scheduler column at the DFI; the
//     column counts here are scheduler columns.

`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_perf_counters
    import mc_common_pkg::*;
#(
    parameter int NUM_BANKS    = 8,
    parameter int ROW_WIDTH    = 14,
    parameter int NUM_ENTRIES  = 8,
    parameter int AXI_ID_WIDTH = 8,
    parameter bit R_PER_ID     = 1'b0,
    parameter bit ROW_CLASS_EN = 1'b1,
    parameter bit HEAD_LAG     = 1'b1,
    parameter int CNT_W        = 32,
    parameter int WIDE_W       = 48,
    parameter int OCC_W        = 16,
    parameter int BKW          = $clog2(NUM_BANKS),
    parameter int SLOTW        = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1
) (
    input  logic                               aclk,
    input  logic                               aresetn,

    // PERF_CTRL.snap (single-cycle pulse)
    input  logic                               snap_i,

    // ---- command counts: the release FIFO's output (cmd valid && ready) ----
    input  logic                               cmd_fire_i,
    input  dram_op_e                           cmd_op_i,
    input  logic                               cmd_ap_i,
    // DUAL_ISSUE row lane, valid with cmd_fire_i (tie 0 without a lane)
    input  logic                               cmd2_act_i,
    input  logic                               cmd2_pre_i,

    // ---- row outcome: the pick, the records it decodes, the read issue ----
    input  mc_pick_evt_t                       pick_i,
    input  mc_head_rec_t [NUM_BANKS-1:0]       rd_head_i,
    input  mc_head_rec_t [NUM_BANKS-1:0]       rd_head2_i,
    input  logic [NUM_ENTRIES*ROW_WIDTH-1:0]   rd_slot_row_i,
    input  logic                               rd_issue_i,
    input  logic [SLOTW-1:0]                   rd_issue_slot_i,
    input  logic [NUM_BANKS-1:0]               bank_open_i,

    // ---- host AXI read channels at the core boundary ----
    input  logic                               arvalid_i,
    input  logic                               arready_i,
    input  logic                               rvalid_i,
    input  logic                               rready_i,
    input  logic                               rlast_i,
    input  logic [AXI_ID_WIDTH-1:0]            rid_i,

    // ---- shadows (PERF_* read-only fields) ----
    output logic [WIDE_W-1:0]                  cycles_o,
    output logic [CNT_W-1:0]                   cmd_rd_o,
    output logic [CNT_W-1:0]                   cmd_rda_o,
    output logic [CNT_W-1:0]                   cmd_wr_o,
    output logic [CNT_W-1:0]                   cmd_wra_o,
    output logic [CNT_W-1:0]                   cmd_act_o,
    output logic [CNT_W-1:0]                   cmd_pre_o,
    output logic [CNT_W-1:0]                   row_hit_o,
    output logic [CNT_W-1:0]                   row_empty_o,
    output logic [CNT_W-1:0]                   row_conflict_o,
    output logic [CNT_W-1:0]                   ar_stall_o,
    output logic [WIDE_W-1:0]                  rdq_occ_sum_o,
    output logic [OCC_W-1:0]                   rdq_occ_max_o,
    output logic [WIDE_W-1:0]                  rd_lat_sum_o,
    output logic [CNT_W-1:0]                   rd_lat_cnt_o
);

    localparam int NSLOT = 1 << SLOTW;
    localparam int INCW  = $clog2(NUM_BANKS + 1);

    // ---- elaboration-time range checks ----------------------------------
    generate
        if ((NUM_BANKS < 2) || (NUM_BANKS > 16)) begin : g_bad_banks
            $error("mc_perf_counters: NUM_BANKS=%0d outside 2..16", NUM_BANKS);
        end
        if ((ROW_WIDTH < 1) || (ROW_WIDTH > MC_HEAD_ROW_W)) begin : g_bad_row
            $error("mc_perf_counters: ROW_WIDTH=%0d outside 1..%0d", ROW_WIDTH, MC_HEAD_ROW_W);
        end
        if ((NUM_ENTRIES < 1) || (NUM_ENTRIES > 256)) begin : g_bad_entries
            $error("mc_perf_counters: NUM_ENTRIES=%0d outside 1..256", NUM_ENTRIES);
        end
        if ((CNT_W < 16) || (CNT_W > 32)) begin : g_bad_cnt_w
            $error("mc_perf_counters: CNT_W=%0d outside 16..32", CNT_W);
        end
        if ((WIDE_W < 33) || (WIDE_W > 63)) begin : g_bad_wide_w
            $error("mc_perf_counters: WIDE_W=%0d outside 33..63", WIDE_W);
        end
        if ((OCC_W < 4) || (OCC_W > 16)) begin : g_bad_occ_w
            $error("mc_perf_counters: OCC_W=%0d outside 4..16", OCC_W);
        end
    endgenerate

    // ---- saturating accumulate: acc + inc, held at all-ones -------------
    function automatic logic [WIDE_W-1:0] f_sat_w(input logic [WIDE_W-1:0] acc,
                                                  input logic [OCC_W-1:0]  inc);
        logic [WIDE_W:0] s;
        s = {1'b0, acc} + (WIDE_W+1)'(inc);
        return s[WIDE_W] ? {WIDE_W{1'b1}} : s[WIDE_W-1:0];
    endfunction

    function automatic logic [CNT_W-1:0] f_sat_c(input logic [CNT_W-1:0] acc,
                                                 input logic [INCW-1:0]  inc);
        logic [CNT_W:0] s;
        s = {1'b0, acc} + (CNT_W+1)'(inc);
        return s[CNT_W] ? {CNT_W{1'b1}} : s[CNT_W-1:0];
    endfunction

    // ---- live counters --------------------------------------------------
    logic [WIDE_W-1:0] r_cycles, r_occ_sum, r_lat_sum;
    logic [CNT_W-1:0]  r_rd, r_rda, r_wr, r_wra, r_act, r_pre;
    logic [CNT_W-1:0]  r_hit, r_empty, r_conflict, r_ar_stall, r_lat_cnt;
    logic [OCC_W-1:0]  r_occ_max;

    // ---- occupancy states (not cleared by a snap) -----------------------
    logic [OCC_W-1:0]  r_rd_out;        // AR handshaken, RLAST not yet
    logic [OCC_W-1:0]  r_nofirst;       // AR handshaken, no R beat yet

    // ---- command counts (the release FIFO's output) ---------------------
    logic w_is_rd, w_is_rda, w_is_wr, w_is_wra, w_is_act, w_is_pre;
    logic w_col_ap;
    always_comb begin
        w_is_rd   = cmd_fire_i && ((cmd_op_i == OP_RD) || (cmd_op_i == OP_RDA));
        w_is_wr   = cmd_fire_i && ((cmd_op_i == OP_WR) || (cmd_op_i == OP_WRA));
        w_col_ap  = (cmd_op_i == OP_RDA) || (cmd_op_i == OP_WRA) || cmd_ap_i;
        w_is_rda  = w_is_rd && w_col_ap;
        w_is_wra  = w_is_wr && w_col_ap;
        w_is_act  = cmd_fire_i && (cmd_op_i == OP_ACT);
        w_is_pre  = cmd_fire_i && ((cmd_op_i == OP_PRE) || (cmd_op_i == OP_PREA));
    end

    logic [INCW-1:0] w_act_inc, w_pre_inc;
    assign w_act_inc = INCW'(w_is_act) + INCW'(cmd_fire_i && cmd2_act_i);
    assign w_pre_inc = INCW'(w_is_pre || w_is_rda || w_is_wra)
                     + INCW'(cmd_fire_i && cmd2_pre_i);

    // =====================================================================
    // Row outcome, stage 1: what the pick fired on each bank, for whom
    // =====================================================================
    // the pick's command classes
    logic            w_pk_rdcol, w_pk_act, w_pk_pre, w_pk_prea, w_pk_wra;
    logic [BKW-1:0]  w_pk_bank, w_pk_bank2;
    always_comb begin
        w_pk_rdcol = pick_i.vld && ((pick_i.op == OP_RD) || (pick_i.op == OP_RDA));
        w_pk_act   = pick_i.vld && (pick_i.op == OP_ACT);
        w_pk_pre   = pick_i.vld && (pick_i.op == OP_PRE);
        w_pk_prea  = pick_i.vld && (pick_i.op == OP_PREA);
        w_pk_wra   = pick_i.vld && ((pick_i.op == OP_WRA)
                                    || ((pick_i.op == OP_WR) && pick_i.ap));
        w_pk_bank  = BKW'(pick_i.bank);
        w_pk_bank2 = BKW'(pick_i.bank2);
    end

    // the record the pick core decodes for each bank this cycle: the head, or
    // (lagged store, the cycle after a read column on that bank) the 2nd
    logic [NUM_BANKS-1:0] r_rdcol_q;
    mc_head_rec_t         w_rec [NUM_BANKS];
    always_comb begin
        for (int b = 0; b < NUM_BANKS; b++)
            w_rec[b] = (HEAD_LAG && r_rdcol_q[b]) ? rd_head2_i[b] : rd_head_i[b];
    end

    // the head's row, for the two ACT lanes only (an unpacked array indexed
    // by slot, not a variable part-select of the flat bus)
    logic [ROW_WIDTH-1:0] w_slot_row [NSLOT];
    always_comb begin
        for (int s = 0; s < NSLOT; s++)
            w_slot_row[s] = (s < NUM_ENTRIES) ? rd_slot_row_i[s*ROW_WIDTH +: ROW_WIDTH]
                                              : '0;
    end

    // ---- stage 0: the pick and its records, registered as they stand ----
    logic                 r0_act, r0_pre, r0_prea, r0_wra, r0_act2, r0_pre2;
    logic [BKW-1:0]       r0_bank, r0_bank2;
    logic [ROW_WIDTH-1:0] r0_row, r0_row2;
    logic [NUM_BANKS-1:0] r0_vld, r0_hit, r0_open;
    logic [SLOTW-1:0]     r0_slot [NUM_BANKS];
    logic                 r0_iss;
    logic [SLOTW-1:0]     r0_iss_slot;

    // ---- stage 1: per bank, from stage 0 ----
    logic [SLOTW-1:0] w_act_slot, w_act2_slot;
    logic             w_act_mine, w_act2_mine;
    assign w_act_slot  = r0_slot[r0_bank];
    assign w_act2_slot = r0_slot[r0_bank2];
    assign w_act_mine  = w_slot_row[w_act_slot]  == r0_row;
    assign w_act2_mine = w_slot_row[w_act2_slot] == r0_row2;

    // per bank: a PRE of another open row / an ACT of the head's row fired
    // for a valid head (classified or not: stage 2 decides)
    logic [NUM_BANKS-1:0] w_s1_pre, w_s1_act;
    always_comb begin
        for (int b = 0; b < NUM_BANKS; b++) begin
            w_s1_pre[b] = r0_vld[b] && !r0_hit[b] && r0_open[b]
                       && (r0_prea
                           || ((r0_pre || r0_wra) && (r0_bank == BKW'(b)))
                           || (r0_pre2 && (r0_bank2 == BKW'(b))));
            w_s1_act[b] = r0_vld[b]
                       && ((r0_act  && (r0_bank  == BKW'(b)) && w_act_mine)
                           || (r0_act2 && (r0_bank2 == BKW'(b)) && w_act2_mine));
        end
    end

    logic [NUM_BANKS-1:0] r_s1_pre, r_s1_act;
    logic [SLOTW-1:0]     r_s1_slot [NUM_BANKS];
    logic                 r_s1_iss;
    logic [SLOTW-1:0]     r_s1_iss_slot;
    logic                 r_snap_q, r_snap_q2;

    // =====================================================================
    // Row outcome, stage 2: one class per read slot
    // =====================================================================
    logic [NSLOT-1:0]     r_done;
    logic                 w_cls_hit;
    logic [NUM_BANKS-1:0] w_cls_conf, w_cls_empty;
    always_comb begin
        w_cls_hit = ROW_CLASS_EN && r_s1_iss && !r_done[r_s1_iss_slot];
        for (int b = 0; b < NUM_BANKS; b++) begin
            w_cls_conf[b]  = ROW_CLASS_EN && r_s1_pre[b] && !r_done[r_s1_slot[b]];
            w_cls_empty[b] = ROW_CLASS_EN && r_s1_act[b] && !r_s1_pre[b]
                          && !r_done[r_s1_slot[b]];
        end
    end

    logic [INCW-1:0] w_empty_inc, w_conf_inc;
    always_comb begin
        w_empty_inc = '0;
        w_conf_inc  = '0;
        for (int b = 0; b < NUM_BANKS; b++) begin
            w_empty_inc = w_empty_inc + INCW'(w_cls_empty[b]);
            w_conf_inc  = w_conf_inc  + INCW'(w_cls_conf[b]);
        end
    end

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_rdcol_q     <= '0;
            r0_act        <= 1'b0;
            r0_pre        <= 1'b0;
            r0_prea       <= 1'b0;
            r0_wra        <= 1'b0;
            r0_act2       <= 1'b0;
            r0_pre2       <= 1'b0;
            r0_bank       <= '0;
            r0_bank2      <= '0;
            r0_row        <= '0;
            r0_row2       <= '0;
            r0_vld        <= '0;
            r0_hit        <= '0;
            r0_open       <= '0;
            r0_iss        <= 1'b0;
            r0_iss_slot   <= '0;
            r_snap_q2     <= 1'b0;
            for (int b = 0; b < NUM_BANKS; b++) r0_slot[b] <= '0;
            r_s1_pre      <= '0;
            r_s1_act      <= '0;
            r_s1_iss      <= 1'b0;
            r_s1_iss_slot <= '0;
            r_snap_q      <= 1'b0;
            r_done        <= '0;
            for (int b = 0; b < NUM_BANKS; b++) r_s1_slot[b] <= '0;
        end else begin
            // stage 0
            r0_act        <= w_pk_act;
            r0_pre        <= w_pk_pre;
            r0_prea       <= w_pk_prea;
            r0_wra        <= w_pk_wra;
            r0_act2       <= pick_i.act2;
            r0_pre2       <= pick_i.pre2;
            r0_bank       <= w_pk_bank;
            r0_bank2      <= w_pk_bank2;
            r0_row        <= ROW_WIDTH'(pick_i.row);
            r0_row2       <= ROW_WIDTH'(pick_i.row2);
            r0_open       <= bank_open_i;
            r0_iss        <= rd_issue_i;
            r0_iss_slot   <= rd_issue_slot_i;
            for (int b = 0; b < NUM_BANKS; b++) begin
                r_rdcol_q[b] <= w_pk_rdcol && (w_pk_bank == BKW'(b));
                r0_vld[b]    <= w_rec[b].vld;
                r0_hit[b]    <= w_rec[b].hit;
                r0_slot[b]   <= SLOTW'(w_rec[b].slot);
                // stage 1
                r_s1_slot[b] <= r0_slot[b];
            end
            r_s1_pre      <= w_s1_pre;
            r_s1_act      <= w_s1_act;
            r_s1_iss      <= r0_iss;
            r_s1_iss_slot <= r0_iss_slot;
            r_snap_q      <= snap_i;
            r_snap_q2     <= r_snap_q;
            // a slot's column clears it; a row command for the head sets it
            // (never the same slot in one cycle: a column needs its row open)
            for (int s = 0; s < NSLOT; s++) begin
                if (r_s1_iss && (r_s1_iss_slot == SLOTW'(s)))
                    r_done[s] <= 1'b0;
                for (int b = 0; b < NUM_BANKS; b++)
                    if ((w_cls_conf[b] || w_cls_empty[b]) && (r_s1_slot[b] == SLOTW'(s)))
                        r_done[s] <= 1'b1;
            end
        end
    )

    // ---- AXI read side --------------------------------------------------
    logic w_ar_hs, w_r_hs, w_r_first, w_ar_stall;
    assign w_ar_hs    = arvalid_i && arready_i;
    assign w_r_hs     = rvalid_i && rready_i;
    assign w_ar_stall = arvalid_i && !arready_i;

    generate if (R_PER_ID) begin : g_mid_per_id
        logic [(1 << AXI_ID_WIDTH)-1:0] r_mid;
        assign w_r_first = w_r_hs && !r_mid[rid_i];
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) r_mid <= '0;
            else if (w_r_hs)            r_mid[rid_i] <= !rlast_i;
        )
    end else begin : g_mid_one
        logic r_mid;
        assign w_r_first = w_r_hs && !r_mid;
        `ALWAYS_FF_RST(aclk, aresetn,
            if (`RST_ASSERTED(aresetn)) r_mid <= 1'b0;
            else if (w_r_hs)            r_mid <= !rlast_i;
        )
        wire _unused_rid = &{1'b0, rid_i};
    end endgenerate

    // ---- next values: shadows take live, live restarts from this cycle --
    // "base" is what a live counter accumulates onto: itself, or 0 in the
    // snap cycle (its old value goes to the shadow). The row counters use the
    // twice-delayed snap: their increment is the stage-2 one, two cycles late.
    logic [OCC_W-1:0] w_occ_max_base;
    assign w_occ_max_base = snap_i ? '0 : r_occ_max;

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_cycles   <= '0;
            r_occ_sum  <= '0;
            r_lat_sum  <= '0;
            r_rd       <= '0;
            r_rda      <= '0;
            r_wr       <= '0;
            r_wra      <= '0;
            r_act      <= '0;
            r_pre      <= '0;
            r_hit      <= '0;
            r_empty    <= '0;
            r_conflict <= '0;
            r_ar_stall <= '0;
            r_lat_cnt  <= '0;
            r_occ_max  <= '0;
            r_rd_out   <= '0;
            r_nofirst  <= '0;
        end else begin
            r_cycles   <= f_sat_w(snap_i ? '0 : r_cycles,  OCC_W'(1));
            r_occ_sum  <= f_sat_w(snap_i ? '0 : r_occ_sum, r_rd_out);
            r_lat_sum  <= f_sat_w(snap_i ? '0 : r_lat_sum, r_nofirst);
            r_rd       <= f_sat_c(snap_i ? '0 : r_rd,       INCW'(w_is_rd));
            r_rda      <= f_sat_c(snap_i ? '0 : r_rda,      INCW'(w_is_rda));
            r_wr       <= f_sat_c(snap_i ? '0 : r_wr,       INCW'(w_is_wr));
            r_wra      <= f_sat_c(snap_i ? '0 : r_wra,      INCW'(w_is_wra));
            r_act      <= f_sat_c(snap_i ? '0 : r_act,      w_act_inc);
            r_pre      <= f_sat_c(snap_i ? '0 : r_pre,      w_pre_inc);
            r_hit      <= f_sat_c(r_snap_q2 ? '0 : r_hit,      INCW'(w_cls_hit));
            r_empty    <= f_sat_c(r_snap_q2 ? '0 : r_empty,    w_empty_inc);
            r_conflict <= f_sat_c(r_snap_q2 ? '0 : r_conflict, w_conf_inc);
            r_ar_stall <= f_sat_c(snap_i ? '0 : r_ar_stall, INCW'(w_ar_stall));
            r_lat_cnt  <= f_sat_c(snap_i ? '0 : r_lat_cnt,  INCW'(w_ar_hs));
            r_occ_max  <= (r_rd_out > w_occ_max_base) ? r_rd_out : w_occ_max_base;
            // states: saturate at all-ones (a count that large is already
            // beyond every product's outstanding-read limit)
            if (!(w_ar_hs && (&r_rd_out)))
                r_rd_out  <= r_rd_out  + OCC_W'(w_ar_hs) - OCC_W'(w_r_hs && rlast_i);
            if (!(w_ar_hs && (&r_nofirst)))
                r_nofirst <= r_nofirst + OCC_W'(w_ar_hs) - OCC_W'(w_r_first);
        end
    )

    // ---- shadows ---------------------------------------------------------
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            cycles_o       <= '0;
            cmd_rd_o       <= '0;
            cmd_rda_o      <= '0;
            cmd_wr_o       <= '0;
            cmd_wra_o      <= '0;
            cmd_act_o      <= '0;
            cmd_pre_o      <= '0;
            ar_stall_o     <= '0;
            rdq_occ_sum_o  <= '0;
            rdq_occ_max_o  <= '0;
            rd_lat_sum_o   <= '0;
            rd_lat_cnt_o   <= '0;
        end else if (snap_i) begin
            cycles_o       <= r_cycles;
            cmd_rd_o       <= r_rd;
            cmd_rda_o      <= r_rda;
            cmd_wr_o       <= r_wr;
            cmd_wra_o      <= r_wra;
            cmd_act_o      <= r_act;
            cmd_pre_o      <= r_pre;
            ar_stall_o     <= r_ar_stall;
            rdq_occ_sum_o  <= r_occ_sum;
            rdq_occ_max_o  <= r_occ_max;
            rd_lat_sum_o   <= r_lat_sum;
            rd_lat_cnt_o   <= r_lat_cnt;
        end
    )

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            row_hit_o      <= '0;
            row_empty_o    <= '0;
            row_conflict_o <= '0;
        end else if (r_snap_q2) begin
            row_hit_o      <= r_hit;
            row_empty_o    <= r_empty;
            row_conflict_o <= r_conflict;
        end
    )

    // the record / pick fields the classification does not read
    logic w_unused;
    always_comb begin
        w_unused = ^{pick_i.ap, pick_i.bank[MC_HEAD_BANK_W-1:0], pick_i.row,
                     pick_i.bank2, pick_i.row2};
        for (int b = 0; b < NUM_BANKS; b++)
            w_unused = w_unused ^ (^{rd_head_i[b].behind_empty, rd_head_i[b].behind_same_row,
                                     rd_head_i[b].age_exceed, rd_head2_i[b].behind_empty,
                                     rd_head2_i[b].behind_same_row,
                                     rd_head2_i[b].age_exceed, rd_head_i[b].slot,
                                     rd_head2_i[b].slot});
    end
    wire _unused_ok = &{1'b0, w_unused};

endmodule : mc_perf_counters

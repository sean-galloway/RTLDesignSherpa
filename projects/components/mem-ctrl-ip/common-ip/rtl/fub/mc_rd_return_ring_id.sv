// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_rd_return_ring_id
// Purpose: The read-return buffer of mc_rd_return_ring with release in order
//          PER AXI ID instead of in global AR order (pumice TASK-063 round 5).
//          AXI orders reads only within one ID; the global-order ring held a
//          read whose data was back behind any older read of ANY id (BANK_PICK
//          on the head-record CAM store: 7,210 of 8,192 windows-random reads
//          waited on another id's older read, median return -> drain 21
//          cycles against 7). Here a returned read waits only for older reads
//          of its own id.
//
//          Same ports as mc_rd_return_ring plus a metadata word per read
//          (alloc_meta_i, written with the ticket; drain_meta_o, carried with
//          every drained beat): the {agg, last, src, len, id} the intake's
//          AR-order FIFO used to supply. The intake frames R from drain_meta_o
//          instead (mc_rd_intake RD_PER_ID). Bits [IW-1:0] are the id, bit
//          META_W-2 the host-burst last flag, bit META_W-1 the agg flag.
//
//          Allocation is unchanged: in AR order at the tail, one ticket per
//          admitted read, a shadow (read combining, pumice TASK-060) pins its
//          source slot while it is unfetched.
//
//          Release, per slot:
//            r_pend   allocated, not yet chosen for fetch
//            r_pred   the youngest OLDER same-id slot still r_pend when this
//                     one was allocated (r_pred_vld); cleared by a broadcast
//                     when that slot is chosen. A slot is never chosen while
//                     its predecessor is pending: same-id order is exact, and
//                     so is the order of one burst's sub-reads (same id,
//                     consecutive tickets).
//          Choice: the OLDEST (ring order from the head) slot that is pending,
//          has no pending predecessor and has its data complete (a shadow:
//          its source's). A read therefore leaves as soon as its data is back
//          and every older read of its id has left.
//          R CONTRACT (pumice TASK-063 round 6, a change from the AR-order
//          ring): the sub-reads (one DRAM burst each) of reads of DIFFERENT
//          ids may interleave on R. One sub-read's beats stay contiguous;
//          a burst's sub-reads, and all reads of one id, keep AR order; RLAST
//          rides the burst's last sub-read (mc_rd_intake RD_PER_ID). AXI4
//          allows read data of different ids to interleave; the char
//          harness's reader matches by RID (rtl/amba BUG-043).
//          Data complete: a slot counts as complete from the cycle its LAST
//          beat is written (registered terms only), so it can be chosen at
//          the edge the data lands and fetch the cycle after (round 7).
//          Free: the drain marks a slot done when its last beat is consumed;
//          the head advances over done slots (one a cycle) -- in the same
//          cycle when the head's own last beat is consumed (round 7) -- and
//          the occupancy (head .. tail) gates allocation as before.
//
//          Not built: RET_BYPASS / RET_FALLTHRU (pumice builds neither).
//          MERGE_MARK_REG is supported.
//
// Documentation: docs/uarch/PUMICE_AXI4_IFC_UARCH.md
`timescale 1ns / 1ps
`include "reset_defs.svh"
module mc_rd_return_ring_id #(
    parameter int DEPTH               = 64,
    parameter bit MERGE_MARK_REG      = 1'b0,
    parameter int AXI_DATA_WIDTH      = 64,
    parameter int AXI_BEATS_PER_BURST = 4,
    parameter int AXI_ID_WIDTH        = 8,
    parameter int META_W              = 3 + 16 + AXI_ID_WIDTH,  // mc_rd_intake ORD_W ({agg, last, src, skip, len, id})
    parameter int IW  = AXI_ID_WIDTH,
    parameter int DW  = AXI_DATA_WIDTH,
    parameter int TW  = $clog2(DEPTH),
    parameter int BCW = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1,
    parameter int OCW = $clog2(DEPTH + 1)
) (
    input  logic                aclk,
    input  logic                aresetn,

    input  logic                alloc_valid_i,
    output logic                alloc_ready_o,
    output logic [TW-1:0]       alloc_ticket_o,
    input  logic                alloc_merge_i,
    input  logic [TW-1:0]       alloc_src_i,
    input  logic [META_W-1:0]   alloc_meta_i,

    input  logic                issue_valid_i,
    output logic                issue_ready_o,
    input  logic [TW-1:0]       issue_ticket_i,

    input  logic                dfi_ret_valid_i,
    output logic                dfi_ret_ready_o,
    input  logic [DW-1:0]       dfi_ret_data_i,
    input  logic [1:0]          dfi_ret_resp_i,
    input  logic                dfi_ret_last_i,

    output logic                drain_valid_o,
    input  logic                drain_ready_i,
    output logic [DW-1:0]       drain_data_o,
    output logic [1:0]          drain_resp_o,
    output logic                drain_last_o,
    output logic [META_W-1:0]   drain_meta_o,

    output logic [OCW-1:0]      occ_o,
    output logic                busy_o,
    output logic                err_orphan_o
);




    // ---- ring state --------------------------------------------------------
    logic [TW-1:0]   r_head, r_tail;
    logic [OCW-1:0]  r_occ;
    logic [DEPTH-1:0] r_ready, r_shadow, r_pend, r_done, r_pred_vld;
    logic [DEPTH-1:0] r_pnew;                        // allocated last cycle: its predecessor is being found
    logic             r_nvld;                        // a slot was allocated last cycle ...
    logic [TW-1:0]    r_nslot;                       // ... this one
    logic [IW-1:0]    r_nid;                         // ... and its id (a register: r_meta[r_nslot] is a 64:1 mux, -2.2 ns)
    logic [DEPTH-1:0] r_yng;                         // the youngest pending read of its id (at most one per id)
    logic             r_tk_vld;                      // a slot was chosen last cycle ...
    logic [TW-1:0]    r_tk;                          // ... this one: its successors are released by the
                                                     // registered broadcast, and count as released now
    logic [1:0]      r_resp  [DEPTH];
    logic [TW-1:0]   r_src   [DEPTH];
    logic [TW-1:0]   r_pred  [DEPTH];
    logic [META_W-1:0] r_meta[DEPTH];

    logic w_take;                                   // load the choice this edge (below)
    logic w_full, w_empty;
    assign w_full  = (r_occ == OCW'(DEPTH));
    assign w_empty = (r_occ == '0);

    // ---- allocate (as mc_rd_return_ring) -----------------------------------
    logic w_alloc, w_tail_pinned;
    logic          r_mk_vld;
    logic [TW-1:0] r_mk_ticket, r_mk_src;
    always_comb begin
        w_tail_pinned = 1'b0;
        for (int i = 0; i < DEPTH; i++)
            if (r_shadow[i] && (r_src[i] == r_tail)) w_tail_pinned = 1'b1;
    end
    assign alloc_ready_o  = !w_full && !w_tail_pinned;
    assign alloc_ticket_o = r_tail;
    assign w_alloc        = alloc_valid_i && alloc_ready_o;

    // ---- the choice: oldest eligible slot, from registers ------------------
    // A shadow's data is its source's.
    logic          w_iq_wr_ready, w_iq_rd_valid, w_iq_rd_ready;
    logic [TW-1:0] w_iq_rd_ticket;
    logic          w_ret_fire;
    logic [DEPTH-1:0] w_rdy, w_elig;
    logic             w_sel_vld;
    logic [TW-1:0]    w_sel;
    always_comb begin
        for (int i = 0; i < DEPTH; i++) begin
            // ready from the cycle its LAST beat is being written (round 7):
            // the choice then lands in r_fptr at the edge the data is
            // complete and the fetch starts that cycle -- a cycle sooner
            // than waiting for r_ready, from registers only (the BRAM read
            // issued that cycle sees the beat written at the edge before).
            // A shadow waits for its source's flag as before.
            w_rdy[i]  = r_shadow[i] ? r_ready[r_src[i]]
                      : (r_ready[i] || (w_ret_fire && dfi_ret_last_i && (w_iq_rd_ticket == TW'(i))));
            w_elig[i] = r_pend[i] && w_rdy[i] && !r_pnew[i]
                     && !(r_pred_vld[i] && !(r_tk_vld && (r_pred[i] == r_tk)));
        end
    end
    // Oldest first without a rotation: the lowest eligible slot at or after
    // the head if there is one, else the lowest overall (ring order wraps).
    // Two 64-bit lowest-set-bit extractions (v & -v, a carry chain) and a
    // mux; the one-hot clears the per-slot state directly. (A barrel
    // rotation, a priority encode and an add closed 75 MHz at +0.04 ns.)
    logic [DEPTH-1:0] w_at_head, w_m, w_sel_oh;
    always_comb
        for (int i = 0; i < DEPTH; i++) w_at_head[i] = (TW'(i) >= r_head);
    assign w_m      = w_elig & w_at_head;
    assign w_sel_oh = (|w_m) ? (w_m & (~w_m + 1'b1)) : (w_elig & (~w_elig + 1'b1));
    assign w_sel_vld = |w_elig;
    always_comb begin
        w_sel = '0;
        for (int i = 0; i < DEPTH; i++) if (w_sel_oh[i]) w_sel |= TW'(i);
    end

    // ---- the predecessor: the youngest OLDER pending same-id slot ---------
    // Found the cycle AFTER the allocation, for the slot allocated then
    // (r_nslot), from registers only: its id is r_meta[r_nslot], and every
    // pending slot other than itself is older (a slot allocated this cycle is
    // not pending yet). Until then the slot is ineligible (r_pnew); its data
    // is tens of cycles away, so the cycle costs nothing. (In the allocation
    // cycle the search hung off the AR skid's id bits through the intake:
    // -0.23 ns at 75 MHz.) A slot chosen THIS cycle stops being pending at
    // this edge and the broadcast below would miss the new record, so a
    // predecessor equal to it is recorded as none (w_pred_live): same-id
    // reads are chosen oldest first, so when the youngest pending one is
    // being chosen no older one of that id is pending either. (The very first
    // cut excluded the chosen slot inside the search: the choice's priority
    // chain then fed the search's, in series -- -7.2 ns.)
    // One-hot: the predecessor is the slot marked youngest-pending of the
    // new read's id (at most one), so the search is an id compare and an OR
    // encode -- no rotation, no priority. (A rotated priority search here
    // closed 75 MHz at +0.02 ns.)
    logic             w_pred_vld;
    logic [TW-1:0]    w_pred;
    logic [DEPTH-1:0] w_same;
    always_comb begin
        w_pred = '0;
        for (int i = 0; i < DEPTH; i++) begin
            w_same[i] = r_yng[i] && (TW'(i) != r_nslot) && (r_meta[i][IW-1:0] == r_nid);
            if (w_same[i]) w_pred |= TW'(i);
        end
    end
    assign w_pred_vld = |w_same;
    logic w_pred_live;
    assign w_pred_live = w_pred_vld;   // a predecessor chosen this cycle is cleared by next edge's broadcast

    // ---- issue-order ticket FIFO and return fill (as mc_rd_return_ring) ----
    assign issue_ready_o = w_iq_wr_ready;

    gaxi_fifo_sync #(.DATA_WIDTH(TW), .DEPTH(DEPTH)) u_issue_q (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (issue_valid_i),
        .wr_ready   (w_iq_wr_ready),
        .wr_data    (issue_ticket_i),
        .rd_ready   (w_iq_rd_ready),
        .count      (),
        .rd_valid   (w_iq_rd_valid),
        .rd_data    (w_iq_rd_ticket)
    );

    logic [BCW-1:0] r_ret_beat;
    assign dfi_ret_ready_o = w_iq_rd_valid;
    assign w_ret_fire      = dfi_ret_valid_i && dfi_ret_ready_o;
    assign w_iq_rd_ready   = w_ret_fire && dfi_ret_last_i;

    logic [31:0] w_ret_idx;
    assign w_ret_idx = 32'(w_iq_rd_ticket) * 32'(AXI_BEATS_PER_BURST) + 32'(r_ret_beat);

    // ---- fetch: the chosen slot's beats through the BRAM prefetch skid -----
    (* ram_style = "block" *)
    logic [DW-1:0]  r_mem [DEPTH*AXI_BEATS_PER_BURST];
    logic [DW-1:0]  r_rd_q;
    logic           r_fvld;                       // a slot is being fetched
    logic [TW-1:0]  r_fptr;
    logic [BCW-1:0] r_fbeat;

    localparam int SKID_DEPTH = 2;
    logic [DW-1:0]     r_sk_data  [SKID_DEPTH];
    logic              r_sk_blast [SKID_DEPTH];
    logic [1:0]        r_sk_resp  [SKID_DEPTH];
    logic [TW-1:0]     r_sk_slot  [SKID_DEPTH];
    logic [META_W-1:0] r_sk_meta  [SKID_DEPTH];
    logic              r_sk_rd, r_sk_wr;
    logic [1:0]        r_sk_cnt;
    logic [1:0]        r_credits;

    logic              r_if_valid, r_if_blast;
    logic [1:0]        r_if_resp;
    logic [TW-1:0]     r_if_slot;
    logic [META_W-1:0] r_if_meta;

    logic w_dr_fire, w_room, w_fetch, w_fin;
    assign drain_valid_o = (r_sk_cnt != 2'd0);
    assign drain_data_o  = r_sk_data [r_sk_rd];
    assign drain_last_o  = r_sk_blast[r_sk_rd];
    assign drain_resp_o  = r_sk_resp [r_sk_rd];
    assign drain_meta_o  = r_sk_meta [r_sk_rd];
    assign w_dr_fire     = drain_valid_o && drain_ready_i;

    assign w_room  = (r_credits != 2'd0) || w_dr_fire;
    assign w_fetch = r_fvld && w_room;            // the chosen slot is complete by construction
    assign w_fin   = w_fetch && (r_fbeat == BCW'(AXI_BEATS_PER_BURST - 1));
    // load the next choice when no slot is being fetched or this one finishes
    assign w_take  = w_sel_vld && (!r_fvld || w_fin);

    logic [TW-1:0] w_fsrc;
    assign w_fsrc = r_src[r_fptr];
    logic [31:0] w_dr_idx;
    assign w_dr_idx = 32'(w_fsrc) * 32'(AXI_BEATS_PER_BURST) + 32'(r_fbeat);

    // a slot is done when its last beat is consumed
    logic          w_free_slot_vld;
    logic [TW-1:0] w_free_slot;
    assign w_free_slot_vld = w_dr_fire && drain_last_o;
    assign w_free_slot     = r_sk_slot[r_sk_rd];

    // the head advances over done slots, one a cycle
    logic w_head_adv;
    // ... or in the very cycle the head's last beat is consumed (round 7)
    assign w_head_adv = !w_empty && (r_done[r_head] || (w_free_slot_vld && (w_free_slot == r_head)));

    assign occ_o  = r_occ;
    assign busy_o = !w_empty || w_iq_rd_valid || (r_sk_cnt != 2'd0) || r_if_valid;

    always_ff @(posedge aclk) begin
        if (r_if_valid) begin
            r_sk_data [r_sk_wr] <= r_rd_q;
            r_sk_blast[r_sk_wr] <= r_if_blast;
            r_sk_resp [r_sk_wr] <= r_if_resp;
            r_sk_slot [r_sk_wr] <= r_if_slot;
            r_sk_meta [r_sk_wr] <= r_if_meta;
        end
    end

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_head <= '0; r_tail <= '0; r_occ <= '0;
            r_mk_vld <= 1'b0; r_mk_ticket <= '0; r_mk_src <= '0;
            r_ret_beat <= '0; r_fvld <= 1'b0; r_fptr <= '0; r_fbeat <= '0;
            r_sk_rd <= 1'b0; r_sk_wr <= 1'b0; r_sk_cnt <= 2'd0;
            r_credits <= 2'(SKID_DEPTH);
            r_if_valid <= 1'b0; r_if_blast <= 1'b0; r_if_resp <= 2'b00;
            r_if_slot <= '0; r_if_meta <= '0;
            r_ready <= '0; r_shadow <= '0; r_pend <= '0; r_done <= '0;
            r_pred_vld <= '0; r_pnew <= '0; r_nvld <= 1'b0; r_nslot <= '0; r_nid <= '0;
            r_yng <= '0; r_tk_vld <= 1'b0; r_tk <= '0;
            for (int i = 0; i < DEPTH; i++) r_resp[i] <= 2'b00;
        end else begin
            // return fill
            if (w_ret_fire) begin
                if (dfi_ret_last_i) begin
                    r_ready[w_iq_rd_ticket] <= 1'b1;
                    r_resp [w_iq_rd_ticket] <= dfi_ret_resp_i;
                    r_ret_beat <= '0;
                end else begin
                    r_ret_beat <= r_ret_beat + 1'b1;
                end
            end

            // the choice: the slot stops being pending; its successor (the
            // slot whose predecessor it is) is released by the broadcast
            if (w_take) begin
                r_pend <= r_pend & ~w_sel_oh;
                r_yng  <= r_yng  & ~w_sel_oh;   // chosen = the oldest pending of its id: youngest only if alone
            end

            // registered broadcast: release the successors of last cycle's choice
            r_tk_vld <= w_take;
            r_tk     <= w_sel;
            if (r_tk_vld)
                for (int i = 0; i < DEPTH; i++)
                    if (r_pred_vld[i] && (r_pred[i] == r_tk)) r_pred_vld[i] <= 1'b0;
            // the predecessor of last cycle's allocation (after the broadcast:
            // a record naming last cycle's choice is cleared by NEXT edge's
            // broadcast and counts as released meanwhile)
            if (r_nvld) begin
                r_pred_vld[r_nslot] <= w_pred_live;
                r_pnew    [r_nslot] <= 1'b0;
                r_yng     [r_nslot] <= 1'b1;
                if (w_pred_vld) r_yng[w_pred] <= 1'b0;
            end
            r_nvld  <= w_alloc;
            r_nslot <= r_tail;
            r_nid   <= alloc_meta_i[IW-1:0];

            // allocate the tail
            if (w_alloc) begin
                r_ready   [r_tail] <= 1'b0;
                r_shadow  [r_tail] <= MERGE_MARK_REG ? 1'b0 : alloc_merge_i;
                r_pend    [r_tail] <= 1'b1;
                r_done    [r_tail] <= 1'b0;
                r_pnew    [r_tail] <= 1'b1;
                r_tail             <= r_tail + 1'b1;
            end
            if (MERGE_MARK_REG && r_mk_vld) r_shadow[r_mk_ticket] <= 1'b1;
            r_mk_vld    <= MERGE_MARK_REG && w_alloc && alloc_merge_i;
            r_mk_ticket <= r_tail;
            r_mk_src    <= alloc_src_i;

            // fetch stage 1
            r_if_valid <= w_fetch;
            if (w_fetch) begin
                r_if_blast <= (r_fbeat == BCW'(AXI_BEATS_PER_BURST - 1));
                r_if_resp  <= r_resp[w_fsrc];
                r_if_slot  <= r_fptr;
                r_if_meta  <= r_meta[r_fptr];
                if (w_fin) begin
                    r_fbeat <= '0;
                    r_shadow[r_fptr] <= 1'b0;      // a shadow releases its source's pin
                end else begin
                    r_fbeat <= r_fbeat + 1'b1;
                end
            end
            if (w_take)     begin r_fvld <= 1'b1; r_fptr <= w_sel; end
            else if (w_fin) r_fvld <= 1'b0;

            // fetch stage 2 -> skid
            if (r_if_valid) r_sk_wr <= r_sk_wr + 1'b1;
            if (w_dr_fire)  r_sk_rd <= r_sk_rd + 1'b1;
            r_sk_cnt  <= r_sk_cnt + (r_if_valid ? 2'd1 : 2'd0) - (w_dr_fire ? 2'd1 : 2'd0);
            r_credits <= r_credits - (w_fetch ? 2'd1 : 2'd0) + (w_dr_fire ? 2'd1 : 2'd0);

            // done / free
            if (w_free_slot_vld) r_done[w_free_slot] <= 1'b1;
            if (w_head_adv) begin
                r_done[r_head] <= 1'b0;
                r_head         <= r_head + 1'b1;
            end
            r_occ <= r_occ + (w_alloc ? OCW'(1) : OCW'(0)) - (w_head_adv ? OCW'(1) : OCW'(0));
        end
    )

    // reset-free per-slot payload (written by every allocation before use)
    always_ff @(posedge aclk) begin
        if (w_alloc) begin
            r_src [r_tail] <= (!MERGE_MARK_REG && alloc_merge_i) ? alloc_src_i : r_tail;
            r_meta[r_tail] <= alloc_meta_i;
        end
        if (MERGE_MARK_REG && r_mk_vld) r_src[r_mk_ticket] <= r_mk_src;
        if (r_nvld) r_pred[r_nslot] <= w_pred;          // the cycle after its allocation
    end

    always_ff @(posedge aclk) begin
        if (w_ret_fire) r_mem[w_ret_idx] <= dfi_ret_data_i;
        if (w_fetch)    r_rd_q           <= r_mem[w_dr_idx];
    end

    assign err_orphan_o = (dfi_ret_valid_i && !w_iq_rd_valid) || (issue_valid_i && w_empty);

`ifndef SYNTHESIS
    always @(posedge aclk)
        if (aresetn) begin
            assert (!(dfi_ret_valid_i && !w_iq_rd_valid))
              else $error("RD_RING_ID @%0t: DFI return beat with NO ticket in flight", $time);
            assert (!(issue_valid_i && w_empty))
              else $error("RD_RING_ID @%0t: issue of ticket %0d with the ring EMPTY", $time, issue_ticket_i);
            // never choose a slot whose same-id predecessor is still pending
            assert (!(w_take && r_pred_vld[w_sel] && !(r_tk_vld && (r_pred[w_sel] == r_tk))))
              else $error("RD_RING_ID @%0t: slot %0d chosen ahead of its same-id predecessor", $time, w_sel);
        end
`endif

endmodule : mc_rd_return_ring_id

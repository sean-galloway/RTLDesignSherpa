// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_rd_return_ring
// Purpose: AR-order read-return buffer, decoupled from the scheduling CAM.
//          A read is given a TICKET (a ring slot) when it is admitted, in AR
//          order; the CAM entry that schedules it is freed the cycle the column
//          ISSUES, and the ticket alone follows the read through DRAM. Returns
//          arrive in ISSUE order (the DFI path is in order), land in the
//          ticket's slot, and the ring drains from its head in AR order once the
//          head's data is complete. So the number of reads the controller can
//          hold in flight is DEPTH (this ring), not the CAM's entry count: the
//          CAM only has to be as deep as the scheduling window.
//
//          Why: with the CAM holding a read from insert to R-drain, eight
//          entries over a ~27-cycle DRAM round trip bound read bandwidth by
//          Little's law to ~8 x 8 B / 27 cyc = 180 MB/s on the board. Here the
//          CAM entry lives insert -> issue only, and DEPTH bounds the in-flight
//          count (32 = 8 B/cycle sustained across a 27-cycle round trip).
//
//          FSM-free. State is a head/tail pointer pair, a per-slot ready bit +
//          resp, the issue-order ticket FIFO, and the BRAM. No age matrix, no
//          oldest pick: AR order IS the ring order.
//
//          The 2-deep prefetch skid over the synchronous-read BRAM is the one
//          from mc_rd_cmd_cam (same 1-cycle read latency contract; see the
//          note at the BRAM process).
//
//          Read combining (pumice TASK-060): a ticket may be allocated as a
//          SHADOW of an older ticket whose read has not issued (the CAM found
//          the same {bank,row,col}). A shadow is never issued and never
//          filled: it becomes ready when its SOURCE's return completes, and
//          the fetch reads its beats from the source's slot. The source slot
//          is PINNED -- the tail will not re-allocate it -- until every shadow
//          of it has been fetched, which is what keeps the source's data alive
//          past the source's own drain. AR order is unchanged: the shadow is
//          younger than its source, so it drains after it.
//
// Documentation: docs/uarch/PUMICE_AXI4_IFC_UARCH.md
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_rd_return_ring #(
    parameter int DEPTH           = 32,     // in-flight reads (power of 2)
    // 1 = a shadow's marking (r_shadow / r_src) lands the cycle AFTER its
    // allocation, from registered {ticket, src}. The merge decision then
    // never fans into the ring's per-slot registers in the push cycle (granite
    // 100 MHz closure, TASK-003 2026-10-30). Safe: a merge source is always
    // still unissued when the merge is decided, so its DFI return is many
    // cycles away, and the source slot is live (not pinnable) until it drains.
    parameter bit MERGE_MARK_REG = 1'b0,
    // 1 = RET_BYPASS: a returning beat that is exactly the next beat the
    // fetch would read (its ticket is the fetch slot, its beat the fetch beat,
    // the slot not a shadow) goes straight into the skid when no BRAM beat is
    // entering it and it has room, drain-valid the next cycle instead of three
    // later (granite TASK-003, 2026-10-31). The BRAM write still happens, so
    // a missed bypass falls back to the fetch unchanged.
    parameter bit RET_BYPASS     = 1'b0,
    // 1 = RET_FALLTHRU (needs RET_BYPASS): a bypass beat that finds the skid
    // EMPTY is also presented on the drain port in its own cycle; taken
    // there, it never enters the skid, else it is written as a plain bypass.
    // One cycle less from DFI return to R (granite TASK-003, 2026-10-31).
    // Its room term is the credits alone, so the drain handshake never feeds
    // back into the condition that drives it.
    parameter bit RET_FALLTHRU   = 1'b0,
    // PER_ID (pumice TASK-063 round 5): release in order PER AXI ID through
    // mc_rd_return_ring_id (its header has the rules); this module's AR-order
    // logic is then tied off (its inputs held at 0) and trims away. The id
    // and the R framing ride in alloc_meta_i / drain_meta_o (mc_rd_intake's
    // order-FIFO word). 0 = the AR-order ring below, unchanged.
    parameter bit PER_ID         = 1'b0,
    // RET_FIFO (MC-051, aplite only): a plain data FIFO (mc_rd_return_fifo)
    // for a store that issues reads in AR order; this module's AR-order
    // logic is tied off as for PER_ID. 0 = the AR-order ring, unchanged.
    parameter bit RET_FIFO       = 1'b0,
    parameter int AXI_ID_WIDTH   = 8,
    parameter int META_W         = 3 + 16 + AXI_ID_WIDTH,  // mc_rd_intake ORD_W ({agg, last, src, skip, len, id})
    parameter int AXI_DATA_WIDTH  = 64,
    parameter int AXI_BEATS_PER_BURST = 4,  // beats per DRAM burst

    parameter int DW  = AXI_DATA_WIDTH,
    parameter int TW  = $clog2(DEPTH),                                        // ticket width
    parameter int BCW = (AXI_BEATS_PER_BURST > 1) ? $clog2(AXI_BEATS_PER_BURST) : 1,
    parameter int OCW = $clog2(DEPTH + 1)
) (
    input  logic                aclk,
    input  logic                aresetn,

    //=========================================================================
    // Allocate (with the CAM insert, AR order): ticket = ring tail
    //=========================================================================
    input  logic                alloc_valid_i,
    output logic                alloc_ready_o,     // ring not full
    output logic [TW-1:0]       alloc_ticket_o,
    // read combining: this allocation is a shadow of alloc_src_i (an older
    // allocated ticket whose read has not issued). Tie 0 without a combiner.
    input  logic                alloc_merge_i,
    input  logic [TW-1:0]       alloc_src_i,
    input  logic [META_W-1:0]   alloc_meta_i,      // PER_ID: the read's {agg, last, src, len, id}

    //=========================================================================
    // Issue notify (from the CAM, when the column issues): ticket -> issue_q
    //=========================================================================
    input  logic                issue_valid_i,
    output logic                issue_ready_o,
    input  logic [TW-1:0]       issue_ticket_i,

    //=========================================================================
    // DFI read return (ISSUE order) -> the issue_q head's slot
    //=========================================================================
    input  logic                dfi_ret_valid_i,
    output logic                dfi_ret_ready_o,
    input  logic [DW-1:0]       dfi_ret_data_i,
    input  logic [1:0]          dfi_ret_resp_i,
    input  logic                dfi_ret_last_i,

    //=========================================================================
    // Drain (AR order = ring order), gated on the head's data being complete
    //=========================================================================
    output logic                drain_valid_o,
    input  logic                drain_ready_i,
    output logic [DW-1:0]       drain_data_o,
    output logic [1:0]          drain_resp_o,
    output logic                drain_last_o,
    output logic [META_W-1:0]   drain_meta_o,      // PER_ID: the drained read's metadata (0 otherwise)

    output logic [OCW-1:0]      occ_o,             // allocated tickets (observability)
    output logic                busy_o,
    // contract break (mc_monlite MC_EV_RET_ORPHAN): a DFI return beat with no
    // issued ticket, or an issue into an empty ring -- the two checks the
    // simulation assertions below also make, as a synthesizable pulse
    output logic                err_orphan_o
);

    // ---- the AR-order ring's port nets (PER_ID: tied off, see the end) ----
    logic                g_alloc_valid_i, g_alloc_merge_i, g_issue_valid_i;
    logic [TW-1:0]       g_alloc_src_i, g_issue_ticket_i;
    logic                g_dfi_ret_valid_i, g_dfi_ret_last_i, g_drain_ready_i;
    logic [DW-1:0]       g_dfi_ret_data_i;
    logic [1:0]          g_dfi_ret_resp_i;
    logic                g_alloc_ready_o, g_issue_ready_o, g_dfi_ret_ready_o;
    logic [TW-1:0]       g_alloc_ticket_o;
    logic                g_drain_valid_o, g_drain_last_o, g_busy_o, g_err_orphan_o;
    logic [DW-1:0]       g_drain_data_o;
    logic [1:0]          g_drain_resp_o;
    logic [OCW-1:0]      g_occ_o;

    // ---- ring state --------------------------------------------------------
    logic [TW-1:0]   r_head, r_tail;               // head = oldest allocated
    logic [OCW-1:0]  r_occ;                        // allocated, not yet freed
    logic            r_ready [DEPTH];              // slot data complete
    logic [1:0]      r_resp  [DEPTH];
    logic            r_shadow[DEPTH];              // allocated as a shadow, not yet fully fetched
    logic [TW-1:0]   r_src   [DEPTH];              // slot whose beats this one drains (itself unless a shadow)

    logic w_full, w_empty;
    assign w_full  = (r_occ == OCW'(DEPTH));
    assign w_empty = (r_occ == '0);

    // ---- allocate ----------------------------------------------------------
    // The tail slot is PINNED while an unfetched shadow still points at it:
    // the shadow reads the source's beats at fetch time, after the source has
    // drained and freed, so the slot must not be re-filled until then. No
    // deadlock: the shadow's fetch waits on its source's return (already
    // issued, or issuing from the CAM regardless of this port) and on the R
    // drain, neither of which waits on an allocation.
    logic w_alloc, w_tail_pinned;
    logic          r_mk_vld;                       // MERGE_MARK_REG: a shadow marking pending
    logic [TW-1:0] r_mk_ticket, r_mk_src;
    always_comb begin
        w_tail_pinned = 1'b0;
        for (int i = 0; i < DEPTH; i++)
            if (r_shadow[i] && (r_src[i] == r_tail)) w_tail_pinned = 1'b1;
    end
    assign g_alloc_ready_o  = !w_full && !w_tail_pinned;
    assign g_alloc_ticket_o = r_tail;
    assign w_alloc        = g_alloc_valid_i && g_alloc_ready_o;

    // ---- issue-order ticket FIFO (tickets awaiting their DFI return) -------
    // Sized DEPTH: a ticket is pushed at most once per allocation, so this can
    // never fill before the ring does; g_issue_ready_o is a safety net, and the
    // arbiter's rd_issue_ready gate honours it.
    logic          w_iq_wr_ready, w_iq_rd_valid, w_iq_rd_ready;
    logic [TW-1:0] w_iq_rd_ticket;
    assign g_issue_ready_o = w_iq_wr_ready;

    gaxi_fifo_sync #(.DATA_WIDTH(TW), .DEPTH(DEPTH)) u_issue_q (
        .axi_aclk   (aclk),
        .axi_aresetn(aresetn),
        .wr_valid   (g_issue_valid_i),
        .wr_ready   (w_iq_wr_ready),
        .wr_data    (g_issue_ticket_i),
        .rd_ready   (w_iq_rd_ready),
        .count      (),
        .rd_valid   (w_iq_rd_valid),
        .rd_data    (w_iq_rd_ticket)
    );

    // ---- return-fill: beats land in the issue_q head's slot ----------------
    // The slot was allocated at admit, so the fill never waits on storage: a
    // return beat is accepted whenever a ticket is at the issue_q head, which
    // is always the case while a read is in flight.
    logic [BCW-1:0] r_ret_beat;
    logic           w_ret_fire;
    assign g_dfi_ret_ready_o = w_iq_rd_valid;
    assign w_ret_fire      = g_dfi_ret_valid_i && g_dfi_ret_ready_o;
    assign w_iq_rd_ready   = w_ret_fire && g_dfi_ret_last_i;

    logic [31:0] w_ret_idx;
    assign w_ret_idx = 32'(w_iq_rd_ticket) * 32'(AXI_BEATS_PER_BURST) + 32'(r_ret_beat);

    // ---- drain: ring order, through the BRAM prefetch skid -----------------
    // A FETCH pointer (r_fptr) runs ahead of the head: it walks the allocated
    // slots in ring order and reads each slot's beats as soon as that slot is
    // complete, so the next slot prefetches while the current one's tail
    // drains (no per-slot bubble -- with one beat per slot on the board a
    // fetch-the-head-only scheme would cap the drain at a beat every 3
    // cycles). The HEAD pointer frees a slot when its last beat is CONSUMED.
    // fetch order == drain order == ring order, so the skid's carried
    // last/resp tags belong to the head being consumed.
    (* ram_style = "block" *)
    logic [DW-1:0]  r_mem [DEPTH*AXI_BEATS_PER_BURST];
    logic [DW-1:0]  r_rd_q;
    logic [TW-1:0]  r_fptr;                        // slot being fetched
    logic [BCW-1:0] r_fbeat;                       // next beat of that slot
    logic [OCW-1:0] r_focc;                        // allocated, not yet fully fetched

    localparam int SKID_DEPTH = 2;
    logic [DW-1:0] r_sk_data  [SKID_DEPTH];
    logic          r_sk_blast [SKID_DEPTH];
    logic [1:0]    r_sk_resp  [SKID_DEPTH];
    logic          r_sk_rd, r_sk_wr;
    logic [1:0]    r_sk_cnt;
    logic [1:0]    r_credits;                      // SKID_DEPTH - (in-flight + buffered)

    logic          r_if_valid, r_if_blast;
    logic [1:0]    r_if_resp;

    logic          w_hd_vld, w_hd_blast;
    logic [DW-1:0] w_hd_data;
    logic [1:0]    w_hd_resp;
    assign w_hd_vld   = (r_sk_cnt != 2'd0);
    assign w_hd_data  = r_sk_data [r_sk_rd];
    assign w_hd_blast = r_sk_blast[r_sk_rd];
    assign w_hd_resp  = r_sk_resp [r_sk_rd];

    logic w_dr_fire, w_room, w_fetch, w_fptr_ready;
    logic w_byp_core, w_ft, w_ft_take;
    assign g_drain_valid_o = w_hd_vld || w_ft;
    assign g_drain_data_o  = w_ft ? g_dfi_ret_data_i : w_hd_data;
    assign g_drain_resp_o  = w_ft ? g_dfi_ret_resp_i : w_hd_resp;
    assign g_drain_last_o  = w_ft ? (r_fbeat == BCW'(AXI_BEATS_PER_BURST - 1)) : w_hd_blast;
    assign w_dr_fire     = g_drain_valid_o && g_drain_ready_i;
    assign w_ft_take     = w_ft && g_drain_ready_i;

    // A shadow is ready when its SOURCE is complete -- evaluated here, at the
    // fetch pointer, instead of by marking every shadow of a returning ticket
    // in the fill (memory-controllers MC-008, ISSUE-001 row 4, 2026-11-07):
    // one DEPTH:1 lookup through r_src in place of DEPTH compare-and-set
    // terms every return cycle. Sound because the source's r_ready is cleared
    // only by a re-allocation, and the tail is pinned while any shadow still
    // points at the source.
    assign w_fptr_ready = (r_focc != '0)
                       && (r_shadow[r_fptr] ? r_ready[r_src[r_fptr]] : r_ready[r_fptr]);
    assign w_room       = (r_credits != 2'd0) || w_dr_fire;
    assign w_fetch      = w_room && w_fptr_ready;

    // RET_BYPASS: the return beat IS the next fetch (exclusive with w_fetch:
    // a fetch needs the slot complete, a bypassed beat's slot is not yet).
    logic w_byp;
    assign w_byp_core = RET_BYPASS && w_ret_fire && (r_focc != '0) && (w_iq_rd_ticket == r_fptr)
                     && (r_ret_beat == r_fbeat) && !r_shadow[r_fptr] && !r_ready[r_fptr]
                     && !r_if_valid;
    assign w_ft  = RET_FALLTHRU && w_byp_core && (r_sk_cnt == 2'd0) && (r_credits != 2'd0);
    assign w_byp = w_byp_core && w_room;

    // a shadow fetches its SOURCE's beats; any other slot fetches its own
    logic [TW-1:0] w_fsrc;
    assign w_fsrc = r_src[r_fptr];

    logic [31:0] w_dr_idx;
    assign w_dr_idx = 32'(w_fsrc) * 32'(AXI_BEATS_PER_BURST) + 32'(r_fbeat);

    // the head is FREED when its last beat is consumed by the drain
    logic w_free;
    assign w_free = w_dr_fire && g_drain_last_o;

    assign g_occ_o  = r_occ;
    assign g_busy_o = !w_empty || w_iq_rd_valid || w_hd_vld || r_if_valid;

    // ---- sequential --------------------------------------------------------
    // Reset-free skid payload (memory-controllers MC-005, 2026-11-06): the
    // 2-deep prefetch skid's data / last / resp were never reset -- r_sk_cnt
    // and the pointers (reset below) say which entries are live -- but they
    // sat inside the async-reset process and Vivado implemented them in flops
    // (Synth 8-4767, both controllers). Same two push conditions as before.
    always_ff @(posedge aclk) begin
        if (r_if_valid) begin
            r_sk_data [r_sk_wr] <= r_rd_q;
            r_sk_blast[r_sk_wr] <= r_if_blast;
            r_sk_resp [r_sk_wr] <= r_if_resp;
        end else if (w_byp && !w_ft_take) begin
            r_sk_data [r_sk_wr] <= g_dfi_ret_data_i;
            r_sk_blast[r_sk_wr] <= (r_fbeat == BCW'(AXI_BEATS_PER_BURST - 1));
            r_sk_resp [r_sk_wr] <= g_dfi_ret_resp_i;
        end
    end

    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_head <= '0; r_tail <= '0; r_occ <= '0;
            r_mk_vld <= 1'b0; r_mk_ticket <= '0; r_mk_src <= '0;
            r_ret_beat <= '0; r_fptr <= '0; r_fbeat <= '0; r_focc <= '0;
            r_sk_rd <= 1'b0; r_sk_wr <= 1'b0; r_sk_cnt <= 2'd0;
            r_credits <= 2'(SKID_DEPTH);
            r_if_valid <= 1'b0; r_if_blast <= 1'b0; r_if_resp <= 2'b00;
            for (int i = 0; i < DEPTH; i++) begin
                r_ready [i] <= 1'b0;
                r_resp  [i] <= 2'b00;
                r_shadow[i] <= 1'b0;
            end
        end else begin
            // return-fill: mark the slot complete on the last beat. A shadow
            // of it reads the source's readiness at fetch time (w_fptr_ready),
            // so nothing is marked here on its behalf.
            if (w_ret_fire) begin
                if (g_dfi_ret_last_i) begin
                    r_ready[w_iq_rd_ticket] <= 1'b1;
                    r_resp [w_iq_rd_ticket] <= g_dfi_ret_resp_i;
                    r_ret_beat <= '0;
                end else begin
                    r_ret_beat <= r_ret_beat + 1'b1;
                end
            end

            // allocate: claim the tail slot (its stale ready bit is cleared).
            // After the return-fill so the clear wins on the slot being
            // claimed; a freed slot is never a shadow (cleared at fetch).
            if (w_alloc) begin
                r_ready [r_tail] <= 1'b0;
                r_shadow[r_tail] <= MERGE_MARK_REG ? 1'b0 : g_alloc_merge_i;
                r_tail           <= r_tail + 1'b1;
            end
            // MERGE_MARK_REG: last cycle's merged allocation becomes a shadow
            // now (its readiness is its source's, read at fetch).
            if (MERGE_MARK_REG && r_mk_vld) begin
                r_shadow[r_mk_ticket] <= 1'b1;
            end
            r_mk_vld    <= MERGE_MARK_REG && w_alloc && g_alloc_merge_i;
            r_mk_ticket <= r_tail;
            r_mk_src    <= g_alloc_src_i;

            // fetch stage 1: issue the BRAM read of the fetch slot's next beat
            r_if_valid <= w_fetch;
            if (w_fetch || w_byp) begin
                r_if_blast <= (r_fbeat == BCW'(AXI_BEATS_PER_BURST - 1));
                r_if_resp  <= r_resp[w_fsrc];
                if (r_fbeat == BCW'(AXI_BEATS_PER_BURST - 1)) begin
                    r_fbeat <= '0;
                    r_fptr  <= r_fptr + 1'b1;      // slot fully fetched: next slot
                    r_shadow[r_fptr] <= 1'b0;      // a shadow releases its source's pin
                end else begin
                    r_fbeat <= r_fbeat + 1'b1;
                end
            end
            r_focc <= r_focc + (w_alloc ? OCW'(1) : OCW'(0))
                             - (((w_fetch || w_byp) && (r_fbeat == BCW'(AXI_BEATS_PER_BURST - 1))) ? OCW'(1) : OCW'(0));

            // fetch stage 2: the captured beat enters the skid tail
            // (RET_BYPASS: or the bypassed return beat, never in the same cycle)
            if (r_if_valid) begin
                r_sk_wr             <= r_sk_wr + 1'b1;
            end else if (w_byp && !w_ft_take) begin
                r_sk_wr             <= r_sk_wr + 1'b1;
            end
            if (w_dr_fire && !w_ft_take) r_sk_rd <= r_sk_rd + 1'b1;
            r_sk_cnt  <= r_sk_cnt  + ((r_if_valid || (w_byp && !w_ft_take)) ? 2'd1 : 2'd0)
                                   - ((w_dr_fire && !w_ft_take) ? 2'd1 : 2'd0);
            r_credits <= r_credits - ((w_fetch || w_byp) ? 2'd1 : 2'd0) + (w_dr_fire ? 2'd1 : 2'd0);

            // free the head when its last beat is consumed
            if (w_free) r_head <= r_head + 1'b1;

            r_occ <= r_occ + (w_alloc ? OCW'(1) : OCW'(0)) - (w_free ? OCW'(1) : OCW'(0));
        end
    )

    // r_src: the source slot a shadow drains. Reset-free (MC-005's rule): it
    // is read only for an allocated slot -- at fetch through r_fptr, in the
    // tail-pin loop under r_shadow -- and every allocation writes it first, so
    // the reset value TW'(i) it used to carry was never observed. DEPTH x TW
    // flops without the async clear can pack as LUTRAM.
    always_ff @(posedge aclk) begin
        if (w_alloc)                  r_src[r_tail]      <= (!MERGE_MARK_REG && g_alloc_merge_i) ? g_alloc_src_i : r_tail;
        if (MERGE_MARK_REG && r_mk_vld) r_src[r_mk_ticket] <= r_mk_src;
    end

    // -------------------------------------------------------------------------
    // Data storage: reset-free clocked process so Vivado maps it to Block RAM.
    // READ LATENCY IS EXACTLY 1 CYCLE and the fetch pipeline depends on it
    // (r_if_* pairs with r_rd_q the cycle after w_fetch). See mc_rd_cmd_cam
    // for the full note.
    // -------------------------------------------------------------------------
    always_ff @(posedge aclk) begin
        if (w_ret_fire) r_mem[w_ret_idx] <= g_dfi_ret_data_i;
        if (w_fetch)    r_rd_q           <= r_mem[w_dr_idx];
    end

    assign g_err_orphan_o = (g_dfi_ret_valid_i && !w_iq_rd_valid) || (g_issue_valid_i && w_empty);

`ifndef SYNTHESIS
    // A return beat with no ticket at the issue_q head means a read reached
    // the DFI that the ring never saw issued -- a lost ticket, and every later
    // read would fill the wrong slot. Also: a ticket must never be issued for
    // a slot that is not allocated.
    always @(posedge aclk)
        if (aresetn) begin
            assert (!(g_dfi_ret_valid_i && !w_iq_rd_valid))
              else $error("RD_RING @%0t: DFI return beat with NO ticket in flight", $time);
            assert (!(g_issue_valid_i && w_empty))
              else $error("RD_RING @%0t: issue of ticket %0d with the ring EMPTY", $time, g_issue_ticket_i);
            // a shadow's source must be an allocated, unreturned, non-shadow
            // slot: anything else never makes the shadow ready
            assert (!(w_alloc && g_alloc_merge_i
                      && (r_shadow[g_alloc_src_i] || r_ready[g_alloc_src_i]
                          || (OCW'(TW'(g_alloc_src_i - r_head)) >= r_occ))))
              else $error("RD_RING @%0t: shadow of ticket %0d which is not a live source", $time, g_alloc_src_i);
        end
`endif

    // ---- PER_ID: the per-id release core; else the AR-order ring above ----
    generate if (PER_ID) begin : g_per_id
        if (RET_BYPASS || RET_FALLTHRU) begin : g_bad
            $error("mc_rd_return_ring: PER_ID does not build RET_BYPASS / RET_FALLTHRU");
        end
        assign {g_alloc_valid_i, g_alloc_merge_i, g_issue_valid_i, g_dfi_ret_valid_i,
                g_dfi_ret_last_i, g_drain_ready_i} = '0;
        assign g_alloc_src_i = '0;  assign g_issue_ticket_i = '0;
        assign g_dfi_ret_data_i = '0;  assign g_dfi_ret_resp_i = '0;
        mc_rd_return_ring_id #(
            .DEPTH              (DEPTH),
            .MERGE_MARK_REG     (MERGE_MARK_REG),
            .AXI_DATA_WIDTH     (AXI_DATA_WIDTH),
            .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
            .AXI_ID_WIDTH       (AXI_ID_WIDTH),
            .META_W             (META_W)
        ) u_id (
            .aclk, .aresetn,
            .alloc_valid_i, .alloc_ready_o, .alloc_ticket_o, .alloc_merge_i, .alloc_src_i, .alloc_meta_i,
            .issue_valid_i, .issue_ready_o, .issue_ticket_i,
            .dfi_ret_valid_i, .dfi_ret_ready_o, .dfi_ret_data_i, .dfi_ret_resp_i, .dfi_ret_last_i,
            .drain_valid_o, .drain_ready_i, .drain_data_o, .drain_resp_o, .drain_last_o, .drain_meta_o,
            .occ_o, .busy_o, .err_orphan_o
        );
        wire _unused_ao = &{1'b0, g_alloc_ready_o, g_alloc_ticket_o, g_issue_ready_o, g_dfi_ret_ready_o,
                            g_drain_valid_o, g_drain_data_o, g_drain_resp_o, g_drain_last_o, g_occ_o,
                            g_busy_o, g_err_orphan_o};
    end else if (RET_FIFO) begin : g_ret_fifo
        assign {g_alloc_valid_i, g_alloc_merge_i, g_issue_valid_i, g_dfi_ret_valid_i,
                g_dfi_ret_last_i, g_drain_ready_i} = '0;
        assign g_alloc_src_i = '0;  assign g_issue_ticket_i = '0;
        assign g_dfi_ret_data_i = '0;  assign g_dfi_ret_resp_i = '0;
        mc_rd_return_fifo #(
            .DEPTH              (DEPTH),
            .MERGE_MARK_REG     (MERGE_MARK_REG),
            .RET_BYPASS         (RET_BYPASS),
            .RET_FALLTHRU       (RET_FALLTHRU),
            .AXI_DATA_WIDTH     (AXI_DATA_WIDTH),
            .AXI_BEATS_PER_BURST(AXI_BEATS_PER_BURST),
            .AXI_ID_WIDTH       (AXI_ID_WIDTH),
            .META_W             (META_W)
        ) u_fifo (
            .aclk, .aresetn,
            .alloc_valid_i, .alloc_ready_o, .alloc_ticket_o, .alloc_merge_i, .alloc_src_i, .alloc_meta_i,
            .issue_valid_i, .issue_ready_o, .issue_ticket_i,
            .dfi_ret_valid_i, .dfi_ret_ready_o, .dfi_ret_data_i, .dfi_ret_resp_i, .dfi_ret_last_i,
            .drain_valid_o, .drain_ready_i, .drain_data_o, .drain_resp_o, .drain_last_o, .drain_meta_o,
            .occ_o, .busy_o, .err_orphan_o
        );
        wire _unused_af = &{1'b0, g_alloc_ready_o, g_alloc_ticket_o, g_issue_ready_o, g_dfi_ret_ready_o,
                            g_drain_valid_o, g_drain_data_o, g_drain_resp_o, g_drain_last_o, g_occ_o,
                            g_busy_o, g_err_orphan_o};
    end else begin : g_ar_order
        assign g_alloc_valid_i = alloc_valid_i;   assign g_alloc_merge_i  = alloc_merge_i;
        assign g_alloc_src_i   = alloc_src_i;     assign g_issue_valid_i  = issue_valid_i;
        assign g_issue_ticket_i = issue_ticket_i; assign g_dfi_ret_valid_i = dfi_ret_valid_i;
        assign g_dfi_ret_data_i = dfi_ret_data_i; assign g_dfi_ret_resp_i  = dfi_ret_resp_i;
        assign g_dfi_ret_last_i = dfi_ret_last_i; assign g_drain_ready_i   = drain_ready_i;
        assign alloc_ready_o   = g_alloc_ready_o;   assign alloc_ticket_o = g_alloc_ticket_o;
        assign issue_ready_o   = g_issue_ready_o;   assign dfi_ret_ready_o = g_dfi_ret_ready_o;
        assign drain_valid_o   = g_drain_valid_o;   assign drain_data_o   = g_drain_data_o;
        assign drain_resp_o    = g_drain_resp_o;    assign drain_last_o   = g_drain_last_o;
        assign drain_meta_o    = '0;
        assign occ_o           = g_occ_o;           assign busy_o         = g_busy_o;
        assign err_orphan_o    = g_err_orphan_o;
        wire _unused_meta = &{1'b0, alloc_meta_i};
    end endgenerate

endmodule : mc_rd_return_ring

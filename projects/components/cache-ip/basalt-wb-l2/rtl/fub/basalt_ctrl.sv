// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: basalt_ctrl
// Purpose: basalt's lookup and its owners (MAS 2.2, 2.4, 2.6, 2.8, as
//   built): the pick, the three-cycle lookup and its verdict, the miss file,
//   the two write slots (two upstream writes), the pass-through read slot,
//   the memory AR mux, the routing of memory R beats, and the data
//   array's write port.
//
// Documentation: projects/components/cache-ip/basalt-wb-l2/docs/basalt_mas/ch02_blocks/02_lookup.md
// Subsystem: basalt (cache-ip)
//
// Author: sean galloway
// Created: 2026-12-02
//==============================================================================
// Module: basalt_ctrl
//==============================================================================
// Description:
//   Owners and the busy vector. Every line in flight has exactly one owner
//   (T5): an MSHR (from its verdict to its last fill beat, or to the
//   invalidation of an errored fill), a victim entry (reserve to memory's
//   BRESP), the write slot (from its verdict to its last array beat or
//   memory's BRESP; an end-point write owns its whole line range from the
//   start of its walk), or the pass-through read slot (likewise, to
//   memory's last beat). busy is one bit per owner:
//     [M-1:0] MSHRs, [M+V-1:M] victim entries, [M+V+WS-1:M+V] the WS
//     write slots, [M+V+WS] read slot. Above the owners, [NB-1:B_WP] one
//     claim bit per write slot (ISSUE-001): not an owner, set while the
//     slot waits after a WAIT verdict.
//
//   The write slots (WS of them, 2 to 4: basalt ISSUE-005, TASK-003). AW,
//   W and B each keep a pointer that steps through the slots in turn
//   (modulo WS), so the writes are taken, fed and answered in AW order. The
//   W line buffer holds WS lines (rounded up to a power of two); only the
//   slot whose beats are at its head (r_wd) copies or sends them. A write
//   is looked up only once every older write (AW order, from r_wb) has its
//   verdict, so it cannot overtake an older one to the same line: from its
//   verdict the older owns its lines, and the younger waits on its busy
//   bit. Pass-through writes go to memory one at a time (one outstanding
//   write per ID on the master port). WS = 2 is the two-slot RTL of
//   ISSUE-005, cycle for cycle.
//   A request that waits records a wait vector over busy and is offered
//   again once one of those bits is clear: the line's owner (T5), any MSHR
//   (MSHR full), any victim entry (victim full), the read slot, or the
//   owners that reserve a way of the set (every way reserved).
//
//   The lookup. One request at a time, three cycles: in the pick cycle the
//   set goes to the tag array (registered read); in the second the hit
//   compare and the LRU's victim choice, registered with the tag bits; in
//   the third the owners' busy bits against the compares registered in the
//   second, the reserved ways, the final victim way and the verdict (the
//   split is basalt ISSUE-003 and ISSUE-004: in one cycle all of it missed
//   75 MHz on the Artix-7). The verdict's tag write is registered and
//   lands the cycle after; no pick is taken in that cycle, so the next
//   lookup reads it. One lookup per three cycles, or four after a tag
//   write, is at least 2 per line transfer, which the slave port cannot
//   outrun; it removes the set-conflict squash. Candidates, round robin by
//   class: the read table (onyx's hybrid slot pick, PRD D6), the write
//   slot, the read slot's walk; an errored fill's invalidation takes a
//   pick cycle ahead of all of them.
//
//   Verdicts (MAS Table 2.2): a valid tag match with no owner is a HIT;
//   a LINE miss ALLOCs (the victim way gets the new tag at the verdict,
//   owned by the MSHR or the write slot until the data is in, so no
//   install write is needed later); a PART miss passes through; an EP
//   access takes its slot and walks its lines, invalidating each held line
//   (a dirty one through a victim entry, which the walk then waits on),
//   before the burst goes to memory whole (T7). The victim way is
//   l1_repl's choice, or the first unreserved way when another in-flight
//   miss holds it (counted: the parity gap of PRD criterion 2).
//
//   Ordering of array traffic (MAS 2.3). Hit jobs read port A into their
//   entries' buffers unconditionally. An array write to {set, way} waits
//   while a hit job naming it has not finished reading (the fence): a
//   write hit checks before its first beat, an allocation before its
//   vic_done, and a fill's AR waits for vic_done. A dirty victim is
//   copied out through port B before vic_done, except that vic_done
//   comes once the copy-out has started on the victim, and at the verdict
//   when the copy engine is idle (TASK-007): the copy-out then reads each
//   beat at least a cycle before the fill can write it, so memory R
//   still waits on nothing but the write slot.
//
//   The write port. Fill beats take it first; a write waiting for it gets
//   it after FILL_BEATS fill beats and keeps it for its piece, so a write
//   waits at most one fill burst, and memory's RREADY is low at most
//   FILL_BEATS cycles at a time (ap_mem_r_free).
// Parameters:
//   SETS, WAYS, M (MSHR_COUNT), V (VICTIM_DEPTH), WS (WR_SLOTS, 2 to 4),
//   NR (read-table entries), SLOT_PICK_T, and the AXI widths (DW = 64).
//==============================================================================

`include "reset_defs.svh"

module basalt_ctrl
    import basalt_pkg::*;
#(
    parameter int AW          = 32,
    parameter int IW          = 8,
    parameter int UW          = 1,
    parameter int DW          = 64,
    parameter int SETS        = 256,
    parameter int WAYS        = 8,
    parameter int M           = 8,
    parameter int V           = 2,
    parameter int WS          = 2,
    parameter int NR          = 12,
    parameter int SLOT_PICK_T = 64,
    parameter int SPEC_EN     = 1,     // the speculative memory AR at the pick (TASK-006)
    localparam int SET_W  = $clog2(SETS),
    localparam int WAY_W  = $clog2(WAYS),
    localparam int LINE_W = AW - BASALT_OFF_W,
    localparam int TAG_W  = LINE_W - SET_W,
    localparam int EW     = (NR > 1) ? $clog2(NR) : 1,
    localparam int MW     = (M > 1) ? $clog2(M) : 1,
    localparam int VW     = (V > 1) ? $clog2(V) : 1,
    localparam int WSW    = (WS > 1) ? $clog2(WS) : 1,
    localparam int NB     = M + V + 2 * WS + 1,
    localparam int BW     = BASALT_BEAT_W,
    localparam int SW     = DW / 8
) (
    input  logic                 clk,
    input  logic                 rst_n,

    // upstream AW / W / B
    input  logic [IW-1:0]        s_axi_awid,
    input  logic [AW-1:0]        s_axi_awaddr,
    input  logic [7:0]           s_axi_awlen,
    input  logic [2:0]           s_axi_awsize,
    input  logic [1:0]           s_axi_awburst,
    input  logic                 s_axi_awlock,
    input  logic [3:0]           s_axi_awcache,
    input  logic [2:0]           s_axi_awprot,
    input  logic [3:0]           s_axi_awqos,
    input  logic [3:0]           s_axi_awregion,
    input  logic [UW-1:0]        s_axi_awuser,
    input  logic                 s_axi_awvalid,
    output logic                 s_axi_awready,
    input  logic [DW-1:0]        s_axi_wdata,
    input  logic [SW-1:0]        s_axi_wstrb,
    input  logic                 s_axi_wlast,
    input  logic [UW-1:0]        s_axi_wuser,
    input  logic                 s_axi_wvalid,
    output logic                 s_axi_wready,
    output logic [IW-1:0]        s_axi_bid,
    output logic [1:0]           s_axi_bresp,
    output logic [UW-1:0]        s_axi_buser,
    output logic                 s_axi_bvalid,
    input  logic                 s_axi_bready,

    // read table
    output logic                 en_o,
    output logic [NB-1:0]        busy_o,
    input  logic [NR-1:0]        elig_i,
    input  logic [AW-1:0]        e_addr_i   [NR],
    input  logic [7:0]           e_len_i    [NR],
    input  logic [2:0]           e_size_i   [NR],
    input  logic [1:0]           e_burst_i  [NR],
    input  logic [3:0]           e_cache_i  [NR],
    input  logic [2:0]           e_prot_i   [NR],
    input  logic [3:0]           e_qos_i    [NR],
    input  logic [3:0]           e_region_i [NR],
    input  logic [UW-1:0]        e_user_i   [NR],
    input  basalt_cls_t          e_cls_i    [NR],
    input  logic [LINE_W-1:0]    e_lo_i     [NR],
    input  logic [LINE_W-1:0]    e_hi_i     [NR],
    output logic                 vd_valid,
    output logic [EW-1:0]        vd_entry,
    output basalt_rv_t           vd_kind,
    output logic [NB-1:0]        vd_wv,
    output logic [SET_W-1:0]     vd_set,
    output logic [WAY_W-1:0]     vd_way,
    input  logic [NR-1:0]        hq_i,
    input  logic [SET_W-1:0]     hset_i [NR],
    input  logic [WAY_W-1:0]     hway_i [NR],
    output logic                 mw_valid,
    output logic [EW-1:0]        mw_entry,
    output logic [DW-1:0]        mw_data,
    output logic [1:0]           mw_resp,
    input  logic [NR-1:0]        pass_space_i,

    // tag array
    output logic [SET_W-1:0]     tg_rd_set,
    input  logic [WAYS-1:0]      tg_rd_valid,
    input  logic [WAYS-1:0]      tg_rd_dirty,
    input  logic [TAG_W-1:0]     tg_rd_tag [WAYS],
    output logic [WAYS-1:0]      tg_wr_mask,
    output logic [SET_W-1:0]     tg_wr_set,
    output logic                 tg_wr_valid,
    output logic                 tg_wr_dirty,
    output logic [TAG_W-1:0]     tg_wr_tag,

    // replacement (l1_repl)
    output logic                 repl_req,
    output logic [SET_W-1:0]     repl_set,
    input  logic [WAY_W-1:0]     repl_victim_way,
    output logic                 repl_hit,
    output logic                 repl_update,
    output logic [WAY_W-1:0]     repl_hit_way,

    // data array write port
    output logic                 da_wr_en,
    output logic [WAYS-1:0]      da_wr_way_onehot,
    output logic [SET_W+BW-1:0]  da_wr_addr,
    output logic [DW-1:0]        da_wr_wdata,
    output logic [SW-1:0]        da_wr_be,

    // victim buffer
    output logic                 rsv_valid,
    output logic [VW-1:0]        rsv_idx,
    output logic [LINE_W-1:0]    rsv_line,
    output logic [SET_W-1:0]     rsv_set,
    output logic [WAY_W-1:0]     rsv_way,
    input  logic [V-1:0]         vic_busy_i,
    input  logic [V-1:0]         vic_copied_i,
    input  logic [VW-1:0]        vic_rd_e_i,
    input  logic [BW:0]          vic_rd_n_i,
    input  logic                 vic_cp_idle_i,
    input  logic [LINE_W-1:0]    vic_line_i [V],
    input  logic [SET_W-1:0]     vic_set_i  [V],
    input  logic [WAY_W-1:0]     vic_way_i  [V],
    output logic                 pw_valid,
    output logic [AW-1:0]        pw_addr,
    output logic [7:0]           pw_len,
    output logic [2:0]           pw_size,
    output logic [1:0]           pw_burst,
    output logic [3:0]           pw_cache,
    output logic [2:0]           pw_prot,
    output logic [3:0]           pw_qos,
    output logic [3:0]           pw_region,
    output logic [UW-1:0]        pw_user,
    input  logic                 pw_take,
    output logic                 pw_wvalid,
    output logic [DW-1:0]        pw_wdata,
    output logic [SW-1:0]        pw_wstrb,
    output logic                 pw_wlast,
    input  logic                 pw_wready,
    input  logic                 pw_bvalid,
    input  logic [1:0]           pw_bresp,

    // master read side (axi4_master_rd's fub port)
    output logic [IW-1:0]        m_arid,
    output logic [AW-1:0]        m_araddr,
    output logic [7:0]           m_arlen,
    output logic [2:0]           m_arsize,
    output logic [1:0]           m_arburst,
    output logic                 m_arlock,
    output logic [3:0]           m_arcache,
    output logic [2:0]           m_arprot,
    output logic [3:0]           m_arqos,
    output logic [3:0]           m_arregion,
    output logic [UW-1:0]        m_aruser,
    output logic                 m_arvalid,
    input  logic                 m_arready,
    input  logic [IW-1:0]        m_rid,
    input  logic [DW-1:0]        m_rdata,
    input  logic [1:0]           m_rresp,
    input  logic                 m_rlast,
    input  logic                 m_rvalid,
    output logic                 m_rready,

    // events (basalt_counters)
    output logic                 ev_rd_hit_o,
    output logic                 ev_rd_miss_o,
    output logic                 ev_wr_alloc_o,
    output logic                 ev_wr_hit_o,
    output logic                 ev_wr_merge_o,
    output logic                 ev_pass_rd_o,
    output logic                 ev_pass_wr_o,
    output logic                 ev_evict_o,
    output logic                 ev_mshr_full_o,
    output logic                 ev_vict_full_o,
    output logic                 ev_fallback_o,
    output logic                 ev_mem_rd_o,
    // the observer's payloads (basalt_monlite)
    output logic [LINE_W-1:0]    ev_line_o,
    output logic [7:0]           ev_aux_o,
    output logic                 ev_whole_o,
    output logic                 ev_write_o,
    output logic                 ev_ep_o,
    output logic                 ev_dirty_o,
    output logic                 ev_fill_o,
    output logic [LINE_W-1:0]    ev_fill_line_o,
    output logic [7:0]           ev_fill_id_o,
    output logic [M-1:0]         mshr_busy_o,

    // the speculative memory AR (SPEC_EN; TASK-006): 0 off; 1 predicted (a
    // miss among the last four read verdicts and none of them a miss whose
    // victim needed a job); 2 always; 3 predicted on misses alone (the
    // victim filter off). Static configuration; a change takes effect at
    // the next pick.
    input  logic [1:0]           cfg_spec_mode_i
);

    localparam int B_WS = M + V;          // slot 0; slot q is B_WS + q
    localparam int B_RS = M + V + WS;
    localparam int B_WP = M + V + WS + 1; // slot q waits again: B_WP + q (ISSUE-001)
    // the W line buffer: WS lines of beats, a power of two (16 at WS = 2)
    localparam int WBUF_DEPTH = 8 * (1 << $clog2(WS));
    localparam int OVTW = $clog2(SLOT_PICK_T + 1);

    initial begin
        if (AW != BASALT_AW)
            $error("basalt_ctrl: ADDR_WIDTH is 32 (HAS Table 5.1)");
        if ((SETS & (SETS - 1)) != 0 || SETS < 2)
            $error("basalt_ctrl: SETS must be a power of two >= 2");
        if (DW != 64)
            $error("basalt_ctrl: the bus is the family's 64 bits");
        if ((1 << IW) < M + 1 || (1 << IW) < V + 1)
            $error("basalt_ctrl: AXI_ID_WIDTH must hold MSHR_COUNT + 1 and VICTIM_DEPTH + 1 IDs");
        if (SLOT_PICK_T < 1)
            $error("basalt_ctrl: SLOT_PICK_T must be >= 1");
        if (WS < 2 || WS > 4)
            $error("basalt_ctrl: WR_SLOTS is 2 to 4");
    end

    // the next slot in AW order
    function automatic logic [WSW-1:0] f_ws_inc(input logic [WSW-1:0] p);
        return (32'(p) == WS - 1) ? '0 : p + WSW'(1);
    endfunction
    // a slot's age: its distance from the oldest write (r_wb), 0 = oldest
    function automatic logic [WSW-1:0] f_ws_age(input logic [WSW-1:0] q, input logic [WSW-1:0] b);
        return (q >= b) ? (q - b) : WSW'(32'(q) + WS - 32'(b));
    endfunction

    function automatic logic f_overlap(input logic [LINE_W-1:0] alo, input logic [LINE_W-1:0] ahi,
                                       input logic [LINE_W-1:0] blo, input logic [LINE_W-1:0] bhi);
        return !((ahi < blo) || (bhi < alo));
    endfunction

    // ==================================================================
    // Reset sweep: valid = 0 into every set, one per cycle
    // ==================================================================
    logic             r_init_done;
    logic [SET_W-1:0] r_init_set;
    assign en_o = r_init_done;

    // ==================================================================
    // State declarations
    // ==================================================================
    // MSHRs
    logic [M-1:0]      r_m_busy, r_m_vh, r_m_vd, r_m_ar, r_m_err, r_m_inv;
    logic [LINE_W-1:0] r_m_line [M];
    logic [SET_W-1:0]  r_m_set  [M];
    logic [WAY_W-1:0]  r_m_way  [M];
    logic [EW-1:0]     r_m_ent  [M];
    logic [VW-1:0]     r_m_vi   [M];
    logic [BW-1:0]     r_m_beat [M];
    // speculation (SPEC_EN; TASK-006): r_m_sp, reserved at a pick and its AR
    // out, waiting for that lookup's verdict; r_m_drop, a speculative read the
    // verdict did not adopt, whose beats are taken and discarded. Neither is
    // an owner of a line or a way; both hold the MSHR's ID.
    logic [M-1:0]      r_m_sp, r_m_drop;
    // r_m_skip: an adopted speculative read whose victim needed a job (dirty
    // or fenced): its burst is taken and discarded, and the MSHR issues its
    // fill AR again once the victim job is done and that burst has ended.
    // r_m_own: the owner view, busy and neither reserved nor dropping, kept
    // as its own register so the verdict's owner compares read one flop.
    logic [M-1:0]      r_m_skip, r_m_own;
    // what the logic reads: constant 0 at elaboration without SPEC_EN, so a
    // build without speculation maps none of it. (Reading the registers
    // directly left ~240 LUTs on the Genesys2: Vivado folded them only late,
    // as "constant across a sequential element", after the logic reading
    // them was mapped.)
    wire  [M-1:0]      w_m_sp   = (SPEC_EN != 0) ? r_m_sp   : '0;
    wire  [M-1:0]      w_m_drop = (SPEC_EN != 0) ? r_m_drop : '0;
    wire  [M-1:0]      w_m_skip = (SPEC_EN != 0) ? r_m_skip : '0;
    wire  [M-1:0]      w_m_own  = (SPEC_EN != 0) ? r_m_own  : r_m_busy;

    // the write slots (index 0 .. WS-1; basalt ISSUE-005, TASK-003)
    typedef enum logic [2:0] {
        W_IDLE = 3'd0, W_LOOK = 3'd1, W_WALK = 3'd2, W_ARR = 3'd3,
        W_ISSUE = 3'd4, W_MEMB = 3'd5, W_B = 3'd6
    } ws_t;
    ws_t               r_ws_st     [WS];
    logic [IW-1:0]     r_ws_id     [WS];
    logic [AW-1:0]     r_ws_addr   [WS];
    logic [7:0]        r_ws_len    [WS];
    logic [2:0]        r_ws_size   [WS];
    logic [1:0]        r_ws_burst  [WS];
    logic [3:0]        r_ws_cache  [WS];
    logic [3:0]        r_ws_qos    [WS];
    logic [3:0]        r_ws_region [WS];
    logic [2:0]        r_ws_prot   [WS];
    logic [UW-1:0]     r_ws_user   [WS];
    logic [WS-1:0]     r_ws_ep, r_ws_whole;
    logic [LINE_W-1:0] r_ws_lo     [WS];
    logic [LINE_W-1:0] r_ws_hi     [WS];
    logic [LINE_W-1:0] r_ws_cur    [WS];
    logic [WS-1:0]     r_ws_wt;
    // the wait cleared (ISSUE-001, the sticky wake): set once any bit the
    // slot waits on clears, held to its next verdict, so a new owner taking
    // that bit in the meantime cannot keep the slot from the pick (the
    // re-lookup checks the real state; G2 keeps out a new owner that would
    // block it again)
    logic [WS-1:0]     r_ws_wk;
    logic [NB-1:0]     r_ws_wv     [WS];
    logic [SET_W-1:0]  r_ws_set    [WS];
    logic [WAY_W-1:0]  r_ws_way    [WS];
    logic [WS-1:0]     r_ws_vh, r_ws_go;
    logic [VW-1:0]     r_ws_vi     [WS];
    logic [BW-1:0]     r_ws_k      [WS];
    logic [1:0]        r_ws_resp   [WS];
    logic [WS-1:0]     r_w_lastin, r_w_allstrb;
    // early lookup (basalt ISSUE-002): a write is looked up as soon as its
    // AW is in. A hit takes the way then and writes the beats as they
    // arrive; its hit / merge event waits for WLAST, which settles the
    // class (r_ws_hev). A miss before WLAST is deferred (r_ws_try) and
    // looked up again once the beats are in, since alloc against pass
    // depends on the strobes.
    logic [WS-1:0]     r_ws_try, r_ws_hev;
    // the slot pointers: the next AW, the beats arriving on W, the beats at
    // the W buffer's head (the one slot that copies or sends), the next B
    // (the oldest write)
    logic [WSW-1:0]    r_wa, r_ww, r_wd, r_wb;

    // read slot
    typedef enum logic [1:0] {R_IDLE = 2'd0, R_WALK = 2'd1, R_ISSUE = 2'd2, R_DATA = 2'd3} rs_t;
    rs_t               r_rs_st;
    logic [EW-1:0]     r_rs_ent;
    logic [LINE_W-1:0] r_rs_lo, r_rs_hi, r_rs_cur;
    logic              r_rs_wt;
    logic              r_rs_wk;          // the sticky wake, as r_ws_wk
    logic [NB-1:0]     r_rs_wv;
    logic              r_rs_vc;          // its wait is for a free victim entry (the claim)

    // busy vector
    logic [WS-1:0] w_ws_own;
    always_comb
        for (int q = 0; q < WS; q++)
            w_ws_own[q] = (r_ws_st[q] == W_WALK) || (r_ws_st[q] == W_ARR)
                       || (r_ws_st[q] == W_ISSUE) || (r_ws_st[q] == W_MEMB);
    wire w_rs_own = (r_rs_st != R_IDLE);
    // basalt ISSUE-001: a write slot that has been sent back to WAIT holds
    // a claim until its next verdict. While it waits in W_LOOK, a
    // read-table lookup may not reserve a way of its set, take a victim
    // entry it waits for, or take the read slot over its range (G2, the
    // verdict), and once its wait clears it takes the next pick (G1).
    // No claim while it waits on another write slot (that wait ends on the
    // older write's upstream W, and reads must not wait on upstream W
    // through it), and an A_DEFER drops it. Read-table entries wait on a
    // claim (bit B_WP + q); a parked entry holds nothing, so that wait
    // cannot close a cycle, and the read slot never waits on one. A write
    // slot waits only on an OLDER slot's victim claim (w_wpb_old, below),
    // and holds no claim of its own while it does. The older slot's claim
    // ends at its next verdict, which waits on victim entries and on the
    // owners of its own line range; a younger slot cannot own in that range
    // (it would have waited on the older owner), so no cycle closes. The
    // resulting bound on WAIT rounds is in MAS 2.2.
    // A walking write slot sent back to WAIT on a victim entry holds the
    // victim part of the claim (w_wpw): until its next verdict no read may
    // take a victim entry, and it takes the next pick. Without it, reads
    // with a dirty victim could take the freed entry ahead of the walk at
    // every round (ISSUE-001, W_WALK). It needs no set or range part: the
    // walk owns its range, so reads overlapping it wait on the owner.
    // w_wp is the whole claim (busy bit, G1, victim entries); w_wpl is the
    // W_LOOK claim alone, the one that also guards the set and the range.
    logic [WS-1:0] w_wpl, w_wpw, w_wp;
    always_comb
        for (int q = 0; q < WS; q++) begin
            w_wpl[q] = (r_ws_st[q] == W_LOOK) && r_ws_wt[q]
                    && !(|r_ws_wv[q][B_WS +: WS]) && !(|r_ws_wv[q][B_WP +: WS]);
            w_wpw[q] = (r_ws_st[q] == W_WALK) && r_ws_wt[q]
                    && |(r_ws_wv[q][M +: V])
                    && !(|r_ws_wv[q][B_WS +: WS]) && !(|r_ws_wv[q][B_WP +: WS]);
        end
    assign w_wp = w_wpl | w_wpw;
    logic [NB-1:0] w_busy;
    assign w_busy = {w_wp, w_rs_own, w_ws_own, vic_busy_i, r_m_busy};
    assign busy_o = w_busy;
    assign mshr_busy_o = r_m_busy;

    // ==================================================================
    // The fence: a hit job on {set, way} that has not finished reading
    // ==================================================================
    function automatic logic f_fence(input logic [SET_W-1:0] s, input logic [WAY_W-1:0] w);
        logic f;
        f = 1'b0;
        for (int e = 0; e < NR; e++)
            if (hq_i[e] && (hset_i[e] == s) && (hway_i[e] == w))
                f = 1'b1;
        return f;
    endfunction

    // ==================================================================
    // W line buffer: WS lines, the beats in AW order (ISSUE-005)
    // ==================================================================
    logic          w_wf_wready, w_wf_vld, w_wf_pop;
    logic [DW-1:0] w_wf_data;
    logic [SW-1:0] w_wf_strb;
    logic          w_wf_last;
    // W beats belong to slot r_ww until its WLAST
    wire w_ws_takes_w = (r_ws_st[r_ww] != W_IDLE) && (r_ws_st[r_ww] != W_B) && !r_w_lastin[r_ww];
    assign s_axi_wready = w_wf_wready && w_ws_takes_w;
    wire   w_w_hs       = s_axi_wvalid && s_axi_wready;

    gaxi_fifo_sync #(.DATA_WIDTH(DW + SW + 1), .DEPTH(WBUF_DEPTH)) u_wbuf (
        .axi_aclk   (clk),
        .axi_aresetn(rst_n),
        .wr_valid   (s_axi_wvalid && w_ws_takes_w),
        .wr_ready   (w_wf_wready),
        .wr_data    ({s_axi_wdata, s_axi_wstrb, s_axi_wlast}),
        .rd_ready   (w_wf_pop),
        .count      (),
        .rd_valid   (w_wf_vld),
        .rd_data    ({w_wf_data, w_wf_strb, w_wf_last})
    );

    assign s_axi_awready = (r_ws_st[r_wa] == W_IDLE) && r_init_done;
    wire   w_aw_hs       = s_axi_awvalid && s_axi_awready;

    // each write's final class, once its beats are in
    basalt_cls_t w_ws_cls [WS];
    always_comb
        for (int q = 0; q < WS; q++) begin
            if (r_ws_ep[q])
                w_ws_cls[q] = BASALT_CL_EP;
            else if (r_ws_whole[q] && f_wb_alloc(r_ws_cache[q]) && r_w_allstrb[q])
                w_ws_cls[q] = BASALT_CL_LINE;
            else
                w_ws_cls[q] = BASALT_CL_PART;
        end

    // ==================================================================
    // The pick
    // ==================================================================
    // read table: onyx's hybrid slot pick (lowest ready, or the
    // turn-holder once SLOT_PICK_T others went ahead of it)
    logic [EW-1:0]   r_rt_ptr;
    logic [OVTW-1:0] r_rt_ovt;
    logic            w_rt_vld, w_rt_th;
    logic [EW-1:0]   w_rt_e;
    always_comb begin
        logic          lo_v, hi_v;
        logic [EW-1:0] lo_i, hi_i, rr_i;
        lo_v = 1'b0; hi_v = 1'b0; lo_i = '0; hi_i = '0;
        for (int e = NR - 1; e >= 0; e--) begin
            if (elig_i[e]) begin
                lo_v = 1'b1; lo_i = EW'(e);
                if (EW'(e) >= r_rt_ptr) begin
                    hi_v = 1'b1; hi_i = EW'(e);
                end
            end
        end
        rr_i     = hi_v ? hi_i : lo_i;
        w_rt_vld = lo_v;
        w_rt_th  = (r_rt_ovt == OVTW'(SLOT_PICK_T)) || (lo_i == rr_i);
        w_rt_e   = (r_rt_ovt == OVTW'(SLOT_PICK_T)) ? rr_i : lo_i;
    end

    // a write slot's lookup; a younger slot only once every older one (AW
    // order from r_wb) has its verdict (no order inversion to a line), and
    // the oldest candidate first
    logic [WS-1:0]  w_wsq_cand;
    always_comb
        for (int q = 0; q < WS; q++) begin
            logic older_look;
            older_look = 1'b0;
            for (int k = 0; k < WS; k++)
                if ((f_ws_age(WSW'(k), r_wb) < f_ws_age(WSW'(q), r_wb)) && (r_ws_st[k] == W_LOOK))
                    older_look = 1'b1;
            w_wsq_cand[q] = (((r_ws_st[q] == W_LOOK) && (r_ws_ep[q] || r_w_lastin[q] || !r_ws_try[q]))
                             || (r_ws_st[q] == W_WALK))
                         && (!r_ws_wt[q] || r_ws_wk[q] || |(r_ws_wv[q] & ~w_busy))
                         && !older_look;
        end
    wire w_ws_cand = |w_wsq_cand;
    // G1 (ISSUE-001): a candidate write slot that was sent back to WAIT
    // takes the pick ahead of the round robin. The slot picked is the oldest
    // candidate that holds a claim or walks: a walking slot is never passed
    // over by a younger write's claim (ISSUE-001, W_WALK). Without that, a
    // walk woken from an MSHR wait (no claim) lost every pick to younger
    // W_LOOK slots while their claims were waking, bounded only by their
    // rounds. Every walking slot is older than every W_LOOK slot (a younger
    // slot is not picked while an older one is in W_LOOK), so when one is
    // a candidate it is the slot taken, and a claimed W_LOOK slot still
    // wins the pick over reads.
    wire w_ws_pri  = |(w_wsq_cand & w_wp);
    logic [WS-1:0] w_ws_walk;
    always_comb
        for (int q = 0; q < WS; q++)
            w_ws_walk[q] = (r_ws_st[q] == W_WALK);
    // the slot the pick takes: the oldest candidate (the slot after r_wb when
    // there is none; that value is not used)
    logic [WSW-1:0] w_ws_q;
    always_comb begin
        w_ws_q = f_ws_inc(r_wb);
        for (int i = WS - 1; i >= 0; i--) begin
            logic [WSW-1:0] qi;
            qi = (32'(r_wb) + i >= WS) ? WSW'(32'(r_wb) + i - WS) : WSW'(32'(r_wb) + i);
            if (w_ws_pri ? (w_wsq_cand[qi] && (w_wp[qi] || w_ws_walk[qi])) : w_wsq_cand[qi]) w_ws_q = qi;
        end
    end
    // the read slot never waits on a claim bit (B_WP + q: only a write
    // slot's verdict names one), so its wake leaves them out of the cone
    wire [NB-1:0] W_NOWP = ~(NB'({WS{1'b1}}) << B_WP);
    wire w_rs_cand = (r_rs_st == R_WALK) && (!r_rs_wt || r_rs_wk || |(r_rs_wv & ~w_busy & W_NOWP));
    // The read slot's victim claim (ISSUE-001, the read slot's walk): a walk
    // step sent back to WAIT for a free victim entry holds it until its next
    // verdict. No other lookup takes a victim entry meanwhile (w_rs_vblk:
    // a read's or write's dirty ALLOC, a write walk's dirty line), and once
    // it is a candidate the read slot takes the next pick, ahead of a
    // claimed write slot (the read slot already passes write claims at its
    // own verdict). Without it a lookup in flight when the entry frees takes
    // it ahead of the walk at every round, and the read slot, and every
    // write waiting on it, has no bound under steady read traffic. The
    // wait after a dirty line's own copy (A_WALK_DIRTY) holds no claim.
    wire w_rsc = (r_rs_st == R_WALK) && r_rs_wt && r_rs_vc;

    // an errored fill's invalidation
    logic          w_inv_vld;
    logic [MW-1:0] w_inv_m;
    always_comb begin
        w_inv_vld = 1'b0;
        w_inv_m   = '0;
        for (int m = M - 1; m >= 0; m--)
            if (r_m_inv[m]) begin
                w_inv_vld = 1'b1;
                w_inv_m   = MW'(m);
            end
    end

    typedef enum logic [1:0] {K_RT = 2'd0, K_WS = 2'd1, K_RS = 2'd2} lk_t;
    logic          r_lk_b;           // the lookup's second cycle: the compares
    logic          r_lk_c;           // its third: the verdict (ISSUE-003)
    lk_t           r_lk_kind;
    logic [WSW-1:0] r_lk_ws;         // the write slot a K_WS lookup is for
    logic [EW-1:0] r_lk_e;
    logic [LINE_W-1:0] r_lk_line;
    logic [1:0]    r_lk_turn;
    logic          r_lk_sp;          // this lookup reserved MSHR r_lk_sm at its pick (SPEC_EN)
    logic [MW-1:0] r_lk_sm;
    wire           w_lk_sp = (SPEC_EN != 0) && r_lk_sp;

    // a registered tag write lands this cycle: no pick (see the tag write)
    wire w_tw_pend   = |tg_wr_mask;
    wire w_pick_slot = r_init_done && !r_lk_b && !r_lk_c && !w_tw_pend;
    wire w_do_inv    = w_pick_slot && w_inv_vld;
    logic   w_pick;
    lk_t    w_pick_kind, w_rr_kind;
    wire    w_rs_first = w_rs_cand && (w_rsc || (r_lk_turn == K_RS));
    always_comb begin
        logic [2:0] c;
        c = {w_rs_cand, w_ws_cand, w_rt_vld};
        w_pick      = w_pick_slot && !w_inv_vld && (|c);
        w_rr_kind = K_RT;
        // round robin from r_lk_turn
        for (int i = 2; i >= 0; i--) begin
            int k;
            k = (int'(r_lk_turn) + i) % 3;
            if (c[k]) w_rr_kind = lk_t'(k);
        end
        // a flat priority, so the read table's eligibility (the latest
        // input) enters only at the last mux: the read slot first on its
        // own turn or under its victim claim, then a claimed write slot
        // (G1), then the round robin. On its own turn the read slot is what
        // the round robin would pick; the claimed write's priority does not
        // override it (ISSUE-001): every write pick hands the turn to the
        // read slot, so a run of claimed write picks (each woken by an
        // owner's release) cannot hold off its walk. A claimed write loses
        // at most one pick to it.
        w_pick_kind = w_rs_first ? K_RS : w_ws_pri ? K_WS : w_rr_kind;
    end
    logic [LINE_W-1:0] w_pick_line;
    always_comb begin
        case (w_pick_kind)
            K_RT:    w_pick_line = e_lo_i[w_rt_e];
            K_WS:    w_pick_line = (r_ws_st[w_ws_q] == W_WALK) ? r_ws_cur[w_ws_q] : r_ws_lo[w_ws_q];
            default: w_pick_line = r_rs_cur;
        endcase
    end
    assign tg_rd_set = w_pick_line[SET_W-1:0];

    // ==================================================================
    // The compares. The tag part (hit, hit way) is taken in the lookup's
    // second cycle and registered below; the owner part (owners, reserved
    // ways, free MSHR / victim entry, the final victim way) is read live in
    // the third, the verdict cycle
    // ==================================================================
    wire [SET_W-1:0] S = r_lk_line[SET_W-1:0];
    wire [TAG_W-1:0] T = r_lk_line[LINE_W-1:SET_W];
    // l1_repl has one set port for the victim read (the compare cycle) and
    // the rank update; the update is registered and applied in the cycle
    // after the verdict (below), which is never a compare cycle
    logic             r_ru_req, r_ru_upd, r_ru_hit;
    logic [WAY_W-1:0] r_ru_way;
    logic [SET_W-1:0] r_ru_set;
    assign repl_set = (r_ru_upd || r_ru_hit) ? r_ru_set : S;

    logic [WAY_W-1:0] r_c_rvw;      // the LRU's victim way, registered in the compare cycle (below)
    // the owners' line and set compares, registered in the compare cycle
    // (basalt ISSUE-004; below)
    logic [M-1:0]     r_c_meq, r_c_mset;
    logic [V-1:0]     r_c_veq, r_c_vset;
    logic [WS-1:0]    r_c_inws, r_c_wsset, r_c_ovws_rt;    // per write slot
    logic [WS-1:0]    r_c_wpset;    // slot q's line is in the looked-up set (ISSUE-001)
    logic [WS-1:0]    r_c_ovws_ws;                         // the looked-up slot's range against each slot's
    logic             r_c_inrs, r_c_ovws_rs;               // the looked-up slot's range
    logic [WAYS-1:0]  b_hv, b_res;
    logic             b_hit;
    logic [WAY_W-1:0] b_hway;
    logic [NB-1:0]    b_own, b_resown;
    logic             b_m_free, b_v_free;
    logic [MW-1:0]    b_m_idx;
    logic [VW-1:0]    b_v_idx;
    logic             b_noway, b_fb;
    logic [WAY_W-1:0] b_vw;
    always_comb begin
        b_hv = '0; b_hit = 1'b0; b_hway = '0;
        for (int w = WAYS - 1; w >= 0; w--)
            if (tg_rd_valid[w] && (tg_rd_tag[w] == T)) begin
                b_hv[w] = 1'b1; b_hit = 1'b1; b_hway = WAY_W'(w);
            end

        b_own = '0; b_resown = '0; b_res = '0;
        for (int m = 0; m < M; m++) begin
            // a reserved or dropping MSHR (speculation) writes no way: no owner
            b_own[m] = w_m_own[m] && r_c_meq[m];
            if (w_m_own[m] && r_c_mset[m]) begin
                b_resown[m]      = 1'b1;
                b_res[r_m_way[m]] = 1'b1;
            end
        end
        for (int v = 0; v < V; v++) begin
            b_own[M + v] = vic_busy_i[v] && r_c_veq[v];
            // a way whose evicted line is not yet copied out stays reserved:
            // an end-point walk's eviction leaves the way invalid and owned
            // by no MSHR, and a fill into it must not overtake the copy
            if (vic_busy_i[v] && !vic_copied_i[v] && r_c_vset[v]) begin
                b_resown[M + v]     = 1'b1;
                b_res[vic_way_i[v]] = 1'b1;
            end
        end
        for (int q = 0; q < WS; q++) begin
            b_own[B_WS + q] = w_ws_own[q] && r_c_inws[q];
            if ((r_ws_st[q] == W_ARR) && r_c_wsset[q]) begin
                b_resown[B_WS + q]  = 1'b1;
                b_res[r_ws_way[q]]  = 1'b1;
            end
        end
        b_own[B_RS] = w_rs_own && r_c_inrs;
        if (r_lk_kind == K_WS) b_own[B_WS + int'(r_lk_ws)] = 1'b0;
        if (r_lk_kind == K_RS) b_own[B_RS] = 1'b0;

        b_m_free = 1'b0; b_m_idx = '0;
        for (int m = M - 1; m >= 0; m--)
            if (!r_m_busy[m]) begin b_m_free = 1'b1; b_m_idx = MW'(m); end
        b_v_free = 1'b0; b_v_idx = '0;
        for (int v = V - 1; v >= 0; v--)
            if (!vic_busy_i[v]) begin b_v_free = 1'b1; b_v_idx = VW'(v); end

        b_noway = 1'b0; b_fb = 1'b0; b_vw = r_c_rvw;    // the LRU's choice, registered in the compare cycle
        if (b_res[r_c_rvw]) begin
            b_noway = 1'b1;
            for (int w = WAYS - 1; w >= 0; w--)
                if (!b_res[w]) begin b_noway = 1'b0; b_fb = 1'b1; b_vw = WAY_W'(w); end
        end
    end
    wire b_hdirty = tg_rd_dirty[b_hway];
    // The compare cycle (r_lk_b) registers what cannot change before the
    // verdict (r_lk_c): everything taken from the tag array (hit, hit way,
    // and each way's valid, dirty and tag bits), the LRU's victim way, and
    // the request's class and span. The tag array is written only by
    // verdicts, invalidations (in a pick cycle) and the reset sweep, and
    // l1_repl only by verdicts, so none of these move in between. That
    // takes the LRU read and the tag compare out of the verdict cycle
    // (basalt ISSUE-003: in one cycle, 17 levels, 2.2 ns over 75 MHz on
    // the Artix-7 -1). Ownership, reservations and the free MSHR / victim
    // entry are compared live in the verdict cycle, as before: registering
    // those too was correct but conservative-stale -- a release in that
    // cycle showed as busy -- and measurably worse (on the onyx pair rig,
    // seed 42150: 2.4x the replacement fallbacks, 20% more MSHR-full waits;
    // on two seeds onyx's read waited past its 1000-cycle bound behind a
    // write-heavy hot set).
    logic             r_c_hit, r_c_hdirty;
    logic [WAY_W-1:0] r_c_hway;
    logic [WAYS-1:0]  r_c_tv, r_c_td;
    logic [TAG_W-1:0] r_c_tags [WAYS];
    // the request's class and (a read-table end-point access) its line span,
    // static while it is in the lookup: registered so the verdict does not
    // go through the read table's entry mux
    basalt_cls_t       r_c_cls;
    logic [LINE_W-1:0] r_c_lo, r_c_hi;
    logic              r_c_lastin;     // a write's beats were all in at the compare (ISSUE-002)
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_c_hit    <= 1'b0;
            r_c_hdirty <= 1'b0;
            r_c_hway   <= '0;
            r_c_rvw    <= '0;
            r_c_tv     <= '0;
            r_c_td     <= '0;
            r_c_cls    <= BASALT_CL_LINE;
            r_c_lo     <= '0;
            r_c_hi     <= '0;
            r_c_lastin <= 1'b0;
            r_c_meq    <= '0;
            r_c_mset   <= '0;
            r_c_veq    <= '0;
            r_c_vset   <= '0;
            r_c_inws   <= '0;
            r_c_inrs   <= 1'b0;
            r_c_wsset  <= '0;
            r_c_wpset  <= '0;
            r_c_ovws_rt <= '0;
            r_c_ovws_rs <= 1'b0;
            r_c_ovws_ws <= '0;
        end else if (r_lk_b) begin
            r_c_hit    <= b_hit;
            r_c_hdirty <= b_hdirty;
            r_c_hway   <= b_hway;
            r_c_rvw    <= repl_victim_way;
            r_c_tv     <= tg_rd_valid;
            r_c_td     <= tg_rd_dirty;
            r_c_cls    <= (r_lk_kind == K_RT) ? e_cls_i[r_lk_e] : w_ws_cls[r_lk_ws];
            r_c_lo     <= e_lo_i[r_lk_e];
            r_c_hi     <= e_hi_i[r_lk_e];
            r_c_lastin <= r_w_lastin[r_lk_ws];
            // Exact, not early: every operand is written only by a verdict
            // (an MSHR's line and set, a victim entry's, the read slot's
            // range, the write slot's set), seen from the next pick on, and
            // no verdict falls between this lookup's pick and its own; or
            // at an AW (a write slot's range), which needs that slot idle,
            // so it cannot own anything at this lookup's verdict.
            // The owners' busy and state bits stay live (see above).
            for (int m = 0; m < M; m++) begin
                r_c_meq[m]  <= (r_m_line[m] == r_lk_line);
                r_c_mset[m] <= (r_m_set[m] == S);
            end
            for (int v = 0; v < V; v++) begin
                r_c_veq[v]  <= (vic_line_i[v] == r_lk_line);
                r_c_vset[v] <= (vic_set_i[v] == S);
            end
            for (int q = 0; q < WS; q++) begin
                r_c_inws[q]    <= (r_lk_line >= r_ws_lo[q]) && (r_lk_line <= r_ws_hi[q]);
                r_c_wsset[q]   <= (r_ws_set[q] == S);
                r_c_wpset[q]   <= (r_ws_lo[q][SET_W-1:0] == S);
                r_c_ovws_rt[q] <= f_overlap(e_lo_i[r_lk_e], e_hi_i[r_lk_e], r_ws_lo[q], r_ws_hi[q]);
                // the looked-up slot against every other slot (its own bit 0)
                r_c_ovws_ws[q] <= (WSW'(q) != r_lk_ws)
                               && f_overlap(r_ws_lo[r_lk_ws], r_ws_hi[r_lk_ws], r_ws_lo[q], r_ws_hi[q]);
            end
            r_c_inrs    <= (r_lk_line >= r_rs_lo) && (r_lk_line <= r_rs_hi);
            r_c_ovws_rs <= f_overlap(r_ws_lo[r_lk_ws], r_ws_hi[r_lk_ws], r_rs_lo, r_rs_hi);
        end
    )
    always_ff @(posedge clk)          // data only, read in the verdict cycle
        if (r_lk_b) r_c_tags <= tg_rd_tag;
    wire             w_hit    = r_c_hit;
    wire             w_hdirty = r_c_hdirty;
    wire [WAY_W-1:0] w_hway   = r_c_hway;
    // live in the verdict cycle (the owner part of the compare block above,
    // whose victim choice reads r_c_rvw)
    wire             w_v_free = b_v_free;
    wire             w_noway  = b_noway;
    wire             w_fb     = b_fb;
    wire [WAY_W-1:0] w_vw     = b_vw;
    wire             w_vdirty = r_c_tv[b_vw] && r_c_td[b_vw];
    wire [NB-1:0]    w_own    = b_own;
    wire [NB-1:0]    w_resown = b_resown;
    // vic_done at allocation (TASK-005): no dirty victim and no hit job
    // still reading the way, so nothing to wait for
    wire             w_m_vd0  = !w_vdirty && !f_fence(S, w_vw);
    // ... and for a dirty victim when the copy engine is idle (TASK-007):
    // the victim is reserved in this cycle and its beat k is presented on
    // port B at +1+k, while the fill's AR leaves at +1 at the earliest and
    // its beat k can reach the write port at +2+k. The copy-out reads each
    // beat a cycle before the fill can write it, by construction, so the
    // AR need not wait for vic_done and memory R waits on nothing new
    // (ap_mem_r_free unchanged). An adopted speculative read's AR left at
    // its pick, ahead of the copy: it still skips (w_m_vd0).
    wire             w_m_vde  = (!w_vdirty || vic_cp_idle_i) && !f_fence(S, w_vw);
    // A lookup that reserved an MSHR at its pick (SPEC_EN) allocates into
    // that one. When the fill needs a victim job, the speculative burst is
    // discarded and the fill AR issued again after it (r_m_skip), so memory
    // R never waits on a victim copy (ap_mem_r_free). Adoption is not part
    // of the free test: that put the victim-choice cone in front of every
    // verdict and broke 75 MHz on the Artix-7 (-0.221 ns, TASK-006).
    wire             w_m_free = b_m_free || w_lk_sp;
    wire [MW-1:0]    w_m_idx  = w_lk_sp ? r_lk_sm : b_m_idx;
    wire [VW-1:0]    w_v_idx  = b_v_idx;

    wire [NB-1:0] W_MSHRS = NB'({M{1'b1}});
    wire [NB-1:0] W_VICS  = NB'({V{1'b1}}) << M;
    wire [NB-1:0] W_RSB   = NB'(1) << B_RS;
    // the looked-up write slot's state; the write slots that own an
    // overlapping range: against a read-table end-point access, and against
    // the looked-up write slot's own range (its own bit is 0)
    wire     w_lk_ws_walk = (r_ws_st[r_lk_ws] == W_WALK);
    wire [WS-1:0] w_ows_rt = w_ws_own & r_c_ovws_rt;
    wire [WS-1:0] w_ows_ws = w_ws_own & r_c_ovws_ws;
    wire [NB-1:0] W_OWS_RT = NB'(w_ows_rt) << B_WS;
    wire [NB-1:0] W_OWS_WS = NB'(w_ows_ws) << B_WS;
    // G2 (ISSUE-001): the waiting write slots a read's way reservation in
    // this set (w_wpb_set) or its taking a victim entry (w_wpb_vic) would
    // re-block; a walking slot's claim (w_wpw) guards victim entries only
    logic [WS-1:0] w_wpb_vic;
    always_comb
        for (int q = 0; q < WS; q++)
            w_wpb_vic[q] = w_wp[q] && |(r_ws_wv[q] & W_VICS);
    wire [WS-1:0] w_wpb_set = w_wpl & r_c_wpset;
    // ... and against a write slot's verdict: the older slots whose victim
    // claim a victim entry taken by this slot (a dirty-victim ALLOC, a walk's
    // dirty line) would re-block (ISSUE-001, W_WALK). Without it a younger
    // write whose lookup is in flight when the entry frees takes it ahead of
    // the claimed walk, once per refill of its slot. Only older claims hold
    // a write back: the oldest never waits on a younger one, so the wait
    // ends at the older slot's next verdict, which waits on no W_LOOK slot.
    logic [WS-1:0] w_wpb_old;
    always_comb
        for (int q = 0; q < WS; q++)
            w_wpb_old[q] = w_wpb_vic[q]
                        && (f_ws_age(WSW'(q), r_wb) < f_ws_age(r_lk_ws, r_wb));
    wire w_ws_vblk = (r_lk_kind == K_WS) && |w_wpb_old;
    // ... and the read slot's victim claim, against every other lookup
    wire w_rs_vblk = w_rsc && (r_lk_kind != K_RS);
    // a read's allocation: its way always, a victim entry only when dirty
    wire [WS-1:0] w_wpb_rt  = w_wpb_set | (w_wpb_vic & {WS{w_vdirty}});
    // a read taking the read slot: a pass over the slot's range; an
    // end-point read also when the slot waits on victims (its walk takes
    // victim entries)
    wire [WS-1:0] w_wpb_ovl = w_wpl & r_c_ovws_rt;
    wire [WS-1:0] w_wpb_ep  = w_wpb_ovl | w_wpb_vic;

    // the verdict's actions
    typedef enum logic [3:0] {
        A_NONE, A_WAIT, A_HIT, A_ALLOC, A_PASS, A_TAKE_EP,
        A_WALK_CLEAN, A_WALK_DIRTY, A_WALK_NEXT, A_DEFER
    } act_t;
    act_t          w_act;
    logic [NB-1:0] w_wv;
    basalt_cls_t   w_cls;
    logic          w_why_mshr, w_why_vic;   // the wait is for a resource
    always_comb begin
        w_act = A_NONE;
        w_wv  = '0;
        w_why_mshr = 1'b0;
        w_why_vic  = 1'b0;
        w_cls = r_c_cls;
        if (r_lk_c) begin
            if (((r_lk_kind == K_WS) && w_lk_ws_walk) || (r_lk_kind == K_RS)) begin
                // a walk step
                if (|w_own) begin
                    w_act = A_WAIT; w_wv = w_own;
                end else if (w_hit && w_hdirty) begin
                    if (w_v_free && !w_ws_vblk && !w_rs_vblk) begin
                        w_act = A_WALK_DIRTY; w_wv = NB'(1) << (M + int'(w_v_idx));
                    end else if (w_v_free && w_ws_vblk) begin
                        w_act = A_WAIT; w_wv = NB'(w_wpb_old) << B_WP;
                    end else if (w_v_free) begin
                        // the read slot's claim: wait for its verdict (it
                        // takes the next pick)
                        w_act = A_WAIT; w_wv = W_VICS;
                    end else begin
                        w_act = A_WAIT; w_wv = W_VICS; w_why_vic = 1'b1;
                    end
                end else if (w_hit) begin
                    w_act = A_WALK_CLEAN;
                end else begin
                    w_act = A_WALK_NEXT;
                end
            end else if (w_cls == BASALT_CL_EP) begin
                // take the slot for the end-point walk
                if (r_lk_kind == K_RT) begin
                    if (w_rs_own) begin
                        w_act = A_WAIT; w_wv = W_RSB;
                    end else if (|w_ows_rt) begin
                        w_act = A_WAIT;
                        w_wv  = W_OWS_RT;
                    end else if (|w_wpb_ep) begin
                        w_act = A_WAIT; w_wv = NB'(w_wpb_ep) << B_WP;
                    end else begin
                        w_act = A_TAKE_EP;
                    end
                end else begin
                    if (w_rs_own && r_c_ovws_rs) begin
                        w_act = A_WAIT; w_wv = W_RSB;
                    end else if (|w_ows_ws) begin
                        w_act = A_WAIT; w_wv = W_OWS_WS;
                    end else begin
                        w_act = A_TAKE_EP;
                    end
                end
            end else if (|w_own) begin
                w_act = A_WAIT; w_wv = w_own;
            end else if (w_hit) begin
                w_act = A_HIT;
            end else if ((r_lk_kind == K_WS) && !r_c_lastin) begin
                // an early lookup that missed: alloc or pass waits for the strobes
                w_act = A_DEFER;
            end else if (w_cls == BASALT_CL_LINE) begin
                if ((r_lk_kind == K_RT) && !w_m_free) begin
                    w_act = A_WAIT; w_wv = W_MSHRS; w_why_mshr = 1'b1;
                end else if (w_noway) begin
                    w_act = A_WAIT; w_wv = w_resown;
                end else if (w_vdirty && !w_v_free) begin
                    w_act = A_WAIT; w_wv = W_VICS; w_why_vic = 1'b1;
                end else if (w_vdirty && w_rs_vblk) begin
                    w_act = A_WAIT; w_wv = W_VICS;
                end else if (w_vdirty && w_ws_vblk) begin
                    w_act = A_WAIT; w_wv = NB'(w_wpb_old) << B_WP;
                end else if ((r_lk_kind == K_RT) && |w_wpb_rt) begin
                    w_act = A_WAIT; w_wv = NB'(w_wpb_rt) << B_WP;
                end else begin
                    w_act = A_ALLOC;
                end
            end else begin
                if ((r_lk_kind == K_RT) && w_rs_own) begin
                    w_act = A_WAIT; w_wv = W_RSB;
                end else if ((r_lk_kind == K_RT) && |w_wpb_ovl) begin
                    w_act = A_WAIT; w_wv = NB'(w_wpb_ovl) << B_WP;
                end else begin
                    w_act = A_PASS;
                end
            end
        end
    end

    wire w_rt_b = r_lk_c && (r_lk_kind == K_RT);
    wire w_ws_b = r_lk_c && (r_lk_kind == K_WS);
    wire w_rs_b = r_lk_c && (r_lk_kind == K_RS);
    wire w_walk_adv = (w_act == A_WALK_CLEAN) || (w_act == A_WALK_NEXT);
    wire w_rt_alloc = w_rt_b && (w_act == A_ALLOC);
    wire w_ws_alloc = w_ws_b && (w_act == A_ALLOC);
    wire w_rsv      = ((w_act == A_ALLOC) && w_vdirty) || (w_act == A_WALK_DIRTY);

    // read-table verdict
    assign vd_valid = w_rt_b && (w_act != A_NONE);
    assign vd_entry = r_lk_e;
    assign vd_wv    = w_wv;
    assign vd_set   = S;
    assign vd_way   = w_hway;
    always_comb begin
        case (w_act)
            A_HIT:              vd_kind = BASALT_RV_HIT;
            A_ALLOC:            vd_kind = BASALT_RV_FILL;
            A_PASS, A_TAKE_EP:  vd_kind = BASALT_RV_PASS;
            default:            vd_kind = BASALT_RV_WAIT;
        endcase
    end

    // victim reservation
    assign rsv_valid = w_rsv;
    assign rsv_idx   = w_v_idx;
    assign rsv_line  = (w_act == A_WALK_DIRTY) ? r_lk_line : {r_c_tags[w_vw], S};
    assign rsv_set   = S;
    assign rsv_way   = (w_act == A_WALK_DIRTY) ? w_hway : w_vw;

    // tag write: the reset sweep, an errored fill's invalidation, a verdict.
    // Registered (basalt ISSUE-004): the verdict's write enables reached the
    // eight tag RAMs' WE in 15 levels, 80% route, and missed 75 MHz on the
    // Artix-7 -1 by up to 0.34 ns under the default flow. The write lands
    // the cycle after its verdict; no pick is taken in that cycle (w_tw_pend
    // in w_pick_slot), because the tag RAM reads the old entry when a read
    // and a write of the same set meet. Nothing else reads the tags.
    logic [WAYS-1:0]  w_tw_mask;
    logic [SET_W-1:0] w_tw_set;
    logic             w_tw_valid, w_tw_dirty;
    always_comb begin
        w_tw_mask  = '0;
        w_tw_set   = S;
        w_tw_valid = 1'b0;
        w_tw_dirty = 1'b0;
        if (!r_init_done) begin
            w_tw_mask = '1;
            w_tw_set  = r_init_set;
        end else if (w_do_inv) begin
            w_tw_mask = WAYS'(1) << r_m_way[w_inv_m];
            w_tw_set  = r_m_set[w_inv_m];
        end else begin
            case (w_act)
                A_HIT: if (w_ws_b) begin               // a write hit: Dirty
                    w_tw_mask  = WAYS'(1) << w_hway;
                    w_tw_valid = 1'b1;
                    w_tw_dirty = 1'b1;
                end
                A_ALLOC: begin                           // the new line, owned
                    w_tw_mask  = WAYS'(1) << w_vw;
                    w_tw_valid = 1'b1;
                    w_tw_dirty = w_ws_b;
                end
                A_WALK_CLEAN, A_WALK_DIRTY:              // evicted
                    w_tw_mask  = WAYS'(1) << w_hway;
                default: ;
            endcase
        end
    end
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            tg_wr_mask  <= '0;
            tg_wr_set   <= '0;
            tg_wr_valid <= 1'b0;
            tg_wr_dirty <= 1'b0;
            tg_wr_tag   <= '0;
        end else begin
            tg_wr_mask  <= w_tw_mask;
            tg_wr_set   <= w_tw_set;
            tg_wr_valid <= w_tw_valid;
            tg_wr_dirty <= w_tw_dirty;
            tg_wr_tag   <= T;
        end
    )

    // The replacement update, one cycle after its verdict (basalt ISSUE-003:
    // verdict -> rank read-modify-write in the same cycle ended the worst
    // path at 75 MHz). Safe: the next lookup's pick is that cycle and its
    // victim read is the cycle after, so it reads the updated ranks.
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_ru_req <= 1'b0;
            r_ru_upd <= 1'b0;
            r_ru_hit <= 1'b0;
            r_ru_way <= '0;
            r_ru_set <= '0;
        end else begin
            r_ru_req <= (w_act == A_ALLOC);
            r_ru_upd <= (w_act == A_ALLOC);
            r_ru_hit <= (w_act == A_HIT);
            r_ru_way <= (w_act == A_ALLOC) ? w_vw : w_hway;
            r_ru_set <= S;
        end
    )
    assign repl_req     = r_ru_req;
    assign repl_update  = r_ru_upd;
    assign repl_hit     = r_ru_hit;
    assign repl_hit_way = r_ru_way;

    // ==================================================================
    // Memory AR: the fills whose victim job is done, and the read slot
    // ==================================================================
    logic          r_ar_vld, r_ar_pass;
    logic [MW-1:0] r_ar_m;
    logic [MW:0]   r_ar_ptr;           // round robin over M fills + the slot
    logic          w_arc_vld, w_arc_pass;
    logic [MW-1:0] w_arc_m;

    // ------------------------------------------------------------------
    // The speculative AR (SPEC_EN; basalt TASK-006). At a read-table pick of
    // a whole-line (LINE class) read, reserve a free MSHR and send its AR
    // the next cycle, two cycles before the verdict. The verdict adopts it
    // on a miss that allocates (A_ALLOC), and otherwise drops it (its beats
    // are discarded). Only with the stale-data gate open: no victim entry
    // busy (an entry is busy to its memory BRESP) and no write slot with a
    // write bound for memory (W_ISSUE, W_MEMB). Every write that reaches
    // memory after this AR is then decided after this lookup's verdict, so
    // it is younger than the read; a line still held in basalt hits, and the
    // read is dropped.
    // ------------------------------------------------------------------
    logic          w_sp_go;
    logic [MW-1:0] w_sp_m;
    logic          w_sp_learn;
    generate if (SPEC_EN != 0) begin : g_spec
        logic          w_gate, w_pk_free;
        logic [MW-1:0] w_pk_m;
        logic [3:0]    r_sp_hist;          // the last four read verdicts, 1 = miss
        // ... 1 = a miss whose victim needed a job (dirty or fenced way).
        // There the adopted read's burst is skipped and its AR waits for
        // it, so a pass of dirty victims is slower speculating than not
        // (TASK-006 board, rd1): mode 1 holds off while any is in view.
        logic [3:0]    r_sp_vhist;
        // Forward progress: a read-table entry whose speculating lookup was
        // told to wait (an owner, no way, or no MSHR once its dirty victim
        // ruled the reserved one out) does not speculate again until its
        // lookup completes. Its retry is the plain path, so it progresses as
        // it would without speculation; otherwise a single-MSHR basalt
        // livelocks (reserve, drop, wait for the drop, reserve again).
        logic [NR-1:0] r_sp_tried;
        `ALWAYS_FF_RST(clk, rst_n,
            if (`RST_ASSERTED(rst_n)) begin
                r_sp_hist  <= '0;
                r_sp_vhist <= '0;
                r_sp_tried <= '0;
            end else begin
                if (w_sp_learn) begin
                    r_sp_hist  <= {r_sp_hist[2:0],  (w_act == A_ALLOC)};
                    r_sp_vhist <= {r_sp_vhist[2:0], (w_act == A_ALLOC) && !w_m_vd0};
                end
                if (w_rt_b)
                    r_sp_tried[r_lk_e] <= (w_act == A_WAIT) && (w_lk_sp || r_sp_tried[r_lk_e]);
            end
        )
        always_comb begin
            w_gate = !(|vic_busy_i);
            for (int q = 0; q < WS; q++)
                if ((r_ws_st[q] == W_ISSUE) || (r_ws_st[q] == W_MEMB)) w_gate = 1'b0;
            w_pk_free = 1'b0; w_pk_m = '0;
            for (int m = M - 1; m >= 0; m--)
                if (!r_m_busy[m]) begin w_pk_free = 1'b1; w_pk_m = MW'(m); end
        end
        wire w_mode_on = (cfg_spec_mode_i == 2'd2)
                      || ((cfg_spec_mode_i != 2'd0) && (|r_sp_hist)
                          && (cfg_spec_mode_i[1] || !(|r_sp_vhist)));
        assign w_sp_go = w_pick && (w_pick_kind == K_RT) && (e_cls_i[w_rt_e] == BASALT_CL_LINE)
                      && !r_sp_tried[w_rt_e] && w_mode_on && w_gate && w_pk_free && !r_ar_vld;
        assign w_sp_m  = w_pk_m;
    end else begin : g_nospec
        assign w_sp_go = 1'b0;
        assign w_sp_m  = '0;
        /* verilator lint_off UNUSEDSIGNAL */
        wire w_unused_sp = (|cfg_spec_mode_i) ^ w_sp_learn;
        /* verilator lint_on UNUSEDSIGNAL */
    end endgenerate
    // the verdict of a lookup that speculated: adopted on an A_ALLOC (its
    // burst skipped when the victim needs a job), else dropped
    wire w_sp_res   = w_rt_b && w_lk_sp;
    wire w_sp_adopt = w_rt_alloc && w_lk_sp;
    wire w_sp_drop  = w_sp_res && !w_rt_alloc;
    // the read verdicts the predictor learns from (LINE class hit or miss)
    assign w_sp_learn = w_rt_b && (r_c_cls == BASALT_CL_LINE)
                     && ((w_act == A_HIT) || (w_act == A_ALLOC));
    always_comb begin
        logic          lo_v, hi_v;
        logic [MW:0]   lo_i, hi_i, sel;
        lo_v = 1'b0; hi_v = 1'b0; lo_i = '0; hi_i = '0;
        for (int c = M; c >= 0; c--) begin
            logic el;
            // a fill is a candidate once its victim job is done, or in its
            // own verdict cycle when the victim is clean and the way is not
            // fenced (TASK-005: the AR leaves a cycle after the verdict)
            // (an adopted speculative read's AR left at its pick)
            el = (c == M) ? (r_rs_st == R_ISSUE)
                          : ((r_m_busy[c] && r_m_vd[c] && !r_m_ar[c] && !r_m_inv[c] && !w_m_skip[c])
                             || (w_rt_alloc && !w_sp_adopt && (MW'(c) == w_m_idx) && w_m_vde));
            if (el) begin
                lo_v = 1'b1; lo_i = (MW+1)'(c);
                if ((MW+1)'(c) >= r_ar_ptr) begin
                    hi_v = 1'b1; hi_i = (MW+1)'(c);
                end
            end
        end
        sel        = hi_v ? hi_i : lo_i;
        // a speculative AR takes the register first (it is one cycle old)
        w_arc_vld  = lo_v && !r_ar_vld && !w_sp_go;
        w_arc_pass = (32'(sel) == M);
        w_arc_m    = sel[MW-1:0];
    end

    // the pass-through read's fields come from its read-table entry
    assign m_arvalid  = r_ar_vld;
    assign m_arid     = r_ar_pass ? IW'(M) : IW'(r_ar_m);
    assign m_araddr   = r_ar_pass ? e_addr_i[r_rs_ent] : {r_m_line[r_ar_m], BASALT_OFF_W'(0)};
    assign m_arlen    = r_ar_pass ? e_len_i[r_rs_ent]   : 8'd7;
    assign m_arsize   = r_ar_pass ? e_size_i[r_rs_ent]  : 3'd3;
    assign m_arburst  = r_ar_pass ? e_burst_i[r_rs_ent] : BASALT_BURST_INCR;
    assign m_arlock   = 1'b0;
    assign m_arcache  = r_ar_pass ? e_cache_i[r_rs_ent] : 4'b1111;
    assign m_arprot   = r_ar_pass ? e_prot_i[r_rs_ent]  : 3'b000;
    assign m_arqos    = r_ar_pass ? e_qos_i[r_rs_ent]   : 4'b0000;
    assign m_arregion = r_ar_pass ? e_region_i[r_rs_ent] : 4'b0000;
    assign m_aruser   = r_ar_pass ? e_user_i[r_rs_ent]  : '0;
    assign ev_mem_rd_o = m_arvalid && m_arready;

    // ==================================================================
    // Memory R and the data array's write port
    // ==================================================================
    wire           w_r_fill = m_rvalid && (32'(m_rid) < M);
    wire           w_r_pass = m_rvalid && (32'(m_rid) == M);
    wire [MW-1:0]  w_r_m    = m_rid[MW-1:0];
    wire [1:0]     w_r_resp = (m_rresp == BASALT_RESP_EXOKAY) ? BASALT_RESP_OKAY : m_rresp;

    logic          r_wp_prio;
    logic [3:0]    r_wp_cnt;
    // only the slot whose beats are at the W buffer's head (r_wd) copies.
    // An allocating write that evicted a dirty line follows the victim's
    // copy out of the way beat by beat (basalt TASK-004): a beat is written
    // only once the copy engine read that beat of the way on an earlier
    // cycle, so the copy-out always reads the old data; once the victim is
    // copied (r_ws_vh cleared) every beat may go.
    wire [BW-1:0]  w_ws_beat = f_word(r_ws_addr[r_wd][BASALT_OFF_W-1 -: BW],
                                      f_mask(r_ws_len[r_wd], r_ws_burst[r_wd]), r_ws_k[r_wd]);
    wire           w_ws_vsafe = !r_ws_vh[r_wd] || vic_copied_i[r_ws_vi[r_wd]]
                             || ((vic_rd_e_i == r_ws_vi[r_wd]) && ((BW+1)'(w_ws_beat) < vic_rd_n_i));
    wire           w_ws_wreq = (r_ws_st[r_wd] == W_ARR) && r_ws_go[r_wd] && w_wf_vld && w_ws_vsafe;
    // A speculative read's beat waits while its MSHR is reserved (to the
    // verdict, at most one cycle); a dropped or skipped burst's beats are
    // taken and written nowhere.
    wire           w_r_drop  = w_r_fill && w_m_drop[w_r_m];
    wire           w_r_skip  = w_r_fill && w_m_skip[w_r_m];
    wire           w_r_fok   = w_r_fill && !w_m_drop[w_r_m] && !w_m_sp[w_r_m] && !w_m_skip[w_r_m];
    wire           w_gnt_ws  = w_ws_wreq && (r_wp_prio || !w_r_fok);
    wire           w_gnt_fill = w_r_fok && !w_gnt_ws;
    wire           w_ws_wlast = w_gnt_ws && (8'(r_ws_k[r_wd]) == r_ws_len[r_wd]);

    assign m_rready = w_r_fill ? (w_gnt_fill || w_r_drop || w_r_skip)
                    : w_r_pass ? pass_space_i[r_rs_ent]
                    : 1'b1;
    wire w_fill_hs = w_r_fill && w_gnt_fill;
    wire w_pass_hs = w_r_pass && pass_space_i[r_rs_ent];

    assign mw_valid = w_fill_hs || w_pass_hs;
    assign mw_entry = w_fill_hs ? r_m_ent[w_r_m] : r_rs_ent;
    assign mw_data  = m_rdata;
    assign mw_resp  = w_r_resp;

    assign da_wr_en         = w_gnt_ws || w_fill_hs;
    assign da_wr_way_onehot = WAYS'(1) << (w_gnt_ws ? r_ws_way[r_wd] : r_m_way[w_r_m]);
    assign da_wr_addr       = w_gnt_ws
                            ? {r_ws_set[r_wd], w_ws_beat}
                            : {r_m_set[w_r_m], r_m_beat[w_r_m]};
    assign da_wr_wdata      = w_gnt_ws ? w_wf_data : m_rdata;
    assign da_wr_be         = w_gnt_ws ? w_wf_strb : '1;

    // ==================================================================
    // The write slots' memory side and the BRESP
    // ==================================================================
    // A pass-through write goes out from the slot whose beats are at the
    // head, and only while no other slot has one in flight: the master port
    // takes one write per ID at a time. So at most one slot is in W_MEMB,
    // and memory's BRESP is that slot's. (A younger slot in W_ISSUE waits for
    // the head; it holds nothing.)
    logic           w_pw_free;
    logic [WSW-1:0] w_pw_q;                      // the slot memory's BRESP answers
    always_comb begin
        w_pw_free = 1'b1;
        w_pw_q    = '0;
        for (int q = 0; q < WS; q++)
            if (r_ws_st[q] == W_MEMB) begin
                if (WSW'(q) != r_wd) w_pw_free = 1'b0;
                w_pw_q = WSW'(q);
            end
    end
    assign pw_valid  = (r_ws_st[r_wd] == W_ISSUE) && w_pw_free;
    assign pw_addr   = r_ws_addr[r_wd];
    assign pw_len    = r_ws_len[r_wd];
    assign pw_size   = r_ws_size[r_wd];
    assign pw_burst  = r_ws_burst[r_wd];
    assign pw_cache  = r_ws_cache[r_wd];
    assign pw_prot   = r_ws_prot[r_wd];
    assign pw_qos    = r_ws_qos[r_wd];
    assign pw_region = r_ws_region[r_wd];
    assign pw_user   = r_ws_user[r_wd];
    assign pw_wvalid = (r_ws_st[r_wd] == W_MEMB) && w_wf_vld;
    assign pw_wdata  = w_wf_data;
    assign pw_wstrb  = w_wf_strb;
    assign pw_wlast  = w_wf_last;
    assign w_wf_pop  = w_gnt_ws || (pw_wvalid && pw_wready);
    // the head slot's last beat leaves the buffer: the next slot's are next
    wire   w_wd_done = w_ws_wlast || (pw_wvalid && pw_wready && w_wf_last);

    // B in AW order: the oldest write's, after its event
    assign s_axi_bvalid = (r_ws_st[r_wb] == W_B) && !r_ws_hev[r_wb];
    assign s_axi_bid    = r_ws_id[r_wb];
    assign s_axi_bresp  = r_ws_resp[r_wb];
    assign s_axi_buser  = '0;
    wire   w_b_hs       = s_axi_bvalid && s_axi_bready;

    // events
    assign ev_rd_hit_o    = w_rt_b && (w_act == A_HIT);
    assign ev_rd_miss_o   = w_rt_alloc;
    assign ev_wr_alloc_o  = w_ws_alloc;
    // a write hit's event: at the verdict when the beats were all in, else
    // held (r_ws_hev) until WLAST and sent in a cycle with no verdict, so it
    // never shares ev_line / ev_aux with a lookup's event
    wire w_ws_hit_now = w_ws_b && (w_act == A_HIT) && r_c_lastin;
    // a held event fires once its beats are in; the oldest slot first
    logic [WS-1:0]  w_hev_q;
    logic [WSW-1:0] w_hev_s;
    always_comb begin
        for (int q = 0; q < WS; q++)
            w_hev_q[q] = r_ws_hev[q] && r_w_lastin[q] && !r_lk_c;
        w_hev_s = f_ws_inc(r_wb);
        for (int i = WS - 1; i >= 0; i--) begin
            logic [WSW-1:0] qi;
            qi = (32'(r_wb) + i >= WS) ? WSW'(32'(r_wb) + i - WS) : WSW'(32'(r_wb) + i);
            if (w_hev_q[qi]) w_hev_s = qi;
        end
    end
    wire w_hev_fire   = |w_hev_q;
    wire w_hev_line   = (w_ws_cls[w_hev_s] == BASALT_CL_LINE);
    assign ev_wr_hit_o    = (w_ws_hit_now && (w_cls == BASALT_CL_LINE)) || (w_hev_fire && w_hev_line);
    assign ev_wr_merge_o  = (w_ws_hit_now && (w_cls != BASALT_CL_LINE)) || (w_hev_fire && !w_hev_line);
    assign ev_pass_rd_o   = w_rt_b && ((w_act == A_PASS) || (w_act == A_TAKE_EP));
    assign ev_pass_wr_o   = w_ws_b && ((w_act == A_PASS) || (w_act == A_TAKE_EP));
    assign ev_evict_o     = (w_act == A_WALK_CLEAN) || (w_act == A_WALK_DIRTY);
    assign ev_mshr_full_o = w_why_mshr;
    assign ev_vict_full_o = w_why_vic;
    assign ev_fallback_o  = (w_act == A_ALLOC) && w_fb;
    assign ev_line_o      = w_hev_fire ? r_ws_lo[w_hev_s] : r_lk_line;
    assign ev_aux_o       = (w_act == A_ALLOC) ? 8'(w_m_idx)
                          : w_ws_b     ? (r_ws_len[r_lk_ws] + 8'd1)
                          : w_hev_fire ? (r_ws_len[w_hev_s] + 8'd1) : 8'(r_lk_e);
    assign ev_whole_o     = w_hev_fire ? w_hev_line : (w_cls == BASALT_CL_LINE);
    assign ev_write_o     = w_ws_b || w_hev_fire;
    assign ev_ep_o        = (w_act == A_TAKE_EP);
    assign ev_dirty_o     = (w_act == A_WALK_DIRTY);
    assign ev_fill_o      = m_arvalid && m_arready && !r_ar_pass;
    assign ev_fill_line_o = r_m_line[r_ar_m];
    assign ev_fill_id_o   = 8'(r_ar_m);

    // a write slot's verdict (called inside the state block for slot q)
    task automatic ws_verdict(input int q);
        r_ws_wk[q] <= 1'b0;
        case (w_act)
            A_WAIT, A_WALK_DIRTY: begin
                r_ws_wt[q] <= 1'b1;
                r_ws_wv[q] <= w_wv;
            end
            A_DEFER: begin
                r_ws_try[q] <= 1'b1;
                r_ws_wt[q]  <= 1'b0;     // no claim while it waits on W (ISSUE-001)
            end
            A_HIT, A_ALLOC: begin
                r_ws_st[q]  <= W_ARR;
                r_ws_hev[q] <= !r_c_lastin;
                r_ws_set[q] <= S;
                r_ws_way[q] <= (w_act == A_HIT) ? w_hway : w_vw;
                r_ws_vh[q]  <= (w_act == A_ALLOC) && w_vdirty;
                r_ws_vi[q]  <= w_v_idx;
                // the copy may start at once when no unfinished read-hit job
                // holds the {set, way} (the fence); otherwise W_ARR sets go
                // when it clears. A dirty victim does not hold go: the copy
                // follows the victim's copy-out beat by beat (w_ws_vsafe;
                // basalt TASK-004).
                r_ws_go[q]  <= !f_fence(S, (w_act == A_HIT) ? w_hway : w_vw);
                r_ws_k[q]   <= '0;
            end
            A_PASS: r_ws_st[q] <= W_ISSUE;
            A_TAKE_EP: begin
                r_ws_st[q]  <= W_WALK;
                r_ws_cur[q] <= r_ws_lo[q];
                r_ws_wt[q]  <= 1'b0;
            end
            A_WALK_CLEAN, A_WALK_NEXT: begin
                r_ws_wt[q] <= 1'b0;
                if (r_ws_cur[q] == r_ws_hi[q]) r_ws_st[q]  <= W_ISSUE;
                else                           r_ws_cur[q] <= r_ws_cur[q] + LINE_W'(1);
            end
            default: ;
        endcase
    endtask

    // ==================================================================
    // State
    // ==================================================================
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_init_done <= 1'b0;
            r_init_set  <= '0;
            r_m_busy    <= '0;
            r_m_vh      <= '0;
            r_m_vd      <= '0;
            r_m_ar      <= '0;
            r_m_err     <= '0;
            r_m_inv     <= '0;
            r_m_sp      <= '0;
            r_m_drop    <= '0;
            r_m_skip    <= '0;
            r_m_own     <= '0;
            r_lk_sp     <= 1'b0;
            r_lk_sm     <= '0;
            for (int m = 0; m < M; m++) r_m_beat[m] <= '0;
            for (int q = 0; q < WS; q++) begin
                r_ws_st[q]   <= W_IDLE;
                r_ws_wv[q]   <= '0;
                r_ws_k[q]    <= '0;
                r_ws_resp[q] <= '0;
            end
            r_ws_wt     <= '0;
            r_ws_wk     <= '0;
            r_ws_go     <= '0;
            r_w_lastin  <= '0;
            r_w_allstrb <= '1;
            r_ws_try    <= '0;
            r_ws_hev    <= '0;
            r_wa        <= '0;
            r_ww        <= '0;
            r_wd        <= '0;
            r_wb        <= '0;
            r_rs_st     <= R_IDLE;
            r_rs_wt     <= 1'b0;
            r_rs_wk     <= 1'b0;
            r_rs_wv     <= '0;
            r_rs_vc     <= 1'b0;
            r_rt_ptr    <= '0;
            r_rt_ovt    <= '0;
            r_lk_b      <= 1'b0;
            r_lk_c      <= 1'b0;
            r_lk_kind   <= K_RT;
            r_lk_ws     <= '0;
            r_lk_e      <= '0;
            r_lk_turn   <= '0;
            r_ar_vld    <= 1'b0;
            r_ar_pass   <= 1'b0;
            r_ar_m      <= '0;
            r_ar_ptr    <= '0;
            r_wp_prio   <= 1'b0;
            r_wp_cnt    <= '0;
        end else begin
            // reset sweep
            if (!r_init_done) begin
                r_init_set <= r_init_set + SET_W'(1);
                if (r_init_set == SET_W'(SETS - 1)) r_init_done <= 1'b1;
            end

            // ----- the pick -----
            r_lk_b <= w_pick;
            r_lk_c <= r_lk_b;
            if (w_pick) begin
                r_lk_sp   <= w_sp_go;
                r_lk_sm   <= w_sp_m;
                r_lk_kind <= w_pick_kind;
                r_lk_ws   <= w_ws_q;
                r_lk_e    <= w_rt_e;
                r_lk_turn <= (w_pick_kind == K_RS) ? 2'd0 : 2'(w_pick_kind) + 2'd1;
                if (w_pick_kind == K_RT) begin
                    if (w_rt_th) begin
                        r_rt_ptr <= (32'(w_rt_e) == NR - 1) ? '0 : w_rt_e + EW'(1);
                        r_rt_ovt <= '0;
                    end else if (r_rt_ovt != OVTW'(SLOT_PICK_T)) begin
                        r_rt_ovt <= r_rt_ovt + OVTW'(1);
                    end
                end
            end
            if (w_do_inv) begin
                r_m_inv[w_inv_m]  <= 1'b0;
                r_m_busy[w_inv_m] <= 1'b0;
                r_m_own[w_inv_m]  <= 1'b0;
            end

            // ----- MSHR allocation and vic_done -----
            // vic_done once the victim is copied, or (TASK-007) once the
            // copy engine has presented its beat 0: beat k then went out by
            // a cycle ago + k, and the AR, offered from the next cycle,
            // brings beat k to the write port two cycles after that + k
            for (int m = 0; m < M; m++)
                if (w_m_own[m] && !r_m_vd[m]
                        && (!r_m_vh[m] || vic_copied_i[r_m_vi[m]]
                            || ((vic_rd_e_i == r_m_vi[m]) && (vic_rd_n_i != '0)))
                        && !f_fence(r_m_set[m], r_m_way[m]))
                    r_m_vd[m] <= 1'b1;
            if (w_rt_alloc) begin
                r_m_busy[w_m_idx] <= 1'b1;
                r_m_vh[w_m_idx]   <= w_vdirty;
                r_m_vd[w_m_idx]   <= w_sp_adopt ? w_m_vd0 : w_m_vde;
                // an adopted read's AR is out; with a victim job its burst is
                // skipped and the AR issued again after the job
                r_m_ar[w_m_idx]   <= w_sp_adopt && w_m_vd0;
                r_m_skip[w_m_idx] <= w_sp_adopt && !w_m_vd0;
                r_m_sp[w_m_idx]   <= 1'b0;
                r_m_own[w_m_idx]  <= 1'b1;
                r_m_err[w_m_idx]  <= 1'b0;
                r_m_inv[w_m_idx]  <= 1'b0;
                r_m_beat[w_m_idx] <= '0;
            end

            // ----- speculation (SPEC_EN) -----
            if (w_sp_drop) begin
                r_m_sp[r_lk_sm]   <= 1'b0;
                r_m_drop[r_lk_sm] <= 1'b1;
            end
            if (w_sp_go) begin
                r_m_busy[w_sp_m] <= 1'b1;
                r_m_sp[w_sp_m]   <= 1'b1;
                r_m_drop[w_sp_m] <= 1'b0;
                r_m_vh[w_sp_m]   <= 1'b0;
                r_m_vd[w_sp_m]   <= 1'b0;
                r_m_ar[w_sp_m]   <= 1'b1;
                r_m_err[w_sp_m]  <= 1'b0;
                r_m_inv[w_sp_m]  <= 1'b0;
                r_m_beat[w_sp_m] <= '0;
                r_m_own[w_sp_m]  <= 1'b0;
                r_m_skip[w_sp_m] <= 1'b0;
            end
            // a skipped burst: its beats taken, the MSHR's fill to follow
            if (w_r_skip && m_rlast) r_m_skip[w_r_m] <= 1'b0;
            // a dropped read's beats: counted (r_m_beat is the beats taken),
            // written nowhere; RLAST frees the MSHR
            if (w_r_drop) begin
                r_m_beat[w_r_m] <= r_m_beat[w_r_m] + BW'(1);
                if (m_rlast) begin
                    r_m_busy[w_r_m] <= 1'b0;
                    r_m_drop[w_r_m] <= 1'b0;
                end
            end

            // ----- memory AR -----
            if (r_ar_vld && m_arready)
                r_ar_vld <= 1'b0;
            if (w_sp_go) begin
                r_ar_vld  <= 1'b1;
                r_ar_pass <= 1'b0;
                r_ar_m    <= w_sp_m;
            end
            if (w_arc_vld) begin
                r_ar_vld  <= 1'b1;
                r_ar_pass <= w_arc_pass;
                r_ar_m    <= w_arc_m;
                r_ar_ptr  <= w_arc_pass ? '0 : (MW+1)'(w_arc_m) + (MW+1)'(1);
                if (w_arc_pass) r_rs_st <= R_DATA;
                else            r_m_ar[w_arc_m] <= 1'b1;
            end

            // ----- fill beats -----
            if (w_fill_hs) begin
                r_m_beat[w_r_m] <= r_m_beat[w_r_m] + BW'(1);
                if (m_rlast) begin
                    if (r_m_err[w_r_m] || w_r_resp[1]) r_m_inv[w_r_m]  <= 1'b1;
                    else begin
                        r_m_busy[w_r_m] <= 1'b0;
                        r_m_own[w_r_m]  <= 1'b0;
                    end
                end else if (w_r_resp[1]) begin
                    r_m_err[w_r_m] <= 1'b1;
                end
            end

            // ----- the write port's bound -----
            if (w_ws_wlast) begin
                r_wp_prio <= 1'b0;
                r_wp_cnt  <= '0;
            end else if (w_ws_wreq && w_gnt_fill) begin
                if (32'(r_wp_cnt) == 7) r_wp_prio <= 1'b1;
                else                    r_wp_cnt  <= r_wp_cnt + 4'd1;
            end

            // ----- the write slots -----
            if (w_hev_fire) r_ws_hev[w_hev_s] <= 1'b0;
            if (w_w_hs) begin
                r_w_lastin[r_ww]  <= s_axi_wlast;
                r_w_allstrb[r_ww] <= r_w_allstrb[r_ww] && (&s_axi_wstrb);
                if (s_axi_wlast) r_ww <= f_ws_inc(r_ww);
            end
            if (w_aw_hs)   r_wa <= f_ws_inc(r_wa);
            if (w_wd_done) r_wd <= f_ws_inc(r_wd);
            if (w_b_hs)    r_wb <= f_ws_inc(r_wb);
            for (int q = 0; q < WS; q++)
                if (r_ws_wt[q] && |(r_ws_wv[q] & ~w_busy)) r_ws_wk[q] <= 1'b1;
            for (int q = 0; q < WS; q++) begin
                case (r_ws_st[q])
                    W_IDLE: if (w_aw_hs && (r_wa == WSW'(q))) begin
                        r_ws_st[q]     <= W_LOOK;
                        r_ws_wt[q]     <= 1'b0;
                        r_ws_wk[q]     <= 1'b0;
                        r_ws_try[q]    <= 1'b0;
                        r_w_lastin[q]  <= 1'b0;
                        r_w_allstrb[q] <= 1'b1;
                    end
                    // (no comma list: this block is a macro argument)
                    W_LOOK: if (w_ws_b && (r_lk_ws == WSW'(q))) ws_verdict(q);
                    W_WALK: if (w_ws_b && (r_lk_ws == WSW'(q))) ws_verdict(q);
                    W_ARR: begin
                        if (!r_ws_go[q] && !f_fence(r_ws_set[q], r_ws_way[q]))
                            r_ws_go[q] <= 1'b1;
                        // the victim copied: drop the hold, so a later
                        // re-reservation of the entry cannot stall this write
                        if (r_ws_vh[q] && vic_copied_i[r_ws_vi[q]])
                            r_ws_vh[q] <= 1'b0;
                        if (w_gnt_ws && (r_wd == WSW'(q))) begin
                            r_ws_k[q] <= r_ws_k[q] + BW'(1);
                            if (w_ws_wlast) begin
                                r_ws_st[q]   <= W_B;
                                r_ws_resp[q] <= BASALT_RESP_OKAY;
                            end
                        end
                    end
                    W_ISSUE: if (pw_take && (r_wd == WSW'(q))) r_ws_st[q] <= W_MEMB;
                    W_MEMB: if (pw_bvalid && (w_pw_q == WSW'(q))) begin
                        r_ws_st[q]   <= W_B;
                        r_ws_resp[q] <= pw_bresp;
                    end
                    default: if (w_b_hs && (r_wb == WSW'(q))) r_ws_st[q] <= W_IDLE;   // W_B
                endcase
            end

            // ----- the read slot -----
            if (r_rs_wt && |(r_rs_wv & ~w_busy & W_NOWP)) r_rs_wk <= 1'b1;
            if (w_rt_b && ((w_act == A_PASS) || (w_act == A_TAKE_EP))) begin
                r_rs_st  <= (w_act == A_PASS) ? R_ISSUE : R_WALK;
                r_rs_ent <= r_lk_e;
                r_rs_wt  <= 1'b0;
                r_rs_wk  <= 1'b0;
                r_rs_vc  <= 1'b0;
                if (w_act == A_PASS) begin
                    r_rs_lo  <= r_lk_line;
                    r_rs_hi  <= r_lk_line;
                end else begin
                    r_rs_lo  <= e_lo_i[r_lk_e];
                    r_rs_hi  <= e_hi_i[r_lk_e];
                    r_rs_cur <= e_lo_i[r_lk_e];
                end
            end
            if (w_rs_b) begin
                r_rs_wk <= 1'b0;
                r_rs_vc <= w_why_vic;
                if ((w_act == A_WAIT) || (w_act == A_WALK_DIRTY)) begin
                    r_rs_wt <= 1'b1;
                    r_rs_wv <= w_wv;
                end else if (w_walk_adv) begin
                    r_rs_wt <= 1'b0;
                    if (r_rs_cur == r_rs_hi) r_rs_st  <= R_ISSUE;
                    else                     r_rs_cur <= r_rs_cur + LINE_W'(1);
                end
            end
            if (w_pass_hs && m_rlast)
                r_rs_st <= R_IDLE;
        end
    )

    // fields without reset: written before they are read
    always_ff @(posedge clk) begin
        if (w_pick)
            r_lk_line <= w_pick_line;
        if (w_sp_go)
            r_m_line[w_sp_m] <= w_pick_line;
        if (w_rt_alloc) begin
            r_m_line[w_m_idx] <= r_lk_line;
            r_m_set[w_m_idx]  <= S;
            r_m_way[w_m_idx]  <= w_vw;
            r_m_ent[w_m_idx]  <= r_lk_e;
            r_m_vi[w_m_idx]   <= w_v_idx;
        end
        if (w_aw_hs) begin
            r_ws_id[r_wa]     <= s_axi_awid;
            r_ws_addr[r_wa]   <= s_axi_awaddr;
            r_ws_len[r_wa]    <= s_axi_awlen;
            r_ws_size[r_wa]   <= s_axi_awsize;
            r_ws_burst[r_wa]  <= s_axi_awburst;
            r_ws_cache[r_wa]  <= s_axi_awcache;
            r_ws_prot[r_wa]   <= s_axi_awprot;
            r_ws_qos[r_wa]    <= s_axi_awqos;
            r_ws_region[r_wa] <= s_axi_awregion;
            r_ws_user[r_wa]   <= s_axi_awuser;
            r_ws_ep[r_wa]     <= !(f_regular(s_axi_awaddr[BASALT_OFF_W-1:0], s_axi_awlen,
                                             s_axi_awsize, s_axi_awburst) && s_axi_awcache[1]);
            r_ws_whole[r_wa]  <= f_whole(s_axi_awaddr[BASALT_OFF_W-1:0], s_axi_awlen,
                                         s_axi_awsize, s_axi_awburst);
            {r_ws_lo[r_wa], r_ws_hi[r_wa]} <= f_span(s_axi_awaddr, s_axi_awlen, s_axi_awsize, s_axi_awburst);
        end
    end


    // AxLOCK is dropped (MAS 3.2); W USER is not carried
    /* verilator lint_off UNUSEDSIGNAL */
    wire w_unused = s_axi_awlock ^ (|s_axi_wuser) ^ (|r_m_vh) ^ m_rlast;
    /* verilator lint_on UNUSEDSIGNAL */

endmodule : basalt_ctrl

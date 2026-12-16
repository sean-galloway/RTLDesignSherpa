// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: basalt_rtab
// Purpose: basalt's read side above the lookup (MAS 2.1, 2.3, 2.5, as
//   built): the AR skid, the read table (one entry per accepted read, the
//   park list and the ID-order table in one), each entry's line buffers,
//   the hit engine on data-array port A, and the upstream R pick.
//
// Documentation: projects/components/cache-ip/basalt-wb-l2/docs/basalt_mas/ch02_blocks/05_fill_return.md
// Subsystem: basalt (cache-ip)
//
// Author: sean galloway
// Created: 2026-12-02
//==============================================================================
// Module: basalt_rtab
//==============================================================================
// Description:
//   An AR leaves the skid into a free entry when no live entry carries its
//   ID (T3: one read per ID in flight, so per-ID order needs no reorder
//   buffer). The entry is classified once (basalt_pkg) and offered to the
//   lookup through elig_o. The lookup answers with a verdict:
//     WAIT  park: the entry is offered again once a bit of its wait vector
//           is clear in busy_i (an owner retired, a resource freed), and
//           stays offered until its next verdict even if a new owner
//           takes that bit first (r_wk, the sticky wake)
//     HIT   a hit job: the hit engine reads the entry's beats from port A,
//           in beat order, into the entry's hit buffer
//     FILL  an MSHR fills the line; its beats arrive on mw_* in line order
//           into the entry's memory buffer (always forwarded)
//     PASS  the pass-through read slot; its beats arrive on mw_* in beat
//           order into the entry's memory buffer, used as an 8-beat ring
//   Every source of upstream R data lands in the entry's own buffer first,
//   so neither port A nor memory's R channel waits on s_axi_rready (T6),
//   except a pass-through read longer than 8 beats, which can fill its
//   ring (pass_space_o low): a recorded v1 limit, Device and odd-shape
//   bursts only.
//   The R pick stays with one read while its next beat is in, and
//   otherwise moves to any read whose next beat is in (AXI4 read
//   interleaving across IDs), so no read waits on another's beats. The pick
//   and the buffer read are two stages (ISSUE-003): the pick registers the
//   entry and word, and the next cycle reads the buffer into the R skid, so
//   the pick's readiness compares never reach the buffer's address. The
//   entry is freed when its last beat leaves that second stage, so a beat
//   still waiting there on a stalled R skid keeps its buffer.
// Parameters:
//   NR      -- read-table entries (RD_INFLIGHT), >= 2
//   NB      -- width of the owner / resource busy vector (basalt_ctrl)
//   AW, IW, UW, DW -- AXI address, ID, user, data widths (DW = 64)
//   SET_W, WAY_W   -- array geometry
//==============================================================================

`include "reset_defs.svh"

module basalt_rtab
    import basalt_pkg::*;
#(
    parameter int NR    = 12,
    parameter int NB    = 13,
    parameter int AW    = 32,
    parameter int IW    = 8,
    parameter int UW    = 1,
    parameter int DW    = 64,
    parameter int SET_W = 8,
    parameter int WAY_W = 3,
    localparam int EW     = (NR > 1) ? $clog2(NR) : 1,
    localparam int LINE_W = AW - BASALT_OFF_W,
    localparam int BW     = BASALT_BEAT_W
) (
    input  logic                 clk,
    input  logic                 rst_n,

    // upstream AR / R
    input  logic [IW-1:0]        s_axi_arid,
    input  logic [AW-1:0]        s_axi_araddr,
    input  logic [7:0]           s_axi_arlen,
    input  logic [2:0]           s_axi_arsize,
    input  logic [1:0]           s_axi_arburst,
    input  logic                 s_axi_arlock,
    input  logic [3:0]           s_axi_arcache,
    input  logic [2:0]           s_axi_arprot,
    input  logic [3:0]           s_axi_arqos,
    input  logic [3:0]           s_axi_arregion,
    input  logic [UW-1:0]        s_axi_aruser,
    input  logic                 s_axi_arvalid,
    output logic                 s_axi_arready,

    output logic [IW-1:0]        s_axi_rid,
    output logic [DW-1:0]        s_axi_rdata,
    output logic [1:0]           s_axi_rresp,
    output logic                 s_axi_rlast,
    output logic [UW-1:0]        s_axi_ruser,
    output logic                 s_axi_rvalid,
    input  logic                 s_axi_rready,

    input  logic                 en_i,          // the reset sweep is done

    // offer to the lookup
    input  logic [NB-1:0]        busy_i,
    output logic [NR-1:0]        elig_o,
    output logic [AW-1:0]        e_addr_o   [NR],
    output logic [7:0]           e_len_o    [NR],
    output logic [2:0]           e_size_o   [NR],
    output logic [1:0]           e_burst_o  [NR],
    output logic [3:0]           e_cache_o  [NR],
    output logic [2:0]           e_prot_o   [NR],
    output logic [3:0]           e_qos_o    [NR],
    output logic [3:0]           e_region_o [NR],
    output logic [UW-1:0]        e_user_o   [NR],
    output basalt_cls_t          e_cls_o    [NR],
    output logic [LINE_W-1:0]    e_lo_o     [NR],
    output logic [LINE_W-1:0]    e_hi_o     [NR],

    // the lookup's verdict for one entry
    input  logic                 vd_valid,
    input  logic [EW-1:0]        vd_entry,
    input  basalt_rv_t           vd_kind,
    input  logic [NB-1:0]        vd_wv,
    input  logic [SET_W-1:0]     vd_set,
    input  logic [WAY_W-1:0]     vd_way,

    // the fence: hit jobs not yet finished reading port A
    output logic [NR-1:0]        hq_o,
    output logic [SET_W-1:0]     hset_o [NR],
    output logic [WAY_W-1:0]     hway_o [NR],

    // data-array port A (registered read; the way goes with the data cycle)
    output logic [SET_W+BW-1:0]  a_addr,
    output logic [WAY_W-1:0]     a_way,
    input  logic [DW-1:0]        a_rdata,

    // memory beats for an entry (fill or pass-through)
    input  logic                 mw_valid,
    input  logic [EW-1:0]        mw_entry,
    input  logic [DW-1:0]        mw_data,
    input  logic [1:0]           mw_resp,
    output logic [NR-1:0]        pass_space_o,

    // events
    output logic                 ev_r_last_o     // a read's last beat entered the R skid
);

    // ------------------------------------------------------------------
    // AR skid
    // ------------------------------------------------------------------
    localparam int ARW = IW + AW + 8 + 3 + 2 + 1 + 4 + 3 + 4 + 4 + UW;
    logic [ARW-1:0] w_ar_q;
    logic           w_ar_vld, w_ar_pop;
    logic [IW-1:0]  q_id;
    logic [AW-1:0]  q_addr;
    logic [7:0]     q_len;
    logic [2:0]     q_size;
    logic [1:0]     q_burst;
    logic           q_lock;
    logic [3:0]     q_cache, q_qos, q_region;
    logic [2:0]     q_prot;
    logic [UW-1:0]  q_user;

    gaxi_skid_buffer #(.DATA_WIDTH(ARW), .DEPTH(2)) u_ar_skid (
        .axi_aclk   (clk),
        .axi_aresetn(rst_n),
        .wr_valid   (s_axi_arvalid),
        .wr_ready   (s_axi_arready),
        .wr_data    ({s_axi_arid, s_axi_araddr, s_axi_arlen, s_axi_arsize,
                      s_axi_arburst, s_axi_arlock, s_axi_arcache, s_axi_arprot,
                      s_axi_arqos, s_axi_arregion, s_axi_aruser}),
        .count      (),
        .rd_valid   (w_ar_vld),
        .rd_ready   (w_ar_pop),
        .rd_count   (),
        .rd_data    (w_ar_q)
    );
    assign {q_id, q_addr, q_len, q_size, q_burst, q_lock, q_cache, q_prot,
            q_qos, q_region, q_user} = w_ar_q;

    // ------------------------------------------------------------------
    // Entries
    // ------------------------------------------------------------------
    logic [NR-1:0]     r_vld, r_act, r_wt, r_src_hit, r_pass, r_hq, r_hs;
    logic [NR-1:0]     r_done;          // last beat picked; freed when it leaves the read stage
    // the wait cleared (basalt ISSUE-001, the sticky wake): set once any bit
    // the entry waits on clears, held to its next verdict, so a new owner
    // taking that bit before the entry is picked cannot pass it over
    logic [NR-1:0]     r_wk;
    // the read stage (pick + 1): the beat picked last cycle, reading its buffer
    logic              r_s2_v;
    logic [EW-1:0]     r_s2_e;
    logic [BW-1:0]     r_s2_slot;
    logic              r_s2_hit, r_s2_last;
    logic [NB-1:0]     r_wv    [NR];
    logic [IW-1:0]     r_id    [NR];
    logic [AW-1:0]     r_addr  [NR];
    logic [7:0]        r_len   [NR];
    logic [2:0]        r_size  [NR];
    logic [1:0]        r_burst [NR];
    logic [3:0]        r_cache [NR];
    logic [2:0]        r_prot  [NR];
    logic [3:0]        r_qos   [NR];
    logic [3:0]        r_region[NR];
    logic [UW-1:0]     r_user  [NR];
    basalt_cls_t       r_cls   [NR];
    logic [LINE_W-1:0] r_lo    [NR];
    logic [LINE_W-1:0] r_hi    [NR];
    logic [SET_W-1:0]  r_hset  [NR];
    logic [WAY_W-1:0]  r_hway  [NR];
    logic [3:0]        r_hcnt  [NR];    // beats in the hit buffer
    logic [8:0]        r_mcnt  [NR];    // beats in the memory buffer
    logic [8:0]        r_kout  [NR];    // beats sent upstream
    // the line word of the next beat upstream, kept in step with r_kout:
    // r_wd[e] == f_word(start, mask, r_kout[e]) always (the start word at
    // accept, where r_kout is 0; stepped by the entry's own next-word
    // logic on each push). The readiness test and the R data address read
    // it instead of doing the wrap arithmetic after the pick mux, which was
    // on the response table's worst paths at 75 MHz (basalt ISSUE-003).
    logic [BW-1:0]     r_wd    [NR];
    logic [BW-1:0]     w_wd_nxt[NR];

    // the class and the lines touched, from the AR fields
    function automatic basalt_cls_t f_rd_cls(input logic [AW-1:0] addr, input logic [7:0] len,
                                             input logic [2:0] size, input logic [1:0] burst,
                                             input logic [3:0] cache);
        if (f_whole(addr[BASALT_OFF_W-1:0], len, size, burst) && f_wb_alloc(cache))
            return BASALT_CL_LINE;
        if (f_regular(addr[BASALT_OFF_W-1:0], len, size, burst) && cache[1])
            return BASALT_CL_PART;
        return BASALT_CL_EP;
    endfunction


    // accept: a free entry, and no live entry with the head's ID
    logic          w_free_any, w_id_hit;
    logic [EW-1:0] w_free_idx;
    always_comb begin
        w_free_any = 1'b0;
        w_free_idx = '0;
        w_id_hit   = 1'b0;
        for (int e = NR - 1; e >= 0; e--)
            if (!r_vld[e]) begin
                w_free_any = 1'b1;
                w_free_idx = EW'(e);
            end
        for (int e = 0; e < NR; e++)
            if (r_vld[e] && (r_id[e] == q_id))
                w_id_hit = 1'b1;
    end
    assign w_ar_pop = w_ar_vld && w_free_any && !w_id_hit && en_i;

    always_comb begin
        for (int e = 0; e < NR; e++)
            elig_o[e] = r_vld[e] && !r_act[e] && (!r_wt[e] || r_wk[e] || |(r_wv[e] & ~busy_i));
    end

    for (genvar e = 0; e < NR; e++) begin : gen_out
        assign e_addr_o[e]   = r_addr[e];
        assign e_len_o[e]    = r_len[e];
        assign e_size_o[e]   = r_size[e];
        assign e_burst_o[e]  = r_burst[e];
        assign e_cache_o[e]  = r_cache[e];
        assign e_prot_o[e]   = r_prot[e];
        assign e_qos_o[e]    = r_qos[e];
        assign e_region_o[e] = r_region[e];
        assign e_user_o[e]   = r_user[e];
        assign e_cls_o[e]    = r_cls[e];
        assign e_lo_o[e]     = r_lo[e];
        assign e_hi_o[e]     = r_hi[e];
        assign hset_o[e]     = r_hset[e];
        assign hway_o[e]     = r_hway[e];
        // a beat picked but still in the read stage has left r_kout and not
        // yet its ring slot: count it, or memory could refill that slot
        assign pass_space_o[e] = ((r_mcnt[e] - r_kout[e]
                                   + 9'(r_s2_v && (r_s2_e == EW'(e)))) < 9'd8);
    end
    assign hq_o = r_hq;

    // ------------------------------------------------------------------
    // Hit engine: one job at a time on port A, beat k presented at t and
    // captured at t + 1 (the way select rides the capture cycle)
    // ------------------------------------------------------------------
    logic          r_he_act;
    logic [EW-1:0] r_he_e;
    logic [BW-1:0] r_he_k;
    logic          r_he_cap;
    logic [EW-1:0] r_he_cap_e;
    logic [BW-1:0] r_he_cap_k;
    logic          r_he_cap_last;
    logic [EW-1:0] r_he_ptr;

    logic          w_hs_vld;
    logic [EW-1:0] w_hs_e;
    always_comb begin
        // round robin: the first waiting job at or after the pointer
        logic          lo_v, hi_v;
        logic [EW-1:0] lo_i, hi_i;
        lo_v = 1'b0; hi_v = 1'b0; lo_i = '0; hi_i = '0;
        for (int e = NR - 1; e >= 0; e--) begin
            if (r_hq[e] && !r_hs[e]) begin
                lo_v = 1'b1; lo_i = EW'(e);
                if (EW'(e) >= r_he_ptr) begin
                    hi_v = 1'b1; hi_i = EW'(e);
                end
            end
        end
        w_hs_vld = lo_v && !r_he_act;
        w_hs_e   = hi_v ? hi_i : lo_i;
    end

    // the job presenting this cycle: the running one, else the one starting
    wire           w_he_pres   = r_he_act || w_hs_vld;
    wire [EW-1:0]  w_he_pe     = r_he_act ? r_he_e : w_hs_e;
    wire [BW-1:0]  w_he_pk     = r_he_act ? r_he_k : '0;
    wire           w_he_plast  = (8'(w_he_pk) == r_len[w_he_pe]);
    assign a_addr = {r_hset[w_he_pe],
                     f_word(r_addr[w_he_pe][BASALT_OFF_W-1 -: BW],
                            f_mask(r_len[w_he_pe], r_burst[w_he_pe]), w_he_pk)};
    assign a_way  = r_hway[r_he_cap_e];

    // ------------------------------------------------------------------
    // Buffers (distributed RAM: one writer each)
    // ------------------------------------------------------------------
    localparam int BUFS = (1 << EW) * 8;
`ifdef XILINX
    (* ram_style = "distributed" *)
`endif
    logic [DW-1:0]   hram [BUFS];
`ifdef XILINX
    (* ram_style = "distributed" *)
`endif
    logic [DW+1:0]   mram [BUFS];

    always_ff @(posedge clk) begin
        if (r_he_cap)
            hram[{r_he_cap_e, r_he_cap_k}] <= a_rdata;
        if (mw_valid)
            mram[{mw_entry, r_mcnt[mw_entry][BW-1:0]}] <= {mw_resp, mw_data};
    end

    // ------------------------------------------------------------------
    // R pick and the R skid
    // ------------------------------------------------------------------
    logic          r_rp_act;
    logic [EW-1:0] r_rp_e;
    logic [EW-1:0] r_rp_ptr;

    // ready: the entry's next beat (k = r_kout[e], word r_wd[e]) is in
    function automatic logic f_rdy(input logic src_hit, input logic pass,
                                   input logic [8:0] hcnt, input logic [8:0] mcnt,
                                   input logic [8:0] k, input logic [BW-1:0] wd);
        if (src_hit)
            return (hcnt > k);
        if (pass)
            return (mcnt > k);
        return (mcnt > 9'(wd));
    endfunction

    // r_brdy[e] is f_rdy on the entry's registers, held a cycle ahead
    // (basalt ISSUE-004): the next cycle's value is computed from each
    // counter's next value, for both outcomes of this cycle's push, so the
    // pick starts from a flop instead of twelve 9-bit compares (the
    // compares, the priority encode and the push enables were 17-18 levels
    // at 75 MHz on the Artix-7 -1). Only the push select is after the pick.
    // The source bits are this cycle's: a verdict sets them while every
    // count of the entry is 0 and r_kout is 0, so the readiness is 0 under
    // either source; an accept clears the entry.
    logic [NR-1:0] r_brdy, w_brdy_n;

    // each entry's word after its next push, from its own registers
    always_comb begin
        for (int e = 0; e < NR; e++)
            w_wd_nxt[e] = f_word(r_addr[e][BASALT_OFF_W-1 -: BW], f_mask(r_len[e], r_burst[e]),
                                 r_kout[e][BW-1:0] + BW'(1));
    end

    // the pick: stay with the current read while its next beat is in;
    // otherwise the first read at or after the pointer whose next beat is
    // in. Reads on different IDs may interleave (AXI4), and must here: a
    // read held waiting for its beats can never block another's beats, so
    // a pass-through ring that has filled always drains (no pick-induced
    // wait on memory R).
    logic          w_rp_vld;
    logic [EW-1:0] w_rp_e;
    always_comb begin
        logic          lo_v, hi_v;
        logic [EW-1:0] lo_i, hi_i;
        lo_v = 1'b0; hi_v = 1'b0; lo_i = '0; hi_i = '0;
        for (int e = NR - 1; e >= 0; e--) begin
            if (r_vld[e] && r_act[e] && !r_done[e] && r_brdy[e]) begin
                lo_v = 1'b1; lo_i = EW'(e);
                if (EW'(e) >= r_rp_ptr) begin
                    hi_v = 1'b1; hi_i = EW'(e);
                end
            end
        end
        if (r_rp_act && r_brdy[r_rp_e]) begin
            w_rp_vld = 1'b1;
            w_rp_e   = r_rp_e;
        end else begin
            w_rp_vld = lo_v;
            w_rp_e   = hi_v ? hi_i : lo_i;
        end
    end

    localparam int RW = IW + DW + 2 + 1;
    logic          w_rs_ready;
    logic [8:0]    w_k;
    logic          w_s2_rdy, w_push, w_last, w_s2_out;
    logic [BW-1:0] w_slot;
    logic [DW-1:0] w_rdata;
    logic [1:0]    w_rresp;
    // pick stage: the pick only names an entry whose next beat is in
    // (r_brdy, both branches above), so it
    // advances whenever the read stage has room
    assign w_s2_rdy = !r_s2_v || w_rs_ready;
    assign w_s2_out = r_s2_v && w_rs_ready;
    always_comb begin
        w_k    = r_kout[w_rp_e];
        w_push = w_rp_vld && w_s2_rdy;
        w_last = (w_k == 9'(r_len[w_rp_e]));
        if (r_src_hit[w_rp_e] || r_pass[w_rp_e])
            w_slot = w_k[BW-1:0];
        else
            w_slot = r_wd[w_rp_e];
    end
    // read stage: registered address into the buffers, straight into the
    // R skid. This split is the response table's half of ISSUE-003: the
    // pick's readiness compares (CARRY4) and priority encode reached the
    // buffer address and the skid data in 13-14 levels at 75 MHz.
    always_comb begin
        if (r_s2_hit) begin
            w_rdata = hram[{r_s2_e, r_s2_slot}];
            w_rresp = BASALT_RESP_OKAY;
        end else begin
            {w_rresp, w_rdata} = mram[{r_s2_e, r_s2_slot}];
        end
    end
    assign ev_r_last_o = w_s2_out && r_s2_last;

    always_comb begin
        for (int e = 0; e < NR; e++) begin
            logic       pe;
            logic [8:0] hc_n, mc_n;
            pe   = w_push && (w_rp_e == EW'(e));
            hc_n = 9'(r_hcnt[e]) + 9'(r_he_cap && (r_he_cap_e == EW'(e)));
            mc_n = r_mcnt[e] + 9'(mw_valid && (mw_entry == EW'(e)));
            if (w_ar_pop && (w_free_idx == EW'(e)))
                w_brdy_n[e] = 1'b0;
            else if (pe)
                w_brdy_n[e] = f_rdy(r_src_hit[e], r_pass[e], hc_n, mc_n,
                                    r_kout[e] + 9'd1, w_wd_nxt[e]);
            else
                w_brdy_n[e] = f_rdy(r_src_hit[e], r_pass[e], hc_n, mc_n,
                                    r_kout[e], r_wd[e]);
        end
    end

    logic [RW-1:0] w_r_q;
    gaxi_skid_buffer #(.DATA_WIDTH(RW), .DEPTH(2)) u_r_skid (
        .axi_aclk   (clk),
        .axi_aresetn(rst_n),
        .wr_valid   (r_s2_v),
        .wr_ready   (w_rs_ready),
        .wr_data    ({r_id[r_s2_e], w_rdata, w_rresp, r_s2_last}),
        .count      (),
        .rd_valid   (s_axi_rvalid),
        .rd_ready   (s_axi_rready),
        .rd_count   (),
        .rd_data    (w_r_q)
    );
    assign {s_axi_rid, s_axi_rdata, s_axi_rresp, s_axi_rlast} = w_r_q;
    assign s_axi_ruser = '0;

    // ------------------------------------------------------------------
    // State
    // ------------------------------------------------------------------
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_vld         <= '0;
            r_act         <= '0;
            r_done        <= '0;
            r_s2_v        <= 1'b0;
            r_s2_e        <= '0;
            r_s2_slot     <= '0;
            r_s2_hit      <= 1'b0;
            r_s2_last     <= 1'b0;
            r_wt          <= '0;
            r_wk          <= '0;
            r_src_hit     <= '0;
            r_pass        <= '0;
            r_hq          <= '0;
            r_hs          <= '0;
            r_he_act      <= 1'b0;
            r_he_e        <= '0;
            r_he_k        <= '0;
            r_he_cap      <= 1'b0;
            r_he_cap_e    <= '0;
            r_he_cap_k    <= '0;
            r_he_cap_last <= 1'b0;
            r_he_ptr      <= '0;
            r_rp_act      <= 1'b0;
            r_rp_e        <= '0;
            r_rp_ptr      <= '0;
            r_brdy        <= '0;
            for (int e = 0; e < NR; e++) begin
                r_wv[e]   <= '0;
                r_hcnt[e] <= '0;
                r_mcnt[e] <= '0;
                r_kout[e] <= '0;
                r_wd[e]   <= '0;
            end
        end else begin
            for (int e = 0; e < NR; e++)
                if (r_wt[e] && |(r_wv[e] & ~busy_i)) r_wk[e] <= 1'b1;
            // accept
            if (w_ar_pop) begin
                r_vld[w_free_idx]     <= 1'b1;
                r_act[w_free_idx]     <= 1'b0;
                r_done[w_free_idx]    <= 1'b0;
                r_wt[w_free_idx]      <= 1'b0;
                r_wk[w_free_idx]      <= 1'b0;
                r_src_hit[w_free_idx] <= 1'b0;
                r_pass[w_free_idx]    <= 1'b0;
                r_hq[w_free_idx]      <= 1'b0;
                r_hs[w_free_idx]      <= 1'b0;
                r_hcnt[w_free_idx]    <= '0;
                r_mcnt[w_free_idx]    <= '0;
                r_kout[w_free_idx]    <= '0;
                r_wd[w_free_idx]      <= q_addr[BASALT_OFF_W-1 -: BW];   // f_word(start, mask, 0)
            end

            // verdict
            if (vd_valid) begin
                r_wk[vd_entry] <= 1'b0;
                case (vd_kind)
                    BASALT_RV_WAIT: begin
                        r_wt[vd_entry] <= 1'b1;
                        r_wv[vd_entry] <= vd_wv;
                    end
                    BASALT_RV_HIT: begin
                        r_act[vd_entry]     <= 1'b1;
                        r_src_hit[vd_entry] <= 1'b1;
                        r_hq[vd_entry]      <= 1'b1;
                    end
                    BASALT_RV_FILL: begin
                        r_act[vd_entry]     <= 1'b1;
                    end
                    default: begin   // PASS
                        r_act[vd_entry]     <= 1'b1;
                        r_pass[vd_entry]    <= 1'b1;
                    end
                endcase
            end

            // hit engine
            r_he_cap   <= w_he_pres;
            r_he_cap_e <= w_he_pe;
            r_he_cap_k <= w_he_pk;
            r_he_cap_last <= w_he_pres && w_he_plast;
            if (w_hs_vld) begin
                r_hs[w_hs_e] <= 1'b1;
                r_he_ptr     <= (32'(w_hs_e) == NR - 1) ? '0 : w_hs_e + EW'(1);
            end
            if (w_he_pres) begin
                r_he_act <= !w_he_plast;
                r_he_e   <= w_he_pe;
                r_he_k   <= w_he_pk + BW'(1);
            end
            if (r_he_cap) begin
                r_hcnt[r_he_cap_e] <= r_hcnt[r_he_cap_e] + 4'd1;
                if (r_he_cap_last) begin
                    r_hq[r_he_cap_e] <= 1'b0;
                    r_hs[r_he_cap_e] <= 1'b0;
                end
            end

            r_brdy <= w_brdy_n;

            // memory beats
            if (mw_valid)
                r_mcnt[mw_entry] <= r_mcnt[mw_entry] + 9'd1;

            // R pick
            for (int e = 0; e < NR; e++)
                if (w_push && (w_rp_e == EW'(e)))
                    r_wd[e] <= w_wd_nxt[e];
            // read stage: the last beat leaving it frees its entry (before
            // the pick below, which can only name an entry not yet done)
            if (w_s2_out && r_s2_last) begin
                r_vld[r_s2_e]  <= 1'b0;
                r_act[r_s2_e]  <= 1'b0;
                r_done[r_s2_e] <= 1'b0;
            end
            if (w_s2_rdy)
                r_s2_v <= w_rp_vld;
            if (w_push) begin
                r_s2_e    <= w_rp_e;
                r_s2_slot <= w_slot;
                r_s2_hit  <= r_src_hit[w_rp_e];
                r_s2_last <= w_last;
            end
            if (w_push) begin
                r_kout[w_rp_e] <= w_k + 9'd1;
                if (w_last) begin
                    r_rp_act       <= 1'b0;
                    r_done[w_rp_e] <= 1'b1;
                    r_rp_ptr       <= (32'(w_rp_e) == NR - 1) ? '0 : w_rp_e + EW'(1);
                end else begin
                    r_rp_act <= 1'b1;
                    r_rp_e   <= w_rp_e;
                end
            end
        end
    )

    // descriptor capture (no reset: written at accept, read only while live)
    always_ff @(posedge clk) begin
        if (w_ar_pop) begin
            r_id[w_free_idx]     <= q_id;
            r_addr[w_free_idx]   <= q_addr;
            r_len[w_free_idx]    <= q_len;
            r_size[w_free_idx]   <= q_size;
            r_burst[w_free_idx]  <= q_burst;
            r_cache[w_free_idx]  <= q_cache;
            r_prot[w_free_idx]   <= q_prot;
            r_qos[w_free_idx]    <= q_qos;
            r_region[w_free_idx] <= q_region;
            r_user[w_free_idx]   <= q_user;
            r_cls[w_free_idx]    <= f_rd_cls(q_addr, q_len, q_size, q_burst, q_cache);
            {r_lo[w_free_idx], r_hi[w_free_idx]} <= f_span(q_addr, q_len, q_size, q_burst);
        end
        if (vd_valid && (vd_kind == BASALT_RV_HIT)) begin
            r_hset[vd_entry] <= vd_set;
            r_hway[vd_entry] <= vd_way;
        end
    end

    // AxLOCK is dropped: basalt never returns EXOKAY (MAS 3.2)
    /* verilator lint_off UNUSEDSIGNAL */
    wire w_unused = q_lock;
    /* verilator lint_on UNUSEDSIGNAL */

endmodule : basalt_rtab

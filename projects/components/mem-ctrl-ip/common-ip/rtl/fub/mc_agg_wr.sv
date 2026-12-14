// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_agg_wr
// Purpose: The write side of the aggregation CAM (memory-controllers MC-044,
//          common-ip/docs/mc_agg_cam.md sections 2, 3, 5, 6). Sits on AW / W /
//          B in front of the record intake: consecutive same-id sub-burst
//          writes to one DRAM burst are gathered in the entry (ruled Q2): the
//          entry holds the burst's data and strobes, each member's W beats
//          merge in by byte (strobes ORed, the later member's bytes win, in
//          AXI order since members are consecutive same-id writes). The entry
//          leaves as ONE AW plus ONE W burst over the beats its members
//          touched, and the B of that write is repeated once per member, back
//          to back, so every AW gets its own B in AW order (one B per AW).
//
//          What waits (Q1, Q4, Q5): an AW that is INCR, full width or
//          single-beat, inside one burst and not a whole full-width burst,
//          while AGG.enable, AGG.age != 0 and the write store holds older
//          work (backlog_i). Everything else passes through in the same
//          cycle, but never passes an unemitted entry of its own id (that
//          entry is closed and leaves first).
//
//          W order. Host W follows host AW order; the intake's W must follow
//          the AW order it sees. Two small FIFOs keep both:
//            u_wdst  one entry per host AW: absorb into slot s from beat b, or
//                    pass through. A host W beat is routed by its head.
//            u_dsrc  one entry per downstream AW: pass-through (the host's
//                    beats) or slot s (the entry's beats, from flops).
//          An entry is eligible only once every member's W has landed, so a
//          slot at the u_dsrc head always has its data; a pass-through head
//          waits for its own host beats, which are next in host order.
//          B: u_bq holds (members - 1) per downstream AW, in downstream AW
//          order, which is the order B returns (the B release queue).
//
// Parameters:
//   - NUM_ENTRIES: slots (PRD range 2..8, 4); AGEW: AGG.age width
//   - AXI_*: widths; AXI_BEATS_PER_BURST: AXI beats per DRAM burst
//   - BQ_DEPTH: downstream AWs awaiting B (covers the B release queue)
//
// Documentation: common-ip/docs/mc_agg_cam.md
`timescale 1ns / 1ps

`include "reset_defs.svh"
`include "fifo_defs.svh"

module mc_agg_wr #(
    parameter int NUM_ENTRIES         = 4,
    parameter int AXI_ID_WIDTH        = 8,
    parameter int AXI_ADDR_WIDTH      = 32,
    parameter int AXI_DATA_WIDTH      = 64,
    parameter int AXI_USER_WIDTH      = 1,
    parameter int AXI_BEATS_PER_BURST = 2,
    parameter int AGEW                = 6,
    parameter int MW                  = 3,
    parameter int BQ_DEPTH            = 64,
    parameter int WQ_DEPTH            = 8,

    parameter int IW    = AXI_ID_WIDTH,
    parameter int AW    = AXI_ADDR_WIDTH,
    parameter int DW    = AXI_DATA_WIDTH,
    parameter int SW    = AXI_DATA_WIDTH / 8,
    parameter int UW    = AXI_USER_WIDTH,
    parameter int BEATS = AXI_BEATS_PER_BURST,
    parameter int BW    = (BEATS > 1) ? $clog2(BEATS) : 1,
    parameter int PTRW  = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1
) (
    input  logic            aclk,
    input  logic            aresetn,

    input  logic            cfg_enable_i,
    input  logic [AGEW-1:0] cfg_age_i,
    input  logic            backlog_i,
    input  logic [3:0]      cfg_idle_i,     // AGG.idle: leave after this many idle host cycles (0 = off)

    // host AW / W / B
    input  logic [IW-1:0]   s_axi_awid,     input  logic [AW-1:0] s_axi_awaddr,
    input  logic [7:0]      s_axi_awlen,    input  logic [2:0]    s_axi_awsize,
    input  logic [1:0]      s_axi_awburst,  input  logic          s_axi_awlock,
    input  logic [3:0]      s_axi_awcache,  input  logic [2:0]    s_axi_awprot,
    input  logic [3:0]      s_axi_awqos,    input  logic [3:0]    s_axi_awregion,
    input  logic [UW-1:0]   s_axi_awuser,   input  logic          s_axi_awvalid,
    output logic            s_axi_awready,
    input  logic [DW-1:0]   s_axi_wdata,    input  logic [SW-1:0] s_axi_wstrb,
    input  logic            s_axi_wlast,    input  logic [UW-1:0] s_axi_wuser,
    input  logic            s_axi_wvalid,   output logic          s_axi_wready,
    output logic [IW-1:0]   s_axi_bid,      output logic [1:0]    s_axi_bresp,
    output logic [UW-1:0]   s_axi_buser,    output logic          s_axi_bvalid,
    input  logic            s_axi_bready,

    // to the record intake
    output logic [IW-1:0]   m_axi_awid,     output logic [AW-1:0] m_axi_awaddr,
    output logic [7:0]      m_axi_awlen,    output logic [2:0]    m_axi_awsize,
    output logic [1:0]      m_axi_awburst,  output logic          m_axi_awlock,
    output logic [3:0]      m_axi_awcache,  output logic [2:0]    m_axi_awprot,
    output logic [3:0]      m_axi_awqos,    output logic [3:0]    m_axi_awregion,
    output logic [UW-1:0]   m_axi_awuser,   output logic          m_axi_awvalid,
    input  logic            m_axi_awready,
    output logic [DW-1:0]   m_axi_wdata,    output logic [SW-1:0] m_axi_wstrb,
    output logic            m_axi_wlast,    output logic [UW-1:0] m_axi_wuser,
    output logic            m_axi_wvalid,   input  logic          m_axi_wready,
    input  logic [IW-1:0]   m_axi_bid,      input  logic [1:0]    m_axi_bresp,
    input  logic [UW-1:0]   m_axi_buser,    input  logic          m_axi_bvalid,
    output logic            m_axi_bready,

    output logic            dbg_merge_o,    // a member joined an entry this cycle
    output logic            busy_o
);

    localparam int BEAT_BO   = $clog2(DW / 8);
    localparam int BBO       = BEAT_BO + ((BEATS > 1) ? $clog2(BEATS) : 0);
    localparam int BAW       = AW - BBO;
    localparam logic [2:0] FULL_SIZE = 3'(BEAT_BO);
    localparam int WD_W      = 1 + PTRW + BW;      // u_wdst {pt, slot, first beat}
    localparam int DS_W      = 1 + PTRW;           // u_dsrc {pt, slot}

    // ---- classify the host AW ------------------------------------------------------
    logic          w_full_sz, w_incr;
    logic [BW-1:0] w_sb, w_eb;
    logic [8:0]    w_end, w_nbeats;
    logic          w_q_agg;
    assign w_full_sz = (s_axi_awsize == FULL_SIZE);
    assign w_incr    = (s_axi_awburst == 2'b01);
    generate if (BEATS > 1) begin : g_sb
        assign w_sb = s_axi_awaddr[BBO-1:BEAT_BO];
    end else begin : g_sb1
        assign w_sb = '0;
    end endgenerate
    assign w_nbeats = 9'(s_axi_awlen) + 9'd1;
    assign w_end    = 9'(w_sb) + (w_full_sz ? 9'(s_axi_awlen) : 9'd0);
    assign w_eb     = w_end[BW-1:0];
    assign w_q_agg  = w_incr && (w_full_sz || (s_axi_awlen == 8'd0))
                   && (w_end < 9'(BEATS))
                   && !(w_full_sz && (w_sb == '0) && (w_end == 9'(BEATS - 1)));

    // ---- FIFOs ---------------------------------------------------------------------
    logic            w_wd_push, w_wd_pop, w_wd_room, w_wd_valid;
    logic [WD_W-1:0] w_wd_in, w_wd_head;
    logic            w_ds_push, w_ds_pop, w_ds_room, w_ds_valid;
    logic [DS_W-1:0] w_ds_in, w_ds_head;
    logic            w_bq_push, w_bq_pop, w_bq_room, w_bq_valid;
    logic [MW-1:0]   w_bq_in, w_bq_head;

    gaxi_fifo_sync #(.MEM_STYLE(FIFO_AUTO), .REGISTERED(0), .DATA_WIDTH(WD_W), .DEPTH(WQ_DEPTH))
    u_wdst (.axi_aclk(aclk), .axi_aresetn(aresetn),
            .wr_valid(w_wd_push), .wr_ready(w_wd_room), .wr_data(w_wd_in),
            .rd_ready(w_wd_pop), .count(), .rd_valid(w_wd_valid), .rd_data(w_wd_head));
    gaxi_fifo_sync #(.MEM_STYLE(FIFO_AUTO), .REGISTERED(0), .DATA_WIDTH(DS_W), .DEPTH(WQ_DEPTH))
    u_dsrc (.axi_aclk(aclk), .axi_aresetn(aresetn),
            .wr_valid(w_ds_push), .wr_ready(w_ds_room), .wr_data(w_ds_in),
            .rd_ready(w_ds_pop), .count(), .rd_valid(w_ds_valid), .rd_data(w_ds_head));
    gaxi_fifo_sync #(.MEM_STYLE(FIFO_AUTO), .REGISTERED(0), .DATA_WIDTH(MW), .DEPTH(BQ_DEPTH))
    u_bq   (.axi_aclk(aclk), .axi_aresetn(aresetn),
            .wr_valid(w_bq_push), .wr_ready(w_bq_room), .wr_data(w_bq_in),
            .rd_ready(w_bq_pop), .count(), .rd_valid(w_bq_valid), .rd_data(w_bq_head));

    // ---- idle evict (Micro Architect 2026-12-14): an entry leaves once the
    // host AW channel has carried no request for AGG.idle cycles. Exact: it
    // counts cycles that have happened, it predicts nothing.
    logic [3:0] r_idle;
    logic       w_idle;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn))  r_idle <= '0;
        else if (s_axi_awvalid)     r_idle <= '0;
        else if (r_idle != 4'hF)     r_idle <= r_idle + 1'b1;
    )
    assign w_idle = (cfg_idle_i != '0) && (r_idle >= cfg_idle_i);

    // ---- the slot core -------------------------------------------------------------
    logic                          w_hit, w_sid, w_free;
    logic [PTRW-1:0]               w_hit_slot, w_free_slot, w_ev_slot;
    logic                          w_ev_valid, w_do_merge, w_do_alloc, w_ev_take;
    logic                          w_slot_free;
    logic [PTRW-1:0]               w_slot_free_slot;
    logic [NUM_ENTRIES-1:0]        w_open, w_elig, w_full;
    logic [NUM_ENTRIES*MW-1:0]     w_nmem;
    logic [NUM_ENTRIES*IW-1:0]     w_id;
    logic [NUM_ENTRIES*BAW-1:0]    w_ba;
    // the downstream offer, held until taken (see "the offer" below)
    logic            r_hold, r_hold_ev;
    logic [PTRW-1:0] r_hold_slot;
    logic            w_off_ev;
    logic [PTRW-1:0] w_off_slot;
    logic            w_ev_expired;
    logic            w_pt_raw, w_alloc_open;

    mc_agg_cam #(
        .NUM_ENTRIES(NUM_ENTRIES), .IW(IW), .BAW(BAW), .BEATS(BEATS),
        .AGEW(AGEW), .MW(MW), .RD(1'b0)
    ) u_cam (
        .aclk            (aclk),
        .aresetn         (aresetn),
        .cfg_enable_i    (cfg_enable_i),
        .cfg_age_i       (cfg_age_i),
        .backlog_i       (backlog_i),
        .idle_i          (w_idle),
        .q_valid_i       (s_axi_awvalid),
        .q_id_i          (s_axi_awid),
        .q_ba_i          (s_axi_awaddr[AW-1:BBO]),
        .q_sb_i          (w_sb),
        .q_eb_i          (w_eb),
        .q_agg_i         (w_q_agg),
        .q_hit_o         (w_hit),
        .q_hit_slot_o    (w_hit_slot),
        .q_sid_o         (w_sid),
        .q_free_o        (w_free),
        .q_free_slot_o   (w_free_slot),
        .do_merge_i      (w_do_merge),
        .do_alloc_i      (w_do_alloc),
        .alloc_closed_i  (!w_alloc_open),
        .elig_i          (w_elig),
        .full_i          (w_full),
        .ev_valid_o      (w_ev_valid),
        .ev_slot_o       (w_ev_slot),
        .ev_expired_o    (w_ev_expired),
        .ev_take_i       (w_ev_take),
        .ev_take_slot_i  (w_off_slot),
        .slot_free_i     (w_slot_free),
        .slot_free_slot_i(w_slot_free_slot),
        .open_o          (w_open),
        .nmem_o          (w_nmem),
        .id_o            (w_id),
        .ba_o            (w_ba),
        .nb_o            ()
    );

    // ---- the offer: held until taken (AXI: a valid command keeps its payload) --------
    // A pass-through goes first unless the offered entry's age has run out
    // (that bounds an entry's wait at its age plus one), so an entry leaving
    // never costs the host port a cycle it was using.
    assign w_off_ev   = r_hold ? r_hold_ev   : (w_ev_valid && (w_ev_expired || !w_pt_raw));
    assign w_off_slot = r_hold ? r_hold_slot : w_ev_slot;

    // ---- decisions -----------------------------------------------------------------
    logic w_wait_on, w_merge_ok, w_alloc_ok, w_pt, w_pt_go;
    assign w_wait_on  = cfg_enable_i && (cfg_age_i != '0);
    assign w_merge_ok = w_hit && w_wd_room && !(w_off_ev && (w_off_slot == w_hit_slot));
    // Allocate: open (it may gather members) when it can wait; or closed when
    // an older entry of its id is still parked -- parking behind it keeps the
    // AXI order without holding the host port. A pass-through already offered
    // downstream stays a pass-through.
    assign w_alloc_open = w_wait_on && backlog_i;
    assign w_alloc_ok = s_axi_awvalid && !w_hit && w_q_agg && w_free && w_wd_room && cfg_enable_i
                     && (w_alloc_open || w_sid) && !(r_hold && !r_hold_ev);
    assign w_pt_raw   = s_axi_awvalid && !w_hit && !w_sid && !w_alloc_ok;
    assign w_pt       = w_pt_raw && !w_off_ev;
    assign w_pt_go    = w_pt && m_axi_awready && w_wd_room && w_ds_room && w_bq_room;

    assign w_do_merge    = w_merge_ok;
    assign w_do_alloc    = w_alloc_ok;
    assign w_ev_take     = w_off_ev && m_axi_awready && w_ds_room && w_bq_room;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_hold      <= 1'b0;
            r_hold_ev   <= 1'b0;
            r_hold_slot <= '0;
        end else begin
            r_hold      <= m_axi_awvalid && !m_axi_awready;
            r_hold_ev   <= w_off_ev;
            r_hold_slot <= w_off_slot;
        end
    )
    assign s_axi_awready = w_merge_ok || w_alloc_ok || w_pt_go;

    // u_wdst: one entry per host AW
    assign w_wd_push = s_axi_awvalid && s_axi_awready;
    assign w_wd_in   = w_pt_go    ? {1'b1, PTRW'(0), BW'(0)}
                     : w_merge_ok ? {1'b0, w_hit_slot, w_sb}
                     :              {1'b0, w_free_slot, w_sb};
    // u_dsrc / u_bq: one entry per downstream AW
    assign w_ds_push = w_ev_take || w_pt_go;
    assign w_ds_in   = w_ev_take ? {1'b0, w_off_slot} : {1'b1, PTRW'(0)};
    assign w_bq_push = w_ds_push;
    assign w_bq_in   = w_ev_take ? (w_nmem[int'(w_off_slot)*MW +: MW] - MW'(1)) : '0;

    // ---- per-slot payload ------------------------------------------------------------
    logic [DW-1:0]  r_data   [NUM_ENTRIES][BEATS];
    logic [SW-1:0]  r_strb   [NUM_ENTRIES][BEATS];
    logic [BW-1:0]  r_lo     [NUM_ENTRIES];
    logic [BW-1:0]  r_hi     [NUM_ENTRIES];
    logic [8:0]     r_wpend  [NUM_ENTRIES];      // member W beats not yet landed
    logic [3:0]     r_qos    [NUM_ENTRIES];
    logic [3:0]     r_cache  [NUM_ENTRIES];
    logic [2:0]     r_prot   [NUM_ENTRIES];
    logic [3:0]     r_region [NUM_ENTRIES];
    logic           r_lock   [NUM_ENTRIES];
    logic [UW-1:0]  r_user   [NUM_ENTRIES];

    // ---- host W: route by the u_wdst head ---------------------------------------------
    logic            w_wd_pt;
    logic [PTRW-1:0] w_wd_slot;
    logic [BW-1:0]   w_wd_sb;
    logic [BW-1:0]   r_wcnt;                    // beat within the absorbing member
    logic            w_ds_pt;
    logic [PTRW-1:0] w_ds_slot;
    logic [BW-1:0]   r_dcnt;                    // beat within the draining entry
    logic            w_absorb, w_fwd;
    assign {w_wd_pt, w_wd_slot, w_wd_sb} = w_wd_head;
    assign {w_ds_pt, w_ds_slot}          = w_ds_head;
    // absorb: the head is a slot member; always ready
    assign w_absorb = w_wd_valid && !w_wd_pt && s_axi_wvalid;
    // forward: both heads are the same pass-through AW (see the header)
    assign w_fwd    = w_wd_valid && w_wd_pt && w_ds_valid && w_ds_pt;
    assign s_axi_wready = (w_wd_valid && !w_wd_pt) || (w_fwd && m_axi_wready);
    assign w_wd_pop = s_axi_wvalid && s_axi_wready && s_axi_wlast;

    logic [BW-1:0] w_abs_beat;
    assign w_abs_beat = w_wd_sb + r_wcnt;

    // ---- downstream W: the u_dsrc head ----------------------------------------------
    logic          w_drain;
    logic [BW-1:0] w_dr_beat;
    assign w_dr_beat = r_lo[w_ds_slot] + r_dcnt;
    assign w_drain   = w_ds_valid && !w_ds_pt;
    always_comb begin
        if (w_drain) begin
            m_axi_wvalid = 1'b1;
            m_axi_wdata  = r_data[w_ds_slot][w_dr_beat];
            m_axi_wstrb  = r_strb[w_ds_slot][w_dr_beat];
            m_axi_wlast  = (w_dr_beat == r_hi[w_ds_slot]);
            m_axi_wuser  = r_user[w_ds_slot];
        end else begin
            m_axi_wvalid = w_fwd && s_axi_wvalid;
            m_axi_wdata  = s_axi_wdata;
            m_axi_wstrb  = s_axi_wstrb;
            m_axi_wlast  = s_axi_wlast;
            m_axi_wuser  = s_axi_wuser;
        end
    end
    assign w_ds_pop         = m_axi_wvalid && m_axi_wready && m_axi_wlast;
    assign w_slot_free      = w_drain && m_axi_wvalid && m_axi_wready && m_axi_wlast;
    assign w_slot_free_slot = w_ds_slot;

    // ---- payload flops (reset-free; read only while the slot is busy) ----------------
    always_ff @(posedge aclk) begin
        if (w_do_alloc) begin
            for (int b = 0; b < BEATS; b++) r_strb[w_free_slot][b] <= '0;
            r_lo    [w_free_slot] <= w_sb;
            r_hi    [w_free_slot] <= w_eb;
            r_qos   [w_free_slot] <= s_axi_awqos;
            r_cache [w_free_slot] <= s_axi_awcache;
            r_prot  [w_free_slot] <= s_axi_awprot;
            r_region[w_free_slot] <= s_axi_awregion;
            r_lock  [w_free_slot] <= s_axi_awlock;
            r_user  [w_free_slot] <= s_axi_awuser;
        end
        if (w_do_merge) begin
            if (w_sb < r_lo[w_hit_slot]) r_lo[w_hit_slot] <= w_sb;
            if (w_eb > r_hi[w_hit_slot]) r_hi[w_hit_slot] <= w_eb;
        end
        // a member's beat lands: bytes with strobe win, strobes OR
        if (w_absorb) begin
            for (int y = 0; y < SW; y++)
                if (s_axi_wstrb[y]) r_data[w_wd_slot][w_abs_beat][8*y +: 8] <= s_axi_wdata[8*y +: 8];
            r_strb[w_wd_slot][w_abs_beat] <= r_strb[w_wd_slot][w_abs_beat] | s_axi_wstrb;
        end
    end

    // pending member beats: + the member's beats at its AW, - each landed beat
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            for (int k = 0; k < NUM_ENTRIES; k++) r_wpend[k] <= '0;
            r_wcnt <= '0;
            r_dcnt <= '0;
        end else begin
            for (int k = 0; k < NUM_ENTRIES; k++) begin
                logic [8:0] add;
                add = '0;
                if (w_do_alloc && (w_free_slot == PTRW'(k))) add = w_full_sz ? w_nbeats : 9'd1;
                if (w_do_merge && (w_hit_slot  == PTRW'(k))) add = w_full_sz ? w_nbeats : 9'd1;
                r_wpend[k] <= r_wpend[k] + add
                            - ((w_absorb && (w_wd_slot == PTRW'(k))) ? 9'd1 : 9'd0);
            end
            if (w_absorb) r_wcnt <= s_axi_wlast ? '0 : r_wcnt + 1'b1;
            if (w_drain && m_axi_wready) r_dcnt <= m_axi_wlast ? '0 : r_dcnt + 1'b1;
        end
    )

    always_comb
        for (int k = 0; k < NUM_ENTRIES; k++) begin
            logic all;
            all = 1'b1;
            for (int b = 0; b < BEATS; b++) all = all && (&r_strb[k][b]);
            w_full[k] = all;
            w_elig[k] = (r_wpend[k] == '0);
        end

    // ---- the downstream AW: an eligible entry, else the host AW ------------------------
    always_comb begin
        if (w_off_ev) begin
            m_axi_awvalid  = w_ds_room && w_bq_room;
            m_axi_awid     = w_id[int'(w_off_slot)*IW +: IW];
            m_axi_awaddr   = {w_ba[int'(w_off_slot)*BAW +: BAW], {BBO{1'b0}}}
                           | (AW'(r_lo[w_off_slot]) << BEAT_BO);
            m_axi_awlen    = 8'(r_hi[w_off_slot]) - 8'(r_lo[w_off_slot]);
            m_axi_awsize   = FULL_SIZE;
            m_axi_awburst  = 2'b01;
            m_axi_awlock   = r_lock[w_off_slot];
            m_axi_awcache  = r_cache[w_off_slot];
            m_axi_awprot   = r_prot[w_off_slot];
            m_axi_awqos    = r_qos[w_off_slot];
            m_axi_awregion = r_region[w_off_slot];
            m_axi_awuser   = r_user[w_off_slot];
        end else begin
            m_axi_awvalid  = w_pt && w_wd_room && w_ds_room && w_bq_room;
            m_axi_awid     = s_axi_awid;
            m_axi_awaddr   = s_axi_awaddr;
            m_axi_awlen    = s_axi_awlen;
            m_axi_awsize   = s_axi_awsize;
            m_axi_awburst  = s_axi_awburst;
            m_axi_awlock   = s_axi_awlock;
            m_axi_awcache  = s_axi_awcache;
            m_axi_awprot   = s_axi_awprot;
            m_axi_awqos    = s_axi_awqos;
            m_axi_awregion = s_axi_awregion;
            m_axi_awuser   = s_axi_awuser;
        end
    end

    // ---- B: repeated once per member ------------------------------------------------
    logic [MW-1:0] r_bcnt;
    assign s_axi_bvalid = m_axi_bvalid && w_bq_valid;
    assign s_axi_bid    = m_axi_bid;
    assign s_axi_bresp  = m_axi_bresp;
    assign s_axi_buser  = m_axi_buser;
    assign m_axi_bready = s_axi_bready && w_bq_valid && (r_bcnt == w_bq_head);
    assign w_bq_pop     = m_axi_bvalid && m_axi_bready;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) r_bcnt <= '0;
        else if (s_axi_bvalid && s_axi_bready) r_bcnt <= w_bq_pop ? '0 : r_bcnt + 1'b1;
    )

    assign dbg_merge_o = w_do_merge;
    assign busy_o      = |w_open || w_wd_valid || w_ds_valid;

endmodule : mc_agg_wr

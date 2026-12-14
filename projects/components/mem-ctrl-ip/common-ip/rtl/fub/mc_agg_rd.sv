// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_agg_rd
// Purpose: The read side of the aggregation CAM (memory-controllers MC-044,
//          common-ip/docs/mc_agg_cam.md sections 2, 4-6). Sits on the AR
//          channel in front of the record intake: consecutive same-id
//          sub-burst ARs whose beats continue one burst (ascending,
//          contiguous) are gathered into ONE AR covering their beats, and
//          that AR carries m_ar_mlast_o: a bit per beat of the burst, set at
//          each member's last beat. The record store carries the mask to the
//          return (mc_rec_rd_return), which puts RLAST on every marked beat,
//          so each member AR gets exactly its own beats and its own RLAST,
//          in AR order (ruled Q3). R itself does not pass through here.
//
//          What waits (ruled Q1, Q4, Q5): an AR that is INCR, full width or
//          single-beat, inside one burst, not a whole burst, and ends before
//          the burst's last beat, while AGG.enable, AGG.age != 0 and the read
//          store holds older work (backlog_i). Anything else passes through in
//          the same cycle (zero-cycle pass-through), except that it never
//          passes an unemitted entry of its own id: that entry is closed and
//          leaves first.
//
//          The downstream AR port gives an eligible entry priority over a
//          pass-through; an entry being offered takes no new member.
//
// Parameters:
//   - NUM_ENTRIES: slots (PRD range 2..8, 4); AGEW: AGG.age width
//   - AXI_*: AR widths; AXI_BEATS_PER_BURST: AXI beats per DRAM burst
// Notes:
//   - With AXI_BEATS_PER_BURST == 1 nothing is aggregable (a second member
//     would read the same beat): every AR passes through.
//
// Documentation: common-ip/docs/mc_agg_cam.md
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_agg_rd #(
    parameter int NUM_ENTRIES         = 4,
    parameter int AXI_ID_WIDTH        = 8,
    parameter int AXI_ADDR_WIDTH      = 32,
    parameter int AXI_DATA_WIDTH      = 64,
    parameter int AXI_USER_WIDTH      = 1,
    parameter int AXI_BEATS_PER_BURST = 2,
    parameter int AGEW                = 6,
    parameter int MW                  = 3,

    parameter int IW   = AXI_ID_WIDTH,
    parameter int AW   = AXI_ADDR_WIDTH,
    parameter int UW   = AXI_USER_WIDTH,
    parameter int BEATS = AXI_BEATS_PER_BURST,
    parameter int BW   = (BEATS > 1) ? $clog2(BEATS) : 1,
    parameter int PTRW = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1
) (
    input  logic            aclk,
    input  logic            aresetn,

    input  logic            cfg_enable_i,
    input  logic [AGEW-1:0] cfg_age_i,
    input  logic            backlog_i,
    input  logic [3:0]      cfg_idle_i,     // AGG.idle: leave after this many idle host cycles (0 = off)

    // host AR
    input  logic [IW-1:0]   s_axi_arid,     input  logic [AW-1:0] s_axi_araddr,
    input  logic [7:0]      s_axi_arlen,    input  logic [2:0]    s_axi_arsize,
    input  logic [1:0]      s_axi_arburst,  input  logic          s_axi_arlock,
    input  logic [3:0]      s_axi_arcache,  input  logic [2:0]    s_axi_arprot,
    input  logic [3:0]      s_axi_arqos,    input  logic [3:0]    s_axi_arregion,
    input  logic [UW-1:0]   s_axi_aruser,   input  logic          s_axi_arvalid,
    output logic            s_axi_arready,

    // to the record intake
    output logic [IW-1:0]   m_axi_arid,     output logic [AW-1:0] m_axi_araddr,
    output logic [7:0]      m_axi_arlen,    output logic [2:0]    m_axi_arsize,
    output logic [1:0]      m_axi_arburst,  output logic          m_axi_arlock,
    output logic [3:0]      m_axi_arcache,  output logic [2:0]    m_axi_arprot,
    output logic [3:0]      m_axi_arqos,    output logic [3:0]    m_axi_arregion,
    output logic [UW-1:0]   m_axi_aruser,   output logic          m_axi_arvalid,
    input  logic            m_axi_arready,
    output logic [BEATS-1:0] m_ar_mlast_o,  // member boundaries (0 = a plain AR)

    output logic            dbg_merge_o,    // a member joined an entry this cycle
    output logic            busy_o
);

    localparam int BEAT_BO   = $clog2(AXI_DATA_WIDTH / 8);
    localparam int BBO       = BEAT_BO + ((BEATS > 1) ? $clog2(BEATS) : 0);
    localparam int BAW       = AW - BBO;
    localparam logic [2:0] FULL_SIZE = 3'(BEAT_BO);

    // ---- classify the host AR ----------------------------------------------------
    logic          w_full_sz, w_incr;
    logic [BW-1:0] w_sb, w_eb;
    logic [8:0]    w_end;                 // sb + beats - 1, unclipped
    logic          w_q_agg, w_room_after;
    assign w_full_sz = (s_axi_arsize == FULL_SIZE);
    assign w_incr    = (s_axi_arburst == 2'b01);
    generate if (BEATS > 1) begin : g_sb
        assign w_sb = s_axi_araddr[BBO-1:BEAT_BO];
    end else begin : g_sb1
        assign w_sb = '0;
    end endgenerate
    assign w_end        = 9'(w_sb) + (w_full_sz ? 9'(s_axi_arlen) : 9'd0);
    assign w_eb         = w_end[BW-1:0];
    assign w_q_agg      = (BEATS > 1) && w_incr && (w_full_sz || (s_axi_arlen == 8'd0))
                       && (w_end < 9'(BEATS))
                       && !((w_sb == '0) && (w_end == 9'(BEATS - 1)));
    assign w_room_after = (w_end < 9'(BEATS - 1));

    // ---- idle evict (Micro Architect 2026-12-14): an entry leaves once the
    // host AR channel has carried no request for AGG.idle cycles. Exact: it
    // counts cycles that have happened, it predicts nothing.
    logic [3:0] r_idle;
    logic       w_idle;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn))  r_idle <= '0;
        else if (s_axi_arvalid)     r_idle <= '0;
        else if (r_idle != 4'hF)     r_idle <= r_idle + 1'b1;
    )
    assign w_idle = (cfg_idle_i != '0) && (r_idle >= cfg_idle_i);

    // ---- the slot core -----------------------------------------------------------
    logic                         w_hit, w_sid, w_free;
    logic [PTRW-1:0]              w_hit_slot, w_free_slot, w_ev_slot;
    logic                         w_ev_valid, w_do_merge, w_do_alloc, w_ev_take;
    logic [NUM_ENTRIES-1:0]       w_open, w_full;
    logic [NUM_ENTRIES*MW-1:0]    w_nmem;
    logic [NUM_ENTRIES*IW-1:0]    w_id;
    logic [NUM_ENTRIES*BAW-1:0]   w_ba;
    logic [NUM_ENTRIES*(BW+1)-1:0] w_nb;
    // the downstream offer, held until taken (see "the offer" below)
    logic            r_hold, r_hold_ev;
    logic [PTRW-1:0] r_hold_slot;
    logic            w_off_ev;
    logic [PTRW-1:0] w_off_slot;
    logic            w_ev_expired;
    logic            w_pt_raw, w_alloc_open;

    mc_agg_cam #(
        .NUM_ENTRIES(NUM_ENTRIES), .IW(IW), .BAW(BAW), .BEATS(BEATS),
        .AGEW(AGEW), .MW(MW), .RD(1'b1)
    ) u_cam (
        .aclk            (aclk),
        .aresetn         (aresetn),
        .cfg_enable_i    (cfg_enable_i),
        .cfg_age_i       (cfg_age_i),
        .backlog_i       (backlog_i),
        .idle_i          (w_idle),
        .q_valid_i       (s_axi_arvalid),
        .q_id_i          (s_axi_arid),
        .q_ba_i          (s_axi_araddr[AW-1:BBO]),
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
        .elig_i          ({NUM_ENTRIES{1'b1}}),
        .full_i          (w_full),
        .ev_valid_o      (w_ev_valid),
        .ev_slot_o       (w_ev_slot),
        .ev_expired_o    (w_ev_expired),
        .ev_take_i       (w_ev_take),
        .ev_take_slot_i  (w_off_slot),
        .slot_free_i     (w_ev_take),         // a read entry frees as it leaves
        .slot_free_slot_i(w_off_slot),
        .open_o          (w_open),
        .nmem_o          (w_nmem),
        .id_o            (w_id),
        .ba_o            (w_ba),
        .nb_o            (w_nb)
    );

    always_comb
        for (int k = 0; k < NUM_ENTRIES; k++)
            w_full[k] = w_nb[k*(BW+1) + BW];   // next beat == BEATS: the burst is covered

    // ---- the offer: held until taken (AXI: a valid command keeps its payload) ------
    // A pass-through goes first unless the offered entry's age has run out
    // (that bounds an entry's wait at its age plus one), so an entry leaving
    // never costs the host port a cycle it was using.
    assign w_off_ev   = r_hold ? r_hold_ev   : (w_ev_valid && (w_ev_expired || !w_pt_raw));
    assign w_off_slot = r_hold ? r_hold_slot : w_ev_slot;

    // ---- decisions ---------------------------------------------------------------
    logic w_wait_on, w_merge_ok, w_alloc_ok, w_pt;
    assign w_wait_on  = cfg_enable_i && (cfg_age_i != '0);
    // an entry being offered takes no new member this cycle
    assign w_merge_ok = w_hit && !(w_off_ev && (w_off_slot == w_hit_slot));
    // Allocate: open (it may gather members) when it can wait; or closed when
    // an older entry of its id is still parked -- parking behind it keeps the
    // AXI order without holding the host port. A pass-through already offered
    // downstream stays a pass-through.
    assign w_alloc_open = w_room_after && w_wait_on && backlog_i;
    assign w_alloc_ok = s_axi_arvalid && !w_hit && w_q_agg && w_free && cfg_enable_i
                     && (w_alloc_open || w_sid) && !(r_hold && !r_hold_ev);
    assign w_pt_raw   = s_axi_arvalid && !w_hit && !w_sid && !w_alloc_ok;
    assign w_pt       = w_pt_raw && !w_off_ev;

    assign w_do_merge    = w_merge_ok;                 // a merge needs no downstream
    assign w_do_alloc    = w_alloc_ok;
    assign w_ev_take     = w_off_ev && m_axi_arready;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_hold      <= 1'b0;
            r_hold_ev   <= 1'b0;
            r_hold_slot <= '0;
        end else begin
            r_hold      <= m_axi_arvalid && !m_axi_arready;
            r_hold_ev   <= w_off_ev;
            r_hold_slot <= w_off_slot;
        end
    )
    assign s_axi_arready = w_merge_ok || w_alloc_ok || (w_pt && m_axi_arready);

    // ---- per-slot payload: the first member's attributes, sb0, the mask -----------
    logic [BW-1:0]    r_sb0    [NUM_ENTRIES];
    logic [BEATS-1:0] r_mlast  [NUM_ENTRIES];
    logic [3:0]       r_qos    [NUM_ENTRIES];
    logic [3:0]       r_cache  [NUM_ENTRIES];
    logic [2:0]       r_prot   [NUM_ENTRIES];
    logic [3:0]       r_region [NUM_ENTRIES];
    logic             r_lock   [NUM_ENTRIES];
    logic [UW-1:0]    r_user   [NUM_ENTRIES];
    always_ff @(posedge aclk) begin
        if (w_do_alloc) begin
            r_sb0   [w_free_slot] <= w_sb;
            r_mlast [w_free_slot] <= BEATS'(1) << w_eb;
            r_qos   [w_free_slot] <= s_axi_arqos;
            r_cache [w_free_slot] <= s_axi_arcache;
            r_prot  [w_free_slot] <= s_axi_arprot;
            r_region[w_free_slot] <= s_axi_arregion;
            r_lock  [w_free_slot] <= s_axi_arlock;
            r_user  [w_free_slot] <= s_axi_aruser;
        end
        if (w_do_merge)
            r_mlast[w_hit_slot] <= r_mlast[w_hit_slot] | (BEATS'(1) << w_eb);
    end

    // ---- the downstream AR: an eligible entry, else the host AR --------------------
    logic [BW:0] w_ev_nb;
    assign w_ev_nb = w_nb[int'(w_off_slot)*(BW+1) +: BW+1];
    always_comb begin
        if (w_off_ev) begin
            m_axi_arvalid  = 1'b1;
            m_axi_arid     = w_id[int'(w_off_slot)*IW +: IW];
            m_axi_araddr   = {w_ba[int'(w_off_slot)*BAW +: BAW], {BBO{1'b0}}}
                           | (AW'(r_sb0[w_off_slot]) << BEAT_BO);
            m_axi_arlen    = 8'(w_ev_nb - 1'b1) - 8'(r_sb0[w_off_slot]);
            m_axi_arsize   = FULL_SIZE;
            m_axi_arburst  = 2'b01;
            m_axi_arlock   = r_lock[w_off_slot];
            m_axi_arcache  = r_cache[w_off_slot];
            m_axi_arprot   = r_prot[w_off_slot];
            m_axi_arqos    = r_qos[w_off_slot];
            m_axi_arregion = r_region[w_off_slot];
            m_axi_aruser   = r_user[w_off_slot];
            m_ar_mlast_o   = r_mlast[w_off_slot];
        end else begin
            m_axi_arvalid  = w_pt;
            m_axi_arid     = s_axi_arid;
            m_axi_araddr   = s_axi_araddr;
            m_axi_arlen    = s_axi_arlen;
            m_axi_arsize   = s_axi_arsize;
            m_axi_arburst  = s_axi_arburst;
            m_axi_arlock   = s_axi_arlock;
            m_axi_arcache  = s_axi_arcache;
            m_axi_arprot   = s_axi_arprot;
            m_axi_arqos    = s_axi_arqos;
            m_axi_arregion = s_axi_arregion;
            m_axi_aruser   = s_axi_aruser;
            m_ar_mlast_o   = '0;
        end
    end

    assign dbg_merge_o = w_do_merge;
    assign busy_o      = |w_open;

    wire _unused = &{1'b0, w_nmem};

endmodule : mc_agg_rd

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: jet_pair_fabric
// Purpose:
//   The minimal 2-master snoopy manager the plain-AXI4 jet pair rig needs
//   -- the amber_pair_fabric structure hosting two jets (the spec's
//   "amber_pair_fabric hosts two jets" deliverable, jet-named; onyx proper
//   waits per amber D10 / onyx v0.2). ONE coherence transaction at a time:
//   system-wide serialization is sufficient -- and required for coherence,
//   because a granted peer snoop must observe the winner's COMMITTED line
//   state, which only grant-after-completion ordering guarantees.  (The
//   jets are NOT blocking/single-outstanding at the CPU port -- the MSHRs
//   pipeline lookups and merges -- but their memory-side fills serialize
//   through the one l1_fill engine per cache and this fabric, so the
//   serial transaction model is unchanged.)  Fair round-robin between the
//   two caches at the grant point and at the shared-memory write port.
//
// Documentation: projects/components/cache-ip/jet-mesi-l1/docs/jet_mas/ch01_overview/01_architecture.md
// Subsystem: jet
//
// Author: sean galloway
// Created: 2026-10-29

`timescale 1ns / 1ps

`include "reset_defs.svh"

//==============================================================================
// Module: jet_pair_fabric
//==============================================================================
// Description:
//   Per direction, the fabric takes the cache's D-8 coherence sideband
//   (coh_req_valid/addr/type: one pulse per fill launch -- READ_NOT_SHARED_DIRTY /
//   READ_UNIQUE on a miss, CLEAN_UNIQUE on an upgrade -- and per dirty
//   write-back launch, WRITE_BACK) and:
//
//     fill / upgrade : drive AC to the PEER -> gather CR/CD (the jet
//                      responder presents CR only after the final CD beat,
//                      onyx-D4) -> DataTransfer: the CD line is buffered
//                      (depth-1 per direction) and the requester's R beats
//                      are sourced from the buffer (the memory AR is
//                      suppressed); no DataTransfer: the AR passes through
//                      to the shared sdpram_slave_axi4_axi4 memory.
//     write-back     : pure write-port pass-through (AW/W/B), arbitrated
//                      onto the single memory write port.
//
//   Snoop map (IHI0022 ACSNOOP[3:0]): READ_SHARED /
//   READ_NOT_SHARED_DIRTY -> SNOOP_READ_SHARED (4'h1), READ_UNIQUE ->
//   SNOOP_READ_UNIQUE (4'h7), CLEAN_UNIQUE -> SNOOP_CLEAN_INVALID (4'h9,
//   jet BUG-010: a dirty peer passes the line and it is absorbed).
//
//   Kill rule: while a coherence transaction is in flight the peer's own
//   same-line fill request stays pending (its AR is held).  In amber this
//   converted the snoop to MakeInvalid because a data-expecting snoop
//   against amber's pending-fill bypass would deadlock (the bypass gates
//   CD beats on fill data the fabric is holding), and amber's blocking
//   pipeline replayed the killed pass.  The rule is kept verbatim here;
//   on jet it is ANSWER-NEUTRAL by construction: a queued peer fill is
//   always pre-AR (this fabric itself holds its AR), and jet_control's
//   pre-AR rule (Task 9, the amber BUG-002 analog -- jet replays no
//   fill, so a kill must never invalidate an in-flight fill; its one
//   replay is a killed upgrade's ReadUnique, jet BUG-010) answers any
//   snoop to such an entry at the Invalid row with no effect and no
//   data, whatever the ACSNOOP encoding.  The loser's own grant then
//   re-resolves against the winner's committed line.
//
//   Safe-peer wait: acvalid is held until the peer's FSM is snoop-safe
//   (peer_state input = the peer jet_top's ctrl_state observability
//   output): not in INIT, the miss states, FILL_WRITE or REPLAY.  On jet
//   this wait is belt-and-suspenders: the responder itself holds an AC
//   presented during the commit window (sn_safe_o covers
//   fill-done-unretired, the capture stream, and the upgrade hold-off),
//   so the wait is a presentation-time optimization, not a correctness
//   mechanism.  Liveness: a peer with an ungranted request has its AR
//   held by this fabric and answers pre-AR (the kill-rule case), so the
//   pending term releases the wait regardless of the peer's lookup or
//   pseudo-state (jet BUG-004: the wait once also demanded an idle peer
//   lookup, which a pipelined request stream never grants while the
//   peer's own fill waits on this fabric -- a circular wait); a peer
//   mid-miss with nothing queued here reaches its fill launch (the
//   sideband pulse) in bounded time, after which the same term applies.
//   The peer's lookup and hit states never hold the AC (jet BUG-008: they
//   once did, and a peer fed a pipelined hit stream -- HIT_RD every cycle
//   -- starved the granted miss for as long as the stream ran).
//
//   Point of coherence: a PassDirty response means the peer owned the only
//   correct copy; the forwarded line is also written to the shared memory
//   (AWID 8'hA0|dir) once the buffer holds it. While an absorption is
//   pending, pass-through ARs and write-back AWs to the same line hold
//   (per-direction pending-absorption address registers) -- the memory
//   image of such a line is stale until the absorption lands. A write-back
//   matching a pending absorption orders behind it (the write-back carries
//   strictly newer bytes). Two write-backs to one line are forwarded in
//   the order they were presented (jet BUG-005: a victim whose drain had
//   started when a snoop passed its line on still drains, and must land
//   before the new owner's write-back of the line).
//
//   Fairness / liveness: round-robin at the coherence grant and at the
//   memory write port (rtl/common arbiter_round_robin in req/grant/ACK
//   mode, the grant held for the whole burst -- jet BUG-006); one memory read in flight at a time (both caches
//   issue ID 0, so the R channel is demuxed by ownership, never
//   interleaved); one write burst in flight at a time (B routed by owner).
//
//------------------------------------------------------------------------------
// Parameters: geometry per l1_pkg (the fabric moves lines; SETS/WAYS are
//   package context only).
//------------------------------------------------------------------------------
//
// Notes:
//   - Single clock / active-low reset (clk / rst_n).
//   - Port handshakes (no one-sided AR/W/B transfer, VALID/payload held
//     until READY) are proved in formal/jet/jet_pair_fabric.
//   - The peer_state inputs are the peer caches' ctrl_state observability
//     outputs (jet_top ctrl_state -- on jet a pseudo-state encoded from
//     the jet events in the amber-family encoding) -- bring-up-fabric
//     visibility, not a production onyx interface.
//
//------------------------------------------------------------------------------
// Related Modules:
//   - Instantiated by: the Task 9 pair rig (jet_pair_rig_tb)
//   - Consumes: two jet_top memory sides + D-8 sidebands + ACE responders
//   - Package: l1_pkg (ACE request classes)
//
//------------------------------------------------------------------------------
// Test:
//   Location: projects/components/cache-ip/jet-mesi-l1/dv/tests/test_jet_pair_rig.py
//   Plan: dv/testplans/jet_pair_rig_testplan.yaml
//   Run: pytest projects/components/cache-ip/jet-mesi-l1/dv/tests/test_jet_pair_rig.py -v
//
//==============================================================================

module jet_pair_fabric
    import l1_pkg::*;
#(
    parameter int ADDR_WIDTH     = AMBER_ADDR_WIDTH,
    parameter int SETS           = AMBER_SETS,
    parameter int WAYS           = AMBER_WAYS,
    parameter int LINE_BYTES     = AMBER_LINE_BYTES,
    parameter int BUS_WIDTH      = AMBER_BUS_WIDTH,
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_USER_WIDTH = 1,
    localparam int STRB_W           = BUS_WIDTH / 8,
    localparam int FILL_BEATS       = LINE_BYTES / STRB_W,
    localparam int BEAT_INDEX_WIDTH = $clog2(FILL_BEATS),
    localparam int IW               = AXI_ID_WIDTH,
    localparam int UW               = AXI_USER_WIDTH
)(
    input  logic                        clk,
    input  logic                        rst_n,

    // ------------------------------------------------------------------
    // Cache 0 / cache 1 AXI4 master-facing ports (the jet_top m_axi_*
    // monlite-wrapped masters)
    // ------------------------------------------------------------------
    input  logic [IW-1:0]               c0_arid,
    input  logic [ADDR_WIDTH-1:0]       c0_araddr,
    input  logic [7:0]                  c0_arlen,
    input  logic [2:0]                  c0_arsize,
    input  logic [1:0]                  c0_arburst,
    input  logic                        c0_arlock,
    input  logic [3:0]                  c0_arcache,
    input  logic [2:0]                  c0_arprot,
    input  logic [3:0]                  c0_arqos,
    input  logic [3:0]                  c0_arregion,
    input  logic [UW-1:0]               c0_aruser,
    input  logic                        c0_arvalid,
    output logic                        c0_arready,
    output logic [IW-1:0]               c0_rid,
    output logic [BUS_WIDTH-1:0]        c0_rdata,
    output logic [1:0]                  c0_rresp,
    output logic                        c0_rlast,
    output logic [UW-1:0]               c0_ruser,
    output logic                        c0_rvalid,
    input  logic                        c0_rready,

    input  logic [IW-1:0]               c0_awid,
    input  logic [ADDR_WIDTH-1:0]       c0_awaddr,
    input  logic [7:0]                  c0_awlen,
    input  logic [2:0]                  c0_awsize,
    input  logic [1:0]                  c0_awburst,
    input  logic                        c0_awlock,
    input  logic [3:0]                  c0_awcache,
    input  logic [2:0]                  c0_awprot,
    input  logic [3:0]                  c0_awqos,
    input  logic [3:0]                  c0_awregion,
    input  logic [UW-1:0]               c0_awuser,
    input  logic                        c0_awvalid,
    output logic                        c0_awready,
    input  logic [BUS_WIDTH-1:0]        c0_wdata,
    input  logic [STRB_W-1:0]           c0_wstrb,
    input  logic                        c0_wlast,
    input  logic [UW-1:0]               c0_wuser,
    input  logic                        c0_wvalid,
    output logic                        c0_wready,
    output logic [IW-1:0]               c0_bid,
    output logic [1:0]                  c0_bresp,
    output logic [UW-1:0]               c0_buser,
    output logic                        c0_bvalid,
    input  logic                        c0_bready,

    input  logic [IW-1:0]               c1_arid,
    input  logic [ADDR_WIDTH-1:0]       c1_araddr,
    input  logic [7:0]                  c1_arlen,
    input  logic [2:0]                  c1_arsize,
    input  logic [1:0]                  c1_arburst,
    input  logic                        c1_arlock,
    input  logic [3:0]                  c1_arcache,
    input  logic [2:0]                  c1_arprot,
    input  logic [3:0]                  c1_arqos,
    input  logic [3:0]                  c1_arregion,
    input  logic [UW-1:0]               c1_aruser,
    input  logic                        c1_arvalid,
    output logic                        c1_arready,
    output logic [IW-1:0]               c1_rid,
    output logic [BUS_WIDTH-1:0]        c1_rdata,
    output logic [1:0]                  c1_rresp,
    output logic                        c1_rlast,
    output logic [UW-1:0]               c1_ruser,
    output logic                        c1_rvalid,
    input  logic                        c1_rready,

    input  logic [IW-1:0]               c1_awid,
    input  logic [ADDR_WIDTH-1:0]       c1_awaddr,
    input  logic [7:0]                  c1_awlen,
    input  logic [2:0]                  c1_awsize,
    input  logic [1:0]                  c1_awburst,
    input  logic                        c1_awlock,
    input  logic [3:0]                  c1_awcache,
    input  logic [2:0]                  c1_awprot,
    input  logic [3:0]                  c1_awqos,
    input  logic [3:0]                  c1_awregion,
    input  logic [UW-1:0]               c1_awuser,
    input  logic                        c1_awvalid,
    output logic                        c1_awready,
    input  logic [BUS_WIDTH-1:0]        c1_wdata,
    input  logic [STRB_W-1:0]           c1_wstrb,
    input  logic                        c1_wlast,
    input  logic [UW-1:0]               c1_wuser,
    input  logic                        c1_wvalid,
    output logic                        c1_wready,
    output logic [IW-1:0]               c1_bid,
    output logic [1:0]                  c1_bresp,
    output logic [UW-1:0]               c1_buser,
    output logic                        c1_bvalid,
    input  logic                        c1_bready,

    // ------------------------------------------------------------------
    // ACE snoop-master side per cache (fabric drives AC into the cache's
    // responder; CR/CD return from it)
    // ------------------------------------------------------------------
    output logic [ADDR_WIDTH-1:0]       s0_acaddr,
    output logic [3:0]                  s0_acsnoop,
    output logic [2:0]                  s0_acprot,
    output logic                        s0_acvalid,
    input  logic                        s0_acready,
    input  logic [AMBER_CRRESP_WIDTH-1:0] s0_crresp,
    input  logic                        s0_crvalid,
    output logic                        s0_crready,
    input  logic [BUS_WIDTH-1:0]        s0_cddata,
    input  logic                        s0_cdlast,
    input  logic                        s0_cdvalid,
    output logic                        s0_cdready,

    output logic [ADDR_WIDTH-1:0]       s1_acaddr,
    output logic [3:0]                  s1_acsnoop,
    output logic [2:0]                  s1_acprot,
    output logic                        s1_acvalid,
    input  logic                        s1_acready,
    input  logic [AMBER_CRRESP_WIDTH-1:0] s1_crresp,
    input  logic                        s1_crvalid,
    output logic                        s1_crready,
    input  logic [BUS_WIDTH-1:0]        s1_cddata,
    input  logic                        s1_cdlast,
    input  logic                        s1_cdvalid,
    output logic                        s1_cdready,

    // ------------------------------------------------------------------
    // D-8 coherence sideband inputs (one pulse per fill / upgrade / WB)
    // ------------------------------------------------------------------
    input  logic                        c0_coh_req_valid,
    input  logic [ADDR_WIDTH-1:0]       c0_coh_req_addr,
    input  logic [2:0]                  c0_coh_req_type,
    input  logic                        c1_coh_req_valid,
    input  logic [ADDR_WIDTH-1:0]       c1_coh_req_addr,
    input  logic [2:0]                  c1_coh_req_type,

    // ------------------------------------------------------------------
    // Peer FSM visibility (the caches' ctrl_state; the safe-peer wait).
    // ISSUE-001 v2: the state is REGISTERED at this fabric's input (the
    // live cone from the peer's cpu_req skid through its classify into the
    // AC skid was the worst 100 MHz path).  The kill rule's relative
    // timing is preserved: the peer's coh pulse is itself registered at
    // the source, so the pulse and the state view shift together.
    // (jet BUG-008 removed the peer's live lookup bit, peerN_lkup_live:
    // the wait no longer looks at the peer's lookup at all -- see the
    // safe-peer block.)
    // ------------------------------------------------------------------
    input  logic [3:0]                  peer0_state,
    input  logic [3:0]                  peer1_state,

    // ------------------------------------------------------------------
    // Shared-memory AXI4 master side (to sdpram_slave_axi4_axi4)
    // ------------------------------------------------------------------
    output logic [IW-1:0]               mem_arid,
    output logic [ADDR_WIDTH-1:0]       mem_araddr,
    output logic [7:0]                  mem_arlen,
    output logic [2:0]                  mem_arsize,
    output logic [1:0]                  mem_arburst,
    output logic                        mem_arlock,
    output logic [3:0]                  mem_arcache,
    output logic [2:0]                  mem_arprot,
    output logic [3:0]                  mem_arqos,
    output logic [3:0]                  mem_arregion,
    output logic [UW-1:0]               mem_aruser,
    output logic                        mem_arvalid,
    input  logic                        mem_arready,
    input  logic [IW-1:0]               mem_rid,
    input  logic [BUS_WIDTH-1:0]        mem_rdata,
    input  logic [1:0]                  mem_rresp,
    input  logic                        mem_rlast,
    input  logic [UW-1:0]               mem_ruser,
    input  logic                        mem_rvalid,
    output logic                        mem_rready,

    output logic [IW-1:0]               mem_awid,
    output logic [ADDR_WIDTH-1:0]       mem_awaddr,
    output logic [7:0]                  mem_awlen,
    output logic [2:0]                  mem_awsize,
    output logic [1:0]                  mem_awburst,
    output logic                        mem_awlock,
    output logic [3:0]                  mem_awcache,
    output logic [2:0]                  mem_awprot,
    output logic [3:0]                  mem_awqos,
    output logic [3:0]                  mem_awregion,
    output logic [UW-1:0]               mem_awuser,
    output logic                        mem_awvalid,
    input  logic                        mem_awready,
    output logic [BUS_WIDTH-1:0]        mem_wdata,
    output logic [STRB_W-1:0]           mem_wstrb,
    output logic                        mem_wlast,
    output logic [UW-1:0]               mem_wuser,
    output logic                        mem_wvalid,
    input  logic                        mem_wready,
    input  logic [IW-1:0]               mem_bid,
    input  logic [1:0]                  mem_bresp,
    input  logic [UW-1:0]               mem_buser,
    input  logic                        mem_bvalid,
    output logic                        mem_bready,

    // ------------------------------------------------------------------
    // Debug / observability taps (unused in the datapath)
    // ------------------------------------------------------------------
    output logic [3:0]                  dbg_state,
    output logic                        dbg_grant_dir,
    output logic [1:0]                  dbg_pend_vld,
    output logic [1:0]                  dbg_buf_vld,
    output logic [1:0]                  dbg_abs_pend,
    output logic                        dbg_kill,
    output logic [3:0]                  dbg_acsnoop,
    output logic [ADDR_WIDTH-1:0]       dbg_grant_addr
);

    // ------------------------------------------------------------------
    // Elaboration-time geometry checks (same contract as the FUBs)
    // ------------------------------------------------------------------
    initial begin
        if ((LINE_BYTES & (LINE_BYTES - 1)) != 0)
            $error("jet_pair_fabric: LINE_BYTES must be a power of two");
        if ((FILL_BEATS & (FILL_BEATS - 1)) != 0 || FILL_BEATS < 2)
            $error("jet_pair_fabric: LINE_BYTES / BUS_WIDTH*8 must be a power of two >= 2");
        if ((BUS_WIDTH % 8) != 0)
            $error("jet_pair_fabric: BUS_WIDTH must be a multiple of 8");
    end

    // ------------------------------------------------------------------
    // Encodings
    // ------------------------------------------------------------------
    localparam logic [3:0] ACSNOOP_READ_SHARED  = 4'h1;   // IHI0022
    localparam logic [3:0] ACSNOOP_READ_UNIQUE  = 4'h7;
    localparam logic [3:0] ACSNOOP_MAKE_INVALID = 4'hD;   // IHI0022 0b1101 (common-ip BUG-003)
    localparam logic [3:0] ACSNOOP_CLEAN_INVALID = 4'h9;
    // ReadNotSharedDirty is issued on the upstream AR channel, but the
    // fabric still probes the peer with a READ_SHARED snoop (the two
    // request classes differ only in upstream ARSNOOP; peer resolution
    // and PassDirty handling are identical for this 2-cache fabric).

    localparam logic [3:0] ST_IDLE        = 4'h0;
    localparam logic [3:0] ST_LOOKUP      = 4'h2;
    localparam logic [3:0] ST_HIT_RD      = 4'h3;
    localparam logic [3:0] ST_HIT_WR      = 4'h4;
    localparam logic [3:0] ST_INIT        = 4'h1;   // l1_pkg ctrl_state_t
    localparam logic [3:0] ST_MISS_VICTIM = 4'h5;
    localparam logic [3:0] ST_MISS_DRAIN  = 4'h6;
    localparam logic [3:0] ST_MISS_FILL   = 4'h7;
    localparam logic [3:0] ST_FILL_WRITE  = 4'h8;
    localparam logic [3:0] ST_REPLAY      = 4'h9;

    function automatic logic [3:0] map_snoop(input logic [2:0] req_type);
        case (req_type)
            AMBER_ACE_READ_SHARED,
            AMBER_ACE_READ_NOT_SHARED_DIRTY: return ACSNOOP_READ_SHARED;
            AMBER_ACE_READ_UNIQUE:           return ACSNOOP_READ_UNIQUE;
            // jet BUG-010 (onyx BUG-001's rule, IHI0022's own mapping): a
            // CleanUnique's peer may hold the line dirty -- a killed
            // upgrade granted after the peer's store -- so it must pass
            // the line (DT + PassDirty, absorbed below), never drop it
            AMBER_ACE_CLEAN_UNIQUE:          return ACSNOOP_CLEAN_INVALID;
            default:                         return ACSNOOP_MAKE_INVALID;
        endcase
    endfunction

    // ------------------------------------------------------------------
    // Request sideband pulse latches: the pending registers ARE the
    // per-direction request queue (one outstanding per blocking cache).
    // WRITE_BACK pulses are not coherence requests.
    // ------------------------------------------------------------------
    // Per-direction pending-request FIFO. An upgrade completes at the
    // cache without waiting for the fabric (the D-8 sideband is an
    // observation output), so a cache can raise its NEXT request while
    // its previous one is still queued here -- the queue must hold more
    // than one entry per direction or requests would be silently
    // overwritten (found by the randomized dual-CPU soak).
    localparam int PEND_DEPTH = 4;
    logic [2:0]              pend_cnt_q [2];
    logic [ADDR_WIDTH-1:0]   pend_line_q [2][PEND_DEPTH];
    logic [2:0]              pend_type_q [2][PEND_DEPTH];
    logic [1:0]              pend_ovf_q;   // overflow: debug only (TB-checked)
    // per-direction drain guard: the just-completed transaction's line,
    // for the cycles between the fabric's F_DONE and the peer's fill
    // commit -- a data-expecting snoop on that line would hit the
    // pending-fill bypass (pf-gated CD on a fabric-held AR) and deadlock,
    // so the kill rule and the safe-peer wait must see it
    logic [1:0]              drain_vld_q;
    logic [ADDR_WIDTH-1:0]   drain_line_q [2];

    wire [1:0] coh_pulse_vld;
    assign coh_pulse_vld[0] = c0_coh_req_valid
        && (c0_coh_req_type != 3'(AMBER_ACE_WRITE_BACK));
    assign coh_pulse_vld[1] = c1_coh_req_valid
        && (c1_coh_req_type != 3'(AMBER_ACE_WRITE_BACK));

    // ------------------------------------------------------------------
    // Grant selection: fair round-robin over pending, buffer-free requests
    // ------------------------------------------------------------------
    logic                       rr_q;             // grant round-robin
    logic [1:0]                 buf_vld_q;

    logic      g_take [2];
    logic      g_dir;
    // Upgrade-priority scheduling: an upgrade completes at the cache
    // without waiting for this fabric (the D-8 sideband is an observation
    // output), so upgrades arrive faster than fills and the per-direction
    // queue would grow unboundedly if fills could hog the serial grant.
    // A CLEAN_UNIQUE head is granted first (round-robin between two);
    // fills drain in the idle slots -- upgrades occupy the fabric ~5
    // cycles of every ~10-cycle arrival period, leaving ample fill slots.
    logic g_up [2];
    always_comb begin
        for (int i = 0; i < 2; i++) begin
            g_take[i] = (pend_cnt_q[i] != 3'd0) && !buf_vld_q[i];
            g_up[i]   = g_take[i]
                && (pend_type_q[i][0] == 3'(AMBER_ACE_CLEAN_UNIQUE));
        end
        if (g_up[1'(rr_q)])
            g_dir = rr_q;
        else if (g_up[1'(1 - rr_q)])
            g_dir = 1 - rr_q;
        else if (g_take[1'(rr_q)])
            g_dir = rr_q;
        else if (g_take[1'(1 - rr_q)])
            g_dir = 1 - rr_q;
        else
            g_dir = rr_q;
    end
    wire g_valid = g_take[0] || g_take[1];
    wire g_peer  = 1 - g_dir;

    // Kill rule (evaluated at AC-ISSUE time, not at grant): the peer
    // holds a same-line TRUE MISS it cannot serve data for -- either an
    // ungranted fill request (AR held by this fabric) or a just-completed
    // transaction still landing beats at the cache (pf-gated bypass either
    // way). Upgrades do NOT arm the bypass, so a snoop to an upgrade-
    // pending line is serviced from the installed state and must not be
    // killed. Evaluating combinationally at issue closes the skew where
    // the peer's fill launched in the cycle before the grant -- a same-
    // cycle pulse is visible here, so the snoop converts to MakeInvalid
    // exactly when it must. g_kill below is the grant-time PREDICTION
    // (debug tap); the issue-time value selects the actual ACSNOOP and
    // the AC valid gating.
    function automatic logic peer_pending_true_miss_match(
        input logic [0:0]               dir,
        input logic [ADDR_WIDTH-1:0]    addr
    );
        peer_pending_true_miss_match = 1'b0;
        for (int k = 0; k < PEND_DEPTH; k++) begin
            if (k < pend_cnt_q[dir]
                && (pend_line_q[dir][k] == addr)
                && ((pend_type_q[dir][k] == 3'(AMBER_ACE_READ_SHARED))
                    || (pend_type_q[dir][k] == 3'(AMBER_ACE_READ_NOT_SHARED_DIRTY))
                    || (pend_type_q[dir][k] == 3'(AMBER_ACE_READ_UNIQUE))))
                peer_pending_true_miss_match = 1'b1;
        end
    endfunction

    wire g_kill = peer_pending_true_miss_match(1'(g_peer),
                                               pend_line_q[1'(g_dir)][0]);

    // ------------------------------------------------------------------
    // Coherence FSM: one transaction at a time
    // ------------------------------------------------------------------
    localparam logic [3:0] F_IDLE      = 4'd0;
    localparam logic [3:0] F_AC        = 4'd1;
    localparam logic [3:0] F_RESP      = 4'd2;
    localparam logic [3:0] F_REPLAY_AR = 4'd3;
    localparam logic [3:0] F_REPLAY_R  = 4'd4;
    localparam logic [3:0] F_PASS_AR   = 4'd5;
    localparam logic [3:0] F_PASS_R    = 4'd6;
    localparam logic [3:0] F_DONE      = 4'd7;
    localparam logic [3:0] F_NODATA_AR = 4'd8;   // accept no-data AR
    localparam logic [3:0] F_NODATA_R  = 4'd9;   // return single RLAST beat

    logic [3:0]                  state_q;
    logic                       grant_q;          // requester cache (0/1)
    logic [ADDR_WIDTH-1:0]      grant_addr_q;     // line-aligned request line
    logic [2:0]                 grant_type_q;     // amber_ace_req_t class
    logic                       no_data_txn_q;    // CleanUnique / MakeUnique
    logic                       kill_q;           // MakeInvalid (kill rule)
    logic [3:0]                 acsnoop_q;
    logic [LINE_BYTES*8-1:0]    line_buf_q [2];
    logic [1:0]                 abs_pend_vld_q;
    logic [ADDR_WIDTH-1:0]      abs_pend_addr_q [2];
    logic [1:0]                 abs_req_q;        // absorb engine kick

    logic [BEAT_INDEX_WIDTH-1:0] beat_q;
    logic [IW-1:0]              replay_rid_q;
    logic [AMBER_CRRESP_WIDTH-1:0] crresp_q;
    logic                       r_owner_q;
    logic [7:0]                 beat_count_q;

    // ------------------------------------------------------------------
    // Write port: write-back pass-through + PassDirty absorption, one
    // burst in flight system-wide, fair round-robin (u_w_arb below)
    // ------------------------------------------------------------------
    localparam logic [2:0] W_IDLE = 3'd0;
    localparam logic [2:0] W_AW   = 3'd1;
    localparam logic [2:0] W_W    = 3'd2;
    localparam logic [2:0] W_B    = 3'd3;

    logic [2:0]                 wstate_q;
    logic [BEAT_INDEX_WIDTH-1:0] w_beat_q;

    // ------------------------------------------------------------------
    // Cache-side channel aggregation
    // ------------------------------------------------------------------
    logic [1:0] c_arvalid, c_arready, c_rready;
    logic [IW-1:0]       c_arid [2];
    logic [ADDR_WIDTH-1:0] c_araddr [2];
    logic [7:0]          c_arlen [2];
    logic [2:0]          c_arsize [2];
    logic [1:0]          c_arburst [2];
    logic                  c_arlock [2];
    logic [3:0]            c_arcache [2];
    logic [2:0]            c_arprot [2];
    logic [3:0]            c_arqos [2];
    logic [3:0]            c_arregion [2];
    logic [UW-1:0]         c_aruser [2];

    assign c_arvalid = {c1_arvalid, c0_arvalid};
    assign c_rready  = {c1_rready, c0_rready};
    assign c_arid[0] = c0_arid;       assign c_arid[1] = c1_arid;
    assign c_araddr[0] = c0_araddr;   assign c_araddr[1] = c1_araddr;
    assign c_arlen[0] = c0_arlen;     assign c_arlen[1] = c1_arlen;
    assign c_arsize[0] = c0_arsize;   assign c_arsize[1] = c1_arsize;
    assign c_arburst[0] = c0_arburst; assign c_arburst[1] = c1_arburst;
    assign c_arlock[0] = c0_arlock;   assign c_arlock[1] = c1_arlock;
    assign c_arcache[0] = c0_arcache; assign c_arcache[1] = c1_arcache;
    assign c_arprot[0] = c0_arprot;   assign c_arprot[1] = c1_arprot;
    assign c_arqos[0] = c0_arqos;     assign c_arqos[1] = c1_arqos;
    assign c_arregion[0] = c0_arregion; assign c_arregion[1] = c1_arregion;
    assign c_aruser[0] = c0_aruser;   assign c_aruser[1] = c1_aruser;

    logic [1:0] c_awvalid, c_awready, c_wvalid, c_wready, c_bready;
    logic [IW-1:0]       c_awid [2];
    logic [ADDR_WIDTH-1:0] c_awaddr [2];
    logic [7:0]          c_awlen [2];
    logic [2:0]          c_awsize [2];
    logic [1:0]          c_awburst [2];
    logic                  c_awlock [2];
    logic [3:0]            c_awcache [2];
    logic [2:0]            c_awprot [2];
    logic [3:0]            c_awqos [2];
    logic [3:0]            c_awregion [2];
    logic [UW-1:0]         c_awuser [2];
    logic [BUS_WIDTH-1:0]  c_wdata [2];
    logic [STRB_W-1:0]     c_wstrb [2];
    logic                  c_wlast [2];
    logic [UW-1:0]         c_wuser [2];

    assign c_awvalid = {c1_awvalid, c0_awvalid};
    assign c_wvalid  = {c1_wvalid, c0_wvalid};
    assign c_bready  = {c1_bready, c0_bready};
    assign c_awid[0] = c0_awid;       assign c_awid[1] = c1_awid;
    assign c_awaddr[0] = c0_awaddr;   assign c_awaddr[1] = c1_awaddr;
    assign c_awlen[0] = c0_awlen;     assign c_awlen[1] = c1_awlen;
    assign c_awsize[0] = c0_awsize;   assign c_awsize[1] = c1_awsize;
    assign c_awburst[0] = c0_awburst; assign c_awburst[1] = c1_awburst;
    assign c_awlock[0] = c0_awlock;   assign c_awlock[1] = c1_awlock;
    assign c_awcache[0] = c0_awcache; assign c_awcache[1] = c1_awcache;
    assign c_awprot[0] = c0_awprot;   assign c_awprot[1] = c1_awprot;
    assign c_awqos[0] = c0_awqos;     assign c_awqos[1] = c1_awqos;
    assign c_awregion[0] = c0_awregion; assign c_awregion[1] = c1_awregion;
    assign c_awuser[0] = c0_awuser;   assign c_awuser[1] = c1_awuser;
    assign c_wdata[0] = c0_wdata;     assign c_wdata[1] = c1_wdata;
    assign c_wstrb[0] = c0_wstrb;     assign c_wstrb[1] = c1_wstrb;
    assign c_wlast[0] = c0_wlast;     assign c_wlast[1] = c1_wlast;
    assign c_wuser[0] = c0_wuser;     assign c_wuser[1] = c1_wuser;

    // ------------------------------------------------------------------
    // Pending-absorption address match: a read or write must not touch a
    // line whose absorption has not landed
    // ------------------------------------------------------------------
    function automatic logic abs_match(input logic [ADDR_WIDTH-1:0] addr);
        return (abs_pend_vld_q[0] && (abs_pend_addr_q[0] == addr))
            || (abs_pend_vld_q[1] && (abs_pend_addr_q[1] == addr));
    endfunction

    // ------------------------------------------------------------------
    // Safe-peer wait: the AC is held while the peer is in INIT or a miss
    // state (MISS_VICTIM / MISS_DRAIN / MISS_FILL / FILL_WRITE / REPLAY)
    // with nothing queued here, and through the drain of the granted line
    // (below).  The peer's lookup and hit states do NOT hold it.
    //
    // jet BUG-008 (2026-11-27): the wait used to count LOOKUP / HIT_RD /
    // HIT_WR as unsafe and also demand an idle peer lookup -- amber's
    // rule: amber's snoop transport skids the AC, and a peer that misses
    // in LOOKUP could reach MISS_FILL with its pending-fill bypass armed
    // before the skidded snoop was granted, deadlocking a data-expecting
    // snoop on that line.  jet has no such bypass, and its responder
    // already orders a snoop against its own pipeline: jet_control grants
    // an AC only while sn_safe_o (no init walk, no service, no
    // fill-done-unretired commit window, no victim capture, not a
    // CleanUnique grant cycle, no pended write hit whose array write has
    // not landed), a captured-not-classified request classifies against
    // the post-snoop state, and a WAITING AC (sn_want) throttles new CPU
    // accepts so the safe window opens within the pipe drain (Task 11's
    // liveness).  A miss the peer takes after the AC is presented is held
    // here (its AR is accepted only at its own grant), so it is pre-AR
    // and answered at the Invalid row -- the BUG-004 argument below.  So
    // on jet the lookup/hit terms were a presentation-time optimization
    // only, and a costly one: a jet fed a pipelined hit stream reports
    // HIT_RD and a live lookup on every cycle, and the granted miss of the
    // other cache waited for as long as that stream ran -- unbounded for a
    // core that never pauses (board r4k_we0 at depth >= 4: one injector
    // ran alone, the other after it).  Without them the AC reaches the
    // peer's transport, sn_want throttles the peer's stream, and the snoop
    // is serviced in bounded time; jet-prime's pair fabric, with the same
    // responder, presents its AC with no peer-state wait at all.
    // ------------------------------------------------------------------
    // Registered peer-state view: the safe-peer decision below never
    // touches the peer's combinational classify cone.
    logic [3:0] peer0_state_q, peer1_state_q;
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            peer0_state_q <= 4'(ST_INIT);
            peer1_state_q <= 4'(ST_INIT);
        end else begin
            peer0_state_q <= peer0_state;
            peer1_state_q <= peer1_state;
        end
    )

    logic [3:0] peer_state_now;
    logic       peer_pend_now;
    always_comb begin
        if (grant_q == 1'b0) begin
            peer_state_now = peer1_state_q;   // snooping cache 1
            peer_pend_now  = (pend_cnt_q[1] != 3'd0) || coh_pulse_vld[1];
        end else begin
            peer_state_now = peer0_state_q;   // snooping cache 0
            peer_pend_now  = (pend_cnt_q[0] != 3'd0) || coh_pulse_vld[0];
        end
    end

    function automatic logic peer_unsafe(input logic [3:0] st);
        return (st == ST_INIT)
            || (st == ST_MISS_VICTIM) || (st == ST_MISS_DRAIN)
            || (st == ST_MISS_FILL) || (st == ST_FILL_WRITE)
            || (st == ST_REPLAY);
    endfunction

    // the peer-pending bypass lets the AC fire while the peer has a
    // request THIS fabric holds (its AR queued here, ungranted) -- but NOT
    // during the drain window on this very line (that fill's beats are
    // flowing; a data-expecting snoop must wait for the commit).
    //
    // jet BUG-004 (2026-11-11): the bypass used to require the peer's
    // lookup to be idle (!peer_lkup_now) and the peer's pseudo-state to be
    // MISS_FILL / MISS_DRAIN.  Both terms were amber's: jet reports those
    // two states only as one-cycle events (the fill accept, the drain
    // start), so the bypass never applied to a jet in steady state, and a
    // jet fed a PIPELINED request stream keeps a request at its lookup for
    // as long as its own fill waits -- the fill-launch register is busy
    // behind the fabric-held AR, the MSHRs fill, a cross-class access
    // waits for a commit; every one of those holds resolves only through
    // this fabric's grant.  Waiting for that lookup to go idle before
    // presenting the AC was a circular wait: both caches parked with an AR
    // held, a launch pending and a miss at the lookup, the fabric in F_AC
    // forever (the pipelined cycle injector of cache-ip common-ip
    // TASK-002 found it at depth 8; pair-rig scenario (i) pins it).
    //
    // Dropping the two terms is sound on jet: while the peer's request is
    // held here, every fill the peer can launch is pre-AR (the single-
    // outstanding engine's AR for this direction is only accepted at this
    // direction's grant), and jet_control's pre-AR rule answers any snoop
    // to a pre-AR entry at the Invalid row with no data, whatever the
    // ACSNOOP encoding -- so a launch the kill rule did not see is
    // answer-neutral.  The commit / capture / snoop-service windows are
    // the responder's own (sn_safe_o holds the presented AC), and the
    // drain-on-this-line window is excluded here as before.
    wire peer_drain_grant = drain_vld_q[1'(1 - grant_q)]
        && (drain_line_q[1'(1 - grant_q)] == grant_addr_q);
    wire peer_safe_data = !peer_unsafe(peer_state_now)
        || (peer_pend_now && !peer_drain_grant);
    // issue-time kill: same rule against the CURRENT queue/drain state,
    // including a same-cycle sideband pulse (the fabric sees it live;
    // the registered queue lags it by a cycle). Only true misses trigger
    // a kill; upgrades are answered from the installed state.
    wire [1:0] issue_pulse = coh_pulse_vld;
    wire issue_peer_pulse_same
        = issue_pulse[1'(1 - grant_q)]
          && ((1 - grant_q) == 1'b0 ? c0_coh_req_addr : c1_coh_req_addr)
             == grant_addr_q
          && (((1 - grant_q) == 1'b0 ? c0_coh_req_type : c1_coh_req_type)
              == 3'(AMBER_ACE_READ_SHARED)
              || ((1 - grant_q) == 1'b0 ? c0_coh_req_type : c1_coh_req_type)
                 == 3'(AMBER_ACE_READ_NOT_SHARED_DIRTY)
              || ((1 - grant_q) == 1'b0 ? c0_coh_req_type : c1_coh_req_type)
                 == 3'(AMBER_ACE_READ_UNIQUE));
    // NB: the DRAIN window is deliberately NOT a kill condition. A kill
    // is only sound while the peer's fill cannot commit (its AR held by
    // this fabric); during the drain the fill completes independently,
    // and an AC issued here can sit in the peer's skid past the commit --
    // a MakeInvalid serviced against a COMMITTED line would discard
    // installed dirty data. Drain-same-line instead waits (peer_safe).
    wire issue_kill
        = peer_pending_true_miss_match(1'(1 - grant_q), grant_addr_q)
          || issue_peer_pulse_same;
    wire [3:0] issue_acsnoop = issue_kill ? ACSNOOP_MAKE_INVALID
                              : map_snoop(grant_type_q);
    // a MakeInvalid snoop carries no data dependency: it is servable in
    // any peer state (it kills a pending fill instead of gathering data),
    // so it issues without the safe-peer wait -- this keeps the upgrade
    // drain rate at or above the cache's upgrade arrival rate
    // a kill issues without the data-side safe wait only when the peer
    // is not mid-commit on this very line (the drain window must wait:
    // the fill completes independently, and a kill serviced after the
    // commit would discard installed dirty data)
    wire peer_safe = (issue_kill && !peer_drain_grant) || peer_safe_data;

    // ------------------------------------------------------------------
    // Snoop channel muxing
    // ------------------------------------------------------------------
    logic [1:0] acready, crvalid, cdvalid, cdlast;
    logic [1:0][AMBER_CRRESP_WIDTH-1:0] crresp_w;
    logic [1:0][BUS_WIDTH-1:0] cddata_w;

    assign acready  = {s1_acready, s0_acready};
    assign crvalid  = {s1_crvalid, s0_crvalid};
    assign cdvalid  = {s1_cdvalid, s0_cdvalid};
    assign cdlast   = {s1_cdlast, s0_cdlast};
    assign crresp_w = {s1_crresp, s0_crresp};
    assign cddata_w = {s1_cddata, s0_cddata};

    // ACE source rule: the safe-peer wait and the kill rule are live, so an
    // AC the peer has not taken yet is latched and held, VALID and ACSNOOP,
    // until ACREADY (amber ISSUE-001 / jet ISSUE-006). The responder's own
    // safety gate still decides when a held snoop is serviced.
    logic       ac_held_q;
    logic [3:0] ac_snoop_q;
    wire        ac_present = (state_q == F_AC) && (ac_held_q || peer_safe);
    wire [3:0]  ac_snoop   = ac_held_q ? ac_snoop_q : issue_acsnoop;

    wire snoop_ac_accept = acready[1'(1 - grant_q)] && ac_present;
    wire snoop_cd_beat   = cdvalid[1'(1 - grant_q)] && (state_q == F_RESP);
    wire snoop_cd_last   = cdlast[1'(1 - grant_q)];
    wire snoop_cr_accept = crvalid[1'(1 - grant_q)] && (state_q == F_RESP);

    assign s0_acaddr  = grant_addr_q;
    assign s1_acaddr  = grant_addr_q;
    assign s0_acsnoop = ac_snoop;
    assign s1_acsnoop = ac_snoop;
    assign s0_acprot  = 3'b000;
    assign s1_acprot  = 3'b000;
    assign s0_acvalid = ac_present && (grant_q == 1'b1);
    assign s1_acvalid = ac_present && (grant_q == 1'b0);
    assign s0_crready = (state_q == F_RESP);
    assign s1_crready = (state_q == F_RESP);
    assign s0_cdready = (state_q == F_RESP);
    assign s1_cdready = (state_q == F_RESP);

    // ------------------------------------------------------------------
    // Cache AR / memory AR / cache R muxing
    // ------------------------------------------------------------------
    assign c_arready[0] = ((state_q == F_REPLAY_AR) && (grant_q == 1'b0))
                       || ((state_q == F_PASS_AR) && (grant_q == 1'b0)
                           && !abs_match(c0_araddr) && mem_arready)
                       || ((state_q == F_NODATA_AR) && (grant_q == 1'b0));
    assign c_arready[1] = ((state_q == F_REPLAY_AR) && (grant_q == 1'b1))
                       || ((state_q == F_PASS_AR) && (grant_q == 1'b1)
                           && !abs_match(c1_araddr) && mem_arready)
                       || ((state_q == F_NODATA_AR) && (grant_q == 1'b1));
    assign c0_arready = c_arready[0];
    assign c1_arready = c_arready[1];

    assign mem_arid     = c_arid[1'(grant_q)];
    assign mem_araddr   = c_araddr[1'(grant_q)];
    assign mem_arlen    = c_arlen[1'(grant_q)];
    assign mem_arsize   = c_arsize[1'(grant_q)];
    assign mem_arburst  = c_arburst[1'(grant_q)];
    assign mem_arlock   = c_arlock[1'(grant_q)];
    assign mem_arcache  = c_arcache[1'(grant_q)];
    assign mem_arprot   = c_arprot[1'(grant_q)];
    assign mem_arqos    = c_arqos[1'(grant_q)];
    assign mem_arregion = c_arregion[1'(grant_q)];
    assign mem_aruser   = c_aruser[1'(grant_q)];
    assign mem_arvalid  = (state_q == F_PASS_AR) && c_arvalid[1'(grant_q)]
                          && !abs_match(c_araddr[1'(grant_q)]);

    logic [IW-1:0]       r_rid;
    logic [BUS_WIDTH-1:0] r_rdata;
    logic [1:0]          r_rresp;
    logic                r_rlast;
    logic [UW-1:0]       r_ruser;
    logic                r_rvalid;

    always_comb begin
        if (state_q == F_REPLAY_R) begin
            r_rid    = replay_rid_q;
            r_rdata  = line_buf_q[1'(grant_q)][32'(beat_q) * BUS_WIDTH
                                           +: BUS_WIDTH];
            r_rresp  = 2'b00;
            r_rlast  = (beat_q == BEAT_INDEX_WIDTH'(FILL_BEATS - 1));
            r_ruser  = '0;
            r_rvalid = 1'b1;
        end else if (state_q == F_PASS_R) begin
            r_rid    = mem_rid;
            r_rdata  = mem_rdata;
            r_rresp  = mem_rresp;
            r_rlast  = mem_rlast;
            r_ruser  = mem_ruser;
            r_rvalid = mem_rvalid;
        end else if (state_q == F_NODATA_R) begin
            // CleanUnique / MakeUnique: one no-data R beat with RLAST
            r_rid    = replay_rid_q;
            r_rdata  = '0;
            r_rresp  = 2'b00;
            r_rlast  = 1'b1;
            r_ruser  = '0;
            r_rvalid = 1'b1;
        end else begin
            r_rid    = '0;
            r_rdata  = '0;
            r_rresp  = '0;
            r_rlast  = 1'b0;
            r_ruser  = '0;
            r_rvalid = 1'b0;
        end
    end

    assign c0_rid    = r_rid;
    assign c1_rid    = r_rid;
    assign c0_rdata  = r_rdata;
    assign c1_rdata  = r_rdata;
    assign c0_rresp  = r_rresp;
    assign c1_rresp  = r_rresp;
    assign c0_rlast  = r_rlast;
    assign c1_rlast  = r_rlast;
    assign c0_ruser  = r_ruser;
    assign c1_ruser  = r_ruser;
    assign c0_rvalid = r_rvalid && (grant_q == 1'b0);
    assign c1_rvalid = r_rvalid && (grant_q == 1'b1);
    assign mem_rready = (state_q == F_PASS_R) && c_rready[1'(r_owner_q)];

    // ------------------------------------------------------------------
    // Write port arbitration: {cache0 wb, cache1 wb, absorb0, absorb1},
    // fair round-robin; a write-back to a line with a pending absorption
    // holds (the absorption is older and must land first), and two
    // write-backs to one line go in the order they were presented.
    // ------------------------------------------------------------------
    // Presentation order (jet BUG-005, ported from jet-prime BUG-002): a
    // cache whose victim drain had started when a snoop passed the line
    // dirty still drains it (its AW is presented and cannot be withdrawn).
    // That AW holds above until the absorption lands; once released it must
    // not lose the round-robin to the NEW owner's later write-back of the
    // same line, or the stale bytes land last.  A write-back presented
    // while the other cache already presents one to the same line yields
    // until that one is taken; the one burst in flight then orders the two
    // in memory.  (Two first presented in the same cycle cannot be a
    // stale/new pair: the new owner's write-back follows its own fill,
    // which follows the snoop that the stale AW predates.)
    localparam int WB_OFFSET_W = $clog2(LINE_BYTES);
    logic [1:0] aw_pres_q;     // presented last cycle and not taken
    logic [1:0] aw_yield_q;    // presented after the other's, same line
    logic       aw_same_line;
    logic [1:0] aw_younger;
    assign aw_same_line = c_awvalid[0] && c_awvalid[1]
        && (c_awaddr[0][ADDR_WIDTH-1:WB_OFFSET_W]
            == c_awaddr[1][ADDR_WIDTH-1:WB_OFFSET_W]);
    assign aw_younger[0] = aw_same_line
                           && (aw_yield_q[0] || (aw_pres_q[1] && !aw_pres_q[0]));
    assign aw_younger[1] = aw_same_line
                           && (aw_yield_q[1] || (aw_pres_q[0] && !aw_pres_q[1]));

    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            aw_pres_q  <= '0;
            aw_yield_q <= '0;
        end else begin
            aw_pres_q  <= c_awvalid & ~{c1_awready, c0_awready};
            aw_yield_q <= aw_younger;
        end
    )

    // Absorption kick: the snoop's CR is accepted with DT + PassDirty, and
    // abs_pend for grant_addr_q is set on this edge.  The write port's
    // arbiter registers its grant from THIS cycle's requests, so a
    // write-back to that line drops its request now rather than a cycle
    // late, when abs_match would catch it (jet BUG-006).
    wire w_abs_kick = snoop_cr_accept
                      && crresp_w[1'(1 - grant_q)][AMBER_CRRESP_DT]
                      && crresp_w[1'(1 - grant_q)][AMBER_CRRESP_PD];
    function automatic logic abs_kick_match(input logic [ADDR_WIDTH-1:0] addr);
        return w_abs_kick && (grant_addr_q == addr);   // abs_pend_addr_q's source
    endfunction

    logic [1:0] wb_blocked;
    assign wb_blocked[0] = c0_awvalid && (abs_match(c0_awaddr)
                                         || abs_kick_match(c0_awaddr) || aw_younger[0]);
    assign wb_blocked[1] = c1_awvalid && (abs_match(c1_awaddr)
                                         || abs_kick_match(c1_awaddr) || aw_younger[1]);

    logic [3:0] w_cand;
    assign w_cand = {abs_req_q[1], abs_req_q[0],
                     (c1_awvalid && !wb_blocked[1]),
                     (c0_awvalid && !wb_blocked[0])};

    // The arbiter (jet BUG-006): arbiter_round_robin in grant/ACK mode.
    // The grant is registered and HELD until the burst's BRESP acks it, so
    // the held grant is the burst's owner: the write FSM leaves W_IDLE on
    // a valid grant and acks it on the cycle it leaves W_B; the arbiter
    // rotates only on that ACK (the next grant forms on the ACK edge when
    // another candidate is waiting, so back-to-back bursts keep the old
    // one-idle-cycle spacing).  The hand-written scan this replaces kept
    // the LAST match of a scan that ended at the previous winner: the
    // winner kept top priority instead of rotating.
    //
    // The arbiter is used as intended: request / grant / ACK, block_arb
    // tied off (it is a test hook).  A request it sees is still valid when
    // its grant appears: absorption requests and AWVALIDs drop only when
    // served, and a write-back about to be blocked by an absorption of its
    // line kicked this cycle has already dropped its request
    // (abs_kick_match, above).

    logic       w_gnt_valid;
    logic [3:0] w_gnt;
    logic [1:0] w_gnt_id;
    logic [3:0] w_gnt_ack;
    wire        w_burst_done = (wstate_q == W_B) && mem_bvalid
                               && mem_bready;
    assign      w_gnt_ack    = w_burst_done ? w_gnt : 4'b0000;

    arbiter_round_robin #(
        .CLIENTS      (4),
        .WAIT_GNT_ACK (1)
    ) u_w_arb (
        .clk          (clk),
        .rst_n        (rst_n),
        .block_arb    (1'b0),          // test hook only
        .request      (w_cand),
        .grant_ack    (w_gnt_ack),
        .grant_valid  (w_gnt_valid),
        .grant        (w_gnt),
        .grant_id     (w_gnt_id),
        .last_grant   ()
    );

    // the burst's owner, from the held grant: {absorb1, absorb0, cache1
    // wb, cache0 wb}
    wire        w_wr_is_abs = w_gnt_id[1];
    wire [1:0]  w_wr_owner  = {1'b0, w_gnt_id[0]};

    assign mem_awid     = w_wr_is_abs ? IW'(8'hA0 | 8'(w_wr_owner))
                                     : c_awid[1'(w_wr_owner)];
    assign mem_awaddr   = w_wr_is_abs ? abs_pend_addr_q[1'(w_wr_owner)]
                                     : c_awaddr[1'(w_wr_owner)];
    assign mem_awlen    = w_wr_is_abs ? 8'(FILL_BEATS - 1) : c_awlen[1'(w_wr_owner)];
    assign mem_awsize   = w_wr_is_abs ? 3'($clog2(STRB_W)) : c_awsize[1'(w_wr_owner)];
    assign mem_awburst  = w_wr_is_abs ? 2'b01 : c_awburst[1'(w_wr_owner)];
    assign mem_awlock   = w_wr_is_abs ? 1'b0 : c_awlock[1'(w_wr_owner)];
    assign mem_awcache  = w_wr_is_abs ? 4'b0000 : c_awcache[1'(w_wr_owner)];
    assign mem_awprot   = w_wr_is_abs ? 3'b000 : c_awprot[1'(w_wr_owner)];
    assign mem_awqos    = w_wr_is_abs ? 4'b0000 : c_awqos[1'(w_wr_owner)];
    assign mem_awregion = w_wr_is_abs ? 4'b0000 : c_awregion[1'(w_wr_owner)];
    assign mem_awuser   = w_wr_is_abs ? '0 : c_awuser[1'(w_wr_owner)];
    assign mem_awvalid  = (wstate_q == W_AW);

    logic [BUS_WIDTH-1:0] w_data;
    logic [STRB_W-1:0]    w_strb;
    logic                 w_last;
    assign w_data = w_wr_is_abs
        ? line_buf_q[1'(w_wr_owner)][32'(w_beat_q) * BUS_WIDTH +: BUS_WIDTH]
        : c_wdata[1'(w_wr_owner)];
    assign w_strb = w_wr_is_abs ? {STRB_W{1'b1}} : c_wstrb[1'(w_wr_owner)];
    assign w_last = w_wr_is_abs
        ? (w_beat_q == BEAT_INDEX_WIDTH'(FILL_BEATS - 1))
        : c_wlast[1'(w_wr_owner)];
    assign mem_wdata = w_data;
    assign mem_wstrb = w_strb;
    assign mem_wlast = w_last;
    assign mem_wuser = '0;
    assign mem_wvalid = (wstate_q == W_W)
                        && (w_wr_is_abs || c_wvalid[1'(w_wr_owner)]);

    assign c0_awready = (wstate_q == W_AW) && !w_wr_is_abs
                        && (w_wr_owner == 2'd0) && mem_awready;
    assign c1_awready = (wstate_q == W_AW) && !w_wr_is_abs
                        && (w_wr_owner == 2'd1) && mem_awready;
    assign c0_wready  = (wstate_q == W_W) && !w_wr_is_abs && (w_wr_owner == 2'd0)
                        && mem_wready;
    assign c1_wready  = (wstate_q == W_W) && !w_wr_is_abs && (w_wr_owner == 2'd1)
                        && mem_wready;

    assign c0_bvalid = (wstate_q == W_B) && !w_wr_is_abs && (w_wr_owner == 2'd0)
                       && mem_bvalid;
    assign c1_bvalid = (wstate_q == W_B) && !w_wr_is_abs && (w_wr_owner == 2'd1)
                       && mem_bvalid;
    assign c0_bid    = mem_bid;
    assign c1_bid    = mem_bid;
    assign c0_bresp  = mem_bresp;
    assign c1_bresp  = mem_bresp;
    assign c0_buser  = mem_buser;
    assign c1_buser  = mem_buser;
    assign mem_bready = (wstate_q == W_B)
                        && (w_wr_is_abs || c_bready[1'(w_wr_owner)]);

    // ------------------------------------------------------------------
    // Coherence FSM (owns: pend/buf/abs bookkeeping, snoop and AR/R flow)
    // ------------------------------------------------------------------
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            state_q            <= F_IDLE;
            grant_q            <= 1'b0;
            grant_addr_q       <= '0;
            grant_type_q       <= '0;
            no_data_txn_q      <= 1'b0;
            kill_q             <= 1'b0;
            ac_held_q          <= 1'b0;
            ac_snoop_q         <= '0;
            acsnoop_q          <= '0;
            rr_q               <= 1'b0;
            pend_cnt_q[0]      <= '0;
            pend_cnt_q[1]      <= '0;
            pend_ovf_q         <= '0;
            drain_vld_q        <= '0;
            drain_line_q[0]    <= '0;
            drain_line_q[1]    <= '0;
            buf_vld_q          <= '0;
            line_buf_q[0]      <= '0;
            line_buf_q[1]      <= '0;
            abs_pend_vld_q     <= '0;
            abs_pend_addr_q[0] <= '0;
            abs_pend_addr_q[1] <= '0;
            abs_req_q          <= '0;
            beat_q             <= '0;
            replay_rid_q       <= '0;
            crresp_q           <= '0;
            r_owner_q          <= 1'b0;
            beat_count_q       <= '0;
        end else begin
            // request pulse push / grant pop (per-direction FIFO)
            for (int i = 0; i < 2; i++) begin
                automatic logic push = coh_pulse_vld[i];
                automatic logic pop  = g_valid && ((g_dir == 1'b0) ? (i == 0) : (i == 1))
                                       && (state_q == F_IDLE);
                if (push && pop) begin
                    // grant the head (shift down); the new request takes
                    // the last valid slot (full: the freed tail)
                    for (int k = 0; k < PEND_DEPTH - 1; k++) begin
                        pend_line_q[i][k] <= pend_line_q[i][k+1];
                        pend_type_q[i][k] <= pend_type_q[i][k+1];
                    end
                    if (pend_cnt_q[i] == 3'(PEND_DEPTH)) begin
                        pend_line_q[i][PEND_DEPTH-1]
                            <= (i == 0) ? c0_coh_req_addr : c1_coh_req_addr;
                        pend_type_q[i][PEND_DEPTH-1]
                            <= (i == 0) ? c0_coh_req_type : c1_coh_req_type;
                    end else begin
                        pend_line_q[i][PEND_DEPTH-1] <= '0;
                        pend_type_q[i][PEND_DEPTH-1] <= '0;
                        pend_line_q[i][2'(pend_cnt_q[i]) - 2'd1]
                            <= (i == 0) ? c0_coh_req_addr : c1_coh_req_addr;
                        pend_type_q[i][2'(pend_cnt_q[i]) - 2'd1]
                            <= (i == 0) ? c0_coh_req_type : c1_coh_req_type;
                    end
                end else if (push) begin
                    if (pend_cnt_q[i] < 3'(PEND_DEPTH)) begin
                        pend_line_q[i][2'(pend_cnt_q[i])]
                            <= (i == 0) ? c0_coh_req_addr : c1_coh_req_addr;
                        pend_type_q[i][2'(pend_cnt_q[i])]
                            <= (i == 0) ? c0_coh_req_type : c1_coh_req_type;
                        pend_cnt_q[i] <= pend_cnt_q[i] + 3'd1;
                    end else begin
                        pend_ovf_q[i] <= 1'b1;   // debug; TB asserts never
                    end
                end else if (pop) begin
                    for (int k = 0; k < PEND_DEPTH - 1; k++) begin
                        pend_line_q[i][k] <= pend_line_q[i][k+1];
                        pend_type_q[i][k] <= pend_type_q[i][k+1];
                    end
                    pend_line_q[i][PEND_DEPTH-1] <= '0;
                    pend_type_q[i][PEND_DEPTH-1] <= '0;
                    pend_cnt_q[i] <= pend_cnt_q[i] - 3'd1;
                end
            end

            // absorption completion (observed from the write FSM)
            if ((wstate_q == W_B) && w_wr_is_abs && mem_bvalid) begin
                abs_pend_vld_q[1'(w_wr_owner)] <= 1'b0;
            end

            // drain guard: arm at transaction completion, drop once the
            // peer's FSM settles in a STABLE snoop-safe state. SNOOP is
            // deliberately not a clearing state -- it can be a detour from
            // an uncommitted fill (the pf bypass still armed), and clearing
            // there let a data-expecting AC in against the armed bypass.
            if (state_q == F_DONE) begin
                drain_vld_q[grant_q]  <= 1'b1;
                drain_line_q[grant_q] <= grant_addr_q;
            end else begin
                if (drain_vld_q[0]
                    && ((peer0_state_q == ST_IDLE) || (peer0_state_q == ST_LOOKUP)
                        || (peer0_state_q == ST_HIT_RD)
                        || (peer0_state_q == ST_HIT_WR)))
                    drain_vld_q[0] <= 1'b0;
                if (drain_vld_q[1]
                    && ((peer1_state_q == ST_IDLE) || (peer1_state_q == ST_LOOKUP)
                        || (peer1_state_q == ST_HIT_RD)
                        || (peer1_state_q == ST_HIT_WR)))
                    drain_vld_q[1] <= 1'b0;
            end

            // buffer free: at transaction end when no absorption trails,
            // or when a trailing absorption completes.  The replay guard
            // protects only the buffer the current grant is replaying
            // FROM: an absorption completing for the OTHER direction's
            // buffer must clear it now, because nothing else ever will --
            // its abs_pend flag drops below on this same BVALID, and the
            // F_DONE clear looks only at grant_q's buffer.  Unqualified,
            // `state_q != F_REPLAY_R` dropped that clear whenever the
            // peer's replay overlapped the BVALID: the stale buf_vld then
            // vetoed every later grant to that direction (g_take) and the
            // rig hung with the request pending and AR held (jet BUG-003,
            // pair rig s128w4 m16v1 fifo, SEED=54355, 2026-11-09).
            if ((state_q == F_DONE) && buf_vld_q[grant_q]
                && !abs_pend_vld_q[1'(grant_q)]) begin
                buf_vld_q[grant_q] <= 1'b0;
            end else if ((wstate_q == W_B) && w_wr_is_abs && mem_bvalid
                         && buf_vld_q[1'(w_wr_owner)]
                         && !(state_q == F_REPLAY_R
                              && 2'(grant_q) == w_wr_owner)
                         && !(state_q == F_REPLAY_AR
                              && 2'(grant_q) == w_wr_owner)) begin
                buf_vld_q[1'(w_wr_owner)] <= 1'b0;
            end

            unique case (state_q)
                F_IDLE: begin
                    if (g_valid) begin
                        grant_q       <= g_dir;
                        grant_addr_q  <= pend_line_q[1'(g_dir)][0];
                        grant_type_q  <= pend_type_q[1'(g_dir)][0];
                        no_data_txn_q <= (pend_type_q[1'(g_dir)][0]
                                            == 3'(AMBER_ACE_CLEAN_UNIQUE))
                                       || (pend_type_q[1'(g_dir)][0]
                                            == 3'(AMBER_ACE_MAKE_UNIQUE));
                        kill_q        <= g_kill;
                        acsnoop_q     <= g_kill ? ACSNOOP_MAKE_INVALID
                                      : map_snoop(pend_type_q[1'(g_dir)][0]);
                        rr_q          <= 1 - rr_q;
                        beat_count_q  <= '0;
                        state_q       <= F_AC;
                    end
                end

                F_AC: begin
                    ac_held_q  <= ac_present && !snoop_ac_accept;
                    ac_snoop_q <= ac_snoop;
                    if (snoop_ac_accept) begin
                        state_q      <= F_RESP;
                        beat_count_q <= '0;
                    end
                end

                F_RESP: begin
                    if (snoop_cd_beat) begin
                        line_buf_q[1'(grant_q)][32'(beat_count_q) * BUS_WIDTH
                                             +: BUS_WIDTH]
                            <= cddata_w[1'(1 - grant_q)];
                        beat_count_q <= beat_count_q + 8'd1;
                        if (snoop_cd_last) begin
                            buf_vld_q[grant_q] <= 1'b1;
                        end
                    end
                    if (snoop_cr_accept) begin
                        crresp_q <= crresp_w[1'(1 - grant_q)];
                        if (no_data_txn_q) begin
                            // CleanUnique / MakeUnique are no-data AR
                            // transactions: accept the AR and return a
                            // single RLAST beat, then finish.  A dirty
                            // peer's CleanInvalid answer (BUG-010) is
                            // absorbed into memory like any PassDirty.
                            if (crresp_w[1'(1 - grant_q)][AMBER_CRRESP_DT]
                                && crresp_w[1'(1 - grant_q)][AMBER_CRRESP_PD]) begin
                                abs_req_q[1'(grant_q)]       <= 1'b1;
                                abs_pend_vld_q[1'(grant_q)]  <= 1'b1;
                                abs_pend_addr_q[1'(grant_q)] <= grant_addr_q;
                            end
                            state_q <= F_NODATA_AR;
                        end else if (crresp_w[1'(1 - grant_q)][AMBER_CRRESP_DT]) begin
                            if (crresp_w[1'(1 - grant_q)][AMBER_CRRESP_PD]) begin
                                abs_req_q[1'(grant_q)]       <= 1'b1;
                                abs_pend_vld_q[1'(grant_q)]  <= 1'b1;
                                abs_pend_addr_q[1'(grant_q)] <= grant_addr_q;
                            end
                            state_q <= F_REPLAY_AR;
                        end else begin
                            state_q <= F_PASS_AR;
                        end
                    end
                end

                F_REPLAY_AR: begin
                    // swallow the requester's AR (arready driven high);
                    // the R beats replay from the buffer
                    if (c_arvalid[1'(grant_q)]) begin
                        replay_rid_q <= c_arid[1'(grant_q)];
                        beat_q       <= '0;
                        state_q      <= F_REPLAY_R;
                    end
                end

                F_REPLAY_R: begin
                    if (c_rready[1'(grant_q)]) begin
                        if (beat_q == BEAT_INDEX_WIDTH'(FILL_BEATS - 1)) begin
                            state_q <= F_DONE;
                        end else begin
                            beat_q <= beat_q + BEAT_INDEX_WIDTH'(1);
                        end
                    end
                end

                F_PASS_AR: begin
                    // forward the AR once no absorption to this line is
                    // pending (the memory image must be authoritative)
                    if (mem_arvalid && mem_arready) begin
                        r_owner_q <= grant_q;
                        state_q   <= F_PASS_R;
                    end
                end

                F_PASS_R: begin
                    if (mem_rvalid && c_rready[1'(r_owner_q)] && mem_rlast) begin
                        state_q <= F_DONE;
                    end
                end

                F_NODATA_AR: begin
                    if (c_arvalid[1'(grant_q)]) begin
                        replay_rid_q <= c_arid[1'(grant_q)];
                        state_q      <= F_NODATA_R;
                    end
                end

                F_NODATA_R: begin
                    if (c_rready[1'(grant_q)]) begin
                        state_q <= F_DONE;
                    end
                end

                F_DONE: begin
                    // the granted request was consumed at the grant; a
                    // follow-on pulse during this transaction stays pending
                    // (the pending latch is re-armed by its own pulse)
                    state_q <= F_IDLE;
                end

                default: state_q <= F_IDLE;
            endcase

            // absorption request consumed by the write port
            if ((wstate_q == W_AW) && w_wr_is_abs && mem_awready) begin
                abs_req_q[1'(w_wr_owner)] <= 1'b0;
            end
        end
    )

    // ------------------------------------------------------------------
    // Write FSM (owns only its own sequencing registers)
    // ------------------------------------------------------------------
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            wstate_q   <= W_IDLE;
            w_beat_q   <= '0;
        end else begin
            unique case (wstate_q)
                W_IDLE: begin
                    if (w_gnt_valid) begin
                        w_beat_q   <= '0;
                        wstate_q   <= W_AW;
                    end
                end
                W_AW: begin
                    if (mem_awready) begin
                        wstate_q <= W_W;
                    end
                end
                W_W: begin
                    if (mem_wvalid && mem_wready) begin
                        if (w_last) begin
                            wstate_q <= W_B;
                        end else begin
                            w_beat_q <= w_beat_q + BEAT_INDEX_WIDTH'(1);
                        end
                    end
                end
                W_B: begin
                    if (w_burst_done) begin   // acks the grant (u_w_arb)
                        wstate_q <= W_IDLE;
                    end
                end
                default: wstate_q <= W_IDLE;
            endcase
        end
    )

    // ------------------------------------------------------------------
    // Debug taps
    // ------------------------------------------------------------------
    assign dbg_state      = state_q;
    assign dbg_grant_dir  = grant_q;
    assign dbg_pend_vld   = {(pend_cnt_q[1] != 3'd0),
                             (pend_cnt_q[0] != 3'd0)};
    assign dbg_buf_vld    = buf_vld_q;
    assign dbg_abs_pend   = abs_pend_vld_q;
    assign dbg_kill       = issue_kill;
    assign dbg_acsnoop    = ac_snoop;
    assign dbg_grant_addr = grant_addr_q;

endmodule : jet_pair_fabric

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for jet_prime_pair_fabric (yosys-compatible) -- BOUNDED LIVENESS.
// Run with: sby jet_prime_pair_fabric_live.sby <task>
//
// jet-prime BUG-005: the pair fabric carried two defects onyx's liveness
// harness found in onyx_ccu (onyx generalized this fabric) -- the replay
// starvation (onyx BUG-006) and the write-back yield deadlock (onyx
// BUG-005).  This unit is the fabric's port of onyx's liveness wrapper
// (formal/onyx/onyx_ccu_live/formal_onyx_ccu_live.sv): bounded-progress
// claims as BMC safety ("X completes within B cycles of Y"), every bound
// DERIVED from the environment's constants and the RTL's fixed lengths,
// written out with its margin.
//
// Properties (each a saturating wait counter asserted below its bound, or a
// deadlock state asserted unreachable):
//   L2.rpl  a due replay (verdict in, AR taken, DataTransfer or no-data, not
//           yet replayed) has its last replay beat taken within B_L2RPL --
//           the K-burst rule (RPL_PRIO_BURSTS, r_rpl_prio).
//   L2.mr   a memory beat whose slot has its verdict is taken within
//           D_L2MR (EXACT): memory is delayed by at most one replay line.
//   L4.yield deadlock freedom of the younger-same-line write-back yield, as
//           safety: every yielding write-back has a same-line write-back to
//           yield TO that is not itself yielding.  NO one-write narrowing
//           (onyx's A-one-wr is not assumed): a cache may present its next
//           AW while its last one's W beats run, as AXI allows.
//   L4.rr   a write-back AW that stays a write-port candidate (presented,
//           not held) is accepted within B_L4RR -- the {wb0, wb1, absorb}
//           round-robin.
//   OWN     (unbounded, k-induction) r_rpl_prio implies !r_mem_own and
//           r_rpl_vld: the replay takes priority only at a burst boundary,
//           so the ~r_mem_own term of the replay select never decides.
//   RSTAB / RSRC  AXI R stability on both requester channels past the
//           depth where the K-burst priority first exists (the safety
//           unit's ap_r_stable runs to 24, short of it): RSTAB the full
//           payload at LIVE_E=1; RSRC its checkable form (source, ID,
//           RLAST) at LIVE_E=0 with the requesters' rready free.
// Not ported: onyx's L1b (grant fairness).  With two requesters the
// rotation r_rr = ~last gives the waiter priority at every unlock (jet-prime
// BUG-005's analysis); L1b exists for N >= 2 requesters PLUS the IO port.
// L2.mar / L2.abs / L3 were not asked for here (no BUG-005 change touches
// them) -- see the onyx unit for their shape.
//
// Geometry: the safety unit's -- ADDR_WIDTH=8 / LINE_BYTES=16 / BUS_WIDTH=32
// (FB = 4 beats a line) / AXI_ID_WIDTH=3 / FAB_SLOTS=4 / SNOOP_INFLIGHT=2 /
// RPL_PRIO_BURSTS=4.  The flat is the safety unit's (same Makefile recipe,
// byte-identical).
//
// Environment = the safety harness's assumption set (A-req, A-ar, A-done,
// A-wb, A-snoop, A-mem: ../jet_prime_pair_fabric/formal_jet_prime_pair_fabric.sv)
// with the CD-before-CR pairing made exact (onyx H1), plus the FAIRNESS
// layer, every rule parameterized by E (`LIVE_E`, the most cycles any
// environment agent may idle or stall at one handshake; this unit runs
// E = 0, except prove_rstab at E = 1 and prove_rsrc at E = 0 with the
// requesters' rready left free, F_RR_FREE).  Fairness keeps the protocol
// (handbook formal note, "a fair environment must keep the protocol"): a
// VALID the environment drives is held until its READY (the safety set's
// stability rules); fairness only says when it must come, and a READY may
// fall at most E cycles at a time.
//   F-rdy   every environment READY (acready, the caches' rready / bready,
//           memory arready / awready / wready) is low for at most E
//           consecutive cycles while its VALID is high;
//   F-ar    a cache presents its AR within E cycles of the fabric raising
//           arready (A-ar already fixes which AR it is);
//   F-done  a cache retires an entry within E cycles of its last R beat
//           (one retire a cycle per port: when several are overdue, the
//           one retired is an overdue one);
//   F-snoop a responder with an accepted AC outstanding idles (presents
//           neither CD nor CR) for at most E consecutive cycles;
//   F-mem   memory returns reads IN AR ORDER, one burst at a time (a
//           NARROWING of A-mem's free interleave -- as onyx's unit; the
//           K-burst counter counts bursts per direction and is argued for
//           in-order return), idling at most E cycles while a read is
//           outstanding; BVALID within E cycles of the last W beat;
//   F-w     a cache's W beats follow its accepted AW with at most E idle
//           cycles between beats, WLAST on the 4th; a write-back is a full
//           line (AWLEN 3, as jet-prime's WB buffer drains).
// No coherence assumption on write-backs (onyx's A-wb-coh) and no
// one-write assumption: none of these properties needs them.
//
// Every bound is a localparam computed from E and the geometry below, with
// its derivation; the .sby depth is init (2) + the task's largest asserted
// bound + 8 steps of setup room.  A wait counter with bound B cannot fail
// before step 2 + B, so a shallower depth passes by arithmetic alone.
//
// F-mem's in-order narrowing is the rig's memory: sdpram_slave_axi4_axi4
// queues burst commands two deep per direction and returns them in order
// (its header, "Burst concurrency").
//
// RESULTS: recorded in the .sby header (jet_prime_pair_fabric_live.sby).
//
// COUNTEREXAMPLES ON THE PRE-FIX RTL (git HEAD before BUG-005; the same
// harness and tasks, the committed pre-fix flat), converted:
//   L4.yield, FAIL at step 5 -- BUG-005's write-back yield deadlock.  Cache
//     0 presents a write-back to line 0 at step 2; at step 3 the fabric
//     takes it (awready) and cache 1 first presents its own write-back to
//     line 0, which is younger, so the sticky r_aw_yield[1] arms; at step 4
//     cache 0 presents its NEXT write-back to line 0 while the first one's
//     W beats run (AXI allows it; nothing in the fabric forbids it), and
//     that one is younger than cache 1's (r_aw_pres[1] & ~r_aw_pres[0]):
//     w_aw_younger = 2'b11 from step 4 on, each yields to the other, and
//     neither AW can be withdrawn.  Reachable in the real system only if a
//     cache presents a second same-line write-back before the first one's
//     BRESP: jet-prime's drain engine runs one write-back at a time, so on
//     the rigs it is latent (as BUG-005 said); the AXI contract allows it.
//     On the fixed RTL the same steps give r_aw_older[1] (cache 1 was
//     presented first, cache 0's was taken): cache 0's next one yields to
//     cache 1's, which is taken first.
//   L2.rpl (asserted bound lowered to 40 to get a trace cheaply), FAIL at
//     step 48 -- the replay starvation (onyx BUG-006's shape).  Every slot
//     is cache 1's; slot 1 is a CleanUnique (one no-data replay beat), its
//     verdict at step 7, loaded into cache 1's replay engine at step 8;
//     slots 0, 2 and 3 are fills with no DataTransfer, freed and re-granted
//     continuously, and memory returns their bursts back to back (rid 0, 2,
//     3, 0, ...) with a verdict-in memory beat for cache 1 in every cycle:
//     memory always wins the requester's R channel, the replay is never
//     presented, r_rpl_hold never arms, and the upgrade never completes.
//     Reachable: a cache with three fills streaming and a pending upgrade
//     (MSHR_COUNT 8 on the rigs).  At the real bound (118) see the .sby.

`ifndef LIVE_E
`define LIVE_E 0
`endif

module formal_jet_prime_pair_fabric_live #(
    parameter int AW = 8      // ADDR_WIDTH of the specialized flat
) (
    input  logic        clk,
    input  logic        rst_n,

    // cache 0 (free)
    input  logic [2:0]  c0_arid,
    input  logic [AW-1:0] c0_araddr,
    input  logic [7:0]  c0_arlen,
    input  logic [2:0]  c0_arsize,
    input  logic [1:0]  c0_arburst,
    input  logic        c0_arlock,
    input  logic [3:0]  c0_arcache,
    input  logic [2:0]  c0_arprot,
    input  logic [3:0]  c0_arqos,
    input  logic [3:0]  c0_arregion,
    input  logic        c0_aruser,
    input  logic        c0_arvalid,
    input  logic        c0_rready,
    input  logic [2:0]  c0_awid,
    input  logic [AW-1:0] c0_awaddr,
    input  logic [7:0]  c0_awlen,
    input  logic [2:0]  c0_awsize,
    input  logic [1:0]  c0_awburst,
    input  logic        c0_awlock,
    input  logic [3:0]  c0_awcache,
    input  logic [2:0]  c0_awprot,
    input  logic [3:0]  c0_awqos,
    input  logic [3:0]  c0_awregion,
    input  logic        c0_awuser,
    input  logic        c0_awvalid,
    input  logic [31:0] c0_wdata,
    input  logic [3:0]  c0_wstrb,
    input  logic        c0_wlast,
    input  logic        c0_wuser,
    input  logic        c0_wvalid,
    input  logic        c0_bready,

    // cache 1 (free)
    input  logic [2:0]  c1_arid,
    input  logic [AW-1:0] c1_araddr,
    input  logic [7:0]  c1_arlen,
    input  logic [2:0]  c1_arsize,
    input  logic [1:0]  c1_arburst,
    input  logic        c1_arlock,
    input  logic [3:0]  c1_arcache,
    input  logic [2:0]  c1_arprot,
    input  logic [3:0]  c1_arqos,
    input  logic [3:0]  c1_arregion,
    input  logic        c1_aruser,
    input  logic        c1_arvalid,
    input  logic        c1_rready,
    input  logic [2:0]  c1_awid,
    input  logic [AW-1:0] c1_awaddr,
    input  logic [7:0]  c1_awlen,
    input  logic [2:0]  c1_awsize,
    input  logic [1:0]  c1_awburst,
    input  logic        c1_awlock,
    input  logic [3:0]  c1_awcache,
    input  logic [2:0]  c1_awprot,
    input  logic [3:0]  c1_awqos,
    input  logic [3:0]  c1_awregion,
    input  logic        c1_awuser,
    input  logic        c1_awvalid,
    input  logic [31:0] c1_wdata,
    input  logic [3:0]  c1_wstrb,
    input  logic        c1_wlast,
    input  logic        c1_wuser,
    input  logic        c1_wvalid,
    input  logic        c1_bready,

    // snoop responders (free)
    input  logic        s0_acready,
    input  logic [4:0]  s0_crresp,
    input  logic        s0_crvalid,
    input  logic [31:0] s0_cddata,
    input  logic        s0_cdlast,
    input  logic        s0_cdvalid,
    input  logic        s1_acready,
    input  logic [4:0]  s1_crresp,
    input  logic        s1_crvalid,
    input  logic [31:0] s1_cddata,
    input  logic        s1_cdlast,
    input  logic        s1_cdvalid,

    // D-8 request / retire sidebands (free)
    input  logic        c0_coh_req_valid,
    input  logic [AW-1:0] c0_coh_req_addr,
    input  logic [2:0]  c0_coh_req_type,
    input  logic        c1_coh_req_valid,
    input  logic [AW-1:0] c1_coh_req_addr,
    input  logic [2:0]  c1_coh_req_type,
    input  logic        c0_coh_done_valid,
    input  logic [2:0]  c0_coh_done_id,
    input  logic        c1_coh_done_valid,
    input  logic [2:0]  c1_coh_done_id,

    // shared memory (free)
    input  logic        mem_arready,
    input  logic [2:0]  mem_rid,
    input  logic [31:0] mem_rdata,
    input  logic [1:0]  mem_rresp,
    input  logic        mem_rlast,
    input  logic        mem_ruser,
    input  logic        mem_rvalid,
    input  logic        mem_awready,
    input  logic        mem_wready,
    input  logic [2:0]  mem_bid,
    input  logic [1:0]  mem_bresp,
    input  logic        mem_buser,
    input  logic        mem_bvalid
);

    // ------------------------------------------------------------------
    // Geometry (the specialized flat is parameterless; these mirror it)
    // ------------------------------------------------------------------
    localparam SLOTS   = 4;
    localparam LINE_W  = AW - 4;
    localparam OFF_W   = 4;
    localparam IW      = 3;
    localparam FB      = 4;           // beats per line
    localparam NW      = 3;           // write-port candidates {wb0, wb1, absorb}

    localparam [2:0] REQ_RU   = 3'b001;
    localparam [2:0] REQ_CU   = 3'b010;
    localparam [2:0] REQ_WB   = 3'b100;
    localparam [2:0] REQ_RNSD = 3'b110;
    localparam [3:0] ACSNOOP_MAKE_INVALID = 4'hD;   // IHI0022 0b1101 (common-ip BUG-003)
    localparam CR_DT = 0;
    localparam CR_PD = 2;

    // ------------------------------------------------------------------
    // Bounds (derived; E = LIVE_E).  Every term is a fixed length of the
    // RTL or an environment constant; the asserted value adds the margin
    // stated with it (~20 %: B = D + (D+4)/5, as onyx and jet-prime).
    // ------------------------------------------------------------------
    localparam integer E   = `LIVE_E;
    // one write-port burst including its selecting IDLE cycle: IDLE 1, AW
    // 1+E (awready), FB W beats at 1+2E (source gap + wready), B 1+2E
    // (BVALID gap + the source's bready).  7 at E = 0.
    localparam integer T_W  = 1 + (1 + E) + FB * (1 + 2 * E) + (1 + 2 * E);
    // L4.rr -- a write-back AW that stays a candidate is accepted within:
    // the burst in flight (<= T_W - 1), at most NW-1 = 2 candidates ahead
    // of it in the round-robin (r_w_rr <= selected + 1, so a candidate
    // present throughout only moves up), each a full burst T_W, then its
    // own IDLE select + AW (2+E).  Counted as NW*T_W + 2 + E: 23 at E = 0.
    localparam integer D_L4RR  = NW * T_W + 2 + E;
    localparam integer B_L4RR  = D_L4RR + (D_L4RR + 4) / 5;      // 28
    // L2.mr -- a memory beat whose slot has its verdict (forward or drop)
    // waits only while the replay of its direction is presented over it.
    // With a memory beat wanting the channel the replay is presented on
    // r_rpl_hold (a replay beat already presented and refused: it stays,
    // AXI) or on r_rpl_prio & ~r_mem_own (it lost K whole bursts); either
    // way that replay goes out to its last beat -- FB beats at 1+E -- and
    // the next replay loads with r_rpl_prio clear, so the two do not
    // chain.  Plus the requester's rready stall (E): FB*(1+E) + E -- 4 at
    // E = 0.  EXACT, no margin.  (Before BUG-005 memory always won: 0.)
    localparam integer D_L2MR  = FB * (1 + E) + E;
    // L2.rpl -- a due replay has its last replay beat taken within (the
    // K-burst rule, K = RPL_PRIO_BURSTS = 4 in the flat): a loaded replay
    // yields to its direction's memory stream for the rest of the burst
    // running when it loaded (that burst never counts, <= FB-1 beats) plus
    // K whole bursts (each counted at its RLAST once its first beat was
    // taken while the replay waited, K*FB beats); r_rpl_prio then arms
    // and the replay goes out whole (FB beats) -- per line < (K+2)*FB
    // beats at 1+E (a gap in the memory stream only lets the replay out
    // sooner).  Lines: the engine picks the lowest-index due slot when it
    // frees, so at most SLOTS-1 other slots' lines are ahead of it, plus
    // its own: SLOTS lines, + the engine's pick and the done flag (2).
    // 98 at K = 4, E = 0 -- the same form as onyx's (one requester's four
    // slots there, the whole table here).  The derivation counts each
    // other slot ONCE; a lower-index slot freed, re-granted and due again
    // inside one replay would be a further line, which the derivation does
    // not exclude and the BMC checks.
    localparam integer K_RPL   = 4;        // the flat's RPL_PRIO_BURSTS (Makefile --param)
    localparam integer D_L2RPL = SLOTS * (K_RPL + 2) * FB * (1 + E) + 2;
`ifdef B_RPL_OVR
    // a smaller asserted bound, for a cheap counterexample trace on the
    // pre-fix RTL only (the scratch runs); never set in the committed .sby
    localparam integer B_L2RPL = `B_RPL_OVR;
`else
    localparam integer B_L2RPL = D_L2RPL + (D_L2RPL + 4) / 5;    // 118
`endif

    function automatic [LINE_W-1:0] line_of(input [AW-1:0] a);
        line_of = a[AW-1:OFF_W];
    endfunction
    function automatic is_nodata(input [2:0] t);
        is_nodata = (t == REQ_CU) || (t == 3'b011);
    endfunction
    function automatic [2:0] d3(input [5:0] f, input d);
        d3 = f[d*3 +: 3];
    endfunction

    // ------------------------------------------------------------------
    // DUT outputs
    // ------------------------------------------------------------------
    logic        c0_arready, c1_arready;
    logic [2:0]  c0_rid, c1_rid;
    logic [31:0] c0_rdata, c1_rdata;
    logic [1:0]  c0_rresp, c1_rresp;
    logic        c0_rlast, c1_rlast;
    logic        c0_ruser, c1_ruser;
    logic        c0_rvalid, c1_rvalid;
    logic        c0_awready, c1_awready;
    logic        c0_wready, c1_wready;
    logic [2:0]  c0_bid, c1_bid;
    logic [1:0]  c0_bresp, c1_bresp;
    logic        c0_buser, c1_buser;
    logic        c0_bvalid, c1_bvalid;
    logic [AW-1:0] s0_acaddr, s1_acaddr;
    logic [3:0]  s0_acsnoop, s1_acsnoop;
    logic [2:0]  s0_acprot, s1_acprot;
    logic        s0_acvalid, s1_acvalid;
    logic        s0_crready, s1_crready;
    logic        s0_cdready, s1_cdready;
    logic [2:0]  mem_arid;
    logic [AW-1:0] mem_araddr;
    logic [7:0]  mem_arlen;
    logic [2:0]  mem_arsize;
    logic [1:0]  mem_arburst;
    logic        mem_arlock;
    logic [3:0]  mem_arcache;
    logic [2:0]  mem_arprot;
    logic [3:0]  mem_arqos;
    logic [3:0]  mem_arregion;
    logic        mem_aruser;
    logic        mem_arvalid;
    logic        mem_rready;
    logic [2:0]  mem_awid;
    logic [AW-1:0] mem_awaddr;
    logic [7:0]  mem_awlen;
    logic [2:0]  mem_awsize;
    logic [1:0]  mem_awburst;
    logic        mem_awlock;
    logic [3:0]  mem_awcache;
    logic [2:0]  mem_awprot;
    logic [3:0]  mem_awqos;
    logic [3:0]  mem_awregion;
    logic        mem_awuser;
    logic        mem_awvalid;
    logic [31:0] mem_wdata;
    logic [3:0]  mem_wstrb;
    logic        mem_wlast;
    logic        mem_wuser;
    logic        mem_wvalid;
    logic        mem_bready;
    logic        dbg_busy;
    logic [3:0]  dbg_slot_vld;
    logic [1:0]  dbg_pend_vld;
    logic        dbg_abs_pend;
    logic        dbg_grant;
    logic        dbg_grant_dir;
    logic [AW-1:0] dbg_grant_addr;
    logic [1:0]  dbg_grant_slot;

    // exposed internals (the .sby `expose`).  Every one of these exists in
    // the pre-fix RTL too, so the property tasks run unchanged on it; the
    // fix's own registers (r_rpl_prio, r_mem_own) are exposed only for the
    // tasks that read them (cover, prove_own).
    logic [3:0]  obs_cr_done, obs_dt, obs_nodata, obs_ar_taken, obs_rpl_done, obs_pd, obs_dir;
    logic [1:0]  obs_rpl_vld, obs_aw_younger, obs_wb_blocked, obs_mem_pres, obs_rpl_pres;
    logic [1:0]  obs_wstate, obs_w_sel;
`ifdef P_FIXREGS
    logic [1:0]  obs_rpl_prio, obs_mem_own;
`endif

    jet_prime_pair_fabric dut (
        .clk(clk), .rst_n(rst_n),
        .c0_arid(c0_arid), .c0_araddr(c0_araddr), .c0_arlen(c0_arlen), .c0_arsize(c0_arsize),
        .c0_arburst(c0_arburst), .c0_arlock(c0_arlock), .c0_arcache(c0_arcache), .c0_arprot(c0_arprot),
        .c0_arqos(c0_arqos), .c0_arregion(c0_arregion), .c0_aruser(c0_aruser), .c0_arvalid(c0_arvalid),
        .c0_arready(c0_arready), .c0_rid(c0_rid), .c0_rdata(c0_rdata), .c0_rresp(c0_rresp),
        .c0_rlast(c0_rlast), .c0_ruser(c0_ruser), .c0_rvalid(c0_rvalid), .c0_rready(c0_rready),
        .c0_awid(c0_awid), .c0_awaddr(c0_awaddr), .c0_awlen(c0_awlen), .c0_awsize(c0_awsize),
        .c0_awburst(c0_awburst), .c0_awlock(c0_awlock), .c0_awcache(c0_awcache), .c0_awprot(c0_awprot),
        .c0_awqos(c0_awqos), .c0_awregion(c0_awregion), .c0_awuser(c0_awuser), .c0_awvalid(c0_awvalid),
        .c0_awready(c0_awready), .c0_wdata(c0_wdata), .c0_wstrb(c0_wstrb), .c0_wlast(c0_wlast),
        .c0_wuser(c0_wuser), .c0_wvalid(c0_wvalid), .c0_wready(c0_wready), .c0_bid(c0_bid),
        .c0_bresp(c0_bresp), .c0_buser(c0_buser), .c0_bvalid(c0_bvalid), .c0_bready(c0_bready),
        .c1_arid(c1_arid), .c1_araddr(c1_araddr), .c1_arlen(c1_arlen), .c1_arsize(c1_arsize),
        .c1_arburst(c1_arburst), .c1_arlock(c1_arlock), .c1_arcache(c1_arcache), .c1_arprot(c1_arprot),
        .c1_arqos(c1_arqos), .c1_arregion(c1_arregion), .c1_aruser(c1_aruser), .c1_arvalid(c1_arvalid),
        .c1_arready(c1_arready), .c1_rid(c1_rid), .c1_rdata(c1_rdata), .c1_rresp(c1_rresp),
        .c1_rlast(c1_rlast), .c1_ruser(c1_ruser), .c1_rvalid(c1_rvalid), .c1_rready(c1_rready),
        .c1_awid(c1_awid), .c1_awaddr(c1_awaddr), .c1_awlen(c1_awlen), .c1_awsize(c1_awsize),
        .c1_awburst(c1_awburst), .c1_awlock(c1_awlock), .c1_awcache(c1_awcache), .c1_awprot(c1_awprot),
        .c1_awqos(c1_awqos), .c1_awregion(c1_awregion), .c1_awuser(c1_awuser), .c1_awvalid(c1_awvalid),
        .c1_awready(c1_awready), .c1_wdata(c1_wdata), .c1_wstrb(c1_wstrb), .c1_wlast(c1_wlast),
        .c1_wuser(c1_wuser), .c1_wvalid(c1_wvalid), .c1_wready(c1_wready), .c1_bid(c1_bid),
        .c1_bresp(c1_bresp), .c1_buser(c1_buser), .c1_bvalid(c1_bvalid), .c1_bready(c1_bready),
        .s0_acaddr(s0_acaddr), .s0_acsnoop(s0_acsnoop), .s0_acprot(s0_acprot), .s0_acvalid(s0_acvalid),
        .s0_acready(s0_acready), .s0_crresp(s0_crresp), .s0_crvalid(s0_crvalid), .s0_crready(s0_crready),
        .s0_cddata(s0_cddata), .s0_cdlast(s0_cdlast), .s0_cdvalid(s0_cdvalid), .s0_cdready(s0_cdready),
        .s1_acaddr(s1_acaddr), .s1_acsnoop(s1_acsnoop), .s1_acprot(s1_acprot), .s1_acvalid(s1_acvalid),
        .s1_acready(s1_acready), .s1_crresp(s1_crresp), .s1_crvalid(s1_crvalid), .s1_crready(s1_crready),
        .s1_cddata(s1_cddata), .s1_cdlast(s1_cdlast), .s1_cdvalid(s1_cdvalid), .s1_cdready(s1_cdready),
        .c0_coh_req_valid(c0_coh_req_valid), .c0_coh_req_addr(c0_coh_req_addr), .c0_coh_req_type(c0_coh_req_type),
        .c1_coh_req_valid(c1_coh_req_valid), .c1_coh_req_addr(c1_coh_req_addr), .c1_coh_req_type(c1_coh_req_type),
        .c0_coh_done_valid(c0_coh_done_valid), .c0_coh_done_id(c0_coh_done_id),
        .c1_coh_done_valid(c1_coh_done_valid), .c1_coh_done_id(c1_coh_done_id),
        .mem_arid(mem_arid), .mem_araddr(mem_araddr), .mem_arlen(mem_arlen), .mem_arsize(mem_arsize),
        .mem_arburst(mem_arburst), .mem_arlock(mem_arlock), .mem_arcache(mem_arcache), .mem_arprot(mem_arprot),
        .mem_arqos(mem_arqos), .mem_arregion(mem_arregion), .mem_aruser(mem_aruser), .mem_arvalid(mem_arvalid),
        .mem_arready(mem_arready), .mem_rid(mem_rid), .mem_rdata(mem_rdata), .mem_rresp(mem_rresp),
        .mem_rlast(mem_rlast), .mem_ruser(mem_ruser), .mem_rvalid(mem_rvalid), .mem_rready(mem_rready),
        .mem_awid(mem_awid), .mem_awaddr(mem_awaddr), .mem_awlen(mem_awlen), .mem_awsize(mem_awsize),
        .mem_awburst(mem_awburst), .mem_awlock(mem_awlock), .mem_awcache(mem_awcache), .mem_awprot(mem_awprot),
        .mem_awqos(mem_awqos), .mem_awregion(mem_awregion), .mem_awuser(mem_awuser), .mem_awvalid(mem_awvalid),
        .mem_awready(mem_awready), .mem_wdata(mem_wdata), .mem_wstrb(mem_wstrb), .mem_wlast(mem_wlast),
        .mem_wuser(mem_wuser), .mem_wvalid(mem_wvalid), .mem_wready(mem_wready), .mem_bid(mem_bid),
        .mem_bresp(mem_bresp), .mem_buser(mem_buser), .mem_bvalid(mem_bvalid), .mem_bready(mem_bready),
        .dbg_busy(dbg_busy), .dbg_slot_vld(dbg_slot_vld), .dbg_pend_vld(dbg_pend_vld),
        .dbg_abs_pend(dbg_abs_pend), .dbg_grant(dbg_grant), .dbg_grant_dir(dbg_grant_dir),
        .dbg_grant_addr(dbg_grant_addr), .dbg_grant_slot(dbg_grant_slot),
        // exposed
        .r_cr_done(obs_cr_done), .r_dt(obs_dt), .r_nodata(obs_nodata), .r_ar_taken(obs_ar_taken),
        .r_rpl_done(obs_rpl_done), .r_pd(obs_pd), .r_dir(obs_dir), .r_rpl_vld(obs_rpl_vld),
        .w_aw_younger(obs_aw_younger), .w_wb_blocked(obs_wb_blocked),
        .w_mem_pres(obs_mem_pres), .w_rpl_pres(obs_rpl_pres),
        .r_wstate(obs_wstate), .r_w_sel(obs_w_sel)
`ifdef P_FIXREGS
        , .r_rpl_prio(obs_rpl_prio), .r_mem_own(obs_mem_own)
`endif
    );

    // ------------------------------------------------------------------
    // Per-direction / per-peer aggregation (packed, bit d / p)
    // ------------------------------------------------------------------
    wire [1:0]  c_arvalid  = {c1_arvalid, c0_arvalid};
    wire [1:0]  c_arready  = {c1_arready, c0_arready};
    wire [1:0]  c_ar_hs    = c_arvalid & c_arready;
    wire [5:0]  c_arid_f   = {c1_arid, c0_arid};
    wire [2*AW-1:0] c_araddr_f = {c1_araddr, c0_araddr};
    wire [15:0] c_arlen_f  = {c1_arlen, c0_arlen};
    wire [1:0]  c_rvalid   = {c1_rvalid, c0_rvalid};
    wire [1:0]  c_rready   = {c1_rready, c0_rready};
    wire [1:0]  c_r_hs     = c_rvalid & c_rready;
    wire [5:0]  c_rid_f    = {c1_rid, c0_rid};
    wire [1:0]  c_rlast    = {c1_rlast, c0_rlast};
    wire [1:0]  c_awvalid  = {c1_awvalid, c0_awvalid};
    wire [1:0]  c_awready  = {c1_awready, c0_awready};
    wire [1:0]  c_aw_hs    = c_awvalid & c_awready;
    wire [5:0]  c_awid_f   = {c1_awid, c0_awid};
    wire [2*AW-1:0] c_awaddr_f = {c1_awaddr, c0_awaddr};
    wire [15:0] c_awlen_f  = {c1_awlen, c0_awlen};
    wire [1:0]  c_wvalid   = {c1_wvalid, c0_wvalid};
    wire [1:0]  c_wready   = {c1_wready, c0_wready};
    wire [1:0]  c_w_hs     = c_wvalid & c_wready;
    wire [1:0]  c_wlast    = {c1_wlast, c0_wlast};
    wire [1:0]  c_bvalid   = {c1_bvalid, c0_bvalid};
    wire [1:0]  c_bready   = {c1_bready, c0_bready};

    wire [1:0]  req_vld    = {c1_coh_req_valid, c0_coh_req_valid};
    wire [2*AW-1:0] req_addr_f = {c1_coh_req_addr, c0_coh_req_addr};
    wire [5:0]  req_type_f = {c1_coh_req_type, c0_coh_req_type};
    wire [1:0]  done_vld   = {c1_coh_done_valid, c0_coh_done_valid};
    wire [5:0]  done_id_f  = {c1_coh_done_id, c0_coh_done_id};

    wire [1:0]  acvalid    = {s1_acvalid, s0_acvalid};
    wire [1:0]  acready    = {s1_acready, s0_acready};
    wire [1:0]  ac_hs      = acvalid & acready;
    wire [7:0]  acsnoop_f  = {s1_acsnoop, s0_acsnoop};
    wire [1:0]  crvalid    = {s1_crvalid, s0_crvalid};
    wire [1:0]  crready    = {s1_crready, s0_crready};
    wire [1:0]  cr_hs      = crvalid & crready;
    wire [1:0]  cr_dt      = {s1_crresp[CR_DT], s0_crresp[CR_DT]};
    wire [1:0]  cr_pd      = {s1_crresp[CR_PD], s0_crresp[CR_PD]};
    wire [1:0]  cdvalid    = {s1_cdvalid, s0_cdvalid};
    wire [1:0]  cdready    = {s1_cdready, s0_cdready};
    wire [1:0]  cd_hs      = cdvalid & cdready;
    wire [1:0]  cdlast     = {s1_cdlast, s0_cdlast};

    wire        mar_hs = mem_arvalid & mem_arready;
    wire        mr_hs  = mem_rvalid & mem_rready;
    wire        mw_hs  = mem_wvalid & mem_wready;
    wire        mb_hs  = mem_bvalid & mem_bready;
    wire [1:0]  mr_slot = mem_rid[1:0];

    // ------------------------------------------------------------------
    // House reset protocol; every environment VALID low under reset
    // ------------------------------------------------------------------
    reg [7:0] f_past_valid = 0;
    always @(posedge clk)
        f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);

    initial assume (!rst_n);
    always @(posedge clk) begin
        if (f_past_valid >= 2) assume (rst_n);
        else                   assume (!rst_n);
    end
    always @(*) begin
        if (!rst_n) begin
            as_rst_quiet: assume (!c0_arvalid && !c1_arvalid && !c0_awvalid && !c1_awvalid
                                  && !c0_wvalid && !c1_wvalid && !s0_crvalid && !s1_crvalid
                                  && !s0_cdvalid && !s1_cdvalid && !c0_coh_req_valid
                                  && !c1_coh_req_valid && !c0_coh_done_valid && !c1_coh_done_valid
                                  && !mem_rvalid && !mem_bvalid);
        end
    end
    wire f_live = rst_n && (f_past_valid >= 2);

    integer d, p, s, k, i;

    // ------------------------------------------------------------------
    // Cache model (A-req / A-ar / A-done; the safety set), per cache d
    // ------------------------------------------------------------------
    reg [2:0]           q_cnt   [0:1];
    reg [4*LINE_W-1:0]  q_line  [0:1];
    reg [3:0]           q_nd    [0:1];
    reg [7:0]           f_infl  [0:1];
    reg [7:0]           f_last  [0:1];
    always @(posedge clk) begin
        if (!rst_n) begin
            for (d = 0; d < 2; d = d + 1) begin
                q_cnt[d]  <= 3'd0;
                q_line[d] <= '0;
                q_nd[d]   <= 4'd0;
                f_infl[d] <= 8'd0;
                f_last[d] <= 8'd0;
            end
        end else begin
            for (d = 0; d < 2; d = d + 1) begin
                if (c_ar_hs[d]) begin
                    q_line[d] <= {{LINE_W{1'b0}}, q_line[d][4*LINE_W-1:LINE_W]};
                    q_nd[d]   <= {1'b0, q_nd[d][3:1]};
                end
                if (req_vld[d] && (d3(req_type_f, d) != REQ_WB)) begin
                    for (k = 0; k < 4; k = k + 1) begin
                        if (k == (q_cnt[d] - (c_ar_hs[d] ? 1 : 0))) begin
                            q_line[d][k*LINE_W +: LINE_W] <= line_of(req_addr_f[d*AW +: AW]);
                            q_nd[d][k] <= is_nodata(d3(req_type_f, d));
                        end
                    end
                    q_cnt[d] <= q_cnt[d] + 3'd1 - (c_ar_hs[d] ? 3'd1 : 3'd0);
                end else if (c_ar_hs[d]) begin
                    q_cnt[d] <= q_cnt[d] - 3'd1;
                end
                if (c_ar_hs[d]) f_infl[d][d3(c_arid_f, d)] <= 1'b1;
                if (c_r_hs[d] && c_rlast[d]) f_last[d][d3(c_rid_f, d)] <= 1'b1;
                if (done_vld[d]) begin
                    f_infl[d][d3(done_id_f, d)] <= 1'b0;
                    f_last[d][d3(done_id_f, d)] <= 1'b0;
                end
            end
        end
    end

    reg [1:0]  ar_v_d, ar_r_d, aw_v_d, aw_r_d, w_v_d, w_r_d, w_last_d;
    reg [5:0]  ar_id_d, aw_id_d;
    reg [2*AW-1:0] ar_addr_d, aw_addr_d;
    reg [15:0] ar_len_d, aw_len_d;
    always @(posedge clk) begin
        ar_v_d <= c_arvalid;  ar_r_d <= c_arready;  ar_id_d <= c_arid_f;
        ar_addr_d <= c_araddr_f;  ar_len_d <= c_arlen_f;
        aw_v_d <= c_awvalid;  aw_r_d <= c_awready;  aw_id_d <= c_awid_f;
        aw_addr_d <= c_awaddr_f;  aw_len_d <= c_awlen_f;
        w_v_d <= c_wvalid;  w_r_d <= c_wready;  w_last_d <= c_wlast;
    end

    always @(posedge clk) begin
        if (f_live) begin
            for (d = 0; d < 2; d = d + 1) begin
                assume /* as_req_type */ (!req_vld[d]
                    || (d3(req_type_f, d) == REQ_RNSD) || (d3(req_type_f, d) == REQ_RU)
                    || (d3(req_type_f, d) == REQ_CU)   || (d3(req_type_f, d) == REQ_WB));
                assume /* as_req_depth */ (!(req_vld[d] && (d3(req_type_f, d) != REQ_WB))
                    || (q_cnt[d] < 3'd4) || c_ar_hs[d]);
                assume /* as_ar_head */ (!c_arvalid[d]
                    || ((q_cnt[d] != 3'd0)
                        && (line_of(c_araddr_f[d*AW +: AW]) == q_line[d][0 +: LINE_W])
                        && (c_arlen_f[d*8 +: 8] == (q_nd[d][0] ? 8'd0 : 8'd3))));
                assume /* as_ar_fresh */ (!c_arvalid[d] || !f_infl[d][d3(c_arid_f, d)]);
                assume /* as_ar_stable */ (!(ar_v_d[d] && !ar_r_d[d])
                    || (c_arvalid[d] && (d3(c_arid_f, d) == d3(ar_id_d, d))
                        && (c_araddr_f[d*AW +: AW] == ar_addr_d[d*AW +: AW])
                        && (c_arlen_f[d*8 +: 8] == ar_len_d[d*8 +: 8])));
                assume /* as_done */ (!done_vld[d]
                    || (f_infl[d][d3(done_id_f, d)] && f_last[d][d3(done_id_f, d)]));
                assume /* as_aw_stable */ (!(aw_v_d[d] && !aw_r_d[d])
                    || (c_awvalid[d] && (d3(c_awid_f, d) == d3(aw_id_d, d))
                        && (c_awaddr_f[d*AW +: AW] == aw_addr_d[d*AW +: AW])
                        && (c_awlen_f[d*8 +: 8] == aw_len_d[d*8 +: 8])));
                assume /* as_w_stable */ (!(w_v_d[d] && !w_r_d[d])
                    || (c_wvalid[d] && (c_wlast[d] == w_last_d[d])));
            end
        end
    end

    // ------------------------------------------------------------------
    // Snoop responder model (A-snoop; the safety set), per peer p
    // ------------------------------------------------------------------
    reg [1:0] sn_out  [0:1];
    reg [7:0] sn_type [0:1];   // 2 entries x ACSNOOP, head at [3:0]
    reg [2:0] cd_cnt  [0:1];
    always @(posedge clk) begin
        if (!rst_n) begin
            for (p = 0; p < 2; p = p + 1) begin
                sn_out[p]  <= 2'd0;
                sn_type[p] <= 8'd0;
                cd_cnt[p]  <= 3'd0;
            end
        end else begin
            for (p = 0; p < 2; p = p + 1) begin
                if (cr_hs[p]) sn_type[p] <= {4'd0, sn_type[p][7:4]};
                if (ac_hs[p]) begin
                    if ((sn_out[p] - (cr_hs[p] ? 2'd1 : 2'd0)) == 2'd0)
                        sn_type[p][3:0] <= acsnoop_f[p*4 +: 4];
                    else
                        sn_type[p][7:4] <= acsnoop_f[p*4 +: 4];
                end
                sn_out[p] <= sn_out[p] + (ac_hs[p] ? 2'd1 : 2'd0) - (cr_hs[p] ? 2'd1 : 2'd0);
                if (cr_hs[p])      cd_cnt[p] <= 3'd0;
                else if (cd_hs[p]) cd_cnt[p] <= cd_cnt[p] + 3'd1;
            end
        end
    end

    reg [1:0] cd_v_d, cd_r_d, cd_l_d;
    always @(posedge clk) begin
        cd_v_d <= cdvalid;  cd_r_d <= cdready;  cd_l_d <= cdlast;
    end

    always @(posedge clk) begin
        if (f_live) begin
            for (p = 0; p < 2; p = p + 1) begin
                assume /* as_cr_outstanding */ (!crvalid[p] || (sn_out[p] != 2'd0));
                assume /* as_cd_outstanding */ (!cdvalid[p] || ((sn_out[p] != 2'd0) && (cd_cnt[p] < 3'd4)));
                assume /* as_cd_last */ (!cdvalid[p] || (cdlast[p] == (cd_cnt[p] == 3'd3)));
                // CD-before-CR, both halves exact (onyx H1): a DT CR after the
                // 4th beat is TRANSFERRED (it may share the CR's cycle only if
                // it handshakes there); a non-DT CR carries no beat, not even
                // in its own cycle
                assume /* as_cr_cd_pairing */ (!crvalid[p]
                    || (cr_dt[p] ? ((cd_cnt[p] == 3'd4) || ((cd_cnt[p] == 3'd3) && cd_hs[p]))
                                 : ((cd_cnt[p] == 3'd0) && !cdvalid[p])));
                assume /* as_cd_stable */ (!(cd_v_d[p] && !cd_r_d[p] && (sn_out[p] != 2'd0))
                    || (cdvalid[p] && (cdlast[p] == cd_l_d[p])));
                assume /* as_cr_pd_dt */ (!crvalid[p] || !cr_pd[p] || cr_dt[p]);
                assume /* as_cr_mi_nodt */ (!(crvalid[p] && (sn_type[p][3:0] == ACSNOOP_MAKE_INVALID))
                    || !cr_dt[p]);
            end
        end
    end

    // ------------------------------------------------------------------
    // Memory model (A-mem; the safety set) + F-mem's in-order return: the
    // reads issued, in AR order (slot ids, head at [1:0])
    // ------------------------------------------------------------------
    reg [3:0] mo;
    reg [7:0] mbeat;
    reg       wo;
    reg [7:0] mq;          // 4 x slot id, head at [1:0]
    reg [2:0] mq_cnt;
    reg       mr_v_d, mr_r_d, mr_last_d;
    reg [2:0] mr_id_d;
    reg [31:0] mr_data_d;
    reg [1:0] mr_resp_d;
    wire      mr_done = mr_hs && mem_rlast;
    always @(posedge clk) begin
        if (!rst_n) begin
            mo <= 4'd0;  mbeat <= 8'd0;  wo <= 1'b0;
            mq <= 8'd0;  mq_cnt <= 3'd0;
        end else begin
            if (mar_hs) begin
                mo[mem_arid[1:0]] <= 1'b1;
                mbeat[mem_arid[1:0]*2 +: 2] <= 2'd0;
            end
            if (mr_hs) begin
                mbeat[mr_slot*2 +: 2] <= mbeat[mr_slot*2 +: 2] + 2'd1;
                if (mem_rlast) mo[mr_slot] <= 1'b0;
            end
            if (mw_hs && mem_wlast) wo <= 1'b1;
            if (mb_hs) wo <= 1'b0;
            if (mr_done && mar_hs) begin
                mq <= ({6'd0, mem_arid[1:0]} << ((mq_cnt - 3'd1) * 2)) | {2'd0, mq[7:2]};
            end else if (mr_done) begin
                mq <= {2'd0, mq[7:2]};
                mq_cnt <= mq_cnt - 3'd1;
            end else if (mar_hs) begin
                mq <= mq | ({6'd0, mem_arid[1:0]} << (mq_cnt * 2));
                mq_cnt <= mq_cnt + 3'd1;
            end
        end
        mr_v_d <= mem_rvalid;  mr_r_d <= mem_rready;  mr_id_d <= mem_rid;
        mr_data_d <= mem_rdata;  mr_resp_d <= mem_rresp;  mr_last_d <= mem_rlast;
    end

    always @(posedge clk) begin
        if (f_live) begin
            as_mr_outstanding: assume (!mem_rvalid || (!mem_rid[2] && mo[mr_slot]));
            as_mr_last: assume (!mem_rvalid || (mem_rlast == (mbeat[mr_slot*2 +: 2] == 2'd3)));
            as_mr_stable: assume (!(mr_v_d && !mr_r_d)
                || (mem_rvalid && (mem_rid == mr_id_d) && (mem_rdata == mr_data_d)
                    && (mem_rresp == mr_resp_d) && (mem_rlast == mr_last_d)));
            as_mb_outstanding: assume (!mem_bvalid || wo);
            // F-mem: in AR order (a narrowing of A-mem's free interleave)
            as_mr_inorder: assume (!mem_rvalid || ((mq_cnt != 3'd0) && (mr_slot == mq[1:0])));
        end
    end

    // ------------------------------------------------------------------
    // Fairness layer (F-*), every wait bounded by E.  Each counter counts
    // consecutive cycles of the wait; the assumption forbids the E+1-th.
    // ------------------------------------------------------------------
    reg [2:0] f_arw  [0:1];
    reg [2:0] f_rrs  [0:1];
    reg [2:0] f_cwg  [0:1];
    reg [2:0] f_cbs  [0:1];
    reg       f_cwo  [0:1];
    reg [1:0] f_cwb  [0:1];
    reg [15:0] f_rt  [0:1];   // per ID: cycles since its last beat without a retire (2 bits each)
    always @(posedge clk) begin
        if (!rst_n) begin
            for (d = 0; d < 2; d = d + 1) begin
                f_arw[d] <= 3'd0;  f_rrs[d] <= 3'd0;  f_cwg[d] <= 3'd0;  f_cbs[d] <= 3'd0;
                f_cwo[d] <= 1'b0;  f_cwb[d] <= 2'd0;  f_rt[d] <= 16'd0;
            end
        end else begin
            for (d = 0; d < 2; d = d + 1) begin
                f_arw[d] <= (c_arready[d] && !c_arvalid[d]) ? f_arw[d] + (f_arw[d] != 3'h7) : 3'd0;
                f_rrs[d] <= (c_rvalid[d] && !c_rready[d]) ? f_rrs[d] + (f_rrs[d] != 3'h7) : 3'd0;
                f_cwg[d] <= (f_cwo[d] && !c_wvalid[d]) ? f_cwg[d] + (f_cwg[d] != 3'h7) : 3'd0;
                f_cbs[d] <= (c_bvalid[d] && !c_bready[d]) ? f_cbs[d] + (f_cbs[d] != 3'h7) : 3'd0;
                if (c_aw_hs[d]) begin
                    f_cwo[d] <= 1'b1;  f_cwb[d] <= 2'd0;
                end
                if (c_w_hs[d]) begin
                    f_cwb[d] <= f_cwb[d] + 2'd1;
                    if (c_wlast[d]) f_cwo[d] <= 1'b0;
                end
                for (i = 0; i < 8; i = i + 1)
                    f_rt[d][i*2 +: 2] <= (f_infl[d][i] && f_last[d][i]
                                          && !(done_vld[d] && (d3(done_id_f, d) == i)))
                                         ? f_rt[d][i*2 +: 2] + (f_rt[d][i*2 +: 2] != 2'h3) : 2'd0;
            end
        end
    end

    // overdue retires per cache (F-done)
    reg [15:0] f_od;   // port d's overdue IDs at [d*8 +: 8]
    always @(*) begin
        for (d = 0; d < 2; d = d + 1)
            for (i = 0; i < 8; i = i + 1)
                f_od[d*8 + i] = f_infl[d][i] && f_last[d][i] && (f_rt[d][i*2 +: 2] >= E);
    end

    // per peer: AC acceptance, responder idle (F-snoop)
    reg [2:0] f_acs [0:1];
    reg [2:0] f_sng [0:1];
    always @(posedge clk) begin
        if (!rst_n) begin
            for (p = 0; p < 2; p = p + 1) begin
                f_acs[p] <= 3'd0;  f_sng[p] <= 3'd0;
            end
        end else begin
            for (p = 0; p < 2; p = p + 1) begin
                f_acs[p] <= (acvalid[p] && !acready[p]) ? f_acs[p] + (f_acs[p] != 3'h7) : 3'd0;
                f_sng[p] <= ((sn_out[p] != 2'd0) && !cdvalid[p] && !crvalid[p])
                            ? f_sng[p] + (f_sng[p] != 3'h7) : 3'd0;
            end
        end
    end

    // memory
    reg [2:0] f_mars, f_maws, f_mws, f_mrg, f_mbg;
    always @(posedge clk) begin
        if (!rst_n) begin
            f_mars <= 3'd0;  f_maws <= 3'd0;  f_mws <= 3'd0;  f_mrg <= 3'd0;  f_mbg <= 3'd0;
        end else begin
            f_mars <= (mem_arvalid && !mem_arready) ? f_mars + (f_mars != 3'h7) : 3'd0;
            f_maws <= (mem_awvalid && !mem_awready) ? f_maws + (f_maws != 3'h7) : 3'd0;
            f_mws  <= (mem_wvalid && !mem_wready)   ? f_mws  + (f_mws  != 3'h7) : 3'd0;
            f_mrg  <= ((mq_cnt != 3'd0) && !mem_rvalid) ? f_mrg + (f_mrg != 3'h7) : 3'd0;
            f_mbg  <= (wo && !mem_bvalid)            ? f_mbg  + (f_mbg  != 3'h7) : 3'd0;
        end
    end

    always @(posedge clk) begin
        if (f_live) begin
            for (d = 0; d < 2; d = d + 1) begin
                assume /* as_f_ar */ (!c_arready[d] || c_arvalid[d] || (f_arw[d] < E));
`ifndef F_RR_FREE
                assume /* as_f_rr */ (!c_rvalid[d] || c_rready[d] || (f_rrs[d] < E));
`endif
                assume /* as_f_wb_len */ (!c_awvalid[d] || (c_awlen_f[d*8 +: 8] == 8'd3));
                assume /* as_f_w_aw */ (!c_wvalid[d] || f_cwo[d]);
                assume /* as_f_w_last */ (!c_wvalid[d] || (c_wlast[d] == (f_cwb[d] == 2'd3)));
                assume /* as_f_w_gap */ (!f_cwo[d] || c_wvalid[d] || (f_cwg[d] < E));
                assume /* as_f_br */ (!c_bvalid[d] || c_bready[d] || (f_cbs[d] < E));
                assume /* as_f_done */ ((f_od[d*8 +: 8] == 8'd0)
                                    || (done_vld[d] && f_od[d*8 + d3(done_id_f, d)]));
            end
            for (p = 0; p < 2; p = p + 1) begin
                assume /* as_f_ac */ (!acvalid[p] || acready[p] || (f_acs[p] < E));
                assume /* as_f_snoop */ ((sn_out[p] == 2'd0) || cdvalid[p] || crvalid[p] || (f_sng[p] < E));
            end
            as_f_mar:  assume (!mem_arvalid || mem_arready || (f_mars < E));
            as_f_maw:  assume (!mem_awvalid || mem_awready || (f_maws < E));
            as_f_mw:   assume (!mem_wvalid || mem_wready || (f_mws < E));
            as_f_mr:   assume ((mq_cnt == 3'd0) || mem_rvalid || (f_mrg < E));
            as_f_mb:   assume (!wo || mem_bvalid || (f_mbg < E));
        end
    end

    // =========================================================================
    // Liveness: the wait counters
    // =========================================================================
    reg [7:0] f_rpl  [0:SLOTS-1];    // L2.rpl: a due replay not yet complete
    reg [3:0] f_mr;                  // L2.mr: a verdict-in memory beat refused
    reg [7:0] f_l4c  [0:1];          // L4.rr: a candidate AW waiting
    wire [SLOTS-1:0] f_rpl_due;
    generate
        for (genvar g = 0; g < SLOTS; g = g + 1) begin : g_due
            assign f_rpl_due[g] = dbg_slot_vld[g] && obs_cr_done[g] && obs_ar_taken[g]
                                  && (obs_dt[g] || obs_nodata[g]) && !obs_rpl_done[g];
        end
    endgenerate
    wire f_mr_due = mem_rvalid && !mem_rid[2] && obs_cr_done[mr_slot];
    always @(posedge clk) begin
        if (!rst_n) begin
            for (s = 0; s < SLOTS; s = s + 1) f_rpl[s] <= 8'd0;
            for (d = 0; d < 2; d = d + 1)     f_l4c[d] <= 8'd0;
            f_mr <= 4'd0;
        end else begin
            for (s = 0; s < SLOTS; s = s + 1)
                f_rpl[s] <= f_rpl_due[s] ? f_rpl[s] + (f_rpl[s] != 8'hFF) : 8'd0;
            for (d = 0; d < 2; d = d + 1)
                f_l4c[d] <= (c_awvalid[d] && !obs_wb_blocked[d] && !c_awready[d])
                            ? f_l4c[d] + (f_l4c[d] != 8'hFF) : 8'd0;
            f_mr <= (f_mr_due && !mem_rready) ? f_mr + (f_mr != 4'hF) : 4'd0;
        end
    end

    // L4.yield: a same-line presented write-back of the OTHER cache that is
    // not itself yielding
    wire       f_aw_same = c_awvalid[0] && c_awvalid[1]
                           && (line_of(c0_awaddr) == line_of(c1_awaddr));
    wire [1:0] f_ytgt = {f_aw_same && !obs_aw_younger[0], f_aw_same && !obs_aw_younger[1]};

    reg [SLOTS-1:0] v_l2rpl;
    reg [1:0]       v_l4y, v_l4rr;
    always @(*) begin
        for (s = 0; s < SLOTS; s = s + 1)
            v_l2rpl[s] = (f_rpl[s] >= B_L2RPL);
        for (d = 0; d < 2; d = d + 1) begin
            v_l4y[d]  = c_awvalid[d] && obs_aw_younger[d] && !f_ytgt[d];
            v_l4rr[d] = (f_l4c[d] >= B_L4RR);
        end
    end

    // Lemma: no wait counter exceeds the cycles since time 0.  Trivially
    // inductive; it hands the solver the arithmetic the bounded properties
    // would otherwise refute by counting below step 2 + B (handbook formal
    // note, "a round bound costs the solver more than a derived one").
    // Per group, so a task's model carries only its own counters.
    reg f_lem_ok;
    always @(*) begin
        f_lem_ok = 1'b1;
`ifdef P_L2_RPL
        for (s = 0; s < SLOTS; s = s + 1) f_lem_ok = f_lem_ok && (f_rpl[s] <= f_past_valid);
`endif
`ifdef P_L2_MR
        f_lem_ok = f_lem_ok && (f_mr <= f_past_valid);
`endif
`ifdef P_L4
        for (d = 0; d < 2; d = d + 1) f_lem_ok = f_lem_ok && (f_l4c[d] <= f_past_valid);
`endif
`ifdef P_L4RR
        for (d = 0; d < 2; d = d + 1) f_lem_ok = f_lem_ok && (f_l4c[d] <= f_past_valid);
`endif
    end

    always @(posedge clk) begin
        if (f_live) begin
            ap_lemma_time: assert (f_lem_ok);
`ifdef P_L2_RPL
            // L2.rpl: a due replay completes within B_L2RPL
            ap_l2_rpl:    assert (v_l2rpl == 0);
`endif
`ifdef P_L2_MR
            // L2.mr: a verdict-in memory beat is refused at most D_L2MR
            // cycles -- EXACT
            ap_l2_mr:     assert (f_mr <= D_L2MR);
`endif
`ifdef P_L4
            // L4.yield: every yielding write-back has a non-yielding
            // same-line one to yield to (two that yield to each other stay
            // presented and blocked forever: AXI cannot withdraw an AW)
            ap_l4_yield:  assert (v_l4y == 0);
            ap_l4_rr:     assert (v_l4rr == 0);
`endif
`ifdef P_L4RR
            ap_l4_rr_only: assert (v_l4rr == 0);
`endif
        end
    end

`ifdef P_OWN
    // OWN (k-induction, all reachable states): the replay holds priority
    // only with a loaded replay and never while memory owns the channel
    always @(*) begin
        if (rst_n) begin
            ap_prio_vld:  assert ((obs_rpl_prio & ~obs_rpl_vld) == 2'd0);
            ap_prio_own:  assert ((obs_rpl_prio & obs_mem_own) == 2'd0);
        end
    end
`endif

`ifdef P_RSTAB
    // RSTAB (run at LIVE_E >= 1, so rready can refuse a beat): AXI R
    // stability on both requester channels, at the depth where a
    // prioritized replay exists (the safety unit's ap_r_stable is the same
    // rule at depth 24, short of the first K-burst priority).  What the
    // r_mem_own gate of the replay select is for: a replay that took
    // priority while memory's beat was presented and refused would switch
    // the payload under RVALID (onyx F5).
    wire [63:0] c_rdata_f = {c1_rdata, c0_rdata};
    wire [3:0]  c_rresp_f = {c1_rresp, c0_rresp};
    reg [1:0]  r_v_d, r_r_d, r_last_d;
    reg [5:0]  r_id_d;
    reg [63:0] r_data_d;
    reg [3:0]  r_resp_d;
    always @(posedge clk) begin
        r_v_d <= c_rvalid;  r_r_d <= c_rready;  r_last_d <= c_rlast;
        r_id_d <= c_rid_f;  r_data_d <= c_rdata_f;  r_resp_d <= c_rresp_f;
    end
    reg [1:0] v_rstab;
    always @(*) begin
        for (d = 0; d < 2; d = d + 1)
            v_rstab[d] = r_v_d[d] && !r_r_d[d]
                         && !(c_rvalid[d] && (d3(c_rid_f, d) == d3(r_id_d, d))
                              && (c_rdata_f[d*32 +: 32] == r_data_d[d*32 +: 32])
                              && (c_rresp_f[d*2 +: 2] == r_resp_d[d*2 +: 2])
                              && (c_rlast[d] == r_last_d[d]));
    end
    always @(posedge clk) begin
        if (rst_n && (f_past_valid >= 3)) ap_r_stable: assert (v_rstab == 2'd0);
    end
`endif

`ifdef P_RSRC
    // RSRC (LIVE_E = 0 with F_RR_FREE: every other agent fair, the
    // requesters' rready free so a beat can be refused): the checkable form of RSTAB without the data
    // word -- a refused beat keeps its SOURCE (memory or replay), its ID
    // and its RLAST.  Memory's payload is stable by A-mem and a replay
    // beat's buffer word cannot change under it (its slot's CD beats are
    // all in before the verdict that makes it replayable), so the source
    // switching is the only way the payload can move -- the onyx F5 shape.
    // Much cheaper than RSTAB: it carries no line-buffer contents.
    reg [1:0]  s_v_d, s_r_d, s_last_d, s_mem_d;
    reg [5:0]  s_id_d;
    always @(posedge clk) begin
        s_v_d <= c_rvalid;  s_r_d <= c_rready;  s_last_d <= c_rlast;
        s_id_d <= c_rid_f;  s_mem_d <= obs_mem_pres;
    end
    reg [1:0] v_rsrc;
    always @(*) begin
        for (d = 0; d < 2; d = d + 1)
            v_rsrc[d] = s_v_d[d] && !s_r_d[d]
                        && !(c_rvalid[d] && (d3(c_rid_f, d) == d3(s_id_d, d))
                             && (c_rlast[d] == s_last_d[d])
                             && (obs_mem_pres[d] == s_mem_d[d]));
    end
    always @(posedge clk) begin
        if (rst_n && (f_past_valid >= 3)) ap_r_source: assert (v_rsrc == 2'd0);
    end
`endif

    // =========================================================================
    // Covers: every antecedent is reached and every tolerated wait occurs
    // =========================================================================
`ifdef P_COVER
    // memory wants direction d's channel this cycle (a verdict-in, non-DT
    // beat routed to d) -- the fabric's w_mem_want, from the ports
    wire [1:0] f_mem_want = {mem_rvalid && obs_cr_done[mr_slot] && !obs_dt[mr_slot] && obs_dir[mr_slot],
                             mem_rvalid && obs_cr_done[mr_slot] && !obs_dt[mr_slot] && !obs_dir[mr_slot]};
    reg [1:0] f_aw_tk;        // cache d's AW was taken while the other's same-line AW yielded to it
    always @(posedge clk) begin
        if (!rst_n) f_aw_tk <= 2'd0;
        else for (d = 0; d < 2; d = d + 1)
            if (c_aw_hs[d] && f_aw_same && obs_aw_younger[1 - d]) f_aw_tk[d] <= 1'b1;
    end
    always @(posedge clk) begin
        if (f_live) begin
            // L2.rpl: a due replay waits; it waits out K bursts; the fix's
            // path -- a prioritized replay presented over a waiting memory beat
            cp_rpl_wait:      cover ((f_rpl[0] > FB + 1) || (f_rpl[1] > FB + 1)
                                     || (f_rpl[2] > FB + 1) || (f_rpl[3] > FB + 1));
            cp_rpl_k_bursts:  cover ((f_rpl[0] >= K_RPL * FB) || (f_rpl[1] >= K_RPL * FB)
                                     || (f_rpl[2] >= K_RPL * FB) || (f_rpl[3] >= K_RPL * FB));
            cp_rpl_prio:      cover (obs_rpl_prio != 2'd0);
            cp_rpl_prio_wins: cover (((obs_rpl_prio & obs_rpl_pres & f_mem_want) != 2'd0));
            cp_rpl_behind_mem: cover ((obs_rpl_vld & obs_mem_pres) != 2'd0);
            // L2.mr: a verdict-in memory beat refused; refused for the whole
            // exact bound (the bound is tight)
            cp_mr_wait:       cover (f_mr != 4'd0);
            cp_mr_tight:      cover (f_mr == D_L2MR);
            // L4: a younger same-line write-back yields; the older is taken
            // while it yields; a candidate waits; one waits >= 3/4 of D_L4RR
            cp_l4_younger:    cover (c_awvalid[0] && obs_aw_younger[0] || c_awvalid[1] && obs_aw_younger[1]);
            cp_l4_yield_done: cover (f_aw_tk != 2'd0);
            cp_l4_next_same:  cover (f_aw_same && (f_cwo[0] || f_cwo[1]));   // next AW while W runs
            cp_l4_rr_wait:    cover ((f_l4c[0] > T_W) || (f_l4c[1] > T_W));
            cp_l4_rr_deep:    cover ((f_l4c[0] >= (3 * D_L4RR) / 4) || (f_l4c[1] >= (3 * D_L4RR) / 4));
            cp_abs_cand:      cover ((dbg_slot_vld & obs_pd) != 4'd0);
        end
    end
`endif

endmodule

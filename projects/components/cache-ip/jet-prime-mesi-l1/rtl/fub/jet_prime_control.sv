// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: jet_prime_control
// Purpose:
//   Lookup + commit control core of the jet (lockup-free MESI L1) -- the
//   two halves of the lookup/commit split that replaces amber's blocking
//   l1_control FSM (MAS ch02_blocks/01).  Lookup: one request, one window
//   (the tag read on port A, the MSHR CAM match, the WB-buffer match, and
//   the set's victim-way claim count all visible in the same cycle, the
//   PoS), classified HIT / MERGE / MISS_ALLOC / STALL with the J6 stall
//   sub-reasons.  Commit: on the head of the done queue (fills complete in
//   any order -- one AXI4 read ID per MSHR entry, jet_prime_fill -- and
//   queue in completion order), the
//   four MAS steps in order -- D-4 store-data merge onto the just-filled
//   beats, tag install (S for RNSD unless PassDirty, M otherwise: amber's
//   #106 rule; M for a write fill), deferred snoop effect applied AFTER
//   the install, then the response deposits (one per merge-list sequence
//   tag, in tag order) and the MSHR retire.
//
// Documentation: projects/components/cache-ip/jet-mesi-l1/docs/jet_mas/ch02_blocks/01_jet_prime_control.md
// Subsystem: jet-prime (forked from jet at 2be919254, 2026-11-12 -- jet-prime TASK-001)
//
// Author: sean galloway
// Created: 2026-10-28

`timescale 1ns / 1ps

`include "reset_defs.svh"

//==============================================================================
// Module: jet_prime_control
//==============================================================================
// Description:
//   The lookup stage is combinational classify + accept around a small
//   amount of sequential state (the init walk, the victim-capture engine,
//   the fill-launch hold register, the drain-arbiter stub, the
//   single-outstanding upgrade tracker, and the claimed-way scoreboard).
//   There is no global FSM: each MSHR entry independently walks its own
//   progress, and a stalled request is simply not accepted -- the front
//   end holds it and the next cycle's classify retries (this is also what
//   makes jet_prime_mshr's no-grant-bypass-on-retire bubble harmless).
//
//   Classify (evaluated in this order; the first match wins):
//     0. UPGRADE-LINE WAIT -- any hit on the in-flight upgrade's line
//        stalls cross_class_wait until the upgrade's CU commit lands: the
//        write's data merge happens only at that commit, so a read
//        overtaking it would return stale data (request-order violation).
//     1. HIT -- line resident (S/E/M) in a way not claimed by an
//        outstanding MSHR entry (the pending-fill hazard: a doomed
//        victim's tag is still installed until the fill's commit, but its
//        data is being captured/overwritten, so the decode skips claimed
//        ways; with no live copy elsewhere the request falls through to
//        the miss path).  Read hits serve
//        from port A and deposit in the classify cycle when the port
//        holds their set's words (the capture-cycle lead, TASK-002) and
//        the completion port is free; otherwise the serve record fires a
//        cycle later.  Write hits (E/M) ack in the classify cycle when the
//        completion port is free (TASK-002; the response is the store
//        itself) and their array write follows from the record; they merge
//        through the data-array W port and promote E->M on the tag port;
//        they YIELD the W port to an in-flight fill beat stream or a
//        commit store-merge (fill beats > commit merge > write hits, both
//        bounded) by holding the request unaccepted.  A write hit on S is
//        an upgrade: JET_CLS_CU is launched to the fabric and the
//        single-outstanding upgrade tracker holds the line until the CU
//        commit (step 0).  Hit accepts are also held for the cycles the
//        commit pipeline owns the deposit port or the port-A read address
//        (commit deposits win; hits retry -- bounded by the merge-list
//        depth).
//     2. MERGE -- no hit, MSHR match, compatible class (a read joins any
//        fill; a write joins only an RU fill): the request's sequence tag
//        is appended to the entry's merge list and its we/beat/be/wdata
//        are recorded in the commit sideband table.  A write behind an
//        RNSD fill is the cross-class wait (STALL, J3).  A merge onto an
//        entry whose merge list is full stalls mshr_full.  A merge onto an
//        entry whose fill has completed stalls commit_in_progress (the
//        merge list is snapshot at commit start; release is the retire).
//     3. MISS_ALLOC -- no hit, no match, resources free: the MSHR entry
//        allocates (jet_prime_mshr's alloc-first same-cycle rule makes it
//        visible to the snoop probe from this cycle), the victim way is
//        claimed from l1_repl AND the policy is updated at the alloc (so
//        back-to-back allocs in one set claim distinct ways; the commit
//        pipeline must NOT repl_update again at install), a dirty victim
//        opens a WB capture, and the fill launch is presented (held until
//        fill_accept_i).  Stall sub-reasons, in priority order:
//        cross_class_wait, WB drain-race (the request line is in the WB
//        buffer or being captured -- the fill must not race the
//        outstanding writeback; release: drain_done), mshr_full,
//        set_oversubscribed (WAYS claims in this set, the victim way is
//        the in-flight upgrade's way, OR the proposed victim way is
//        already claimed by a live entry -- the claim-aware victim check
//        that makes RANDOM (and LRU under hit reordering) safe without a
//        mask input on l1_repl; release: the conflicting entry's commit),
//        wb_full_dirty_victim (WB full or a capture is streaming AND the
//        victim is dirty -- clean-victim misses allocate freely with the
//        WB full, J6), tag_full (the response sequencer ring has no free
//        slot).
//     4. STALL -- lkup_stall_o + lkup_stall_reason_o report the reason;
//        the request is retried next cycle.  Holds that are not
//        congestion stalls (write-hit W-port yield, fill-launch register
//        busy, upgrade pipe busy, commit port ownership) depress
//        lkup_ready_o without raising lkup_stall_o.
//
//   Commit pipeline (one fill completion at a time, in completion order):
//   a small FSM walks C_MERGE -> C_INSTALL -> [C_PEND] -> [C_DEPOSIT] ->
//   C_RETIRE.  The completing entry is identified by the done queue:
//   jet_prime_fill reports each completion with its entry index and class
//   (one AXI4 read ID per entry, so fills -- including the no-data
//   CLEAN_UNIQUE upgrade -- complete in whatever order the memory side
//   returns them), and the queue hands them to the commit in that order
//   (TASK-001 step 2; jet's launch-order completion queue assumed a
//   single read ID).  At the
//   commit start the entry's line/pend_eff/merge-list are snapshot from
//   the jet_prime_mshr commit read port (one cycle; merges hold that cycle --
//   the port is otherwise the lookup stage's merge-room probe).  A
//   completion landing on an empty queue with the commit idle starts its
//   commit in the done cycle itself (the queue is bypassed for the
//   snapshot, still pushed for the bookkeeping; TASK-001 step 5) -- not
//   in a snoop grant cycle, whose pend record must land before the
//   snapshot.  The
//   requester sideband table (we/beat/be/wdata per merge slot, recorded
//   at the alloc/merge accepts) drives C_MERGE: write slots merge their
//   store data onto the just-filled beats through the W port (amber D-4
//   byte-enable semantics, in requester order); read slots capture their
//   response beat from port A at their own position in the order, so a
//   read observes exactly the writes that precede it.  The walk leaves
//   C_MERGE as the last slot advances (no separate done cycle).
//   C_INSTALL writes {tag, install_state} and hands the FIRST response
//   (merge slot 0, the allocator) to jet_prime_rsp_seq in the same cycle --
//   with the sync data array a last-slot read's word arrives in that very
//   cycle and is deposited from the port, not the capture register;
//   C_PEND writes the deferred snoop effect (downgrade-S / invalidate-I)
//   AFTER the install (amber pending semantics); C_DEPOSIT hands the
//   remaining responses, one per merge-list tag (write requesters echo
//   their store data, read requesters the captured beat); C_RETIRE
//   retires the entry and frees the claim.  A single-requester read miss
//   answers three cycles after its last beat lands (step 4: six).
//   A CU completion walks C_CU_MERGE -> C_CU_INSTALL -> C_CU_DEPOSIT from
//   the upgrade tracker (merge the held write, install M, echo), clearing
//   the tracker -- the tracker clear is qualified by the completing
//   fill's identity through the completion queue.  A snoop that
//   invalidated the upgrade's line before the CU grant marks the tracker
//   killed; the killed commit installs I instead of resurrecting M,
//   writes no store and acknowledges nothing, and the store reissues as a
//   ReadUnique into the tracker's own way with its original seq (the
//   replay; IHI0022 C4.6.1, jet-prime BUG-007 / jet BUG-010).
//
//   Port arbitration (all holds bounded; commit progress is the liveness
//   anchor -- fills retiring is what frees MSHR entries):
//     data W port : fill beats > commit store merge > write-hit merge
//     tag W port  : init walk > commit install/pend > E->M promotion
//     deposit     : commit deposits > hit deposits (hits held)
//     port A read : commit read-beat capture > read hits (held)
//
//   Fill-engine contract: the engine must not write an entry's fill beats
//   before that entry's victim capture has completed.  jet_prime_control
//   owns the launch but not the engine's W-port drives, so the contract is
//   enforced at the engine's beat side (TASK-001 step 5): the capture
//   engine exports its (set, way) with cap_busy_o (cap_set_o/cap_way_o)
//   and jet_prime_fill holds any beat for that way at its staging-queue
//   head until the capture completes.  The launch itself is presented in
//   the alloc cycle, dirty victim or not, so the memory read's round trip
//   overlaps the capture (step 4 held the launch behind it: ten cycles
//   per dirty-victim miss at depth 1).  One capture streams at a time
//   (w_wb_block), and a clean-victim alloc during it claims a different
//   (set, way) by the claim-aware victim check.  Several fills are in
//   flight at once (jet_prime_fill, one read ID per entry); the launch
//   register still holds one unaccepted launch at a time (the unit TB's
//   stub models the same rules).
//
//   The snoop path (Task 7, MAS ch02_blocks/05): one snoop at a time on
//   the l1_snoop_resp core-facing contract (the AC accept cycle is the
//   grant; CRRESP is combinational on the three probes -- WB snarf CAM,
//   MSHR snoop probe, tag port B -- in the fixed match order WB > MSHR >
//   array).  A WB match answers at M from a grant-cycle snapshot of the
//   buffer line (the BRESP-cycle ships-in-the-night corner).  An MSHR
//   match with a fill beat landed answers at the entry's post-fill
//   install state (M for an RU fill, S for RNSD) with PF_GUARD:
//   DataTransfer/PassDirty are promised only when every fill beat has
//   landed at the grant (a snoop never waits on a fill), and the state
//   effect is recorded in the entry's pend_eff.  Repeat snoops chain
//   against the armed effect (BUG-004: the effect's next state resolves
//   against the armed state, so an armed downgrade survives READ_ONCE
//   and invalidate dominates a later downgrade -- I-sticks, via the
//   shadow this module keeps as the record's only driver).  Task 9 adds
//   the pre-AR boundary to that
//   answer (the amber BUG-002 analog): an entry whose fill AR has not
//   been accepted on the memory side yet -- launch unaccepted, or its AR
//   still in the transport (per-entry r_ar_done low; the AR handshake
//   carries the entry's read ID) -- is answered at the Invalid row
//   with no data and no effect, and so is an entry whose AR was accepted
//   but no beat has landed (jet ISSUE-004: IHI0022 C6 orders a snoop that
//   arrives before the first response beat ahead of the transaction).
//   The fill's data then post-dates the snoop; jet-prime replays no
//   fill, so the no-effect answer is what keeps a same-line kill from
//   dropping a write fill's merge at the commit.  An array hit answers
//   at the installed state with the downgrade/invalidate on the tag write
//   port at the end of the service; a way claimed by a live MSHR entry
//   holds the doomed victim's stale tag and is skipped by the decode
//   (amber's stale-victim rule), so a live copy of the line in another
//   way still answers.  Snoops
//   arbitrate ahead of new CPU accepts: the lookup stage holds through
//   the grant and the service, AND a pending-but-not-yet-safe snoop
//   (sn_want_i) throttles new accepts so the safe window always opens --
//   without it, sustained max-rate miss traffic keeps the completion
//   queue non-empty forever and the snoop starves (the Task-11 formal
//   counterexample); the throttled wait is bounded by the pipe drain.
//   The commit pipeline never starts
//   during a service (the pend record must land before the commit's
//   snapshot).  sn_safe_o deasserts only in bounded windows: the init
//   walk, an active service, a fill-done-unretired entry (the commit
//   window), a victim capture streaming on port B, and the grant cycle of
//   a CLEAN_UNIQUE completion -- which with the commit window is the
//   anti-livelock hold-off (ch02/01: snoop service to the upgraded line
//   resumes when the granted write's commit lands; the bound is the CU
//   commit's own length, never event-dependent).
//
//------------------------------------------------------------------------------
// Parameters:
//------------------------------------------------------------------------------
//   ADDR_WIDTH / SETS / WAYS / LINE_BYTES / BUS_WIDTH:
//     Description: geometry per l1_pkg defaults (shared with the arrays)
//     Type: int
//
//   MSHR_COUNT / VICTIM_DEPTH:
//     Description: J1/J5 geometry (forwarded to jet_prime_mshr / jet_prime_wb_buffer)
//     Type: int
//
//------------------------------------------------------------------------------
// Notes:
//------------------------------------------------------------------------------
//   - The D-3 init walk writes STATE_I to every way of every set, one set
//     per cycle; lookups are not accepted until it completes.
//   - lkup_ready_o is valid-qualified and combinational: the accept lands
//     on the posedge ending the presenting cycle.
//   - The stall reasons are the whole congestion story (J6): each has a
//     bounded release (an entry retires, a drain completes, a fill
//     commits, a response releases).
//
//------------------------------------------------------------------------------
// Related Modules:
//------------------------------------------------------------------------------
//   - Instantiated by: jet_prime_control_th (unit DV); jet_prime_top (Task 8)
//   - Drives: l1_tag_array / l1_data_array port A, l1_repl, jet_prime_mshr,
//     jet_prime_wb_buffer capture, jet_prime_rsp_seq tag-alloc + deposit
//   - Package: jet_prime_pkg (JET_CLS_*, JET_PEND_*, RSP_DEPTH derivation), l1_pkg
//
//------------------------------------------------------------------------------
// Test:
//------------------------------------------------------------------------------
//   Location: projects/components/cache-ip/jet-prime-mesi-l1/dv/tests/test_jet_prime_control.py
//   Plan: dv/testplans/jet_prime_control_testplan.yaml
//   Run: pytest projects/components/cache-ip/jet-prime-mesi-l1/dv/tests/test_jet_prime_control.py -v
//
//==============================================================================

module jet_prime_control
    import jet_prime_pkg::*;
    import l1_pkg::*;
#(
    parameter int ADDR_WIDTH   = AMBER_ADDR_WIDTH,
    parameter int SETS         = AMBER_SETS,
    parameter int WAYS         = AMBER_WAYS,
    parameter int LINE_BYTES   = AMBER_LINE_BYTES,
    parameter int BUS_WIDTH    = AMBER_BUS_WIDTH,
    parameter int MSHR_COUNT   = jet_prime_pkg::MSHR_COUNT,
    parameter int VICTIM_DEPTH = jet_prime_pkg::VICTIM_DEPTH,
    // DATA_SYNC_READ=1: the data array's read ports are registered (block
    // RAM); read data lands one cycle after the address.  Every port
    // consumer presents its address a cycle ahead and fires only when the
    // address presented LAST cycle was its own (ports are shared), so a
    // response is never built from another consumer's word.  The way
    // select is applied in the data cycle (l1_data_array SYNC_READ).  The
    // arriving request's address leads in its CAPTURE cycle (TASK-002; the
    // array reads every way per address, so the way is selected after the
    // tag compare), and a read hit answers in its classify cycle; a hit
    // that lost the port leads in the classify cycle instead (TASK-003)
    // and answers from the serve record a cycle later.
    parameter bit DATA_SYNC_READ = 1'b0,
    localparam int SET_W      = $clog2(SETS),
    localparam int OFF_W      = $clog2(LINE_BYTES),
    localparam int TAG_W      = ADDR_WIDTH - SET_W - OFF_W,
    localparam int TSW        = TAG_W + 3,
    localparam int STRB_W     = BUS_WIDTH / 8,
    localparam int FILL_BEATS = LINE_BYTES / STRB_W,
    localparam int BEAT_W     = $clog2(FILL_BEATS),
    localparam int WAY_W      = $clog2(WAYS),
    localparam int MEM_ADDR_W = SET_W + BEAT_W,
    localparam int LINE_W     = ADDR_WIDTH - OFF_W,
    localparam int MW         = $clog2(MSHR_COUNT),
    localparam int RSP_DEPTH  = MSHR_COUNT + 2,
    localparam int SEQ_W      = $clog2(RSP_DEPTH),
    localparam int WB_W       = (VICTIM_DEPTH <= 2) ? 1 : $clog2(VICTIM_DEPTH),
    localparam int LINE_BITS  = LINE_BYTES * 8
)(
    input  logic                        clk,
    input  logic                        rst_n,

    // init-walk status (D-3)
    output logic                        init_busy_o,

    // front-end lookup request (accept = lkup_valid_i & lkup_ready_o)
    input  logic                        lkup_valid_i,
    input  logic [ADDR_WIDTH-1:0]       lkup_addr_i,
    input  logic                        lkup_we_i,
    input  logic [STRB_W-1:0]           lkup_be_i,
    input  logic [BUS_WIDTH-1:0]        lkup_wdata_i,
    output logic                        lkup_ready_o,

    // classify observability (DV / MonBus taps): one-cycle accept pulses
    output logic                        lkup_hit_o,
    output logic                        lkup_merge_o,
    output logic                        lkup_miss_alloc_o,
    output logic                        lkup_upgrade_o,
    output logic                        lkup_stall_o,
    output logic [2:0]                  lkup_stall_reason_o,
    output logic                        lkup_wr_yield_o,
    output logic                        cap_busy_o,
    // the (set, way) the capture is reading (valid with cap_busy_o): the
    // fill engine holds beats for it
    output logic [SET_W-1:0]            cap_set_o,
    output logic [WAY_W-1:0]            cap_way_o,

    // response sequencer front end (jet_prime_rsp_seq)
    output logic                        tag_req_o,
    input  logic                        tag_gnt_i,
    input  logic [SEQ_W-1:0]            tag_i,
    output logic                        cpl_valid_o,
    output logic [SEQ_W-1:0]            cpl_tag_o,
    output logic [BUS_WIDTH-1:0]        cpl_data_o,

    // tag array port A (lookup + init walk + E->M promotion)
    output logic [SET_W-1:0]            tag_a_set_o,
    input  logic [WAYS-1:0][TSW-1:0]    tag_a_tag_state_i,
    output logic                        tag_a_wr_en_o,
    output logic [WAYS-1:0]             tag_a_wr_way_onehot_o,
    output logic [SET_W-1:0]            tag_a_wr_set_o,
    output logic [TSW-1:0]              tag_a_wr_tag_state_o,

    // data array port A (hit read + write-hit merge)
    output logic [MEM_ADDR_W-1:0]       dat_a_addr_o,
    output logic [WAY_W-1:0]            dat_a_way_o,
    input  logic [BUS_WIDTH-1:0]        dat_a_rdata_i,
    output logic                        dat_a_wr_en_o,
    output logic [WAYS-1:0]             dat_a_wr_way_onehot_o,
    output logic [MEM_ADDR_W-1:0]       dat_a_wr_addr_o,
    output logic [BUS_WIDTH-1:0]        dat_a_wr_wdata_o,
    output logic [STRB_W-1:0]           dat_a_wr_be_o,

    // data array port B (victim capture + the snoop CD read, Task 7)
    output logic [MEM_ADDR_W-1:0]       dat_b_addr_o,
    output logic [WAY_W-1:0]            dat_b_way_o,
    input  logic [BUS_WIDTH-1:0]        dat_b_rdata_i,

    // replacement engine (victim claimed AND policy-updated at alloc)
    output logic                        repl_req_o,
    output logic [SET_W-1:0]            repl_set_o,
    input  logic [WAY_W-1:0]            repl_victim_way_i,
    output logic                        repl_hit_o,
    output logic                        repl_update_o,
    output logic [WAY_W-1:0]            repl_hit_way_o,

    // MSHR file (jet_prime_mshr)
    output logic                        mshr_alloc_o,
    output logic [LINE_W-1:0]           mshr_alloc_line_o,
    output logic [SET_W-1:0]            mshr_alloc_set_o,
    output logic [1:0]                  mshr_alloc_cls_o,
    output logic                        mshr_alloc_install_o,
    output logic [WAY_W-1:0]            mshr_alloc_victim_way_o,
    output logic [WB_W-1:0]             mshr_alloc_wb_slot_o,
    output logic                        mshr_alloc_wb_valid_o,
    output logic [SEQ_W-1:0]            mshr_alloc_seq_o,
    input  logic                        mshr_alloc_gnt_i,
    input  logic [MW-1:0]               mshr_alloc_idx_i,
    input  logic                        mshr_full_i,
    input  logic                        mshr_set_full_i,
    output logic [LINE_W-1:0]           mshr_lkup_line_o,
    input  logic                        mshr_lkup_reg_match_i,
    input  logic [MW-1:0]               mshr_lkup_reg_match_idx_i,
    input  logic [1:0]                  mshr_lkup_reg_match_cls_i,
    output logic [MW-1:0]               mshr_cpl_idx_o,
    input  logic [MW:0]                 mshr_cpl_merge_count_i,
    input  logic [LINE_W-1:0]           mshr_cpl_line_i,
    input  logic [1:0]                  mshr_cpl_pend_eff_i,
    input  logic [MSHR_COUNT*SEQ_W-1:0] mshr_cpl_merge_seqs_i,
    output logic                        mshr_merge_o,
    output logic [MW-1:0]               mshr_merge_idx_o,
    output logic [SEQ_W-1:0]            mshr_merge_seq_o,
    output logic                        mshr_beat_o,
    output logic [MW-1:0]               mshr_beat_idx_o,
    output logic [BEAT_W-1:0]           mshr_beat_num_o,
    output logic                        mshr_retire_o,
    output logic [MW-1:0]               mshr_retire_idx_o,
    // the upgrade's completion cycle (C_CU_DEPOSIT): with mshr_retire_o,
    // the plane's retire sideband to the pair fabric (step 3)
    output logic                        cu_done_o,

    // WB buffer (jet_prime_wb_buffer)
    output logic                        wb_cap_o,
    output logic [LINE_W-1:0]           wb_cap_line_o,
    output logic                        wb_cap_beat_o,
    output logic [BUS_WIDTH-1:0]        wb_cap_beat_data_o,
    input  logic                        wb_cap_gnt_i,
    input  logic [WB_W-1:0]             wb_cap_slot_i,
    input  logic                        wb_full_i,
    output logic [LINE_W-1:0]           wb_sn_line_o,
    input  logic                        wb_sn_hit_i,
    // the matched entry passed the line on with its drain already started:
    // it answers no snoop (the own-lookup drain-race stall still sees it)
    input  logic                        wb_sn_passed_i,
    // the matched entry is the WB head (a drain start would take it)
    input  logic                        wb_sn_head_i,
    output logic [1:0]                  wb_sn_eff_o,
    // snarf stream: the CAM's slot is latched at the grant; the CD beats
    // are read from the WB store by beat (slot, beat) while wb_sn_lock_o
    // pins that slot against reuse (the entry may retire on its BRESP
    // mid-stream) -- no line-wide snapshot (FPGA review 2026-11-07)
    input  logic [WB_W-1:0]             wb_sn_match_idx_i,
    output logic                        wb_sn_lock_o,
    output logic [WB_W-1:0]             wb_sn_rd_slot_o,
    output logic [BEAT_W-1:0]           wb_sn_rd_beat_o,
    input  logic [BUS_WIDTH-1:0]        wb_sn_rd_data_i,
    input  logic                        wb_sn_bresp_cycle_i,
    input  logic                        wb_drain_valid_i,
    output logic                        drain_start_o,
    input  logic                        drain_done_i,

    // tag array port B (snoop lookup probe; the harness muxes the TB
    // backdoor read when tag_b_req_o is low)
    output logic                        tag_b_req_o,
    output logic [SET_W-1:0]            tag_b_set_o,
    input  logic [WAYS-1:0][TSW-1:0]    tag_b_tag_state_i,

    // MSHR snoop probe + deferred-effect record (jet_prime_mshr sn_*)
    output logic [LINE_W-1:0]           mshr_sn_line_o,
    input  logic                        mshr_sn_match_i,
    input  logic [MW-1:0]               mshr_sn_match_idx_i,
    input  logic [FILL_BEATS-1:0]       mshr_sn_beats_rcvd_i,
    input  logic                        mshr_sn_install_i,
    output logic                        mshr_sn_eff_o,
    output logic [MW-1:0]               mshr_sn_eff_idx_o,
    output logic [1:0]                  mshr_sn_eff_value_o,

    // snoop responder (the l1_snoop_resp core-facing contract: the AC
    // accept cycle IS the grant; CRRESP is combinational that cycle; CD
    // beats handshake on cdvalid/cdready with cdlast on the final beat).
    // sn_want_i is the transport's snoop-pending indication (an AC valid
    // at the shim, granted or not) -- a WAITING snoop throttles new CPU
    // accepts (J6 fairness; see w_sn_block_cpu)
    input  logic                        sn_req_i,
    input  logic                        sn_want_i,
    input  logic [ADDR_WIDTH-1:0]       sn_addr_i,
    input  logic [2:0]                  sn_type_i,
    output logic                        sn_ready_o,
    output logic                        sn_safe_o,
    output logic [AMBER_CRRESP_WIDTH-1:0] sn_crresp_o,
    output logic [BUS_WIDTH-1:0]        sn_cddata_o,
    output logic                        sn_cdlast_o,
    output logic                        sn_cdvalid_o,
    input  logic                        sn_cdready_i,

    // fill engine launch (jet_prime_fill: start held until accept; the
    // launch carries the entry and its claimed set/way so the engine can
    // place the beats itself)
    output logic                        fill_start_o,
    output logic [ADDR_WIDTH-1:0]       fill_addr_o,
    output logic [1:0]                  fill_cls_o,
    output logic [MW-1:0]               fill_idx_o,
    output logic [SET_W-1:0]            fill_set_o,
    output logic [WAY_W-1:0]            fill_way_o,
    input  logic                        fill_accept_i,
    // beat-stream observation (any in-flight entry, any interleaving)
    input  logic                        fill_beat_valid_i,
    input  logic [MW-1:0]               fill_beat_idx_i,
    input  logic [BEAT_W-1:0]           fill_beat_num_i,
    // completion: with the entry's last beat (a CU with its no-data beat),
    // in whatever order the fills complete; PassDirty accumulated over
    // the burst
    input  logic                        fill_done_i,
    input  logic [MW-1:0]               fill_done_idx_i,
    input  logic [1:0]                  fill_done_cls_i,
    input  logic                        fill_cu_done_i,    // == fill_done_i & (fill_done_cls_i == CU), early (jet_prime_fill)
    input  logic                        fill_pass_dirty_i,
    // a data fill's AR acceptance on the memory side (the transport/m_axi
    // handshake, from the rig top, decoded to the entry by its read ID):
    // the pre-AR snoop rule's progress input -- see the snoop-path note
    input  logic                        fill_ar_done_i,
    input  logic [MW-1:0]               fill_ar_done_idx_i,

    // commit pipeline observability
    output logic                        cmt_busy_o,

    // sticky CTRL_ERROR (MAS ch02/01 "Illegal states", inherited from
    // amber): a reserved commit-FSM or snoop-FSM encoding latches the flag
    // and dead-stops the lookup stage; reset is the only exit
    output logic                        ctrl_error_o
);

    // ------------------------------------------------------------------
    // Elaboration-time geometry checks (same contract as the arrays)
    // ------------------------------------------------------------------
    initial begin
        if ((SETS & (SETS - 1)) != 0)
            $error("jet_prime_control: SETS must be a power of two");
        if ((LINE_BYTES & (LINE_BYTES - 1)) != 0)
            $error("jet_prime_control: LINE_BYTES must be a power of two");
        if ((FILL_BEATS & (FILL_BEATS - 1)) != 0)
            $error("jet_prime_control: LINE_BYTES / BUS_WIDTH*8 must be a power of two");
        if ((BUS_WIDTH % 8) != 0)
            $error("jet_prime_control: BUS_WIDTH must be a multiple of 8");
        if (WAYS < 2)
            $error("jet_prime_control: WAYS must be >= 2");
        if (MSHR_COUNT < 2 || MSHR_COUNT > 16)
            $error("jet_prime_control: MSHR_COUNT must be in 2..16 (J1)");
        if (VICTIM_DEPTH < 1 || VICTIM_DEPTH > 4)
            $error("jet_prime_control: VICTIM_DEPTH must be in 1..4 (J5)");
    end

    // ------------------------------------------------------------------
    // Stall sub-reasons (J6 congestion story).  STALL_WB covers both
    // WB-induced stalls: the buffer cannot take this miss's dirty victim
    // (wb_full_dirty_victim), and the drain race (the request line itself
    // sits in the WB buffer or is mid-capture; release is drain_done).
    // ------------------------------------------------------------------
    localparam logic [2:0] STALL_NONE        = 3'd0;
    localparam logic [2:0] STALL_MSHR_FULL   = 3'd1;
    localparam logic [2:0] STALL_WB          = 3'd2;   // wb_full_dirty_victim / drain race
    localparam logic [2:0] STALL_SET_OVERSUB = 3'd3;
    localparam logic [2:0] STALL_XCLASS      = 3'd4;
    localparam logic [2:0] STALL_TAG_FULL    = 3'd5;
    localparam logic [2:0] STALL_COMMIT      = 3'd6;   // merge onto a fill-done entry

    // Commit FSM (one fill completion at a time, completion-queue order)
    localparam logic [3:0] C_IDLE       = 4'd0;
    localparam logic [3:0] C_MERGE      = 4'd1;   // D-4 store merge + read capture
    localparam logic [3:0] C_INSTALL    = 4'd2;   // tag install (amber #106 state)
    localparam logic [3:0] C_PEND       = 4'd3;   // deferred snoop effect, after install
    localparam logic [3:0] C_DEPOSIT    = 4'd4;   // one response per merge-list tag
    localparam logic [3:0] C_RETIRE     = 4'd5;   // retire entry, free the claim
    localparam logic [3:0] C_CU_MERGE   = 4'd6;   // upgrade: merge the held write
    localparam logic [3:0] C_CU_INSTALL = 4'd7;   // upgrade: install M
    localparam logic [3:0] C_CU_DEPOSIT = 4'd8;   // upgrade: echo response, clear tracker

    // Fill-completion queue depth: every MSHR entry plus the single
    // outstanding upgrade (CU)
    localparam int FQ_DEPTH = MSHR_COUNT + 1;
    localparam int FQ_W     = $clog2(FQ_DEPTH);

    // Snoop service FSM (one snoop at a time, MAS ch02_blocks/05)
    localparam logic [1:0] SN_IDLE   = 2'd0;
    localparam logic [1:0] SN_DATA   = 2'd1;   // CD beat stream (DT answers)
    localparam logic [1:0] SN_EFFECT = 2'd2;   // tag write / pend / WB record
    // snoop answer sources (the fixed match order: WB > MSHR > array)
    localparam logic [1:0] SRC_NONE  = 2'd0;
    localparam logic [1:0] SRC_WB    = 2'd1;
    localparam logic [1:0] SRC_MSHR  = 2'd2;
    localparam logic [1:0] SRC_ARRAY = 2'd3;
    // PF_GUARD: a pending-fill answer suppresses DataTransfer and PassDirty
    // (keeps IsShared/WasUnique -- the post-fill row; a pre-fill entry,
    // pre-AR or zero beats, answers the Invalid row instead)
    localparam logic [AMBER_CRRESP_WIDTH-1:0] CRRESP_NO_DT = 5'b11000;

    // ------------------------------------------------------------------
    // State
    // ------------------------------------------------------------------
    // D-3 init walk
    logic                    r_init_busy;
    logic [SET_W-1:0]        r_init_cnt;
    // victim capture engine (data-array port B -> WB buffer)
    logic                    r_cap_busy;
    logic [SET_W-1:0]        r_cap_set;
    logic [WAY_W-1:0]        r_cap_way;
    logic [LINE_W-1:0]       r_cap_line;
    logic [BEAT_W-1:0]       r_cap_beat;
    // DATA_SYNC_READ pipeline qualifiers (all constant 0 when the read is
    // combinational):
    logic                    r_cap_d1;      // a capture read was presented last cycle (its word is on port B now)
    logic                    w_cap_active;  // capture busy OR its last word still in flight
    logic                    w_cap_adr;     // the capture owns port B's address this cycle
    logic                    w_sn_portb_pre;// the snoop takes port B's address in its grant cycle (beat 0 lead)
    logic                    r_pa_srv_d1;   // port A's address last cycle was the serve record's (re-presented, or led at its accept)
    logic                    w_srv_adr;     // an unfired read serve owns port A's address this cycle
    logic                    w_live_lead;   // the ARRIVING request's {set, beat} leads on port A in its capture cycle (TASK-002)
    logic                    w_occ_need;    // the classify-stage occupant may need its own lead this cycle (it cannot serve directly)
    logic                    w_lead_adr;    // the classify-stage occupant's address leads on port A this cycle
    logic                    r_pa_live_d1;  // the occupant's own capture-cycle lead landed: its set's words are on port A now
    logic                    r_dwr_d1;      // the data array was written last cycle (a word read then may predate the write)
    logic                    w_direct_fire; // a read hit answers from port A in its classify cycle (TASK-002)
    logic                    w_direct_ack;  // a write hit's response leaves in its classify cycle; the array write follows from the record (TASK-002)
    logic                    w_srv_cpl;     // the serve record deposits this cycle (fires AND its response has not left)
    logic                    r_cmt_rd_d1;   // a commit read slot was presented last cycle
    logic [MW-1:0]           r_cmt_rd_k_d1; // ... for this cursor position
    // fill launch hold (one launch awaits fill_accept_i at a time)
    logic                    r_fill_pend;
    logic [ADDR_WIDTH-1:0]   r_fill_addr;
    logic [1:0]              r_fill_cls;
    logic [MW-1:0]           r_fill_idx;
    // per-entry AR acceptance (Task 9, the pre-AR rule): set by
    // fill_ar_done_i for fill_ar_done_idx_i, cleared at the entry's
    // retire (so a reused entry starts pre-AR)
    logic [MSHR_COUNT-1:0]   r_ar_done;
    // drain arbiter: present drain_start when the WB head is valid and no
    // drain is outstanding (the real l1_drain samples it in D_IDLE, Task 8)
    logic                    r_drain_busy;
    // single-outstanding upgrade (CLEAN_UNIQUE) tracker: the full request
    // context -- the CU commit merges the held write and echoes it
    logic                    r_upgr_valid;
    logic [LINE_W-1:0]       r_upgr_line;
    logic [SET_W-1:0]        r_upgr_set;
    logic [WAY_W-1:0]        r_upgr_way;
    logic [SEQ_W-1:0]        r_upgr_seq;
    logic [BEAT_W-1:0]       r_upgr_beat;
    logic [STRB_W-1:0]       r_upgr_be;
    logic [BUS_WIDTH-1:0]    r_upgr_wdata;
    // killed-upgrade record (Task 8, MAS ch02/01): a snoop that invalidates
    // the in-flight upgrade's line BEFORE the CU grant writes I to the tag
    // (the line is legitimately resident S); without this record the CU
    // commit would blindly reinstall M, silently resurrecting a line the
    // peer now owns.  The killed CU commit demotes the install to I.
    logic                    r_upgr_killed;
    // killed-upgrade replay (jet-prime BUG-007 = jet BUG-010): the killed
    // CU commit does NOT acknowledge the held store (IHI0022 C4.6.1: a
    // CleanUnique whose line was invalidated in flight must be reissued
    // before the store).  The tracker stays valid (line stall, way block)
    // and the store is reissued as a ReadUnique fill allocated straight
    // from the tracker into its own way, ahead of the classify (which
    // holds); its commit merges the store and deposits under the seq.
    logic                    r_upgr_replay;
    logic                    w_replay_fire;
    logic                    w_alloc;
    logic [LINE_W-1:0]       w_al_line;
    logic [SET_W-1:0]        w_al_set;
    logic [WAY_W-1:0]        w_al_way;
    logic [BEAT_W-1:0]       w_al_beat;
    logic                    w_al_we;
    logic [STRB_W-1:0]       w_al_be;
    logic [BUS_WIDTH-1:0]    w_al_wdata;
    logic [SEQ_W-1:0]        w_al_seq;
    // sticky CTRL_ERROR (MAS ch02/01 "Illegal states")
    logic                    r_ctrl_err;
    // claimed-way scoreboard: which (set, way) each live MSHR entry's fill
    // will install into -- the pending-fill hazard for hit suppression
    logic [MSHR_COUNT-1:0]   r_claim_vld;
    logic [SET_W-1:0]        r_claim_set [MSHR_COUNT];
    logic [WAY_W-1:0]        r_claim_way [MSHR_COUNT];
    // per-entry fill-done flags: an entry whose fill completed is
    // committing (or queued to) -- merges onto it are the commit stall
    logic [MSHR_COUNT-1:0]   r_efill_done;
    // done queue (completion order): which entry/upgrade completed, with
    // its class and PassDirty, awaiting the commit pipeline
    logic [FQ_W-1:0]         r_fq_head;
    logic [FQ_W-1:0]         r_fq_tail;
    logic [FQ_W:0]           r_fq_cnt;
    logic [MW-1:0]           r_fq_idx  [FQ_DEPTH];
    logic [1:0]              r_fq_cls  [FQ_DEPTH];
    logic                    r_fq_pd   [FQ_DEPTH];
    // requester sideband: per entry, per merge-list slot, the data the
    // commit needs -- the D-4 store payload for writes, the beat for reads
    // Written once per cycle (alloc and merge are exclusive), read once per
    // cycle by the commit cursor: a distributed RAM, no reset (payload is
    // qualified by the entry's merge count). FPGA review 2026-11-07: as
    // flops under the reset macro this was MSHR_COUNT^2 x 76 bits of FDCE
    // per core (2k+ kept at 8 entries) plus the enable fan-out.
    (* ram_style = "distributed" *)
    logic                    r_req_we    [MSHR_COUNT * MSHR_COUNT];
    (* ram_style = "distributed" *)
    logic [BEAT_W-1:0]       r_req_beat  [MSHR_COUNT * MSHR_COUNT];
    (* ram_style = "distributed" *)
    logic [STRB_W-1:0]       r_req_be    [MSHR_COUNT * MSHR_COUNT];
    (* ram_style = "distributed" *)
    logic [BUS_WIDTH-1:0]    r_req_wdata [MSHR_COUNT * MSHR_COUNT];
    // commit pipeline registers (the entry snapshot + walk state)
    logic [3:0]              r_cmt_state;
    logic [MW-1:0]           r_cmt_idx;
    logic [LINE_W-1:0]       r_cmt_line;
    logic [1:0]              r_cmt_cls;
    logic                    r_cmt_pd;
    logic [1:0]              r_cmt_pend;
    logic [WAY_W-1:0]        r_cmt_way;
    logic [MW:0]             r_cmt_count;
    logic [SEQ_W-1:0]        r_cmt_seqs [MSHR_COUNT];
    logic [MW:0]             r_cmt_k;
    // read-slot response beats, captured at the cursor and replayed at the
    // cursor: payload store, no reset
    logic [BUS_WIDTH-1:0]    r_cmt_rdata [MSHR_COUNT];
    // snoop service (MAS ch02_blocks/05): grant-cycle context + stream
    logic [1:0]              r_sn_state;
    logic [LINE_W-1:0]       r_sn_line;
    logic [SET_W-1:0]        r_sn_set;
    logic [TAG_W-1:0]        r_sn_tag;
    logic [1:0]              r_sn_src;
    logic                    r_sn_allb;   // every fill beat landed at grant
    logic [WAY_W-1:0]        r_sn_way;    // array hit way / MSHR claimed way
    logic [MW-1:0]           r_sn_idx;    // the matched MSHR entry
    logic [2:0]              r_sn_ref;
    logic [2:0]              r_sn_nxt;
    logic [BEAT_W-1:0]       r_sn_beat;
    logic [WB_W-1:0]         r_sn_wbslot;   // WB slot the snarf stream reads
    // pend_eff I-sticks shadow: the recorded effect per entry (invalidate
    // dominates a later downgrade; the MSHR write port is unconditional)
    logic [1:0]              r_sn_pend [MSHR_COUNT];

    // ------------------------------------------------------------------
    // Lookup pipeline stage (ISSUE-001 v3, 2026-11-04): the request is
    // captured into registers at the interface accept, and the classify
    // runs the NEXT cycle from those registers.  The tag read is the one
    // input that must lead by a cycle: port A reads the live request's set
    // during the capture cycle and the way/state snapshot is captured with
    // the request.  The MSHR CAM and the replacement victim proposal are
    // NOT snapshotted -- their lookup inputs (mshr_lkup_line_o, repl_set_o)
    // are driven from the registered address, so they compare live register
    // state during the classify cycle.
    //
    //   * lkup_ready_o is structural: the interface accepts whenever the
    //     classify register is empty or advancing this cycle.  The rsp_seq
    //     tag is allocated at the capture (request order = tag order).
    //   * Tag-dirty replay: any tag-port-A write to the captured set
    //     between the capture and the classify (commit install, pend E->M,
    //     snoop effect) makes the snapshot stale; the classify holds and
    //     re-reads (w_req_set) until a clean snapshot lands.  Bounded: tag
    //     writes to one set are bounded by outstanding fills + snoop rate.
    //   * Snoop interlock: sn_safe_o requires an EMPTY pipe (a captured
    //     request must classify against post-snoop state), and a WAITING
    //     snoop blocks new captures (J6 fairness) but never the classify
    //     advance of an already-captured request -- gating both directions
    //     on the same condition would deadlock.  An ACTIVE snoop service
    //     (r_sn_state != SN_IDLE) does hold the classify (the service owns
    //     the tag effects; its tag write also dirties the snapshot).
    // ------------------------------------------------------------------
    logic                    r_lk_valid;
    logic [ADDR_WIDTH-1:0]   r_lk_addr;
    logic                    r_lk_we;
    logic [STRB_W-1:0]       r_lk_be;
    logic [BUS_WIDTH-1:0]    r_lk_wdata;
    logic [SEQ_W-1:0]        r_lk_seq;
    logic [WAYS-1:0][TSW-1:0] r_lk_tagstate;
    logic                    r_lk_dirty;

    logic w_lk_capture;
    logic w_cls_advance;
    logic w_cls_fire;
    logic w_pipe_room;

    // ------------------------------------------------------------------
    // Request address decode
    // ------------------------------------------------------------------
    logic [TAG_W-1:0]   w_req_tag;
    logic [SET_W-1:0]   w_req_set;
    logic [BEAT_W-1:0]  w_req_beat;
    logic [LINE_W-1:0]  w_req_line;

    // live decode of the INTERFACE request (capture-cycle tag read address
    // and, TASK-002, the capture-cycle data read address)
    logic [SET_W-1:0]   w_live_set;
    logic [BEAT_W-1:0]  w_live_beat;

    assign w_live_set  = lkup_addr_i[OFF_W +: SET_W];
    assign w_live_beat = lkup_addr_i[OFF_W-1 -: BEAT_W];

    assign w_req_tag  = r_lk_addr[ADDR_WIDTH-1 -: TAG_W];
    assign w_req_set  = r_lk_addr[OFF_W +: SET_W];
    assign w_req_beat = r_lk_addr[OFF_W-1 -: BEAT_W];
    assign w_req_line = r_lk_addr[ADDR_WIDTH-1:OFF_W];

    // ------------------------------------------------------------------
    // Tag hit decode (the amber LOOKUP compare: S/E/M only; reserved
    // encodings never hit)
    // ------------------------------------------------------------------
    logic                w_hit;
    logic [WAY_W-1:0]    w_hit_way;
    logic [2:0]          w_hit_state;
    logic [WAYS-1:0]     w_hit_way_onehot;

    // Ways claimed by a live MSHR entry of the request's set: each holds a
    // doomed victim's stale tag until that entry's fill commits, so no hit
    // decode may match one. The same line can also sit LIVE in another way
    // of the set (evicted by the claiming miss, then refetched by a later
    // one whose fill landed first -- memory completes fills out of order),
    // and that copy is the one a lookup must find.
    logic [WAYS-1:0] w_req_claimed;
    always_comb begin
        w_req_claimed = '0;
        for (int e = 0; e < MSHR_COUNT; e++)
            if (r_claim_vld[e] && (r_claim_set[e] == w_req_set))
                w_req_claimed[r_claim_way[e]] = 1'b1;
    end

    always_comb begin
        w_hit       = 1'b0;
        w_hit_way   = '0;
        w_hit_state = AMBER_STATE_I;
        for (int w = 0; w < WAYS; w++) begin
            if (!w_hit && !w_req_claimed[w]
                && (r_lk_tagstate[w][TSW-1 -: TAG_W] == w_req_tag)
                && (r_lk_tagstate[w][2:0] == AMBER_STATE_S
                    || r_lk_tagstate[w][2:0] == AMBER_STATE_E
                    || r_lk_tagstate[w][2:0] == AMBER_STATE_M)) begin
                w_hit       = 1'b1;
                w_hit_way   = WAY_W'(w);
                w_hit_state = r_lk_tagstate[w][2:0];
            end
        end
    end

    always_comb begin
        for (int w = 0; w < WAYS; w++) begin
            w_hit_way_onehot[w] = (w_hit_way == WAY_W'(w));
        end
    end


    // ------------------------------------------------------------------
    // Classify inputs
    // ------------------------------------------------------------------
    logic           w_serve_hit;
    logic           w_hit_rd;
    logic           w_hit_wr;
    logic           w_hit_upgr;
    logic           w_xclass;
    logic           w_merge_room;
    logic [2:0]     w_victim_state;
    logic [TAG_W-1:0] w_victim_tag;
    logic           w_victim_dirty;
    logic           w_victim_claimed;
    logic           w_wb_race;
    logic           w_wb_block;
    logic           w_upgr_victim_block;
    logic           w_upgr_line_stall;

    assign w_serve_hit = w_hit;
    assign w_hit_rd    = w_serve_hit & ~r_lk_we;
    assign w_hit_wr    = w_serve_hit & r_lk_we
                         & (w_hit_state != AMBER_STATE_S);
    assign w_hit_upgr  = w_serve_hit & r_lk_we
                         & (w_hit_state == AMBER_STATE_S);

    // J3: a read joins any outstanding fill; a write joins only an RU
    // fill; a write behind an RNSD fill is the cross-class wait (the only
    // incompatible combination, so it is also the merge gate's complement).
    assign w_xclass       = mshr_lkup_reg_match_i & r_lk_we
                            & (mshr_lkup_reg_match_cls_i == JET_CLS_RNSD);
    assign w_merge_room   = (mshr_cpl_merge_count_i < (MW+1)'(MSHR_COUNT));

    // The victim's state/tag come from the request's SNAPSHOT, not the
    // live port-A read.  The snapshot equals the array whenever the
    // classify can advance (a write to the set marks it dirty and replays
    // the read first), and the live port is NOT ours in the advance cycle:
    // a back-to-back capture (w_pipe_room via w_cls_advance) owns port A
    // for the next request's snapshot.  Reading the live port here forced
    // tag_a_set_o onto the occupant's set in that cycle, so the incoming
    // request snapshotted the WRONG set and a same-tag line in the
    // occupant's set classified as a hit (jet_prime_core func, 2026-11-07).
    assign w_victim_state = r_lk_tagstate[repl_victim_way_i][2:0];
    assign w_victim_tag   = r_lk_tagstate[repl_victim_way_i][TSW-1 -: TAG_W];
    assign w_victim_dirty = (w_victim_state == AMBER_STATE_M);

    // Claim-aware victim check: the proposed victim way must not be
    // claimed by a live entry of this set.  LRU/FIFO propose distinct
    // ways under update-at-alloc only until hits reorder the ranks (and
    // RANDOM may repeat a way at any time); without a mask input on
    // l1_repl the miss stalls (bounded by the conflicting entry's
    // commit).  This is the RANDOM-policy safety fix.
    always_comb begin
        w_victim_claimed = 1'b0;
        for (int e = 0; e < MSHR_COUNT; e++) begin
            if (r_claim_vld[e] && (r_claim_set[e] == w_req_set)
                && (r_claim_way[e] == repl_victim_way_i)) begin
                w_victim_claimed = 1'b1;
            end
        end
    end

    // Drain race: the request line itself sits in the WB buffer (or is
    // mid-capture) -- its refetch must wait for the writeback (the
    // address is held until BRESP, Chinnakonda 10.10.1).
    assign w_wb_race = wb_sn_hit_i
                       | (w_cap_active & (r_cap_line == w_req_line));

    // WB-full stalls ONLY dirty-victim misses (J6); a busy capture stream
    // is the same one-slot-at-a-time resource.
    assign w_wb_block = w_victim_dirty & (wb_full_i | w_cap_active);

    // The in-flight upgrade's way is claimed (its commit installs M
    // there); the set-claim accounting counts it.
    assign w_upgr_victim_block = r_upgr_valid & (r_upgr_set == w_req_set)
                                 & (r_upgr_way == repl_victim_way_i);

    // Any hit on the in-flight upgrade's own line waits for the CU
    // commit: the held write's data merge lands only there, so a read
    // overtaking it would return stale data (request-order violation).
    // Hit or miss: once a snoop has killed the upgrade its line misses,
    // and a miss allocated ahead of the replay (BUG-007) would order a
    // later request before the held store.
    assign w_upgr_line_stall = r_upgr_valid & (r_upgr_line == w_req_line);

    // ------------------------------------------------------------------
    // Hit-serve pend register, declarations (ISSUE-001 v2, 2026-11-03):
    // the hit serve (array read for read hits, array write + E->M tag
    // write for write hits, and the response deposit) moves ONE CYCLE
    // after the accept -- except the RESPONSE of a hit with the completion
    // port free: a read hit whose set is already on port A answers in the
    // accept cycle and never loads the record (TASK-002, w_direct_fire); a
    // write hit acks in the accept cycle and the record carries only its
    // array write and promotion (w_direct_ack, r_srv_dep).  The classify still decides accept/stall/merge/
    // alloc at the accept; only the array serve defers.  jet_prime_rsp_seq
    // deposits are tag-indexed and latency-agnostic, so the deposit
    // landing a cycle later is contract-clean.
    //   * The pend is one-deep; a hit accept needs it empty or draining
    //     this cycle (w_srv_fire).
    //   * Fire conditions move the OLD accept-time port holds to the
    //     fire cycle: reads need the deposit port and the port-A read
    //     address; writes also need the W port (fill beats > commit
    //     merge > pend write) and, for an E->M promotion, the tag port.
    //   * Hazards: any request to the pend's line stalls while a write
    //     pends (RAW through the deferred array/tag write); snoop grants
    //     are held while a write pends (sn_safe must stay address-
    //     agnostic, so the gate is not line-qualified).  Both bounded:
    //     the pend drains as soon as its ports free up.
    // ------------------------------------------------------------------
    logic                  r_srv_vld;
    logic                  r_srv_we;
    logic [SEQ_W-1:0]      r_srv_seq;
    logic [LINE_W-1:0]     r_srv_line;
    logic [SET_W-1:0]      r_srv_set;
    logic [BEAT_W-1:0]     r_srv_beat;
    logic [TAG_W-1:0]      r_srv_atag;
    logic [WAY_W-1:0]      r_srv_way;
    logic [WAYS-1:0]       r_srv_way_onehot;
    logic [BUS_WIDTH-1:0]  r_srv_wdata;
    logic [STRB_W-1:0]     r_srv_be;
    logic                  r_srv_e2m;
    logic                  r_srv_dep;     // the record's response already left (early write ack, TASK-002)

    logic w_srv_fire_rd;
    logic w_srv_fire_wr;
    logic w_srv_fire;

    // ------------------------------------------------------------------
    // Snoop service (MAS ch02_blocks/05: the three answer sources in the
    // fixed match order WB > MSHR > array -- the newest claim on the line
    // answers).  The l1_snoop_resp transport accepts an AC only while
    // sn_safe_o, and the accept cycle IS the grant: the CRRESP is
    // combinational on the three probes that cycle (sn_safe is therefore
    // necessarily address-agnostic -- an address-dependent safe would
    // close a combinational loop through the transport's accept mux).
    // Bounded safe windows: the init walk, an active service (one snoop
    // at a time), a fill-done-unretired entry (the commit window: the
    // array answer is the post-commit state only after the install/pend
    // writes land -- ch02/05 rule 5 -- and a pend record must precede the
    // commit's snapshot), a victim capture streaming on port B (the
    // capture completes, then the WB snarf answers), and the grant cycle
    // of a CLEAN_UNIQUE completion (the anti-livelock hold-off, ch02/01:
    // the fabric granted ownership but the tag still shows S until the CU
    // commit lands).
    // ------------------------------------------------------------------
    logic [TAG_W-1:0]   w_sn_tag;
    logic [SET_W-1:0]   w_sn_set;
    logic [LINE_W-1:0]  w_sn_line;
    logic               w_sn_thit;
    logic [WAY_W-1:0]   w_sn_tway;
    logic [2:0]         w_sn_tstate;
    logic               w_src_wb;
    logic               w_sn_wb_live;   // a WB-sourced snoop granted / in service
    logic               w_sn_wb_ends;   // a snoop of this type ends a WB (M) entry
    logic               w_src_mshr;
    logic               w_src_array;
    logic [1:0]         w_sn_src;
    logic [2:0]         w_sn_ref;
    logic [2:0]         w_sn_nxt;
    logic               w_sn_deliver;
    logic [AMBER_CRRESP_WIDTH-1:0] w_crresp_raw;
    logic [AMBER_CRRESP_WIDTH-1:0] w_sn_crresp;
    logic               w_any_done;
    logic               w_cu_completing;
    logic               w_sn_gnt;
    logic               w_sn_block_cpu;
    logic               w_sn_eff_needed;
    logic               w_sn_eff_done;
    logic [1:0]         w_sn_eff_new;
    logic               w_sn_tagwr;
    logic               w_sn_portb;
    logic [WAYS-1:0]    w_sn_way_onehot;

    assign w_sn_tag  = sn_addr_i[ADDR_WIDTH-1 -: TAG_W];
    assign w_sn_set  = sn_addr_i[OFF_W +: SET_W];
    assign w_sn_line = sn_addr_i[ADDR_WIDTH-1:OFF_W];

    // the snoop probes carry the snoop line at the grant and through the
    // service; the WB probe serves the lookup drain-race check otherwise
    assign tag_b_req_o   = sn_req_i;
    assign tag_b_set_o   = w_sn_set;
    assign wb_sn_line_o   = sn_req_i ? w_sn_line
                            : (r_sn_state != SN_IDLE) ? r_sn_line
                            : w_req_line;
    assign mshr_sn_line_o = sn_req_i ? w_sn_line : r_sn_line;

    // port-B tag hit decode (the amber LOOKUP compare on the snoop set),
    // skipping claimed ways exactly as the request decode does: a claimed
    // way's tag is a doomed victim's (amber's stale-victim rule), and a
    // live copy of the same line in another way must answer the snoop
    logic [WAYS-1:0] w_sn_claimed;
    always_comb begin
        w_sn_claimed = '0;
        for (int e = 0; e < MSHR_COUNT; e++)
            if (r_claim_vld[e] && (r_claim_set[e] == w_sn_set))
                w_sn_claimed[r_claim_way[e]] = 1'b1;
    end

    always_comb begin
        w_sn_thit   = 1'b0;
        w_sn_tway   = '0;
        w_sn_tstate = AMBER_STATE_I;
        for (int w = 0; w < WAYS; w++) begin
            if (!w_sn_thit && !w_sn_claimed[w]
                && (tag_b_tag_state_i[w][TSW-1 -: TAG_W] == w_sn_tag)
                && (tag_b_tag_state_i[w][2:0] == AMBER_STATE_S
                    || tag_b_tag_state_i[w][2:0] == AMBER_STATE_E
                    || tag_b_tag_state_i[w][2:0] == AMBER_STATE_M)) begin
                w_sn_thit   = 1'b1;
                w_sn_tway   = WAY_W'(w);
                w_sn_tstate = tag_b_tag_state_i[w][2:0];
            end
        end
    end


    // the match order: the WB buffer owns a draining line (SINK_WB_ACK --
    // that data exists NOW), then the pending fill (the post-fill state --
    // the fill's answer would otherwise be a promise), then the arrays
    assign w_src_wb    = wb_sn_hit_i & ~wb_sn_passed_i;
    // Pre-AR rule (Task 9; the amber BUG-002 analog): a snoop matching an
    // MSHR entry whose fill AR has not been accepted yet is answered at
    // the Invalid row with no data and NO effect -- on the pair rig the
    // fabric holds that AR until the snooping transaction completes, so
    // the fill's data necessarily post-dates the snoop, and the entry's
    // own grant re-resolves it against the winner's committed line.
    // jet-prime replays no fill (its one replay is the killed upgrade's
    // ReadUnique), so recording a pend_eff here would silently drop a
    // write fill's merge at the commit (the killed-write-fill demote
    // corner) -- answering I keeps it correct.  An
    // entry is pre-AR until its own AR handshakes on the memory side
    // (per-entry r_ar_done, set by the ID-decoded handshake, cleared at
    // the retire): that covers the unaccepted launch (hold register or
    // fast path) and an AR queued in the transport behind other fills.
    logic [MW-1:0] w_launch_idx;
    logic          w_mshr_pre_ar;
    assign w_launch_idx = r_fill_pend ? r_fill_idx : mshr_alloc_idx_i;
    // jet ISSUE-004 / BUG-010: an accepted AR with NO fill beat landed is
    // the same case to an ACE interconnect (a same-line snoop before the
    // first response beat is ordered first, IHI0022 C6) -- amber
    // BUG-009's rule.  Unreachable on onyx and jet_prime_pair_fabric.
    assign w_mshr_pre_ar = mshr_sn_match_i
                           & (~r_ar_done[mshr_sn_match_idx_i]
                              | ~(|mshr_sn_beats_rcvd_i));
    assign w_src_mshr  = ~w_src_wb & mshr_sn_match_i & ~w_mshr_pre_ar;
    // A pre-AR pending fill to the snoop line supersedes the array: the
    // tag still shows the old (doomed) copy, but the line is being re-
    // fetched and the old data must not answer.  Without this mask the
    // match order would fall through to SRC_ARRAY and answer from the
    // stale tag (Issue-001 v3 find).
    assign w_src_array = ~w_src_wb & ~w_src_mshr & ~w_mshr_pre_ar
                         & w_sn_thit;
    assign w_sn_src    = w_src_wb    ? SRC_WB
                         : w_src_mshr  ? SRC_MSHR
                         : w_src_array ? SRC_ARRAY
                         :               SRC_NONE;
    assign w_sn_ref    = w_src_wb    ? AMBER_STATE_M
                         : w_src_mshr  ? (mshr_sn_install_i
                                          ? AMBER_STATE_M : AMBER_STATE_S)
                         : w_src_array ? w_sn_tstate
                         :               AMBER_STATE_I;
    // pend_eff chaining (BUG-004): on a pending-fill-source snoop with an
    // armed post-commit effect, the effect's next state resolves against
    // the ARMED state -- the state the commit will install -- not the
    // original post-fill reference (gem5 _im_step chaining; mapping-notes
    // divergence 3: the armed effect is sticky).  The grant-cycle CRRESP
    // stays at the post-fill row (w_sn_ref below): the bypass answers at
    // pf_state, never at the pending effect.  I-sticks falls out: armed I
    // -> effective I -> every next state is I.  An armed effect implies
    // post-AR (effects arm only on SRC_MSHR resolutions), so the pre-AR
    // exclusion above already covers the shadow's lifetime.
    logic [2:0] w_sn_eff_ref;
    assign w_sn_eff_ref =
        (w_src_mshr
         && (r_sn_pend[mshr_sn_match_idx_i] == JET_PEND_INVALIDATE_I))
            ? AMBER_STATE_I
        : (w_src_mshr
           && (r_sn_pend[mshr_sn_match_idx_i] == JET_PEND_DOWNGRADE_S))
            ? AMBER_STATE_S
            : w_sn_ref;
    assign w_sn_nxt    = amber_snoop_next_state(w_sn_eff_ref, sn_type_i);

    // PF_GUARD: the bypass promises data only when the fill can actually
    // deliver it -- every beat landed at the grant (a snoop never waits
    // on a fill, HAS J4); the guarded answer keeps the post-fill row's
    // IsShared/WasUnique (a matched entry with no beat landed is not an
    // MSHR source at all: it answers the Invalid row).
    assign w_sn_deliver = w_src_wb | w_src_array
                          | (w_src_mshr & (&mshr_sn_beats_rcvd_i));
    assign w_crresp_raw = amber_snoop_crresp(w_sn_ref, sn_type_i);
    assign w_sn_crresp  = w_sn_deliver ? w_crresp_raw
                                       : (w_crresp_raw & CRRESP_NO_DT);
    assign sn_crresp_o  = w_sn_crresp;

    // safe (AC-accept) windows: all bounded; the commit window expression
    // is "some fill is done but its commit hasn't retired" (covers the
    // active commit too -- the pop lands at the retire), plus the grant
    // cycle of a CU completion (the engine reports the completing fill's
    // class with the done)
    assign w_any_done      = (r_fq_cnt != '0);
    // fill_cu_done_i equals fill_done_i & (fill_done_cls_i == CU) by the
    // fill stage's contract, computed there without the capture-hold
    // compare that fill_done_i carries (jet-prime ISSUE-001)
    assign w_cu_completing = fill_cu_done_i;
    assign sn_safe_o  = ~r_init_busy & (r_sn_state == SN_IDLE)
                        & ~w_any_done & ~w_cap_active & ~w_cu_completing
                        // a pended write hit's array/tag write has not
                        // landed: a snoop answered now could read the
                        // pre-write data.  Address-agnostic (the safe
                        // window rule); bounded by the pend drain.
                        & ~(r_srv_vld & r_srv_we);
    // v3 (2026-11-07): the grant does NOT wait for an empty lookup pipe.
    // The old `~r_lk_valid` term deadlocked (pair-rig SEED 27994): the
    // occupant was a true miss HELD on the fill-launch register, the
    // launch waited on the fill engine, whose AR the fabric would not
    // accept while it sat in F_RESP waiting for THIS core's snoop response
    // -- a wait the "bounded classify stall" argument never covered.  A
    // captured-not-classified lookup still runs against post-snoop state
    // without it: the classify holds in the grant cycle (w_cls_advance &
    // ~w_sn_gnt) and through the service (r_sn_state != SN_IDLE); a
    // service tag write to the request's set marks the snapshot dirty and
    // replays the tag read; the MSHR CAM, WB CAM, claim count and victim
    // way are live lookups, never snapshotted.
    assign w_sn_gnt   = sn_req_i & sn_safe_o;
    assign sn_ready_o = w_sn_gnt;

    // snoop priority over new CPU accepts (J6): the lookup stage holds the
    // request (no accept, no stall reason) through the grant and the
    // service -- bounded by the service length (<= FILL_BEATS + 2 in CD
    // handshakes, extended by cdready backpressure).  A WAITING snoop
    // (sn_want_i: an AC at the transport, granted or not) joins the
    // throttle (Task 11: the formal liveness harness's L3 counterexample
    // -- sustained max-rate miss traffic completes fills as fast as the
    // commits retire, so w_any_done never clears and a pending snoop
    // starved unboundedly).  With new accepts throttled, no misses
    // allocate; the outstanding fills (<= MSHR_COUNT) complete and commit
    // in bounded time, w_any_done clears, and the safe window opens --
    // the snoop wait is bounded by the pipe drain (fills x commit length
    // + capture windows), never workload-unbounded.  The throttle gates
    // only the classify accept: the commit pipeline, fill beats, WB
    // capture/drain, and an in-progress snoop service never depend on new
    // CPU accepts, so the drain always completes.  The remaining sn_safe_o
    // terms stay bounded under the throttle: r_cap_busy is one capture of
    // <= FILL_BEATS port-B reads per dirty-victim commit (and no new
    // allocs means no new captures), w_cu_completing is the single CU
    // grant cycle (the Task-7 anti-livelock hold-off, unchanged).
    assign w_sn_block_cpu = w_sn_gnt | (r_sn_state != SN_IDLE) | sn_want_i;

    // the effect to apply at the end of the service: a state change on the
    // resolved reference (a fixed-point snoop is a no-op); the WB/MSHR
    // record encodes downgrade-S / invalidate-I, the array path writes
    // the tag with the resolved next state
    assign w_sn_eff_needed =
        ((w_sn_src == SRC_WB) | (w_sn_src == SRC_MSHR)
         | (w_sn_src == SRC_ARRAY)) & (w_sn_nxt != w_sn_ref);
    assign w_sn_eff_done  =
        ((r_sn_src == SRC_WB) | (r_sn_src == SRC_MSHR)
         | (r_sn_src == SRC_ARRAY)) & (r_sn_nxt != r_sn_ref);
    assign w_sn_eff_new   = (r_sn_nxt == AMBER_STATE_I)
                            ? JET_PEND_INVALIDATE_I : JET_PEND_DOWNGRADE_S;

    // pend_eff I-sticks: an armed invalidate dominates a later downgrade
    // (the shadow mirrors the MSHR record exactly -- this module is its
    // only driver; the alloc clears the reused entry's)
    assign mshr_sn_eff_o       = (r_sn_state == SN_EFFECT)
                                 & (r_sn_src == SRC_MSHR)
                                 & (r_sn_nxt != r_sn_ref)
                                 & (r_sn_pend[r_sn_idx]
                                    != JET_PEND_INVALIDATE_I);
    assign mshr_sn_eff_idx_o   = r_sn_idx;
    assign mshr_sn_eff_value_o = w_sn_eff_new;
    // The WB effect ends the snarfed entry (jet_prime_wb_buffer: out of
    // the CAM, retired undrained) unless its drain had already started.
    // It may arrive after a mid-service BRESP retired the entry (the
    // grant can land in the entry's BRESP cycle; the effect slot follows
    // the CD stream); the buffer acts only on a CURRENT CAM match of the
    // snoop line, so the effect of a retired entry is dropped -- the
    // drain completed and the manager orders it before the new owner's
    // write-back.  Misapplication to a
    // reused slot is impossible: CPU accepts (hence new captures) are
    // suppressed for the whole service, and a line occupies at most one
    // WB slot at a time (the lookup drain-race stall).
    assign wb_sn_lock_o    = (r_sn_state == SN_DATA) & (r_sn_src == SRC_WB);
    assign wb_sn_rd_slot_o = r_sn_wbslot;
    assign wb_sn_rd_beat_o = r_sn_beat;
    assign wb_sn_eff_o         = ((r_sn_state == SN_EFFECT)
                                  & (r_sn_src == SRC_WB)
                                  & (r_sn_nxt != r_sn_ref))
                                 ? w_sn_eff_new : JET_PEND_NONE;
    assign w_sn_tagwr          = (r_sn_state == SN_EFFECT)
                                 & (r_sn_src == SRC_ARRAY)
                                 & (r_sn_nxt != r_sn_ref);

    // CD beat stream: a WB snarf serves the grant-cycle snapshot (the
    // entry may retire mid-stream -- the BRESP-cycle corner); the other
    // sources read the data array on port B (the fill way for a pending
    // fill, the hit way otherwise), pausing the victim capture
    assign sn_cdvalid_o = (r_sn_state == SN_DATA);
    assign sn_cdlast_o  = (r_sn_state == SN_DATA)
                          & (r_sn_beat == BEAT_W'(FILL_BEATS - 1));
    assign sn_cddata_o  = (r_sn_src == SRC_WB)
                          ? wb_sn_rd_data_i
                          : dat_b_rdata_i;
    assign w_sn_portb   = (r_sn_state == SN_DATA) & (r_sn_src != SRC_WB);

    always_comb begin
        for (int w = 0; w < WAYS; w++) begin
            w_sn_way_onehot[w] = (r_sn_way == WAY_W'(w));
        end
    end

    // ------------------------------------------------------------------
    // Commit pipeline: completion-queue head and FSM decodes
    // ------------------------------------------------------------------
    logic           w_fq_head_done;
    logic           w_fq_push;
    logic           w_fq_pop;
    logic           w_cmt_snap;
    logic           w_cmt_cpl;
    logic           w_cmt_datrd;
    logic           w_cmt_datwr;
    logic           w_cmt_tagwr;
    logic           w_cmt_retire;
    logic           w_slot_done;
    logic           w_slot_last;
    logic           w_cmt_byp;
    logic           w_cmt_start;
    logic [MW-1:0]  w_cmt_hd_idx;
    logic [1:0]     w_cmt_hd_cls;
    logic           w_cmt_hd_pd;
    logic [MW-1:0]  w_cpl_k;
    logic           w_cpl_we;
    logic [BUS_WIDTH-1:0] w_cpl_wdata;
    logic [BUS_WIDTH-1:0] w_cpl_rdata;
    logic           w_slot_we;
    logic [BEAT_W-1:0] w_slot_beat;
    logic [STRB_W-1:0] w_slot_be;
    logic [BUS_WIDTH-1:0] w_slot_wdata;
    logic [SEQ_W-1:0]  w_cmt_cpl_tag;
    logic [BUS_WIDTH-1:0] w_cmt_cpl_data;
    logic [2:0]        w_install_state;
    logic [WAYS-1:0]   w_cmt_way_onehot;
    logic [WAYS-1:0]   w_upgr_way_onehot;
    logic [SET_W-1:0]  w_cmt_set;
    logic [TAG_W-1:0]  w_cmt_tag;
    logic [TAG_W-1:0]  w_upgr_tag;

    // the done queue holds completed fills only; the commit starts when
    // it is non-empty
    assign w_fq_head_done = (r_fq_cnt != '0);

    // head of the completion stream: the queue head, or -- queue empty,
    // commit idle -- the completion landing this cycle (the bypass; the
    // queue is still pushed, and popped at the retire).  Never in a snoop
    // grant cycle: with the queue non-empty sn_safe_o already excludes the
    // grant (w_any_done); the bypass cycle has to exclude it itself, since
    // the snoop's pend record must land before the snapshot.
    assign w_cmt_byp    = fill_done_i & (r_fq_cnt == '0);
    assign w_cmt_hd_idx = w_fq_head_done ? r_fq_idx[r_fq_head] : fill_done_idx_i;
    assign w_cmt_hd_cls = w_fq_head_done ? r_fq_cls[r_fq_head] : fill_done_cls_i;
    assign w_cmt_hd_pd  = w_fq_head_done ? r_fq_pd[r_fq_head]  : fill_pass_dirty_i;
    assign w_cmt_start  = (r_cmt_state == C_IDLE) & (r_sn_state == SN_IDLE)
                          & (w_fq_head_done | (w_cmt_byp & ~w_sn_gnt));
    // the snapshot cycle drives the jet_prime_mshr commit read port with the
    // head entry's index (the lookup stage owns the port otherwise)
    assign w_cmt_snap = w_cmt_start & (w_cmt_hd_cls != JET_CLS_CU);

    assign w_slot_done = (r_cmt_k == r_cmt_count);
    assign w_slot_last = (r_cmt_k == r_cmt_count - 1'b1);
    // the deposit cursor: slot 0 in the install cycle, r_cmt_k after
    assign w_cpl_k      = (r_cmt_state == C_INSTALL) ? '0 : r_cmt_k[MW-1:0];
    assign w_cpl_we     = r_req_we[32'(r_cmt_idx) * MSHR_COUNT + 32'(w_cpl_k)];
    assign w_cpl_wdata  = r_req_wdata[32'(r_cmt_idx) * MSHR_COUNT + 32'(w_cpl_k)];
    // a read slot's word: from the capture register, or straight off port
    // A when it is the word arriving this cycle (sync read, the last slot
    // deposited in the install cycle)
    assign w_cpl_rdata  = (DATA_SYNC_READ & r_cmt_rd_d1 & (r_cmt_rd_k_d1 == w_cpl_k))
                          ? dat_a_rdata_i : r_cmt_rdata[w_cpl_k];
    assign w_slot_we    = r_req_we[32'(r_cmt_idx) * MSHR_COUNT
                                   + 32'(r_cmt_k[MW-1:0])];
    assign w_slot_beat  = r_req_beat[32'(r_cmt_idx) * MSHR_COUNT
                                     + 32'(r_cmt_k[MW-1:0])];
    assign w_slot_be    = r_req_be[32'(r_cmt_idx) * MSHR_COUNT
                                   + 32'(r_cmt_k[MW-1:0])];
    assign w_slot_wdata = r_req_wdata[32'(r_cmt_idx) * MSHR_COUNT
                                      + 32'(r_cmt_k[MW-1:0])];

    // port ownership decodes (see the arbitration table in the header)
    assign w_cmt_datwr = ((r_cmt_state == C_MERGE) & ~w_slot_done
                          & w_slot_we & ~fill_beat_valid_i)
                         | ((r_cmt_state == C_CU_MERGE) & ~fill_beat_valid_i
                            & ~r_upgr_killed);
    assign w_cmt_datrd = (r_cmt_state == C_MERGE) & ~w_slot_done
                         & ~w_slot_we;
    assign w_cmt_cpl   = (r_cmt_state == C_INSTALL)
                         | (r_cmt_state == C_DEPOSIT)
                         | ((r_cmt_state == C_CU_DEPOSIT) & ~r_upgr_killed);
    assign w_cmt_tagwr = (r_cmt_state == C_INSTALL)
                         | (r_cmt_state == C_PEND)
                         | (r_cmt_state == C_CU_INSTALL);
    assign w_cmt_retire = (r_cmt_state == C_RETIRE);

    // install state: S for a ReadNotSharedDirty fill unless PassDirty was
    // received (amber's #106 rule); M for a write fill -- and M for an
    // upgrade (C_CU_INSTALL).  The deferred snoop effect writes AFTER the
    // install (amber pending semantics).
    assign w_install_state =
        ((r_cmt_cls == JET_CLS_RNSD) && !r_cmt_pd) ? AMBER_STATE_S
                                                   : AMBER_STATE_M;

    assign w_cmt_set = r_cmt_line[SET_W-1:0];
    assign w_cmt_tag = r_cmt_line[LINE_W-1 -: TAG_W];
    assign w_upgr_tag = r_upgr_line[LINE_W-1 -: TAG_W];

    always_comb begin
        for (int w = 0; w < WAYS; w++) begin
            w_cmt_way_onehot[w]  = (r_cmt_way == WAY_W'(w));
            w_upgr_way_onehot[w] = (r_upgr_way == WAY_W'(w));
        end
    end

    assign w_cmt_cpl_tag  = (r_cmt_state == C_CU_DEPOSIT)
                            ? r_upgr_seq
                            : r_cmt_seqs[w_cpl_k];
    assign w_cmt_cpl_data = (r_cmt_state == C_CU_DEPOSIT)
                            ? r_upgr_wdata
                            : (w_cpl_we ? w_cpl_wdata : w_cpl_rdata);

    // ------------------------------------------------------------------
    // Hit-serve pend register (ISSUE-001 v2, 2026-11-03): the hit serve
    // (array read for read hits, array write + E->M tag write for write
    // hits, and the response deposit) moves ONE CYCLE after the accept
    // (the response of a hit leaves in the accept cycle instead when the
    // completion port is free: a read hit with its words on the port is
    // served there, w_direct_fire; a write hit is acked there and the
    // record keeps only its array write, w_direct_ack -- TASK-002).
    // The accept cycle used to close cpu_req-skid -> tag read -> classify
    // -> way select -> array WE / deposit in a single cycle (~13 ns on
    // Kintex-7, 55k failing endpoints at 100 MHz); the classify still
    // decides accept/stall/merge/alloc at the accept, only the array
    // serve defers.  jet_prime_rsp_seq deposits are tag-indexed and latency-
    // agnostic, so the deposit landing a cycle later is contract-clean.
    // (Declarations live with the classify inputs, ahead of the snoop
    // section -- sn_safe_o below gates on r_srv_vld.)
    // ------------------------------------------------------------------
    assign w_srv_fire_rd = r_srv_vld & ~r_srv_we
                           & ~w_cmt_cpl & ~w_cmt_datrd
                           // sync read: the word on port A is the serve's
                           // only if port A carried its address last cycle
                           & (~DATA_SYNC_READ | r_pa_srv_d1);
    // a write record whose response already left (r_srv_dep) needs only
    // the W port and the tag port, not the completion port
    assign w_srv_fire_wr = r_srv_vld & r_srv_we
                           & (r_srv_dep | ~w_cmt_cpl)
                           & ~fill_beat_valid_i & ~w_cmt_datwr
                           & ~(r_srv_e2m & (w_cmt_tagwr | w_sn_tagwr));
    assign w_srv_fire    = w_srv_fire_rd | w_srv_fire_wr;
    assign w_srv_cpl     = w_srv_fire & ~r_srv_dep;


    // ------------------------------------------------------------------
    // Classify (one request, one window)
    // ------------------------------------------------------------------
    logic           w_acceptable;
    logic           w_stall;
    logic [2:0]     w_reason;

    always_comb begin
        w_acceptable = 1'b0;
        w_stall      = 1'b0;
        w_reason     = STALL_NONE;
        // the classify runs on the lookup pipeline register, one cycle
        // after the interface accept (v3); it holds during an ACTIVE
        // snoop service (the service owns the tag effects -- a WAITING
        // snoop must NOT hold it or sn_safe's ~r_lk_valid deadlocks)
        if (r_lk_valid && (r_sn_state == SN_IDLE)) begin
            if (w_upgr_line_stall) begin
                // any access to the in-flight upgrade's line waits for
                // the CU commit (the held write merges only there)
                w_stall  = 1'b1;
                w_reason = STALL_XCLASS;
            end else if (r_srv_vld & r_srv_we & (r_srv_line == w_req_line)) begin
                // a write hit's array/tag write is still pending on this
                // line (ISSUE-001 v2 serve pend): any new access would see
                // the pre-write state.  Bounded: the pend drains as soon
                // as its ports free.
                w_stall  = 1'b1;
                w_reason = STALL_COMMIT;
            end else if (w_hit_rd) begin
                // the serve is deferred to the pend register: the accept
                // needs only pend room (the deposit/read-port holds moved
                // to the pend's fire condition)
                if (~r_srv_vld | w_srv_fire) begin
                    w_acceptable = 1'b1;
                end
            end else if (w_hit_wr) begin
                // same pend room rule; the W-port / tag-port holds moved
                // to w_srv_fire_wr
                if (~r_srv_vld | w_srv_fire) begin
                    w_acceptable = 1'b1;
                end
            end else if (w_hit_upgr) begin
                if (!r_upgr_valid && !r_fill_pend) begin
                    w_acceptable = 1'b1;
                end
                // upgrade pipe / launch register busy: hold (not a stall)
            end else if (mshr_lkup_reg_match_i) begin
                if (w_xclass) begin
                    w_stall  = 1'b1;
                    w_reason = STALL_XCLASS;
                end else if (r_efill_done[mshr_lkup_reg_match_idx_i]) begin
                    // the entry's fill completed: its merge list is
                    // snapshot at the commit start -- no more joins
                    w_stall  = 1'b1;
                    w_reason = STALL_COMMIT;
                end else if (w_cmt_snap) begin
                    // the snapshot cycle owns the merge-room probe: hold
                end else if (!w_merge_room) begin
                    w_stall  = 1'b1;
                    w_reason = STALL_MSHR_FULL;
                end else begin
                    w_acceptable = 1'b1;   // merge
                end
            end else begin
                // true miss
                if (w_wb_race) begin
                    w_stall  = 1'b1;
                    w_reason = STALL_WB;
                end else if (mshr_full_i) begin
                    w_stall  = 1'b1;
                    w_reason = STALL_MSHR_FULL;
                end else if (r_srv_vld & (r_srv_set == w_req_set)
                             & (r_srv_way == repl_victim_way_i)) begin
                    // the hit-serve pend targets the way this miss would
                    // evict: the victim capture would read the pre-serve
                    // data, and fill beats could land in the slot before a
                    // pended read serve fires.  Bounded by the pend drain.
                    w_stall  = 1'b1;
                    w_reason = STALL_COMMIT;
                end else if ((mshr_set_full_i
                              // while a killed-upgrade replay is pending the
                              // MSHR's set probe carries the tracker's set
                              // (w_al_set): it is this occupant's own only
                              // when the sets match (jet BUG-013 L1).  A
                              // full set of its own shows here once the
                              // replay has fired; until then the occupant
                              // is held by the replay (not a stall).
                              & (~r_upgr_replay | (r_upgr_set == w_req_set)))
                             | w_upgr_victim_block | w_victim_claimed) begin
                    w_stall  = 1'b1;
                    w_reason = STALL_SET_OVERSUB;
                end else if (w_wb_block) begin
                    w_stall  = 1'b1;
                    w_reason = STALL_WB;
                end else if (!r_fill_pend) begin
                    w_acceptable = 1'b1;   // miss_alloc
                end
                // fill-launch register busy: hold (not a stall)
            end
        end
    end

    // ------------------------------------------------------------------
    // Lookup pipeline capture (v3): the interface accept is structural --
    // the request lands in the lookup register whenever the classify stage
    // has room, and the rsp_seq tag is allocated there.  The classify
    // (w_acceptable above) runs one cycle later on the captured registers;
    // its effects fire in the classify cycle (w_cls_fire).
    // ------------------------------------------------------------------
    logic w_accept;
    logic w_accept_rd;
    logic w_accept_wr;
    logic w_accept_upgr;
    logic w_accept_merge;
    logic w_accept_alloc;

    assign w_pipe_room   = ~r_lk_valid | w_cls_advance;
    assign tag_req_o     = lkup_valid_i & ~r_init_busy & w_pipe_room
                           & ~r_ctrl_err & ~w_sn_block_cpu;
    assign w_lk_capture  = tag_req_o & tag_gnt_i;
    assign lkup_ready_o  = w_lk_capture;

    // the classify retires the occupant when it can execute and the
    // snapshot is clean (a dirty snapshot replays the tag read first)
    assign w_cls_advance = r_lk_valid & ~r_lk_dirty & w_acceptable
                           & (r_sn_state == SN_IDLE)
                           // never in a snoop's grant cycle: its resolution
                           // must not race a classify firing on the
                           // pre-snoop snapshot (write-hit serve load vs.
                           // the CD stream, alloc vs. the MSHR CAM)
                           & ~w_sn_gnt
                           // a pending killed-upgrade replay owns the
                           // alloc/launch resources and goes first
                           & ~r_upgr_replay;
    assign w_cls_fire    = w_cls_advance;

    // stall reporting: the classify-stage occupant's stall is the event,
    // visible whether or not a new request waits at the interface (v3 --
    // the request was already captured when its stall condition is known).
    // A capture blocked by a full response ring reports TAG_FULL as before.
    assign lkup_stall_o  = (r_lk_valid & w_stall & (r_sn_state == SN_IDLE))
                           | (tag_req_o & ~tag_gnt_i);
    assign lkup_stall_reason_o = (r_lk_valid & w_stall) ? w_reason
                                 : STALL_TAG_FULL;

    // lkup_wr_yield_o keeps its pre-pend meaning ("a write hit is waiting
    // on the W port behind fill beats / a commit merge"), now observed at
    // the serve pend instead of the accept (ISSUE-001 v2).
    assign lkup_wr_yield_o   = r_srv_vld & r_srv_we & ~w_srv_fire_wr
                               & (fill_beat_valid_i | w_cmt_datwr);

    assign w_accept       = w_cls_fire;
    assign w_accept_rd    = w_accept & w_hit_rd;
    assign w_accept_wr    = w_accept & w_hit_wr;
    assign w_accept_upgr  = w_accept & w_hit_upgr;
    assign w_accept_merge = w_accept & ~w_serve_hit & mshr_lkup_reg_match_i;
    assign w_accept_alloc = w_accept & ~w_serve_hit & ~mshr_lkup_reg_match_i;

    // killed-upgrade replay (BUG-007): a ReadUnique allocation sourced
    // from the tracker into the upgrade's own (Invalid, way-blocked) way:
    // no victim, no capture.  The MSHR's set-claim probe sees the
    // tracker's set while the replay is pending (the classify holds).
    assign w_replay_fire = r_upgr_replay & ~r_init_busy & ~r_fill_pend
                           & ~mshr_full_i & ~mshr_set_full_i
                           & (r_sn_state == SN_IDLE) & ~w_sn_gnt;
    assign w_alloc    = w_accept_alloc | w_replay_fire;
    assign w_al_line  = r_upgr_replay ? r_upgr_line  : w_req_line;
    assign w_al_set   = r_upgr_replay ? r_upgr_set   : w_req_set;
    assign w_al_way   = r_upgr_replay ? r_upgr_way   : repl_victim_way_i;
    assign w_al_beat  = r_upgr_replay ? r_upgr_beat  : w_req_beat;
    assign w_al_we    = r_upgr_replay | r_lk_we;
    assign w_al_be    = r_upgr_replay ? r_upgr_be    : r_lk_be;
    assign w_al_wdata = r_upgr_replay ? r_upgr_wdata : r_lk_wdata;
    assign w_al_seq   = r_upgr_replay ? r_upgr_seq   : r_lk_seq;

    assign lkup_hit_o        = w_accept_rd | w_accept_wr;
    assign lkup_merge_o      = w_accept_merge;
    assign lkup_miss_alloc_o = w_accept_alloc;
    assign lkup_upgrade_o    = w_accept_upgr;

    // (placed after the w_accept_* assigns they read -- declaration order)
    // Direct read-hit serve (TASK-002, 2026-11-19): the classify answers a
    // read hit from port A in the ACCEPT cycle when the port's word is the
    // occupant's -- under DATA_SYNC_READ its own capture-cycle lead landed
    // (r_pa_live_d1) and nothing wrote the array at that edge (a word read
    // at the write's edge predates it: r_dwr_d1); with the combinational
    // read the occupant's address is on the port now (w_lead_adr) -- and
    // the completion port is free: no commit deposit this cycle and the
    // serve record not firing (a record that holds a READ owns the port's
    // address, so our lead did not land anyway; a pending WRITE that is
    // not firing leaves both ports to us -- a same-line write would have
    // held us in the classify).  Otherwise the hit loads the serve
    // record and fires from there as before.  The serve record still
    // carries every write hit.  The way select for the direct word is
    // keyed off the port ownership, not the classify, so dat_a_way_o
    // stays off the classify cone; only the deposit valid carries it.
    assign w_direct_fire = w_accept_rd & ~w_cmt_cpl & ~w_srv_cpl
                           & ~(r_srv_vld & ~r_srv_we)
                           & (DATA_SYNC_READ ? (r_pa_live_d1 & ~r_dwr_d1)
                                             : w_lead_adr);

    // Early write ack (TASK-002): a write hit's response is its own write
    // data (jet echoes the store), so it needs no array word -- it leaves
    // in the accept cycle whenever the completion port is free, and the
    // record still does the array write and the E->M promotion when the
    // W port and the tag port are free (r_srv_dep marks the record as
    // already answered).  The window between the ack and the array write
    // is the one the record always had: a later access to the line is
    // held in the classify until the record fires, and sn_safe_o holds
    // snoops while a write record is pending, so no observer sees the
    // pre-write data after the ack.
    assign w_direct_ack  = w_accept_wr & ~w_cmt_cpl & ~w_srv_cpl;
    assign cap_busy_o        = w_cap_active;
    assign cap_set_o         = r_cap_set;
    assign cap_way_o         = r_cap_way;
    assign init_busy_o       = r_init_busy;
    assign ctrl_error_o      = r_ctrl_err;

    // capture register + tag snapshot + dirty tracking
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_lk_valid    <= 1'b0;
            r_lk_addr     <= '0;
            r_lk_we       <= 1'b0;
            r_lk_be       <= '0;
            r_lk_wdata    <= '0;
            r_lk_seq      <= '0;
            r_lk_tagstate <= '0;
            r_lk_dirty    <= 1'b0;
        end else begin
            r_lk_valid <= w_lk_capture | (r_lk_valid & ~w_cls_advance);
            if (w_lk_capture) begin
                r_lk_addr  <= lkup_addr_i;
                r_lk_we    <= lkup_we_i;
                r_lk_be    <= lkup_be_i;
                r_lk_wdata <= lkup_wdata_i;
                r_lk_seq   <= tag_i;
            end
            // the tag snapshot: at the capture edge it holds the live read
            // of the request's set; a dirty mark replays the read (port A
            // sits on w_req_set while the pipe is occupied)
            if (w_lk_capture | (r_lk_valid & r_lk_dirty)) begin
                r_lk_tagstate <= tag_a_tag_state_i;
            end
            if (w_lk_capture) begin
                // a tag write landing on the capture edge is not in the
                // snapshot
                r_lk_dirty <= tag_a_wr_en_o & (tag_a_wr_set_o == w_live_set);
            end else if (r_lk_valid) begin
                r_lk_dirty <= tag_a_wr_en_o & (tag_a_wr_set_o == w_req_set);
            end else begin
                r_lk_dirty <= 1'b0;
            end
        end
    )

    // ------------------------------------------------------------------
    // Hit-serve pend capture: a hit accept loads the serve record; the
    // array serve and deposit happen when w_srv_fire (next cycle at the
    // earliest).  A push in the pend's fire cycle reloads it (depth-1
    // pipe), which the classify's pend-room rule already allows.
    // ------------------------------------------------------------------
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_srv_vld        <= 1'b0;
            r_srv_we         <= 1'b0;
            r_srv_seq        <= '0;
            r_srv_line       <= '0;
            r_srv_set        <= '0;
            r_srv_beat       <= '0;
            r_srv_atag       <= '0;
            r_srv_way        <= '0;
            r_srv_way_onehot <= '0;
            r_srv_wdata      <= '0;
            r_srv_be         <= '0;
            r_srv_e2m        <= 1'b0;
            r_srv_dep        <= 1'b0;
        end else begin
            // a directly served read hit never occupies the record
            // (its fields may load; vld is what qualifies them)
            r_srv_vld <= ((w_accept_rd & ~w_direct_fire) | w_accept_wr)
                         | (r_srv_vld & ~w_srv_fire);
            if (w_accept_rd | w_accept_wr) begin
                r_srv_dep        <= w_direct_ack;
                r_srv_we         <= w_accept_wr;
                r_srv_seq        <= r_lk_seq;
                r_srv_line       <= w_req_line;
                r_srv_set        <= w_req_set;
                r_srv_beat       <= w_req_beat;
                r_srv_atag       <= w_req_tag;
                r_srv_way        <= w_hit_way;
                r_srv_way_onehot <= w_hit_way_onehot;
                r_srv_wdata      <= r_lk_wdata;
                r_srv_be         <= r_lk_be;
                r_srv_e2m        <= w_accept_wr & (w_hit_state == AMBER_STATE_E);
            end
        end
    )

    // ------------------------------------------------------------------
    // Fill launch (held until fill_accept_i).  The launch carries the
    // entry index and its claimed set/way (jet_prime_fill places the beats
    // itself); the done queue is pushed at fill_done_i (sequential block).
    // ------------------------------------------------------------------
    logic                  w_launch;
    logic [ADDR_WIDTH-1:0] w_launch_addr;
    logic [1:0]            w_launch_cls;

    assign w_launch      = w_alloc | w_accept_upgr;
    assign w_launch_addr = {w_al_line, {OFF_W{1'b0}}};
    assign w_launch_cls  = w_accept_upgr ? JET_CLS_CU
                           : w_al_we     ? JET_CLS_RU
                           :               JET_CLS_RNSD;

    assign fill_start_o = r_fill_pend | w_launch;
    assign fill_addr_o  = r_fill_pend ? r_fill_addr : w_launch_addr;
    assign fill_cls_o   = r_fill_pend ? r_fill_cls  : w_launch_cls;
    assign fill_idx_o   = w_launch_idx;
    // the fast path carries the alloc's claim (the tracker's for a
    // BUG-007 replay)
    assign fill_set_o   = r_fill_pend ? r_claim_set[r_fill_idx] : w_al_set;
    assign fill_way_o   = r_fill_pend ? r_claim_way[r_fill_idx] : w_al_way;

    assign w_fq_push = fill_done_i;
    assign w_fq_pop  = w_cmt_retire | (r_cmt_state == C_CU_DEPOSIT);

    // ------------------------------------------------------------------
    // Response deposit: the commit pipeline wins the port; the serve pend
    // fires only when the port is free, so no deposit is ever lost.
    // ------------------------------------------------------------------
    // Four depositors, one at a time: the commit wins the port, a pending
    // serve record whose response has not left deposits when the port is
    // free, and the classify-stage occupant (a direct read serve or an
    // early write ack, TASK-002) only when neither does.  The tag and data
    // select on the record's deposit and the occupant's own we bit, off
    // the classify cone: when neither the commit nor the record deposits,
    // the only depositor left is the occupant.
    assign cpl_valid_o = w_cmt_cpl | w_srv_cpl | w_direct_fire | w_direct_ack;
    assign cpl_tag_o   = w_cmt_cpl ? w_cmt_cpl_tag
                         : w_srv_cpl ? r_srv_seq : r_lk_seq;
    assign cpl_data_o  = w_cmt_cpl ? w_cmt_cpl_data
                         : w_srv_cpl ? (r_srv_we ? r_srv_wdata : dat_a_rdata_i)
                                     : (r_lk_we  ? r_lk_wdata  : dat_a_rdata_i);

    // pragma translate_off
    assert property (@(posedge clk) disable iff (`RST_ASSERTED(rst_n))
        ($countones({w_cmt_cpl, w_srv_cpl, w_direct_fire, w_direct_ack}) <= 1))
        else $error("jet_prime_control: two depositors in one cycle");
    assert property (@(posedge clk) disable iff (`RST_ASSERTED(rst_n))
        (w_direct_fire |-> (DATA_SYNC_READ ? ~r_cmt_rd_d1 : ~w_cmt_datrd)))
        else $error("jet_prime_control: direct serve with the commit's word on port A");
    // pragma translate_on

    // ------------------------------------------------------------------
    // Array port A
    // ------------------------------------------------------------------
    // tag port-A read address: the LIVE interface address whenever a
    // capture can land this cycle (pipe empty, or the occupant advancing
    // -- w_pipe_room), so the snapshot is the request's own set; the
    // captured set only while the occupant is held (the dirty-replay
    // re-read).  The classify itself reads no live tag state (victim
    // state/tag come from the snapshot above), so the advance cycle has
    // exactly one port-A consumer.  w_cls_advance depends on registered
    // state and the MSHR/repl lookups keyed by r_lk_addr, never on
    // tag_a_tag_state_i, so this is loop-free.
    assign tag_a_set_o = r_init_busy ? r_init_cnt
                         : (r_lk_valid & ~w_cls_advance) ? w_req_set
                                                         : w_live_set;
    assign tag_a_wr_en_o = (r_init_busy & ~`RST_ASSERTED(rst_n))
                           | w_cmt_tagwr
                           | w_sn_tagwr
                           | (w_srv_fire_wr & r_srv_e2m);
    assign tag_a_wr_way_onehot_o = r_init_busy ? {WAYS{1'b1}}
                           : w_cmt_tagwr
                             ? ((r_cmt_state == C_CU_INSTALL)
                                ? w_upgr_way_onehot : w_cmt_way_onehot)
                           : w_sn_tagwr
                             ? w_sn_way_onehot
                           : r_srv_way_onehot;
    assign tag_a_wr_set_o        = r_init_busy ? r_init_cnt
                           : w_cmt_tagwr
                             ? ((r_cmt_state == C_CU_INSTALL)
                                ? r_upgr_set : w_cmt_set)
                           : w_sn_tagwr
                             ? r_sn_set
                           : r_srv_set;
    assign tag_a_wr_tag_state_o  = r_init_busy
                                   ? {{TAG_W{1'b0}}, AMBER_STATE_I}
                           : (r_cmt_state == C_INSTALL)
                             ? {w_cmt_tag, w_install_state}
                           : (r_cmt_state == C_PEND)
                             ? {w_cmt_tag,
                                (r_cmt_pend == JET_PEND_INVALIDATE_I)
                                ? AMBER_STATE_I : AMBER_STATE_S}
                           : (r_cmt_state == C_CU_INSTALL)
                             // a killed upgrade (the line was invalidated
                             // by a pre-grant snoop) demotes to I instead
                             // of resurrecting M
                             ? {w_upgr_tag, r_upgr_killed ? AMBER_STATE_I
                                                          : AMBER_STATE_M}
                           : w_sn_tagwr
                             ? {r_sn_tag, r_sn_nxt}
                           : {r_srv_atag, AMBER_STATE_M};

    // Port A read address (TASK-003 step 1, 2026-11-09): the classify-stage
    // occupant's {set, beat} LEADS on the port whenever neither the commit
    // read cursor nor an unfired read serve needs it.  Under DATA_SYNC_READ
    // the word for that address lands in the next cycle -- the cycle the
    // accepted hit sits in the serve record -- so the serve fires there
    // (r_pa_srv_d1 records the lead) and a resident read hit answers one
    // cycle sooner than when the serve record presented its own address.
    // Presenting an address that turns out not to be a read hit (write hit,
    // miss, stall) is harmless: the read has no side effect and its word is
    // consumed only through the qualifier.  With the combinational read the
    // serve record owns the port for its whole residence, as before.
    //   lead : w_cmt_datrd=0, w_srv_adr=0        -> {w_req_set, w_req_beat}
    //   serve: a read record that has not fired  -> {r_srv_set, r_srv_beat}
    //   cmt  : the commit read cursor wins outright
    //
    // TASK-002 (2026-11-19): under DATA_SYNC_READ the ARRIVING request's
    // {set, beat} leads one cycle earlier still -- in its capture cycle,
    // ahead of the occupant's lead -- so every way's word for its set is
    // on the port in its classify cycle and a read hit answers there
    // (w_direct_fire).  The array reads all ways per address and selects
    // the way on the output side, so the way is chosen after the tag
    // compare at no cost.  The live lead is keyed off lkup_valid_i alone
    // (never off the capture, whose room term is the classify cone):
    // presenting it when no capture lands is harmless.  It yields to the
    // occupant whenever the occupant may need its own lead (w_occ_need:
    // its live lead did not land, the array was written at that edge, a
    // record is pending or the commit deposits this cycle -- registers
    // and commit state, not the classify): an occupant that cannot serve
    // directly must lead now to answer from its record a cycle later, as
    // TASK-003 had it; taking that lead from it sends it down the record's
    // own re-presented address (one cycle later still) and the one-deep
    // record then holds the classify -- measured on the board as the
    // mixed read/write resident rows losing 40 % of their throughput at
    // depth 4+ (bin 5a, 2026-11-19) before this term existed.  After a
    // write the stream therefore runs the record path at one per cycle
    // (3 cycles) until a bubble lets a lead land again; a pure read
    // stream serves every hit directly.
    //   live : lkup_valid_i, cmt=0, serve=0, occupant does not need the lead
    //                                            -> {w_live_set, w_live_beat}
    assign w_srv_adr            = r_srv_vld & ~r_srv_we
                                  & ~(DATA_SYNC_READ & w_srv_fire_rd);
    assign w_occ_need           = r_lk_valid
                                  & ~(r_pa_live_d1 & ~r_dwr_d1 & ~r_srv_vld
                                      & ~w_cmt_cpl);
    assign w_live_lead          = DATA_SYNC_READ & lkup_valid_i
                                  & ~w_cmt_datrd & ~w_srv_adr & ~w_occ_need;
    assign w_lead_adr           = ~w_cmt_datrd & ~w_srv_adr & ~w_live_lead;
    assign dat_a_addr_o         = w_cmt_datrd  ? {w_cmt_set, w_slot_beat}
                                : w_srv_adr    ? {r_srv_set, r_srv_beat}
                                : w_live_lead  ? {w_live_set, w_live_beat}
                                               : {w_req_set, w_req_beat};
    // sync read: a commit read slot's word lands the cycle after its
    // address, and the way select applies in that data cycle -- hold the
    // commit's way while its word is in flight (the serve read cannot
    // fire in that cycle: it needs port A's address last cycle)
    // The direct serve's way (TASK-002): when the occupant's words are on
    // the port (its live lead landed; with the combinational array, its
    // address is on the port and no read record owns it), the hit way
    // selects -- a port-ownership term plus the tag compare, not the
    // classify; if the direct fire does not happen in that cycle nobody
    // consumes the word (a firing read record's address was on the port
    // instead, and the two are exclusive).
    assign dat_a_way_o          = (DATA_SYNC_READ & r_cmt_rd_d1) ? r_cmt_way
                                : (r_lk_valid
                                   & (DATA_SYNC_READ ? r_pa_live_d1
                                      : (w_lead_adr & ~(r_srv_vld & ~r_srv_we))))
                                              ? w_hit_way
                                : w_cmt_datrd ? r_cmt_way : r_srv_way;
    assign dat_a_wr_en_o        = w_srv_fire_wr | w_cmt_datwr;
    assign dat_a_wr_way_onehot_o = w_cmt_datwr
                                   ? ((r_cmt_state == C_CU_MERGE)
                                      ? w_upgr_way_onehot
                                      : w_cmt_way_onehot)
                                   : r_srv_way_onehot;
    assign dat_a_wr_addr_o      = w_cmt_datwr
                                  ? ((r_cmt_state == C_CU_MERGE)
                                     ? {r_upgr_set, r_upgr_beat}
                                     : {w_cmt_set, w_slot_beat})
                                  : {r_srv_set, r_srv_beat};
    assign dat_a_wr_wdata_o     = w_cmt_datwr
                                  ? ((r_cmt_state == C_CU_MERGE)
                                     ? r_upgr_wdata : w_slot_wdata)
                                  : r_srv_wdata;
    assign dat_a_wr_be_o        = w_cmt_datwr
                                  ? ((r_cmt_state == C_CU_MERGE)
                                     ? r_upgr_be : w_slot_be)
                                  : r_srv_be;

    // ------------------------------------------------------------------
    // Array port B: the snoop's CD read owns the port while a data-carrying
    // snoop streams from the array (MSHR/array sources); the victim capture
    // stream pauses for it (jet_prime_wb_buffer tolerates capture pauses; the
    // snoop service is bounded, so the pause is bounded).
    // ------------------------------------------------------------------
    // Sync read (DATA_SYNC_READ): the snoop's beat-0 address leads in the
    // grant cycle and each accepted beat presents the next one (a stalled
    // beat re-presents itself, so the port's word is always the current
    // beat during SN_DATA); the capture presents its beat and consumes
    // the word a cycle later (r_cap_d1), keeping its way selected in that
    // data cycle.  The capture never presents in a cycle the snoop owns,
    // so the two words never share a data cycle.
    assign w_sn_portb_pre = DATA_SYNC_READ & w_sn_gnt & ~w_src_wb
                            & w_sn_crresp[AMBER_CRRESP_DT];
    // The grant needs ~w_cap_active (sn_safe_o), so w_sn_portb_pre never
    // overlaps r_cap_busy: the capture's claim does not depend on it.
    assign w_cap_adr      = r_cap_busy & ~w_sn_portb;
    assign w_cap_active   = r_cap_busy | (DATA_SYNC_READ & r_cap_d1);

    always_comb begin
        if (DATA_SYNC_READ) begin
            // jet-prime ISSUE-001: the select never looks at the grant or
            // the tag probe (the DT bit in w_sn_portb_pre).  A port that is
            // neither the snoop's nor the capture's leads the pending
            // snoop's beat 0 every cycle; in the grant cycle that is
            // exactly the w_sn_portb_pre address (the grant needs SN_IDLE
            // and ~w_cap_active), and in any other idle cycle nobody
            // consumes the word (the capture uses the word of a cycle it
            // presented in, r_cap_d1).
            if (w_sn_portb) begin
                dat_b_addr_o = {r_sn_set, sn_cdready_i ? BEAT_W'(r_sn_beat + 1'b1)
                                                       : r_sn_beat};
            end else if (r_cap_busy) begin
                dat_b_addr_o = {r_cap_set, r_cap_beat};
            end else begin
                dat_b_addr_o = {w_sn_set, BEAT_W'(0)};
            end
            // the way is applied in the DATA cycle
            dat_b_way_o = r_cap_d1 ? r_cap_way
                        : w_sn_portb ? r_sn_way : r_cap_way;
        end else begin
            dat_b_addr_o = w_sn_portb ? {r_sn_set, r_sn_beat}
                                      : {r_cap_set, r_cap_beat};
            dat_b_way_o  = w_sn_portb ? r_sn_way : r_cap_way;
        end
    end

    // ------------------------------------------------------------------
    // Replacement engine: the victim way is claimed AND the policy
    // updated at the alloc (the commit pipeline must not repl_update at
    // install); hits (and the upgrade launch) touch the policy with
    // repl_hit.
    // ------------------------------------------------------------------
    assign repl_req_o      = w_accept_alloc;
    assign repl_set_o      = w_req_set;
    assign repl_hit_o      = w_accept_rd | w_accept_wr | w_accept_upgr;
    assign repl_update_o   = w_accept_alloc;
    assign repl_hit_way_o  = w_accept_alloc ? repl_victim_way_i : w_hit_way;

    // ------------------------------------------------------------------
    // MSHR file
    // ------------------------------------------------------------------
    assign mshr_alloc_o            = w_alloc;
    assign mshr_alloc_line_o       = w_al_line;
    assign mshr_alloc_set_o        = w_al_set;
    assign mshr_alloc_cls_o        = w_al_we ? JET_CLS_RU : JET_CLS_RNSD;
    assign mshr_alloc_install_o    = w_al_we;
    assign mshr_alloc_victim_way_o = w_al_way;
    assign mshr_alloc_wb_slot_o    = wb_cap_slot_i;
    assign mshr_alloc_wb_valid_o   = w_victim_dirty & ~r_upgr_replay;
    assign mshr_alloc_seq_o        = w_al_seq;
    assign mshr_lkup_line_o        = w_req_line;
    assign mshr_cpl_idx_o          = w_cmt_snap ? w_cmt_hd_idx
                                                : mshr_lkup_reg_match_idx_i;
    assign mshr_merge_o            = w_accept_merge;
    assign mshr_merge_idx_o        = mshr_lkup_reg_match_idx_i;
    assign mshr_merge_seq_o        = r_lk_seq;
    assign mshr_beat_o             = fill_beat_valid_i;
    assign mshr_beat_idx_o         = fill_beat_idx_i;
    assign mshr_beat_num_o         = fill_beat_num_i;
    assign mshr_retire_o           = w_cmt_retire;
    assign mshr_retire_idx_o       = r_cmt_idx;
    assign cu_done_o               = (r_cmt_state == C_CU_DEPOSIT);
    assign cmt_busy_o              = (r_cmt_state != C_IDLE) | w_fq_head_done;

    // ------------------------------------------------------------------
    // WB buffer: capture open + beat stream (paused while a snoop's CD
    // stream owns port B) + the snarf probe (the snoop line during a
    // grant/service, the lookup line for the drain-race check otherwise)
    // ------------------------------------------------------------------
    assign wb_cap_o          = (w_accept_alloc & w_victim_dirty) | w_cap_active;
    assign wb_cap_line_o     = w_cap_active ? r_cap_line
                                            : {w_victim_tag, w_req_set};
    // sync read: the beat strobe follows its address by one cycle
    assign wb_cap_beat_o     = DATA_SYNC_READ ? r_cap_d1 : w_cap_adr;
    assign wb_cap_beat_data_o = dat_b_rdata_i;

    // Drain arbiter: present drain_start when the head is valid and
    // no drain is outstanding (l1_drain samples victim_valid in D_IDLE),
    // and the head entry is not under a WB-sourced snoop.  Such a snoop
    // ends its entry at SN_EFFECT (the line is passed on, the entry
    // retires undrained), unless that entry's drain has started -- so the
    // head's drain must not start between the grant and the effect, or a
    // passed line would drain after all (jet-prime BUG-002).  Only the
    // head: a snoop on another entry cannot race the head's drain, and
    // holding the head for it let back-to-back snoops starve the drain
    // (ap_drain_progress, 2026-11-24).  wb_sn_head_i is live: the snoop
    // line drives the CAM through the service, so an entry that becomes
    // the head mid-service (the old head's BRESP) is held from that cycle.
    // Bounded by the service (<= FILL_BEATS + 2 CD handshakes), after
    // which the head has ended.
    // Only a snoop that ENDS the entry holds it: the hold carries the
    // same next != ref term as wb_sn_eff_o.  A fixed-point snoop (DVM,
    // common-ip BUG-003) answers CRRESP 0 with no data, never ends the
    // entry, and so cannot race the drain; held anyway, a back-to-back
    // DVM stream on the head line kept the drain from ever starting
    // (ap_drain_progress, 2026-12-20).
    // The grant-cycle term reads the type alone: a WB source is always the
    // M row, so next != ref is a function of sn_type_i.  Comparing w_sn_nxt
    // with w_sn_ref here is the same function, but it hangs the drain start
    // (and the monitor queue behind it) on the whole source decode: 24
    // levels against 16, and the rig's setup margin with it (2026-12-20).
    assign w_sn_wb_ends  = amber_snoop_next_state(AMBER_STATE_M, sn_type_i)
                           != AMBER_STATE_M;
    assign w_sn_wb_live  = wb_sn_head_i
                           & ((w_sn_gnt & w_src_wb & w_sn_wb_ends)
                              | ((r_sn_state != SN_IDLE) & (r_sn_src == SRC_WB)
                                 & (r_sn_nxt != r_sn_ref)));
    assign drain_start_o = wb_drain_valid_i & ~r_drain_busy & ~w_sn_wb_live;

    // ------------------------------------------------------------------
    // Sequential state
    // ------------------------------------------------------------------
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_init_busy  <= 1'b1;
            r_init_cnt   <= '0;
            r_cap_busy   <= 1'b0;
            r_cap_set    <= '0;
            r_cap_way    <= '0;
            r_cap_line   <= '0;
            r_cap_beat   <= '0;
            r_fill_pend  <= 1'b0;
            r_fill_addr  <= '0;
            r_fill_cls   <= '0;
            r_fill_idx   <= '0;
            r_ar_done    <= '0;
            r_drain_busy <= 1'b0;
            r_upgr_valid <= 1'b0;
            r_upgr_line  <= '0;
            r_upgr_set   <= '0;
            r_upgr_way   <= '0;
            r_upgr_seq   <= '0;
            r_upgr_beat  <= '0;
            r_upgr_be    <= '0;
            r_upgr_wdata <= '0;
            r_upgr_killed <= 1'b0;
            r_upgr_replay <= 1'b0;
            r_ctrl_err   <= 1'b0;
            r_claim_vld  <= '0;
            r_efill_done <= '0;
            r_fq_head    <= '0;
            r_fq_tail    <= '0;
            r_fq_cnt     <= '0;
            r_cmt_state  <= C_IDLE;
            r_cmt_idx    <= '0;
            r_cmt_line   <= '0;
            r_cmt_cls    <= '0;
            r_cmt_pd     <= 1'b0;
            r_cmt_pend   <= JET_PEND_NONE;
            r_cmt_way    <= '0;
            r_cmt_count  <= '0;
            r_cmt_k      <= '0;
            r_sn_state   <= SN_IDLE;
            r_sn_line    <= '0;
            r_sn_set     <= '0;
            r_sn_tag     <= '0;
            r_sn_src     <= SRC_NONE;
            r_sn_wbslot  <= '0;
            r_sn_allb    <= 1'b0;
            r_sn_way     <= '0;
            r_sn_idx     <= '0;
            r_sn_ref     <= '0;
            r_sn_nxt     <= '0;
            r_sn_beat    <= '0;
            for (int e = 0; e < MSHR_COUNT; e++) begin
                r_claim_set[e] <= '0;
                r_claim_way[e] <= '0;
                r_cmt_seqs[e]  <= '0;
                r_sn_pend[e]   <= JET_PEND_NONE;
            end
            for (int q = 0; q < FQ_DEPTH; q++) begin
                r_fq_idx[q]  <= '0;
                r_fq_cls[q]  <= '0;
                r_fq_pd[q]   <= 1'b0;
            end
        end else begin
            // D-3 init walk: one set per cycle
            if (r_init_busy) begin
                if (r_init_cnt == SET_W'(SETS - 1)) begin
                    r_init_busy <= 1'b0;
                end else begin
                    r_init_cnt <= r_init_cnt + 1'b1;
                end
            end
            // victim capture: opened by a dirty-victim alloc, then
            // FILL_BEATS consecutive port-B reads, pausing while a snoop's
            // CD stream owns the port (the snoop service is bounded, so
            // the pause is bounded)
            if (w_accept_alloc & w_victim_dirty) begin
                r_cap_busy <= 1'b1;
                r_cap_set  <= w_req_set;
                r_cap_way  <= repl_victim_way_i;
                r_cap_line <= {w_victim_tag, w_req_set};
                r_cap_beat <= '0;
            end else if (w_cap_adr) begin
                if (r_cap_beat == BEAT_W'(FILL_BEATS - 1)) begin
                    r_cap_busy <= 1'b0;
                    r_cap_beat <= '0;
                end else begin
                    r_cap_beat <= r_cap_beat + 1'b1;
                end
            end
            // fill launch hold (a launch implies the register was free);
            // the entry index rides along for the completion-queue push
            if (w_launch & ~fill_accept_i) begin
                r_fill_pend <= 1'b1;
                r_fill_addr <= w_launch_addr;
                r_fill_cls  <= w_launch_cls;
                r_fill_idx  <= w_accept_upgr ? '0 : mshr_alloc_idx_i;
            end else if (fill_accept_i) begin
                r_fill_pend <= 1'b0;
            end
            // per-entry AR acceptance (the pre-AR rule's progress input):
            // set by the ID-decoded memory-side handshake, cleared when
            // the entry retires (below, with the claim)
            if (fill_ar_done_i) begin
                r_ar_done[fill_ar_done_idx_i] <= 1'b1;
            end
            // drain arbiter stub
            if (drain_start_o) begin
                r_drain_busy <= 1'b1;
            end else if (drain_done_i) begin
                r_drain_busy <= 1'b0;
            end
            // upgrade tracker: set at the launch, cleared by the CU's own
            // commit (the completion queue qualifies the clear by the
            // completing fill's identity -- never by another fill's done)
            if (w_accept_upgr) begin
                r_upgr_valid <= 1'b1;
                r_upgr_line  <= w_req_line;
                r_upgr_set   <= w_req_set;
                r_upgr_way   <= w_hit_way;
                r_upgr_seq   <= r_lk_seq;
                r_upgr_beat  <= w_req_beat;
                r_upgr_be    <= r_lk_be;
                r_upgr_wdata <= r_lk_wdata;
                r_upgr_killed <= 1'b0;
            end else if ((r_cmt_state == C_CU_DEPOSIT) && r_upgr_killed) begin
                // BUG-007: no acknowledgement; reissue as a ReadUnique
                r_upgr_replay <= 1'b1;
            end else if (r_cmt_state == C_CU_DEPOSIT) begin
                r_upgr_valid  <= 1'b0;
                r_upgr_killed <= 1'b0;
            end else if (w_replay_fire) begin
                r_upgr_valid  <= 1'b0;
                r_upgr_killed <= 1'b0;
                r_upgr_replay <= 1'b0;
            end
            // killed-upgrade record: a snoop service that resolves an ARRAY
            // hit on the in-flight upgrade's own line to Invalid writes I to
            // the tag at its effect cycle -- remember it so the CU commit
            // demotes its install to I instead of resurrecting M.  (The
            // snoop service and the CU commit are mutually exclusive, and
            // the tag-hit way IS the upgrade's way for its own line.)
            if ((r_sn_state == SN_EFFECT) && (r_sn_src == SRC_ARRAY)
                && r_upgr_valid && (r_sn_line == r_upgr_line)
                && (r_sn_nxt == AMBER_STATE_I)) begin
                r_upgr_killed <= 1'b1;
            end
            // sticky CTRL_ERROR (MAS ch02/01): a reserved commit-FSM or
            // snoop-FSM encoding latches the flag; reset is the only exit
            if ((r_cmt_state > C_CU_DEPOSIT) || (r_sn_state == 2'd3)) begin
                r_ctrl_err <= 1'b1;
            end
            // claimed-way scoreboard (pending-fill hazard): set at the
            // alloc, cleared by the commit's retire -- hits on the way
            // stay suppressed until the tag install + pend effect have
            // landed and the entry is gone
            if (w_alloc) begin
                r_claim_vld[mshr_alloc_idx_i] <= 1'b1;
                r_claim_set[mshr_alloc_idx_i] <= w_al_set;
                r_claim_way[mshr_alloc_idx_i] <= w_al_way;
            end
            if (w_cmt_retire) begin
                r_claim_vld[r_cmt_idx]  <= 1'b0;
                r_efill_done[r_cmt_idx] <= 1'b0;
                r_ar_done[r_cmt_idx]    <= 1'b0;
            end
            // requester sideband (r_req_*): written in the reset-free
            // payload block below -- slot 0 at the alloc, the append slot
            // (the pre-append merge count) at a merge
            // done queue: push at fill_done_i (the engine's entry index,
            // class and PassDirty), pop at the commit's retire (or the CU
            // deposit)
            if (w_fq_push) begin
                r_fq_idx[r_fq_tail] <= fill_done_idx_i;
                r_fq_cls[r_fq_tail] <= fill_done_cls_i;
                r_fq_pd[r_fq_tail]  <= fill_pass_dirty_i;
                if (fill_done_cls_i != JET_CLS_CU)
                    r_efill_done[fill_done_idx_i] <= 1'b1;
                if (r_fq_tail == FQ_W'(FQ_DEPTH - 1))
                    r_fq_tail <= '0;
                else
                    r_fq_tail <= r_fq_tail + 1'b1;
            end
            if (w_fq_pop) begin
                if (r_fq_head == FQ_W'(FQ_DEPTH - 1))
                    r_fq_head <= '0;
                else
                    r_fq_head <= r_fq_head + 1'b1;
            end
            case ({w_fq_push, w_fq_pop})
                2'b10:   r_fq_cnt <= r_fq_cnt + 1'b1;
                2'b01:   r_fq_cnt <= r_fq_cnt - 1'b1;
                default: ;  // 00: no event; 11: push+pop net to hold
            endcase
            // snoop service: the grant latches the context (a WB snarf
            // snapshots the whole line -- the entry may retire mid-stream
            // in its BRESP cycle); SN_DATA streams the CD beats; SN_EFFECT
            // applies the state effect (array tag write / MSHR pend record
            // with I-sticks / WB record).  The commit pipeline never runs
            // during a service (below), so the effect cycle's tag port and
            // the pend record's snapshot ordering are contention-free.
            if (w_sn_gnt) begin
                r_sn_line <= w_sn_line;
                r_sn_set  <= w_sn_set;
                r_sn_tag  <= w_sn_tag;
                r_sn_src  <= w_sn_src;
                r_sn_wbslot <= wb_sn_match_idx_i;
                r_sn_allb <= &mshr_sn_beats_rcvd_i;
                r_sn_way  <= w_src_mshr ? r_claim_way[mshr_sn_match_idx_i]
                                        : w_sn_tway;
                r_sn_idx  <= mshr_sn_match_idx_i;
                r_sn_ref  <= w_sn_ref;
                r_sn_nxt  <= w_sn_nxt;
                r_sn_beat <= '0;
                // (a WB snarf streams from the WB store by beat; the slot
                // is latched here and locked for the stream's duration
                // the reset-free payload block below)
                if (w_sn_crresp[AMBER_CRRESP_DT]) begin
                    r_sn_state <= SN_DATA;
                end else if (w_sn_eff_needed) begin
                    r_sn_state <= SN_EFFECT;
                end
            end else if (r_sn_state == SN_DATA) begin
                if (sn_cdready_i) begin
                    if (r_sn_beat == BEAT_W'(FILL_BEATS - 1)) begin
                        r_sn_state <= w_sn_eff_done ? SN_EFFECT : SN_IDLE;
                    end else begin
                        r_sn_beat <= r_sn_beat + 1'b1;
                    end
                end
            end else if (r_sn_state == SN_EFFECT) begin
                r_sn_state <= SN_IDLE;
                if ((r_sn_src == SRC_MSHR) && (r_sn_nxt != r_sn_ref)
                    && (r_sn_pend[r_sn_idx] != JET_PEND_INVALIDATE_I)) begin
                    r_sn_pend[r_sn_idx] <= w_sn_eff_new;
                end
            end
            // the alloc clears the reused entry's pend shadow (the MSHR
            // clears its own record at the alloc; this module is the only
            // sn_eff driver, so the shadow is exact)
            if (w_alloc) begin
                r_sn_pend[mshr_alloc_idx_i] <= JET_PEND_NONE;
            end
            // commit FSM: the four MAS commit steps in order
            case (r_cmt_state)
                C_IDLE: begin
                    // the commit never starts during a snoop service (nor
                    // in a grant cycle): the pend record of a snoop
                    // matching the about-to-commit entry must land BEFORE
                    // the snapshot (and the effect cycle's tag write needs
                    // the port).  The head is the queue's, or this cycle's
                    // completion when the queue is empty (the bypass).
                    if (w_cmt_start) begin
                        if (w_cmt_hd_cls == JET_CLS_CU) begin
                            r_cmt_state <= C_CU_MERGE;
                        end else begin
                            // snapshot the entry (the commit read port is
                            // driven with the head index this cycle)
                            r_cmt_state <= C_MERGE;
                            r_cmt_idx   <= w_cmt_hd_idx;
                            r_cmt_cls   <= w_cmt_hd_cls;
                            r_cmt_pd    <= w_cmt_hd_pd;
                            r_cmt_line  <= mshr_cpl_line_i;
                            r_cmt_pend  <= mshr_cpl_pend_eff_i;
                            r_cmt_count <= mshr_cpl_merge_count_i;
                            r_cmt_way   <= r_claim_way[w_cmt_hd_idx];
                            for (int k = 0; k < MSHR_COUNT; k++) begin
                                r_cmt_seqs[k] <=
                                    mshr_cpl_merge_seqs_i[k*SEQ_W +: SEQ_W];
                            end
                            r_cmt_k <= '0;
                        end
                    end
                end
                C_MERGE: begin
                    // step 1: D-4 store-data merge onto the just-filled
                    // beats, in requester order; read slots capture their
                    // response beat at their own position, so a read
                    // observes exactly the writes that precede it.  The
                    // walk leaves as the last slot advances (count >= 1
                    // by construction -- slot 0 is the allocator; the
                    // w_slot_done arm is defensive).
                    if (w_slot_done) begin
                        r_cmt_state <= C_INSTALL;
                    end else if (w_slot_we) begin
                        if (!fill_beat_valid_i) begin
                            r_cmt_k <= r_cmt_k + 1'b1;
                            if (w_slot_last) r_cmt_state <= C_INSTALL;
                        end
                        // fill beats own the W port: hold the cursor
                    end else begin
                        // (the beat lands in r_cmt_rdata in the payload
                        // block -- or, for the last slot, is deposited
                        // straight off the port in the install cycle)
                        r_cmt_k <= r_cmt_k + 1'b1;
                        if (w_slot_last) r_cmt_state <= C_INSTALL;
                    end
                end
                C_INSTALL: begin
                    // step 2: the tag install (combinational drive) and
                    // the first deposit (slot 0); the cursor restarts at
                    // slot 1 for the remaining deposits, if any
                    r_cmt_k <= (MW+1)'(1);
                    if (r_cmt_pend != JET_PEND_NONE) begin
                        r_cmt_state <= C_PEND;
                    end else if (r_cmt_count > (MW+1)'(1)) begin
                        r_cmt_state <= C_DEPOSIT;
                    end else begin
                        r_cmt_state <= C_RETIRE;
                    end
                end
                C_PEND: begin
                    // step 3: the deferred snoop effect, AFTER the install
                    if (r_cmt_count > (MW+1)'(1)) begin
                        r_cmt_state <= C_DEPOSIT;
                    end else begin
                        r_cmt_state <= C_RETIRE;
                    end
                end
                C_DEPOSIT: begin
                    // step 4a: the remaining deposits, one per merge-list
                    // tag, in order (the deposit port is never
                    // backpressured)
                    if (w_slot_last) begin
                        r_cmt_state <= C_RETIRE;
                    end else begin
                        r_cmt_k <= r_cmt_k + 1'b1;
                    end
                end
                C_RETIRE: begin
                    // step 4b: retire the entry, free the claim, pop
                    r_cmt_state <= C_IDLE;
                end
                C_CU_MERGE: begin
                    // upgrade commit: merge the held write (D-4 on the
                    // resident line), subject to fill-beat priority
                    if (!fill_beat_valid_i) begin
                        r_cmt_state <= C_CU_INSTALL;
                    end
                end
                C_CU_INSTALL: begin
                    r_cmt_state <= C_CU_DEPOSIT;
                end
                C_CU_DEPOSIT: begin
                    r_cmt_state <= C_IDLE;
                end
                default: begin
                    // defensive recovery (amber engines); the reserved
                    // encoding also latches the sticky CTRL_ERROR below
                    r_cmt_state <= C_IDLE;
                end
            endcase
        end
    )

    // ------------------------------------------------------------------
    // DATA_SYNC_READ qualifiers: who owned each read port's address last
    // cycle.  r_pa_srv_d1 is "port A carried the CURRENT serve record's
    // address last cycle": either the unfired record re-presented it (a
    // reload only happens in a fire cycle), or the classify-stage occupant
    // led its own address while being accepted as a read hit (TASK-003
    // step 1) -- w_accept_rd implies the record is free or firing, so the
    // led address is the one the new record holds.
    // ------------------------------------------------------------------
    // r_pa_live_d1 (TASK-002) is "the occupant now in the classify stage
    // led its own {set, beat} in its capture cycle": the live lead was on
    // the port AND the capture landed.  r_dwr_d1 is any data-array write
    // last cycle (the control's own, or a fill beat through the core's
    // write mux): a word read at that edge predates the write, so the
    // direct serve declines and the record path reads after it.
    `ALWAYS_FF_RST(clk, rst_n,
        if (`RST_ASSERTED(rst_n)) begin
            r_cap_d1      <= 1'b0;
            r_pa_srv_d1   <= 1'b0;
            r_pa_live_d1  <= 1'b0;
            r_dwr_d1      <= 1'b0;
            r_cmt_rd_d1   <= 1'b0;
            r_cmt_rd_k_d1 <= '0;
        end else begin
            r_cap_d1      <= DATA_SYNC_READ & w_cap_adr;
            r_pa_srv_d1   <= DATA_SYNC_READ
                             & ((w_srv_adr & ~w_cmt_datrd)
                                | (w_accept_rd & w_lead_adr));
            r_pa_live_d1  <= w_live_lead & w_lk_capture;
            r_dwr_d1      <= DATA_SYNC_READ
                             & (dat_a_wr_en_o | fill_beat_valid_i);
            r_cmt_rd_d1   <= DATA_SYNC_READ & w_cmt_datrd;
            r_cmt_rd_k_d1 <= r_cmt_k[MW-1:0];
        end
    )

    // ------------------------------------------------------------------
    // Payload stores: no reset (GLOBAL_REQUIREMENTS 1.4 shape). Each word
    // is qualified by control state that IS reset -- the entry's merge
    // count for r_req_*, the commit cursor for r_cmt_rdata, r_sn_src for
    // the snarf snapshot -- so a reset value would never be observed, and
    // the async reset only stops Vivado inferring RAM (FPGA review
    // 2026-11-07, jet item 5).
    // ------------------------------------------------------------------
    // one write port: the alloc writes slot 0 of the new entry, the merge
    // writes the append slot of the matched entry (never both in a cycle)
    wire         w_req_st_we = w_alloc | w_accept_merge;
    logic [31:0] w_req_st_idx;
    always_comb begin
        if (w_alloc)
            w_req_st_idx = 32'(mshr_alloc_idx_i) * MSHR_COUNT;
        else
            w_req_st_idx = 32'(mshr_lkup_reg_match_idx_i) * MSHR_COUNT
                           + 32'(mshr_cpl_merge_count_i[MW-1:0]);
    end

    always_ff @(posedge clk) begin
        if (w_req_st_we) begin
            r_req_we[w_req_st_idx]    <= w_al_we;
            r_req_beat[w_req_st_idx]  <= w_al_beat;
            r_req_be[w_req_st_idx]    <= w_al_be;
            r_req_wdata[w_req_st_idx] <= w_al_wdata;
        end
        // read slot: the response beat lands at the cursor (same predicate
        // as the cursor advance in C_MERGE above)
        if (DATA_SYNC_READ) begin
            // sync read: the slot's word lands the cycle after its address
            if (r_cmt_rd_d1)
                r_cmt_rdata[r_cmt_rd_k_d1] <= dat_a_rdata_i;
        end else begin
            if (r_cmt_state == C_MERGE && !w_slot_done && !w_slot_we)
                r_cmt_rdata[r_cmt_k[MW-1:0]] <= dat_a_rdata_i;
        end
        // WB snarf: snapshot the whole line at the grant (the entry may
        // retire mid-stream in its BRESP cycle)
    end

    // ------------------------------------------------------------------
    // Simulation-only contract checks
    // ------------------------------------------------------------------
    // pragma translate_off
    // A dirty-victim alloc must find the WB buffer able to open a slot
    // (the classify guarantees it; this pins the integration).
    assert property (@(posedge clk) disable iff (!rst_n)
        ((w_accept_alloc & w_victim_dirty) |-> wb_cap_gnt_i))
        else $error("jet_prime_control: dirty-victim alloc refused by the WB buffer");

    // The classify only drives an alloc it has proven grantable.
    assert property (@(posedge clk) disable iff (!rst_n)
        (mshr_alloc_o |-> mshr_alloc_gnt_i))
        else $error("jet_prime_control: alloc driven but refused by the MSHR file");

    // fill_done always names a live, not-yet-done entry (or the in-flight
    // upgrade for a CU).
    assert property (@(posedge clk) disable iff (!rst_n)
        (fill_done_i |-> ((fill_done_cls_i == JET_CLS_CU)
                          ? r_upgr_valid
                          : (r_claim_vld[fill_done_idx_i]
                             & ~r_efill_done[fill_done_idx_i]))))
        else $error("jet_prime_control: fill_done for an entry not in flight");

    // An AR handshake names a live entry whose AR was not yet accepted.
    assert property (@(posedge clk) disable iff (!rst_n)
        (fill_ar_done_i |-> (r_claim_vld[fill_ar_done_idx_i]
                             & ~r_ar_done[fill_ar_done_idx_i])))
        else $error("jet_prime_control: AR handshake for an entry not awaiting one");

    // The done queue never overflows: every entry contributes at most one
    // completion (its slot frees at the retire's pop) and the single
    // upgrade one (freed at the CU deposit's pop).
    assert property (@(posedge clk) disable iff (!rst_n)
        ((w_fq_push & ~w_fq_pop) |-> (r_fq_cnt < (FQ_W+1)'(FQ_DEPTH))))
        else $error("jet_prime_control: fill-completion queue overflow");

    // fill_accept without a launch presented is a contract violation.
    assert property (@(posedge clk) disable iff (!rst_n)
        (fill_accept_i |-> fill_start_o))
        else $error("jet_prime_control: fill_accept with no launch presented");

    // Fill beats land only on an entry with a live way claim (they write
    // the claimed victim way).
    assert property (@(posedge clk) disable iff (!rst_n)
        (fill_beat_valid_i |-> r_claim_vld[fill_beat_idx_i]))
        else $error("jet_prime_control: fill beat for an entry with no live claim");

    // The commit retires only an entry whose way claim is live.
    assert property (@(posedge clk) disable iff (!rst_n)
        (mshr_retire_o |-> r_claim_vld[mshr_retire_idx_o]))
        else $error("jet_prime_control: retire of an entry with no live way claim");

    // A CU commit requires the upgrade tracker to be live.
    assert property (@(posedge clk) disable iff (!rst_n)
        ((r_cmt_state == C_CU_MERGE) |-> r_upgr_valid))
        else $error("jet_prime_control: CU commit with no in-flight upgrade");

    // No two live claims share a (set, way) -- the claim-aware victim
    // check makes a double claim impossible for every policy (incl.
    // RANDOM repeats and LRU hit reordering).
    logic w_claim_dup;
    always_comb begin
        w_claim_dup = 1'b0;
        for (int e1 = 0; e1 < MSHR_COUNT; e1++) begin
            for (int e2 = e1 + 1; e2 < MSHR_COUNT; e2++) begin
                if (r_claim_vld[e1] && r_claim_vld[e2]
                    && (r_claim_set[e1] == r_claim_set[e2])
                    && (r_claim_way[e1] == r_claim_way[e2])) begin
                    w_claim_dup = 1'b1;
                end
            end
        end
    end

    assert property (@(posedge clk) disable iff (!rst_n)
        (!w_claim_dup))
        else $error("jet_prime_control: two live entries claim the same (set, way)");

    // The transport presents a snoop only in a safe cycle (l1_snoop_resp
    // accepts the AC only while ctrl_snoop_safe).
    assert property (@(posedge clk) disable iff (!rst_n)
        (sn_req_i |-> sn_safe_o))
        else $error("jet_prime_control: snoop presented while not safe");

    // A snoop service never overlaps the commit pipeline (the interlock
    // that lands a pend record before the commit's snapshot and keeps the
    // effect cycle's tag write contention-free).
    assert property (@(posedge clk) disable iff (!rst_n)
        ((r_sn_state != SN_IDLE) |-> (r_cmt_state == C_IDLE)))
        else $error("jet_prime_control: snoop service overlaps the commit pipeline");

    // PF_GUARD: a data-carrying pending-fill answer had every fill beat
    // landed at the grant (no CD beat is ever presented for a beat the
    // fill has not landed).
    assert property (@(posedge clk) disable iff (!rst_n)
        (((r_sn_state == SN_DATA) && (r_sn_src == SRC_MSHR)) |-> r_sn_allb))
        else $error("jet_prime_control: PF_GUARD violated (CD before the fill beat landed)");

    // Pre-AR rule (Task 9): a snoop matching an entry whose fill AR has
    // not been accepted is answered at the Invalid row -- the MSHR source
    // is suppressed and no effect is recorded.
    assert property (@(posedge clk) disable iff (!rst_n)
        ((w_sn_gnt & w_mshr_pre_ar & ~w_src_wb) |-> (w_sn_src == SRC_NONE)))
        else $error("jet_prime_control: pre-AR pending fill answered as a live fill");

    // The grant-cycle beat-0 lead and the capture never share port B
    // (the idle-port address lead in dat_b_addr_o relies on it).
    assert property (@(posedge clk) disable iff (!rst_n)
        (w_sn_portb_pre |-> (~r_cap_busy & ~r_cap_d1 & ~w_sn_portb)))
        else $error("jet_prime_control: snoop beat-0 lead overlaps the capture");

    // A deferred effect is recorded only on a live (claimed) entry -- the
    // matched entry cannot retire mid-service (commits are blocked).
    assert property (@(posedge clk) disable iff (!rst_n)
        (mshr_sn_eff_o |-> r_claim_vld[mshr_sn_eff_idx_o]))
        else $error("jet_prime_control: pend record targets a dead entry");

    // No entry retires during a snoop service.
    assert property (@(posedge clk) disable iff (!rst_n)
        (mshr_retire_o |-> (r_sn_state == SN_IDLE)))
        else $error("jet_prime_control: retire during a snoop service");

    // The snoop effect's tag write never collides with a commit tag write.
    assert property (@(posedge clk) disable iff (!rst_n)
        (!(w_sn_tagwr & w_cmt_tagwr)))
        else $error("jet_prime_control: tag port collision (snoop effect vs commit)");
    // pragma translate_on

endmodule : jet_prime_control

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for onyx_ccu (yosys-compatible) -- BOUNDED LIVENESS.
// Run with: sby onyx_ccu_live.sby <task>   (N=2 here; N=3 / N=4 units read
// this file with -DNP=3 / -DNP=4, see ../onyx_ccu_n3_live, ../onyx_ccu_n4_live)
//
// onyx PRD criterion 3, liveness half ("no deadlock under fair arbitration
// at N in {2,3,4}; the gather cannot livelock; fairness: no fixed-priority
// starvation"), onyx TASK-001 step 4.  Model: jet-prime's control liveness
// wrapper (formal/jet-prime/jet_prime_control/formal_jet_prime_control_live.sv):
// bounded-progress claims as BMC safety ("X completes within B cycles of
// Y"), every bound DERIVED from the environment's constants and the
// design's fixed lengths, written out at the assertion with its margin.
//
// Properties (each a saturating wait counter asserted below its bound, or a
// deadlock state asserted unreachable).  An end-to-end bound at this
// geometry is 145-217 cycles derived (two gathers in series plus write-port
// round-robins), far past any affordable BMC depth, and a BMC shallower
// than 2 + bound passes by arithmetic alone -- so each claim is split into
// stages whose bounds are small enough to be checked, and the end-to-end
// composition is recorded (task prove_e2e) but not claimed:
//   L1  grant progress / fairness.  L1b, the checkable form: while a
//       request waits, no other requester is granted ITS line more than
//       once each (N overtakes; a per-line FIFO allows no more).  If L1b
//       fails, L1 fails for every bound: the overtakes repeat.
//   L2  slot progress, by stage: L2.mar (a due memory AR issues), L2.mr (a
//       memory beat for a gathered slot is taken), L2.rpl (a due replay
//       completes), L2.abs (a PassDirty absorption lands); the requester's
//       retire is the environment's (F-done).
//   L3  the gather: every slot's gather completes within B3 of its grant
//       (end to end), and a peer's CD beat is never refused longer than the
//       CD-write round-robin allows (B_CD, exact).
//   L4  the write port: L4.yield -- deadlock freedom of the younger-same-
//       line yield, as safety (every yielding write-back has a non-yielding
//       same-line one to yield to); L4.rr -- a write-back AW that stays a
//       candidate (not held) is accepted within B_L4RR.  The gather hold
//       and the absorption hold are bounded by L3 and L2.abs.
//
// Geometry: the safety units' -- ADDR_WIDTH=8 / LINE_BYTES=16 / BUS_WIDTH=32
// (FB = 4 beats a line) / AXI_ID_WIDTH=3 / SLOTS=4 / SNOOP_INFLIGHT=2 /
// DEFER_AR=0 / SERIAL_MODE=0.  The flat is the safety unit's (same Makefile
// recipe, same md5 at the same N).
//
// Environment = the safety harnesses' assumption set (A-req, A-ar, A-done,
// A-wb, A-snoop, A-mem, A-io: formal/onyx/onyx_ccu_n3/formal_onyx_ccu_n.sv),
// plus the FAIRNESS layer below, every rule parameterized by one constant
// E (`LIVE_E`, the most cycles any environment agent may idle or stall at
// one handshake).  Fairness keeps the protocol (handbook formal note, "a
// fair environment must keep the protocol"): a VALID the environment
// drives is held until its READY (the safety set's stability rules); the
// fairness only says when it must come, and a READY the environment drives
// may fall at most E cycles at a time.
//   F-rdy   every environment READY (acready, the caches' and the IO's
//           rready / bready, memory arready / awready / wready) is low
//           for at most E consecutive cycles while its VALID is high;
//   F-ar    a cache presents its AR within E cycles of onyx raising arready
//           (the granted launch; A-ar already fixes which AR it is);
//   F-done  a cache retires an entry within E cycles of its last R beat
//           (one retire a cycle per port: when several are overdue, the
//           one retired must be an overdue one);
//   F-snoop a responder with an accepted AC outstanding idles (presents
//           neither CD nor CR) for at most E consecutive cycles; cycles in
//           which onyx refuses its CD beat are not idle;
//   F-mem   memory returns reads IN AR ORDER, one burst at a time
//           (a narrowing of A-mem's free interleave, stated), idling at
//           most E cycles while a read is outstanding; BVALID within E
//           cycles of the last W beat;
//   F-w     a cache's / the IO's W beats follow its accepted AW with at
//           most E idle cycles between beats; a cache write-back is a full
//           line (AWLEN 3, as jet-prime's WB buffer drains);
//   A-wb-coh (coherence, MESI): no cache FIRST presents a write-back to
//           the line of a valid slot whose gather is complete, unless it is
//           that slot's own requester AFTER the slot's retire (r_rack: its
//           fill installed -- before that the requester has no copy, only
//           the one drain it may already have presented), or the slot is an
//           IO read (ReadOnce leaves an Exclusive holder Exclusive: it may
//           store and evict -- ONCE per cache per slot, re-acquiring the
//           line needs a grant the slot's lock forbids).  Every
//           other slot's snoop (ReadShared / ReadUnique / CleanInvalid) left
//           the peers without a dirty copy, and re-acquiring the line needs a
//           grant the slot's lock forbids; a ReadOnce leaves an Exclusive
//           holder Exclusive (it may store and evict), and the requester is
//           the line's new owner (the BUG-003 "newer write-back" case).  A
//           write-back already presented -- a drain that started before
//           the snoop, the case the hold rules exist for -- is free;
//   A-one-wr (OPTIONAL, -DA_ONE_WR; the jet-prime / core-rig shape, not
//           the AXI contract): a cache has one write in flight -- it first
//           presents an AW only after its previous write's BRESP (jet-prime's
//           drain engine starts a drain after the last one's BRESP; the core
//           rig hands the BFM one write at a time).  Without it a cache may
//           present its next AW while the last one's W beats still run, as
//           AXI allows;
//   A-io-nsh (ACE domains): the IO does not FIRST present a non-shareable
//           write (WriteNoSnoop) to the line of a valid slot -- a cache's (a
//           non-shareable access to a line a cache is coherently using is a
//           software error the protocol does not order) or its own read's
//           (AXI orders nothing between a master's read and write in flight
//           to one line).  Without it the liveness run found: an IO that
//           keeps writing the line of its own outstanding read starves that
//           read's memory AR -- each burst holds w_wfly on the line
//           (BUG-002's read-after-write hold) and in every IDLE cycle between
//           bursts a lower-index slot wins the lowest-index-first AR pick
//           (recorded with the results).
//
// Every bound is a localparam computed from E, NP and the geometry in the
// "Bounds" block, with its derivation; the .sby depth is init + the
// largest bound in the task + margin.
//
// RESULTS ON THE HYBRID-PICK RTL (2026-11-29..12-01: onyx_ccu.sv md5
// cd5fdea7, commit 918f8e5e6 -- BUG-007 / BUG-008 hybrid slot picks,
// SLOT_PICK_T = 64, RPL_PRIO_BURSTS = 4; T = 64 flats N=2 f77bfd0f, N=3
// b32a4008, N=4 b28e691f; the overtake runs used T = 1 / T = 2 flats of the
// same RTL that differ only in the T literal.  Per-task lines with depths,
// wall times and exit codes are in the three .sby headers.  BMC bounds, not
// proofs, unless marked PROVEN):
//   covers, L1b, L4, L4.rr, L2.absrr: PASS at N=2/3/4 to the .sby depths.
//   L2.mard PASS N=3 / N=4 (depth 60); N=2 BMC-clean through frame 50 (stopped).
//   L2.rplline BMC-clean through frames 47 / 45 / 44 of depth 60 (stopped;
//           the bound needs 32, the f3 / kcnt mutants fail it at step 39).
//   L3d     G1 + G2 + G3 (CD refused <= SIG) + the count lemma PROVEN by
//           k-induction (k=16) at N=2/3/4 with the P_L3D_LEM lemmas
//           (ap_l3d_dir): 44 / 135 / 367 s, rc=0 (2026-12-01, onyx ISSUE-003).
//           The deciding lemmas are three facts about the IO write port: the
//           IO write slot register names a live, undelivered IO write slot and
//           implies r_iow_busy; an IO write on the write port implies
//           r_iow_busy, and for the slot r_cr_left == 0.  Hence at most two
//           IO-owned slots (read, write) are ungathered, two CD writers at
//           most reach the IO's buffer, and SIG = 1 holds.  Earlier attempts
//           (BMC 28 h, plain k-induction, pdr 18 h, lemmas without these
//           three) are recorded in the .sby headers.
//   Overtakes, parametric in T, checked at T = 1 and 2 only (the shipped
//           T = 64 gives 195): ABS PASS all six (T, N) at E=0; MAR PASS all
//           six at E=0 and E=4; RPL PASS T=1 N=2 E=4 (depth 80), the other
//           five BMC-clean through frames 74 / 60 (T=1 N=3 / 4) and 80 / 75 /
//           62 (T=2 N=2 / 3 / 4) of depths 80 / 110 (stopped).  E=4 includes
//           every E=0 behaviour (each fairness assumption is a wait < E); the
//           E=0 RPL runs were stopped as superseded.  Tightness: ABS reaches
//           its bound (T=1 step 55, T=2 step 83); MAR and RPL reach bound-1 =
//           5 (T=1, E=4, steps 21 / 24) and the bound is unreached to depth
//           90 -- sound, not shown exact.  These runs used this wrapper with
//           6-bit counters, equivalent below 63 (the bound here is <= 9).
//   Mutants (each fails the property it targets): defer rule removed and
//           the IO write's age removed -> L1b step 18; age order symmetric ->
//           L4 step 4; write-port pointer frozen -> L4.rr step 39 and absrr
//           step 45; r_rpl_prio never set and the burst counter never at K ->
//           rplline step 39; RAW hold line-blind -> mard step 5; CD pointer
//           frozen -> G3 step 8; AC with no snoop out only -> G1 step 5; CR
//           with one out only -> G2 step 6; per pick, never-forces and
//           pointer-never-advances: ABS step 54 (E=0), RPL step 26 (E=4),
//           MAR step 23 (E=4); r_mar_th dropped (the held AR re-reads the
//           threshold) -> MAR step 23 at E=4.  The three MAR mutants PASS to
//           depth 80 at E=0 and E=2: without ready stalls the held AR and the
//           competing slots never build up the overtakes, so they are caught
//           only at E=4.
//   The end-to-end L2.mar / L2.rpl / L2.abs / e2e tasks are retired: their
//           bounds now carry (T+1)*(SLOTS-1) overtakes (thousands of steps at
//           T = 64); L2 is closed by its decomposition.
//
// RESULTS ON THE K-BURST REPLAY RTL (2026-11-28: onyx_ccu.sv md5 0825cd29,
// RPL_PRIO_BURSTS = 4 pinned in the Makefiles' --param list; flats N=2 md5
// b4f9752f, N=3 23c29457, N=4 2e8575d1; LIVE_E=0; BMC bounds, not proofs):
//   covers  N=2 19 / 19 (1727 s), N=3 19 / 19 (4099 s), N=4 19 / 19 (31632 s)
//   L1b     PASS N=2 (depth 61, 3640 s), N=3 (61, 6616 s), N=4 (80, 63577 s)
//   L4      PASS N=2 (46, 70 s), N=3 (55, 2690 s), N=4 (63, 3887 s); L4.rr
//           alone PASS N=2 / 3 / 4 (115 / 2911 / 3437 s)
//   L2.rpl  bound re-derived for the K-burst rule (98 derived, 118
//           asserted, depth 128): PASS N=2 (10524 s), N=3 (5569 s),
//           N=4 (8802 s)
//   L2.mr   bound unchanged (an armed replay still goes out as one line).
//   L2.mar, L2.abs, L3: see the slow-BMC note below.
//   F5 (the ap_r_stable mutation check), settled by cover, not argument: on
//           this RTL the F5 window -- replay priority armed while a memory
//           beat is presented to the requester and refused -- is UNREACHED to
//           depth 80 at K=4 (2278 s) and at K=1 (104 s), and the invariant
//           "r_rpl_prio => !r_mem_own" holds by BMC to depth 40 (k-induction
//           at k=20 does not close it).  The K-burst rule arms the priority
//           only at a TAKEN RLAST, where ownership clears, and once armed the
//           replay is presented so memory cannot re-own; the ~r_mem_own gate
//           is therefore redundant here, and the two F5 mutants of the gate
//           (dropped; ownership set on the handshake) are EQUIVALENT -- their
//           PASS at depth 24 was not a missed bug.  The mutant that restores
//           the F5 mechanism (priority armed when memory merely PRESENTS, gate
//           dropped) fails ap_r_stable at step 9.
//   F6 (NEW FINDING, ap_l2_absovt, N=2 and N=3 step 33): the absorption pick
//           is lowest-index-first, so a higher slot's PassDirty absorption is
//           overtaken without bound while lower slots keep coming back with
//           their own -- N=2 trace: slot 2 due from step 10; slots 0 and 1,
//           re-granted and passed dirty again, are absorbed at steps 10, 17,
//           24, 31 (the write port runs absorptions back to back; at each
//           IDLE a lower slot has just become due); period 14, nothing
//           accumulates.  Slot 2's transaction never completes.
//   decomposed (cheaper routes to L3 and L2.abs): L3d = G1 (a queued AC is
//           presented while < SNOOP_INFLIGHT are out), G2 (CR accepted when
//           a snoop is out), G3 (CD refused <= SIG) -- the gather bound is
//           those + the environment's T_AC / T_SN + FIFO order + the safety
//           units' ap_snq_count / ap_peer_shadow; L2.absrr = the absorption
//           candidate (per slot) is selected within the L4.rr bound: PASS
//           N=2 (depth 79, 19 s).
//   L3d     G1 + G2 + the count lemma PROVEN (k-induction, k=12, UNBOUNDED)
//           at N=2 / 3 / 4 (7 / 10 / 14 s); G3 (CD refused <= SIG) since
//           PROVEN with the P_L3D_LEM lemmas (see RESULTS above); G4 / G5 are the safety units' ap_snq_count /
//           ap_peer_shadow (N=3 / 4 safety PASS, depth 20).  Mutants: AC
//           shown only with no snoop out -> ap_l3d_acv step 5; CR accepted
//           only with exactly one out -> ap_l3d_crr step 6; CD pointer
//           frozen -> ap_l3d_cd step 8.
//   L2.rpl  FAILS on the RTL (finding F7): the depth-128 PASS above was too
//           shallow (8 steps of setup).  At K=1 (same rule, bound 60) the
//           real RTL fails ap_l2_rpl at step 70 (4951 s); at the shipped K=4
//           ap_l2_rplovt fails at N=2 step 24 (8064 s).  F7: the replay
//           engine loads the LOWEST-index due replay of its requester, so a
//           higher slot's replay waits while lower slots come back -- N=2 K=1
//           trace: all four slots cache 1's; slot 3 a CleanUnique due from
//           step 9; the engine alternates slots 2 and 0 (re-granted fills)
//           and never picks 3 (period ~18).  BUG-006's K-burst rule bounds
//           memory's preemption of a LOADED replay, not this pick.
//   L2.abs  FAILS on the RTL (finding F6 above, ap_l2_absovt N=2 / 3 step
//           33); the per-candidate round-robin half holds: ap_l2_absrr PASS
//           N=2 / 3 / 4 (depth 79 / 96 / 112; 19 / 854 / 81 s), the
//           frozen-pointer mutant fails it at step 45.
//   mutants (N=2) also: line-blind hold -> ap_l2_mar step 46 (76195 s);
//           absorption waits on any AW -> ap_l2_abs step 78 (18054 s).
//
// RESULTS ON THE FINAL RTL OF THIS ROUND (2026-11-27: BUG-004/005/006 + F5
// fixed (r_mem_own) + per-entry ages with the IO read and write separate;
// flats N=2 md5 2c51a968, N=3 cce56d5b, N=4 efd94712; LIVE_E=0; BMC bounds,
// not proofs; nice 19):
//   covers  N=2 19 / 19 (77 s; the L1b tightness covers: a cache overtaken
//           NP+1 times, the IO write NP times, and the IO write overtaken
//           twice by its own reads -- reachable, by the RTL's design);
//           N=3 19 / 19 (693 s); N=4 running (17 reached by step 31)
//   L1b (cache NP+2, IO read / IO write NP+1): PASS N=2 (depth 61, 721 s);
//           N=3 (61, 944 s), N=4 running (step 29 of 80)
//   L4 (yield + rr, no A-one-wr): PASS N=2 (depth 46, 64 s), N=3 (55, 128
//           s), N=4 (63, 616 s); L4.rr alone N=2 / 3 PASS (59 / 133 s), N=4 (63, 360 s)
//   L2.rpl  PASS N=2 / 3 (depth 51; 28 / 128 s), N=4 (51, 165 s)
//   L2.mar + mr, L2.abs, L3: running (01:16: L2.mar frame 43 / 47 / 28 of
//           50 / 58 / 67; L2.abs frame 77 / 94 / 110 of 79 / 96 / 112; L3 step
//           28 / 19 / 19 of 61 / 61 / 80)
//   mutants (N=2): defer rule removed -> ap_l1b_io_rd step 18; IO write's
//           age removed (w_cw_vld[IOWR] = 0) -> ap_l1b_io_wr step 18; age
//           order symmetric -> ap_l4_yield step 4; F5 -- ownership set on the
//           memory HANDSHAKE (the F5 bug) -> SAFETY ap_r_stable step 9, the
//           ~r_mem_own gate dropped -> ap_r_stable step 9; write-port pointer
//           frozen -> ap_l4_rr step 39; CD pointer frozen -> ap_l3_cd step 8;
//           memory yields to any replay -> ap_l2_mr step 14; r_rpl_prio never set
//           -> ap_l2_rpl step 49; running: CR counter (step 28), AR deferred
//           and line-blind hold (frame 41-42), absorption hold (frame 77)
//
// RESULTS ON THE BUG-004/005/006 RTL (2026-11-27, LIVE_E=0, flats N=2 md5
// a45b7464, N=3 80e9afc5, N=4 bc962866; BMC bounds, not proofs; nice 19):
//   L1b     PASS N=2 (depth 61, 137 s), N=3 (depth 61, 584 s); N=4 running
//           (step 24 of 80 at 22:34).
//   L4      yield + rr WITHOUT A-one-wr: PASS N=2 (depth 46, 53 s), N=3 (55,
//           197 s), N=4 (63, 518 s); L4.rr alone N=2 / 3 / 4 PASS (53 / 168 /
//           206 s).
//   L2.rpl  PASS N=2 / 3 / 4 (depth 51; 27 / 100 / 155 s), bound re-derived
//           for BUG-006 (SLOTS lines of 2*FB beats).
//   L2.mr   bound re-derived for BUG-006 (a prioritized replay line delays
//           memory: FB*(1+E)+E = 4); the 0-wait bound failed at step 11 at
//           every N, as BUG-006 intends.  L2.mar + mr: running (abc
//           bmc3; clean through frame 24 / 24 / 23 of depth 50 / 58 / 67).
//   L2.abs  running (clean through frame 77 / 94 / 110 of 79 / 96 / 112).
//   L3      running (boolector; clean through step 23 / 17 / 16 of 61 / 61 / 80).
//   covers  16 of 17 reached at every N by step 36; the 17th
//           (cp_l1b_overtake6, six same-line overtakes in one wait) is the
//           starvation BUG-004 removes: UNREACHED to depth 60 at N=3 (755 s,
//           as the fix intends); N=2 / N=4 stopped at step 36 / 21 when the
//           runs were halted for the next RTL change.  All other post-fix
//           runs not listed as PASS / FAIL were stopped, not finished.
//   mutants (N=2): defer rule removed -> ap_l1b_overtake step 15; age order
//           symmetric -> ap_l4_yield step 4; r_rpl_prio never set ->
//           ap_l2_rpl step 49 (first possible 2 + 41 + setup); write-port
//           pointer frozen -> ap_l4_rr step 39; CD pointer frozen ->
//           ap_l3_cd step 8; memory yields to any replay -> ap_l2_mr step
//           14; running: CR counter steps by one (step 23), AR deferred to the
//           gather and line-blind hold (frame 24-25), absorption hold (frame 77).
//   F5 (NEW, from the SAFETY prove, ap_r_stable step 9 at N=2, 3, 4): the
//           BUG-006 fix withdraws an unaccepted memory beat.  r_rpl_prio is
//           set the cycle a memory beat is PRESENTED to the requester; if
//           its rready is low that beat is not taken (r_mem_mid stays 0),
//           and next cycle the prioritized replay takes the channel -- RVALID
//           stays high while the payload switches (N=2: cache 1, steps 7-8,
//           rid 2 -> 0).  An AXI R-stability violation; invisible to this
//           wrapper at E=0 (rready never stalls).
//
// PRE-FIX RESULTS (the RTL before BUG-004/005/006: flats N=2 md5 34a9908c,
// N=3 3f5e635c, N=4 f3e0b274 -- F1 / F2 / F3 below are those bugs).  BMC bounds, not proofs;
// wall times on a shared host (load 40-70, these jobs at nice 19).
//   covers: 17 of 17 reached at N=2, 3, 4, with and without A-one-wr
//     (1008 / 1383 / 1217 s; A-one-wr 689 / 726 / 1150 s).  Deepest: six
//     same-line overtakes of one waiting request (step 30) and a candidate
//     AW waiting >= 3/4 of D_L4RR (steps 27-32) -- the L4.rr bound is near
//     tight; every other wait cover by step 19.
//   L1b  FAIL at N=2 (step 15), N=3 (step 20), N=4 (step 25) -- see
//        finding F1.  L1 therefore fails for every bound.
//   L2.mar + L2.mr  RUNNING at the time of writing (abc bmc3; depths 50 /
//        58 / 67): clean through frame 45 / 53 / 58, sitting on the first
//        frames where the bound can fail.  A first 32-cycle bound failed
//        only on environment artefacts (A-wb-coh's exemptions, A-io-nsh;
//        both tightened above) and on F4; the bound was then re-derived.
//   L2.rpl  FAIL at N=2, 3, 4 (step 44) -- finding F3.
//   L2.abs  RUNNING (abc bmc3; depths 79 / 96 / 112): clean through frame
//        77 / 94 / 110, the first frames where it can fail.
//   L3 (gather + CD refusal)  RUNNING (boolector; depths 61 / 61 / 80):
//        clean through step 25 / 18 / 17 after 22 min.  abc pdr
//        (unbounded) on N=2: no proof yet.
//   L4.yield FAIL at N=2 (step 5) -- finding F2; with A-one-wr PASS at N=2
//        (depth 46), FAIL at N=3 and N=4 (step 5).
//   L4.rr   PASS at N=2 (depth 46, 71 s), N=3 (depth 55, 144 s), N=4
//        (depth 63, 275 s).
//   e2e     not run: B2 / B4 need BMC depths 210-288 at this geometry.
//
// FINDINGS (route to rds-rtl-design; each a counterexample converted):
//   F1 L1 grant starvation (N=2, 3, 4).  The rotating pointer is "last
//      granted + 1" and the per-line lock masks eligibility, so a request
//      eligible only in the cycle its line's lock drops loses to any
//      requester ahead in the rotation that wants the same line.  Trace
//      (N=2): cache 0 waits with a CleanUnique to line B from step 3; the
//      IO, holding io_arvalid on line B, is granted it at steps 3, 8, 13;
//      cache 1's grants on other lines (steps 5, 9, 12) rotate r_rr to the
//      IO's turn each time; cache 0's candidate is unlocked at steps 8 and
//      13 and loses.  No state accumulates (period ~5 cycles); the cover
//      reaches six overtakes.  Real system: a device polling a flag line
//      while CPU 0 waits to write it and CPU 1 has any miss traffic.
//   F2 L4 write-back yield deadlock.  r_aw_yield[d] re-arms from
//      w_aw_younger every cycle and w_aw_younger[d] holds while ANY other
//      port presents the same line, so two yielding write-backs can see
//      each other and both yield forever (AXI cannot withdraw an AW).
//      N=2 trace: cache 0's WB to line F accepted at step 3, cache 1's
//      first presented then (younger), cache 0 presents a second WB to F at
//      step 4 -- both blocked from step 4.  N=3 / N=4, one write per cache
//      (A-one-wr): cache 1 accepted at step 3, cache 2 presents F then,
//      cache 0 at step 4 -- caches 0 and 2 yield to each other forever.
//      Needs three write-backs to one line presented together (N >= 3), or
//      a cache that presents its next same-line AW while the last one's W
//      runs (N = 2; jet-prime's one-drain-at-a-time engine does not).
//   F3 L2 replay starvation (N=2, 3, 4).  A memory beat for a requester
//      always wins its R channel over the replay engine, and r_rpl_hold
//      arms only after a replay beat was presented and refused, so a
//      replay that is never presented is never protected.  Trace (N=2):
//      all four slots are cache 1's; slot 2 is a CleanUnique (one no-data
//      replay beat) loaded into the engine at step 8; slots 0 / 1 / 3 are
//      fills re-granted continuously, memory returning their beats back to
//      back -- the upgrade's beat never goes out (to step 44).  Needs a
//      cache with >= 3 fills streaming plus a pending upgrade (jet-prime at
//      MSHR_COUNT >= 3).
//   F4 (weak, excluded by A-io-nsh) L2.mar: an IO that keeps writing,
//      non-coherently, the line of its own outstanding read starves that
//      read's memory AR (each burst holds w_wfly; the IDLE cycle between
//      bursts goes to a lower-index slot's AR).
//   H1 (harness, the SAFETY units too) as_cr_cd_pairing has two gaps the
//      N=3 liveness runs used: a DT CR may share its cycle with a REFUSED
//      last CD beat (the CR retires the snoop, the beat is never written),
//      and a CD beat may share its cycle with a NON-DT CR.  Both break the
//      family's CD-before-CR contract; fixed here, not in
//      formal/onyx/onyx_ccu{,_n3}.
//
// MUTATIONS (N=2 flat, scratch copies; one per bound; each fails where
// the derivation says it can):
//   M-L4y   younger rule without !r_aw_pres[d]: ap_l4_yield step 4;
//   M-L4rr  write-port pointer frozen (fixed priority): ap_l4_rr step 39 =
//           the first step 2 + B_L4RR(36) + 1 can be reached;
//   M-L3cd  CD-write pointer frozen: ap_l3_cd step 8;
//   M-L3g   a slot's CR counter steps by one when two peers answer in one
//           cycle (the historical IO-read hang): RUNNING (step 25; it cannot
//           fail before ~step 56: 2 + B3 51 + the IO slot's setup);
//   M-L2mr  a memory beat yields to any active replay: ap_l2_mr step 10;
//   M-L2mar AR deferred to the gather: RUNNING (frame 45) -- may PASS
//           under the re-derived 40 (the deferral adds at most the gather
//           time after the last AC); M-L2mar2 the
//           read-after-write hold line-blind (any burst holds every AR): ap_l2_mar step 46 (first possible: 2 + B_L2MAR 40 + the steps to make an AR due);
//   M-L2abs absorption waits while any cache presents an AW: RUNNING
//           (frame 77, the first frame it can fail).

`ifndef NP
`define NP 2
`endif
`ifndef LIVE_E
`define LIVE_E 0
`endif
`ifndef LIVE_K
`define LIVE_K 4
`endif
`ifndef LIVE_T
`define LIVE_T 4
`endif

module formal_onyx_ccu_live #(
    parameter int AW = 8,         // ADDR_WIDTH of the specialized flat
    parameter int NP = `NP        // N_PORTS of the specialized flat
) (
    input  logic                clk,
    input  logic                rst_n,

    // caches (free), port d at [d*W +: W]
    input  logic [NP*3-1:0]     c_arid,
    input  logic [NP*AW-1:0]    c_araddr,
    input  logic [NP*8-1:0]     c_arlen,
    input  logic [NP*3-1:0]     c_arsize,
    input  logic [NP*2-1:0]     c_arburst,
    input  logic [NP-1:0]       c_arlock,
    input  logic [NP*4-1:0]     c_arcache,
    input  logic [NP*3-1:0]     c_arprot,
    input  logic [NP*4-1:0]     c_arqos,
    input  logic [NP*4-1:0]     c_arregion,
    input  logic [NP-1:0]       c_aruser,
    input  logic [NP-1:0]       c_arvalid,
    input  logic [NP-1:0]       c_rready,
    input  logic [NP*3-1:0]     c_awid,
    input  logic [NP*AW-1:0]    c_awaddr,
    input  logic [NP*8-1:0]     c_awlen,
    input  logic [NP*3-1:0]     c_awsize,
    input  logic [NP*2-1:0]     c_awburst,
    input  logic [NP-1:0]       c_awlock,
    input  logic [NP*4-1:0]     c_awcache,
    input  logic [NP*3-1:0]     c_awprot,
    input  logic [NP*4-1:0]     c_awqos,
    input  logic [NP*4-1:0]     c_awregion,
    input  logic [NP-1:0]       c_awuser,
    input  logic [NP-1:0]       c_awvalid,
    input  logic [NP*32-1:0]    c_wdata,
    input  logic [NP*4-1:0]     c_wstrb,
    input  logic [NP-1:0]       c_wlast,
    input  logic [NP-1:0]       c_wuser,
    input  logic [NP-1:0]       c_wvalid,
    input  logic [NP-1:0]       c_bready,

    // snoop responders (free)
    input  logic [NP-1:0]       s_acready,
    input  logic [NP*5-1:0]     s_crresp,
    input  logic [NP-1:0]       s_crvalid,
    input  logic [NP*32-1:0]    s_cddata,
    input  logic [NP-1:0]       s_cdlast,
    input  logic [NP-1:0]       s_cdvalid,

    // D-8 request / retire sidebands (free)
    input  logic [NP-1:0]       c_coh_req_valid,
    input  logic [NP*AW-1:0]    c_coh_req_addr,
    input  logic [NP*3-1:0]     c_coh_req_type,
    input  logic [NP-1:0]       c_coh_done_valid,
    input  logic [NP*3-1:0]     c_coh_done_id,

    // ACE-Lite IO port (free)
    input  logic [2:0]  io_arid,
    input  logic [AW-1:0] io_araddr,
    input  logic [7:0]  io_arlen,
    input  logic [2:0]  io_arsize,
    input  logic [1:0]  io_arburst,
    input  logic        io_arlock,
    input  logic [3:0]  io_arcache,
    input  logic [2:0]  io_arprot,
    input  logic [3:0]  io_arqos,
    input  logic [3:0]  io_arregion,
    input  logic        io_aruser,
    input  logic [3:0]  io_arsnoop,
    input  logic [1:0]  io_ardomain,
    input  logic [1:0]  io_arbar,
    input  logic        io_arvalid,
    input  logic        io_rready,
    input  logic [2:0]  io_awid,
    input  logic [AW-1:0] io_awaddr,
    input  logic [7:0]  io_awlen,
    input  logic [2:0]  io_awsize,
    input  logic [1:0]  io_awburst,
    input  logic        io_awlock,
    input  logic [3:0]  io_awcache,
    input  logic [2:0]  io_awprot,
    input  logic [3:0]  io_awqos,
    input  logic [3:0]  io_awregion,
    input  logic        io_awuser,
    input  logic [2:0]  io_awsnoop,
    input  logic [1:0]  io_awdomain,
    input  logic [1:0]  io_awbar,
    input  logic        io_awvalid,
    input  logic [31:0] io_wdata,
    input  logic [3:0]  io_wstrb,
    input  logic        io_wlast,
    input  logic        io_wuser,
    input  logic        io_wvalid,
    input  logic        io_bready,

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
    localparam FB      = 4;               // beats per line
    localparam NRQ     = NP + 1;          // requesters: the caches and the IO
    localparam RQW     = $clog2(NP + 1);  // a requester index (onyx RQ_W)
    localparam WSW     = $clog2(NP + 2);  // the write-port selector (onyx WSEL_W)
    localparam NW      = NP + 2;          // write-port candidates
    localparam IO      = NP;              // the IO port's requester index

    localparam [2:0] REQ_RU   = 3'b001;
    localparam [2:0] REQ_CU   = 3'b010;
    localparam [2:0] REQ_WB   = 3'b100;
    localparam [2:0] REQ_RNSD = 3'b110;
    localparam [2:0] REQ_WC   = 3'b111;
    localparam [3:0] ACSNOOP_MAKE_INVALID = 4'hD;   // IHI0022 0b1101 (common-ip BUG-003)
    localparam CR_DT = 0;
    localparam CR_PD = 2;

    // ------------------------------------------------------------------
    // Bounds (derived; E = LIVE_E).  Every term is a fixed length of the
    // RTL or an environment constant; the asserted value adds the margin
    // stated with it.  "cycle g" is the grant; a slot is valid from g+1.
    // ------------------------------------------------------------------
    localparam integer E   = `LIVE_E;
    // CD-write round-robin stall per beat: the writers of one buffer are the
    // peers whose current snoop belongs to that buffer's requester -- at
    // N=2 one peer for a cache's buffer and two for the IO's (its read and
    // its write slot, two suppliers); N-2 for a cache's buffer at N >= 3.
    localparam integer SIG = (NP >= 4) ? (NP - 2) : 1;
    // one snoop's AC handshake, and one snoop's service once it is the
    // peer's oldest: FB CD beats at <= 1+E+SIG each (idle E, refused SIG),
    // then the CR (<= 1+E: it may share the last beat's cycle)
    localparam integer T_AC = 1 + E;
    localparam integer T_SN = FB * (1 + E + SIG) + (1 + E);
    // L3, the gather: the slot's AC joins each peer's queue at g behind at
    // most SLOTS-1 live slots' ACs (one per slot per peer), the peer serves
    // its ACs in order; serially (no AC/service overlap credited) the last
    // CR lands by g + 1 + SLOTS*(T_AC + T_SN), and the counter reads it as
    // gathered one cycle later.
    localparam integer D_B3 = 2 + SLOTS * (T_AC + T_SN);
    // one write-port burst including its selecting IDLE cycle: IDLE 1, AW
    // 1+E (awready), FB W beats at 1+2E (source gap + wready), B 1+2E
    // (BVALID gap + the source's bready)
    localparam integer T_W  = 1 + (1 + E) + FB * (1 + 2 * E) + (1 + 2 * E);
    // one line to a requester (replay or forwarded memory beats), rready
    localparam integer T_R  = FB * (1 + E);

    // margins: ~20 % on each derived bound, as jet-prime's 18-29 %
    localparam integer B3   = D_B3 + (D_B3 + 4) / 5;
    localparam integer B_CD = SIG + 1;            // refused <= SIG cycles, exact

    // ------------------------------------------------------------------
    // Functions
    // ------------------------------------------------------------------
    function automatic [LINE_W-1:0] line_of(input [AW-1:0] a);
        line_of = a[AW-1:OFF_W];
    endfunction
    function automatic is_wr_pulse(input [2:0] t);
        is_wr_pulse = (t == REQ_WB) || (t == REQ_WC);
    endfunction
    function automatic is_nodata(input [2:0] t);
        is_nodata = (t == REQ_CU) || (t == 3'b011);
    endfunction
    function automatic [1:0] p2(input [NP*2-1:0] f, input [2:0] p);
        p2 = f[p*2 +: 2];
    endfunction
    function automatic [2:0] p3(input [NP*3-1:0] f, input [2:0] p);
        p3 = f[p*3 +: 3];
    endfunction
    function automatic [AW-1:0] pa(input [NP*AW-1:0] f, input [2:0] p);
        pa = f[p*AW +: AW];
    endfunction
    function automatic [7:0] p8(input [NP*8-1:0] f, input [2:0] p);
        p8 = f[p*8 +: 8];
    endfunction
    function automatic [3:0] p4(input [NP*4-1:0] f, input [2:0] p);
        p4 = f[p*4 +: 4];
    endfunction

    // ------------------------------------------------------------------
    // DUT outputs (harness order: port d at [d*W +: W])
    // ------------------------------------------------------------------
    logic [NP-1:0]     c_arready, c_rlast, c_rvalid, c_awready, c_wready, c_bvalid;
    logic [NP*3-1:0]   c_rid, c_bid;
    logic [NP*32-1:0]  c_rdata;
    logic [NP*2-1:0]   c_rresp, c_bresp;
    logic [NP-1:0]     c_ruser, c_buser;
    logic [NP*AW-1:0]  s_acaddr;
    logic [NP*4-1:0]   s_acsnoop;
    logic [NP*3-1:0]   s_acprot;
    logic [NP-1:0]     s_acvalid, s_crready, s_cdready;
    logic        io_arready, io_rvalid, io_rlast, io_ruser, io_awready, io_wready, io_bvalid, io_buser;
    logic [2:0]  io_rid, io_bid;
    logic [31:0] io_rdata;
    logic [1:0]  io_rresp, io_bresp;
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
    logic [NP-1:0] dbg_pend_vld;
    logic        dbg_abs_pend;
    logic        dbg_grant;
    logic [RQW-1:0] dbg_grant_dir;
    logic [AW-1:0] dbg_grant_addr;
    logic [1:0]  dbg_grant_slot;

    // exposed internals (the .sby `expose`; a short list -- liveness reads
    // the table only for the A-snoop supplier rule, the gather flag, and
    // the covers that witness each wait)
    logic [3:0]     obs_gathered, obs_dt, obs_pd, obs_abs_done, obs_iow;
    logic [NRQ-1:0] obs_cand_locked;
    logic [RQW-1:0] obs_rr;
    logic [1:0]     obs_wstate;
    logic [NP-1:0]  obs_aw_old, obs_wb_blocked;
    logic           obs_iow_slot_vld;
    logic [SLOTS-1:0] obs_iow_done;   // (G3 lemma only)
    logic [1:0]     obs_iow_slot;
    logic [NP*2-1:0] obs_sni_head_f;
    logic [SLOTS*LINE_W-1:0] obs_line_f;
    logic [3:0]     obs_ar_taken, obs_nodata, obs_rpl_done, obs_mem_issued, obs_ac_all, obs_rack;
    logic [NP-1:0]  obs_aw_younger;
    logic [NRQ*AW-1:0] obs_cand_addr_f;
    logic           obs_ior_busy, obs_iow_busy;
    logic [NP*3-1:0] obs_snq_cnt_f;   // per peer: slots queued for an AC (L3d)
    logic [NP*2-1:0] obs_sni_cnt_f;   // per peer: ACs accepted, not answered (L3d)
    logic [NP*4*2-1:0] obs_snq_f;     // per peer: the AC queue's slots (G3 lemma only)
    logic [NP*2*2-1:0] obs_sni_f;     // per peer: the outstanding snoops' slots (G3 lemma only)
    logic [1:0] obs_ior_slot;         // the IO read's slot (G3 lemma only)
    logic [SLOTS*RQW-1:0] obs_crl_f;  // per slot: CRs still owed (onyx r_cr_left, PC_W = RQW) (G3 lemma only)
    logic           obs_absc_vld;     // the absorption is a write-port candidate (L2.absrr)
    logic [1:0]     obs_absc_slot;    // ... for this slot (the lowest due one)
    logic [3:0]     obs_abs_issued;
    logic [3:0]     obs_absc_elig;    // the absorption pick's eligibility vector
    logic [WSW-1:0] obs_w_sel;
    logic [1:0]     obs_w_slot;
    logic [LINE_W-1:0] obs_wfly_line;   // the line of the write-port burst in flight (BUG-002 hold)
    logic [NRQ-1:0] obs_rpl_vld;     // a replay is loaded per requester (L2.rplline)
    logic [NRQ*2-1:0] obs_rpl_slot_f; // the loaded replay's slot per requester
    logic           obs_mar_vld;     // a presented memory AR is held (L2.mard)
    logic [SLOTS*RQW-1:0] obs_dir_f;

    // ------------------------------------------------------------------
    // sv2v packing: an unpacked-array port has element 0 at the TOP of the
    // vector (as in the safety harnesses)
    // ------------------------------------------------------------------
    wire [NP*3-1:0]  c_arid_v, c_arsize_v, c_arprot_v, c_awid_v, c_awsize_v, c_awprot_v;
    wire [NP*3-1:0]  c_coh_req_type_v, c_coh_done_id_v;
    wire [NP*AW-1:0] c_araddr_v, c_awaddr_v, c_coh_req_addr_v;
    wire [NP*8-1:0]  c_arlen_v, c_awlen_v;
    wire [NP*2-1:0]  c_arburst_v, c_awburst_v;
    wire [NP*4-1:0]  c_arcache_v, c_arqos_v, c_arregion_v, c_awcache_v, c_awqos_v, c_awregion_v, c_wstrb_v;
    wire [NP-1:0]    c_aruser_v, c_awuser_v, c_wuser_v;
    wire [NP*32-1:0] c_wdata_v, s_cddata_v;
    wire [NP*5-1:0]  s_crresp_v;
    wire [NP*3-1:0]  c_rid_v, c_bid_v, s_acprot_v;
    wire [NP*32-1:0] c_rdata_v;
    wire [NP*2-1:0]  c_rresp_v, c_bresp_v;
    wire [NP-1:0]    c_ruser_v, c_buser_v;
    wire [NP*AW-1:0] s_acaddr_v;
    wire [NP*4-1:0]  s_acsnoop_v;
    generate
        for (genvar g = 0; g < NP; g = g + 1) begin : g_pack
            localparam integer R = NP - 1 - g;
            assign c_arid_v[R*3 +: 3]          = c_arid[g*3 +: 3];
            assign c_araddr_v[R*AW +: AW]      = c_araddr[g*AW +: AW];
            assign c_arlen_v[R*8 +: 8]         = c_arlen[g*8 +: 8];
            assign c_arsize_v[R*3 +: 3]        = c_arsize[g*3 +: 3];
            assign c_arburst_v[R*2 +: 2]       = c_arburst[g*2 +: 2];
            assign c_arcache_v[R*4 +: 4]       = c_arcache[g*4 +: 4];
            assign c_arprot_v[R*3 +: 3]        = c_arprot[g*3 +: 3];
            assign c_arqos_v[R*4 +: 4]         = c_arqos[g*4 +: 4];
            assign c_arregion_v[R*4 +: 4]      = c_arregion[g*4 +: 4];
            assign c_aruser_v[R]               = c_aruser[g];
            assign c_awid_v[R*3 +: 3]          = c_awid[g*3 +: 3];
            assign c_awaddr_v[R*AW +: AW]      = c_awaddr[g*AW +: AW];
            assign c_awlen_v[R*8 +: 8]         = c_awlen[g*8 +: 8];
            assign c_awsize_v[R*3 +: 3]        = c_awsize[g*3 +: 3];
            assign c_awburst_v[R*2 +: 2]       = c_awburst[g*2 +: 2];
            assign c_awcache_v[R*4 +: 4]       = c_awcache[g*4 +: 4];
            assign c_awprot_v[R*3 +: 3]        = c_awprot[g*3 +: 3];
            assign c_awqos_v[R*4 +: 4]         = c_awqos[g*4 +: 4];
            assign c_awregion_v[R*4 +: 4]      = c_awregion[g*4 +: 4];
            assign c_awuser_v[R]               = c_awuser[g];
            assign c_wdata_v[R*32 +: 32]       = c_wdata[g*32 +: 32];
            assign c_wstrb_v[R*4 +: 4]         = c_wstrb[g*4 +: 4];
            assign c_wuser_v[R]                = c_wuser[g];
            assign s_crresp_v[R*5 +: 5]        = s_crresp[g*5 +: 5];
            assign s_cddata_v[R*32 +: 32]      = s_cddata[g*32 +: 32];
            assign c_coh_req_addr_v[R*AW +: AW] = c_coh_req_addr[g*AW +: AW];
            assign c_coh_req_type_v[R*3 +: 3]  = c_coh_req_type[g*3 +: 3];
            assign c_coh_done_id_v[R*3 +: 3]   = c_coh_done_id[g*3 +: 3];
            assign c_rid[g*3 +: 3]             = c_rid_v[R*3 +: 3];
            assign c_rdata[g*32 +: 32]         = c_rdata_v[R*32 +: 32];
            assign c_rresp[g*2 +: 2]           = c_rresp_v[R*2 +: 2];
            assign c_ruser[g]                  = c_ruser_v[R];
            assign c_bid[g*3 +: 3]             = c_bid_v[R*3 +: 3];
            assign c_bresp[g*2 +: 2]           = c_bresp_v[R*2 +: 2];
            assign c_buser[g]                  = c_buser_v[R];
            assign s_acaddr[g*AW +: AW]        = s_acaddr_v[R*AW +: AW];
            assign s_acsnoop[g*4 +: 4]         = s_acsnoop_v[R*4 +: 4];
            assign s_acprot[g*3 +: 3]          = s_acprot_v[R*3 +: 3];
        end
    endgenerate

    onyx_ccu dut (
        .clk(clk), .rst_n(rst_n),
        .c_arid(c_arid_v), .c_araddr(c_araddr_v), .c_arlen(c_arlen_v), .c_arsize(c_arsize_v),
        .c_arburst(c_arburst_v), .c_arlock(c_arlock), .c_arcache(c_arcache_v), .c_arprot(c_arprot_v),
        .c_arqos(c_arqos_v), .c_arregion(c_arregion_v), .c_aruser(c_aruser_v),
        .c_arvalid(c_arvalid), .c_arready(c_arready),
        .c_rid(c_rid_v), .c_rdata(c_rdata_v), .c_rresp(c_rresp_v), .c_rlast(c_rlast), .c_ruser(c_ruser_v),
        .c_rvalid(c_rvalid), .c_rready(c_rready),
        .c_awid(c_awid_v), .c_awaddr(c_awaddr_v), .c_awlen(c_awlen_v), .c_awsize(c_awsize_v),
        .c_awburst(c_awburst_v), .c_awlock(c_awlock), .c_awcache(c_awcache_v), .c_awprot(c_awprot_v),
        .c_awqos(c_awqos_v), .c_awregion(c_awregion_v), .c_awuser(c_awuser_v),
        .c_awvalid(c_awvalid), .c_awready(c_awready),
        .c_wdata(c_wdata_v), .c_wstrb(c_wstrb_v), .c_wlast(c_wlast), .c_wuser(c_wuser_v),
        .c_wvalid(c_wvalid), .c_wready(c_wready),
        .c_bid(c_bid_v), .c_bresp(c_bresp_v), .c_buser(c_buser_v), .c_bvalid(c_bvalid), .c_bready(c_bready),
        .s_acaddr(s_acaddr_v), .s_acsnoop(s_acsnoop_v), .s_acprot(s_acprot_v),
        .s_acvalid(s_acvalid), .s_acready(s_acready),
        .s_crresp(s_crresp_v), .s_crvalid(s_crvalid), .s_crready(s_crready),
        .s_cddata(s_cddata_v), .s_cdlast(s_cdlast), .s_cdvalid(s_cdvalid), .s_cdready(s_cdready),
        .c_coh_req_valid(c_coh_req_valid), .c_coh_req_addr(c_coh_req_addr_v), .c_coh_req_type(c_coh_req_type_v),
        .c_coh_done_valid(c_coh_done_valid), .c_coh_done_id(c_coh_done_id_v),
        .io_arid(io_arid), .io_araddr(io_araddr), .io_arlen(io_arlen), .io_arsize(io_arsize),
        .io_arburst(io_arburst), .io_arlock(io_arlock), .io_arcache(io_arcache), .io_arprot(io_arprot),
        .io_arqos(io_arqos), .io_arregion(io_arregion), .io_aruser(io_aruser), .io_arsnoop(io_arsnoop),
        .io_ardomain(io_ardomain), .io_arbar(io_arbar), .io_arvalid(io_arvalid), .io_arready(io_arready),
        .io_rid(io_rid), .io_rdata(io_rdata), .io_rresp(io_rresp), .io_rlast(io_rlast), .io_ruser(io_ruser),
        .io_rvalid(io_rvalid), .io_rready(io_rready),
        .io_awid(io_awid), .io_awaddr(io_awaddr), .io_awlen(io_awlen), .io_awsize(io_awsize),
        .io_awburst(io_awburst), .io_awlock(io_awlock), .io_awcache(io_awcache), .io_awprot(io_awprot),
        .io_awqos(io_awqos), .io_awregion(io_awregion), .io_awuser(io_awuser), .io_awsnoop(io_awsnoop),
        .io_awdomain(io_awdomain), .io_awbar(io_awbar), .io_awvalid(io_awvalid), .io_awready(io_awready),
        .io_wdata(io_wdata), .io_wstrb(io_wstrb), .io_wlast(io_wlast), .io_wuser(io_wuser),
        .io_wvalid(io_wvalid), .io_wready(io_wready), .io_bid(io_bid), .io_bresp(io_bresp),
        .io_buser(io_buser), .io_bvalid(io_bvalid), .io_bready(io_bready),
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
        .w_gathered(obs_gathered), .r_dt(obs_dt), .r_pd(obs_pd), .r_abs_done(obs_abs_done),
        .r_iow(obs_iow), .w_cand_locked(obs_cand_locked), .r_rr(obs_rr), .r_wstate(obs_wstate),
        .r_aw_old(obs_aw_old), .w_wb_blocked(obs_wb_blocked),
        .r_iow_slot_vld(obs_iow_slot_vld), .r_iow_slot(obs_iow_slot),
`ifdef P_L3D_LEM
        .r_iow_done(obs_iow_done),
`endif
        .r_ar_taken(obs_ar_taken), .r_nodata(obs_nodata), .r_rpl_done(obs_rpl_done),
        .r_mem_issued(obs_mem_issued), .w_ac_all(obs_ac_all), .w_aw_younger(obs_aw_younger),
        .r_rack(obs_rack), .r_ior_busy(obs_ior_busy), .r_iow_busy(obs_iow_busy),
        .\w_cand_addr[0] (obs_cand_addr_f[0*AW +: AW]), .\w_cand_addr[1] (obs_cand_addr_f[1*AW +: AW]),
        .\w_cand_addr[2] (obs_cand_addr_f[2*AW +: AW]),
        .\r_dir[0] (obs_dir_f[0*RQW +: RQW]), .\r_dir[1] (obs_dir_f[1*RQW +: RQW]),
        .\r_dir[2] (obs_dir_f[2*RQW +: RQW]), .\r_dir[3] (obs_dir_f[3*RQW +: RQW]),
        .\r_line[0] (obs_line_f[0*LINE_W +: LINE_W]), .\r_line[1] (obs_line_f[1*LINE_W +: LINE_W]),
        .\r_line[2] (obs_line_f[2*LINE_W +: LINE_W]), .\r_line[3] (obs_line_f[3*LINE_W +: LINE_W]),
        .\w_sni_head[0] (obs_sni_head_f[0 +: 2]), .\w_sni_head[1] (obs_sni_head_f[2 +: 2]),
        .\r_snq_cnt[0] (obs_snq_cnt_f[0 +: 3]), .\r_snq_cnt[1] (obs_snq_cnt_f[3 +: 3]),
        .\r_sni_cnt[0] (obs_sni_cnt_f[0 +: 2]), .\r_sni_cnt[1] (obs_sni_cnt_f[2 +: 2]),
        .w_absc_vld(obs_absc_vld), .w_absc_slot(obs_absc_slot), .r_abs_issued(obs_abs_issued), .w_absc_elig(obs_absc_elig),
        .r_w_sel(obs_w_sel), .r_w_slot(obs_w_slot), .r_wfly_line(obs_wfly_line),
        .r_rpl_vld(obs_rpl_vld), .r_mar_vld(obs_mar_vld),
        .\r_rpl_slot[0] (obs_rpl_slot_f[0 +: 2]), .\r_rpl_slot[1] (obs_rpl_slot_f[2 +: 2]),
        .\r_rpl_slot[2] (obs_rpl_slot_f[4 +: 2])
`ifdef NP3UP
        , .\w_sni_head[2] (obs_sni_head_f[4 +: 2]), .\w_cand_addr[3] (obs_cand_addr_f[3*AW +: AW])
        , .\r_snq_cnt[2] (obs_snq_cnt_f[6 +: 3]), .\r_sni_cnt[2] (obs_sni_cnt_f[4 +: 2])
        , .\r_rpl_slot[3] (obs_rpl_slot_f[6 +: 2])
`endif
`ifdef NP4
        , .\w_sni_head[3] (obs_sni_head_f[6 +: 2]), .\w_cand_addr[4] (obs_cand_addr_f[4*AW +: AW])
        , .\r_snq_cnt[3] (obs_snq_cnt_f[9 +: 3]), .\r_sni_cnt[3] (obs_sni_cnt_f[6 +: 2])
        , .\r_rpl_slot[4] (obs_rpl_slot_f[8 +: 2])
`endif
`ifdef P_L3D_LEM
        , .r_ior_slot(obs_ior_slot)
        , .\r_cr_left[0] (obs_crl_f[0*RQW +: RQW]), .\r_cr_left[1] (obs_crl_f[1*RQW +: RQW])
        , .\r_cr_left[2] (obs_crl_f[2*RQW +: RQW]), .\r_cr_left[3] (obs_crl_f[3*RQW +: RQW])
        , .\r_snq[0] (obs_snq_f[0 +: 2])
        , .\r_snq[1] (obs_snq_f[2 +: 2])
        , .\r_snq[2] (obs_snq_f[4 +: 2])
        , .\r_snq[3] (obs_snq_f[6 +: 2])
        , .\r_sni[0] (obs_sni_f[0 +: 2])
        , .\r_sni[1] (obs_sni_f[2 +: 2])
        , .\r_snq[4] (obs_snq_f[8 +: 2])
        , .\r_snq[5] (obs_snq_f[10 +: 2])
        , .\r_snq[6] (obs_snq_f[12 +: 2])
        , .\r_snq[7] (obs_snq_f[14 +: 2])
        , .\r_sni[2] (obs_sni_f[4 +: 2])
        , .\r_sni[3] (obs_sni_f[6 +: 2])
`ifdef NP3UP
        , .\r_snq[8] (obs_snq_f[16 +: 2])
        , .\r_snq[9] (obs_snq_f[18 +: 2])
        , .\r_snq[10] (obs_snq_f[20 +: 2])
        , .\r_snq[11] (obs_snq_f[22 +: 2])
        , .\r_sni[4] (obs_sni_f[8 +: 2])
        , .\r_sni[5] (obs_sni_f[10 +: 2])
`endif
`ifdef NP4
        , .\r_snq[12] (obs_snq_f[24 +: 2])
        , .\r_snq[13] (obs_snq_f[26 +: 2])
        , .\r_snq[14] (obs_snq_f[28 +: 2])
        , .\r_snq[15] (obs_snq_f[30 +: 2])
        , .\r_sni[6] (obs_sni_f[12 +: 2])
        , .\r_sni[7] (obs_sni_f[14 +: 2])
`endif
`endif
    );

    // ------------------------------------------------------------------
    // Handshakes
    // ------------------------------------------------------------------
    wire [NP-1:0] c_ar_hs = c_arvalid & c_arready;
    wire [NP-1:0] c_r_hs  = c_rvalid & c_rready;
    wire [NP-1:0] c_aw_hs = c_awvalid & c_awready;
    wire [NP-1:0] c_w_hs  = c_wvalid & c_wready;
    wire [NP-1:0] ac_hs   = s_acvalid & s_acready;
    wire [NP-1:0] cr_hs   = s_crvalid & s_crready;
    wire [NP-1:0] cd_hs   = s_cdvalid & s_cdready;
    wire [NP-1:0] req_vld = c_coh_req_valid;
    wire [NP-1:0] done_vld = c_coh_done_valid;
    wire [NP-1:0] cr_dt, cr_pd;
    generate
        for (genvar g = 0; g < NP; g = g + 1) begin : g_cr
            assign cr_dt[g] = s_crresp[g*5 + CR_DT];
            assign cr_pd[g] = s_crresp[g*5 + CR_PD];
        end
    endgenerate

    wire        mar_hs = mem_arvalid & mem_arready;
    wire        mr_hs  = mem_rvalid & mem_rready;
    wire        mw_hs  = mem_wvalid & mem_wready;
    wire        mb_hs  = mem_bvalid & mem_bready;
    wire [1:0]  mr_slot = mem_rid[1:0];

    wire        io_ar_hs = io_arvalid & io_arready;
    wire        io_r_hs  = io_rvalid & io_rready;
    wire        io_aw_hs = io_awvalid & io_awready;
    wire        io_w_hs  = io_wvalid & io_wready;

    function automatic [LINE_W-1:0] sl_line(input [1:0] s);
        sl_line = obs_line_f[s*LINE_W +: LINE_W];
    endfunction
    function automatic [RQW-1:0] sl_dir(input [1:0] s);
        sl_dir = obs_dir_f[s*RQW +: RQW];
    endfunction
    // an IO ReadOnce slot (the IO's, not its WriteUnique)
    function automatic f_io_ro(input [1:0] s);
        f_io_ro = (obs_dir_f[s*RQW +: RQW] == IO) && !obs_iow[s];
    endfunction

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
            as_rst_quiet: assume ((c_arvalid == 0) && (c_awvalid == 0) && (c_wvalid == 0)
                                  && (s_crvalid == 0) && (s_cdvalid == 0) && (c_coh_req_valid == 0)
                                  && (c_coh_done_valid == 0) && !mem_rvalid && !mem_bvalid
                                  && !io_arvalid && !io_awvalid && !io_wvalid);
        end
    end
    wire f_live = rst_n && (f_past_valid >= 2);

    integer d, p, q, s, k, i;
    reg f_dir_ok;
    integer f_ent;
    always @(*) begin
        f_dir_ok = 1'b1;
        for (s = 0; s < SLOTS; s = s + 1)
            if (obs_dir_f[s*RQW +: RQW] > NP) f_dir_ok = 1'b0;
        // a peer is never snooped for its own request: the slot at the head
        // of peer p's outstanding-snoop queue belongs to another requester
`ifdef P_L3D_LEM
        // over every queued and outstanding entry (the inductive form): the
        // slot is live and belongs to another requester
        for (p = 0; p < NP; p = p + 1) begin
            for (k = 0; k < 4; k = k + 1)
                if ((k < obs_snq_cnt_f[p*3 +: 3])
                    && (!dbg_slot_vld[obs_snq_f[(p*4+k)*2 +: 2]]
                        || (obs_dir_f[obs_snq_f[(p*4+k)*2 +: 2]*RQW +: RQW] == p))) f_dir_ok = 1'b0;
            for (k = 0; k < 2; k = k + 1)
                if ((k < obs_sni_cnt_f[p*2 +: 2])
                    && (!dbg_slot_vld[obs_sni_f[(p*2+k)*2 +: 2]]
                        || (obs_dir_f[obs_sni_f[(p*2+k)*2 +: 2]*RQW +: RQW] == p))) f_dir_ok = 1'b0;
        end
        // the CRs a slot is owed are exactly its queued + outstanding entries
        // (so a slot with an entry is not gathered, hence not freed)
        for (s = 0; s < SLOTS; s = s + 1) begin
            f_ent = 0;
            for (p = 0; p < NP; p = p + 1) begin
                for (k = 0; k < 4; k = k + 1)
                    if ((k < obs_snq_cnt_f[p*3 +: 3]) && (obs_snq_f[(p*4+k)*2 +: 2] == s)) f_ent = f_ent + 1;
                for (k = 0; k < 2; k = k + 1)
                    if ((k < obs_sni_cnt_f[p*2 +: 2]) && (obs_sni_f[(p*2+k)*2 +: 2] == s)) f_ent = f_ent + 1;
            end
            if (dbg_slot_vld[s] && (f_ent != obs_crl_f[s*RQW +: RQW])) f_dir_ok = 1'b0;
        end
        // the IO's slots: its read slot is the one r_ior_slot names while
        // r_ior_busy; a write slot still owed CRs is the one r_iow_slot names
        for (s = 0; s < SLOTS; s = s + 1)
            if (dbg_slot_vld[s] && (obs_dir_f[s*RQW +: RQW] == NP)) begin
                if (obs_iow[s]) begin
                    // (r_iow_slot_vld drops before the slot frees, after its gather)
                    if ((obs_crl_f[s*RQW +: RQW] != 0) && (!obs_iow_slot_vld || (obs_iow_slot != s))) f_dir_ok = 1'b0;
                end else begin
                    if (!obs_ior_busy || (obs_ior_slot != s)) f_dir_ok = 1'b0;
                end
            end
        // the IO write slot's register: it names a live IO write slot, only
        // while the IO write port is busy, and the write port carries that
        // slot's write only after its gather (r_cr_left never rises after the
        // grant), so the drop at its BRESP leaves no CR owed
        // an IO write on the write port holds the IO write port busy
        if ((obs_wstate != 2'd0) && (obs_w_sel == NP + 1) && !obs_iow_busy) f_dir_ok = 1'b0;
        if (obs_iow_slot_vld) begin
            if (!obs_iow_busy) f_dir_ok = 1'b0;
            if (obs_iow_done[obs_iow_slot]) f_dir_ok = 1'b0;
            if (!dbg_slot_vld[obs_iow_slot] || (obs_dir_f[obs_iow_slot*RQW +: RQW] != NP)
                || !obs_iow[obs_iow_slot]) f_dir_ok = 1'b0;
            if ((obs_wstate != 2'd0) && (obs_w_sel == NP + 1)
                && (obs_crl_f[obs_iow_slot*RQW +: RQW] != 0)) f_dir_ok = 1'b0;
        end
        // queue occupancy in range, and a slot at most once per peer
        for (p = 0; p < NP; p = p + 1) begin
            if ((obs_snq_cnt_f[p*3 +: 3] > 3'd4) || (obs_sni_cnt_f[p*2 +: 2] > 2'd2)) f_dir_ok = 1'b0;
            for (s = 0; s < SLOTS; s = s + 1) begin
                f_ent = 0;
                for (k = 0; k < 4; k = k + 1)
                    if ((k < obs_snq_cnt_f[p*3 +: 3]) && (obs_snq_f[(p*4+k)*2 +: 2] == s)) f_ent = f_ent + 1;
                for (k = 0; k < 2; k = k + 1)
                    if ((k < obs_sni_cnt_f[p*2 +: 2]) && (obs_sni_f[(p*2+k)*2 +: 2] == s)) f_ent = f_ent + 1;
                if (f_ent > 1) f_dir_ok = 1'b0;
            end
        end
`endif
    end

    // ------------------------------------------------------------------
    // Cache model (A-req / A-ar / A-done; the safety set), per cache d
    // ------------------------------------------------------------------
    reg [2:0]           q_cnt   [0:NP-1];
    reg [4*LINE_W-1:0]  q_line  [0:NP-1];
    reg [3:0]           q_nd    [0:NP-1];
    reg [7:0]           f_infl  [0:NP-1];
    reg [7:0]           f_last  [0:NP-1];
    reg [7:0]           f_mid   [0:NP-1];
    always @(posedge clk) begin
        if (!rst_n) begin
            for (d = 0; d < NP; d = d + 1) begin
                f_mid[d]  <= 8'd0;
                q_cnt[d]  <= 3'd0;
                q_line[d] <= '0;
                q_nd[d]   <= 4'd0;
                f_infl[d] <= 8'd0;
                f_last[d] <= 8'd0;
            end
        end else begin
            for (d = 0; d < NP; d = d + 1) begin
                if (c_ar_hs[d]) begin
                    q_line[d] <= {{LINE_W{1'b0}}, q_line[d][4*LINE_W-1:LINE_W]};
                    q_nd[d]   <= {1'b0, q_nd[d][3:1]};
                end
                if (req_vld[d] && !is_wr_pulse(p3(c_coh_req_type, d))) begin
                    for (k = 0; k < 4; k = k + 1) begin
                        if (k == (q_cnt[d] - (c_ar_hs[d] ? 1 : 0))) begin
                            q_line[d][k*LINE_W +: LINE_W] <= line_of(pa(c_coh_req_addr, d));
                            q_nd[d][k] <= is_nodata(p3(c_coh_req_type, d));
                        end
                    end
                    q_cnt[d] <= q_cnt[d] + 3'd1 - (c_ar_hs[d] ? 3'd1 : 3'd0);
                end else if (c_ar_hs[d]) begin
                    q_cnt[d] <= q_cnt[d] - 3'd1;
                end
                if (c_ar_hs[d]) f_infl[d][p3(c_arid, d)] <= 1'b1;
                if (c_r_hs[d] && c_rlast[d]) f_last[d][p3(c_rid, d)] <= 1'b1;
                // mid-fill (onyx ISSUE-006): a beat of the ID has landed and
                // its last has not -- the caches' commit window
                if (c_r_hs[d]) f_mid[d][p3(c_rid, d)] <= !c_rlast[d];
                if (done_vld[d]) begin
                    f_infl[d][p3(c_coh_done_id, d)] <= 1'b0;
                    f_last[d][p3(c_coh_done_id, d)] <= 1'b0;
                end
            end
        end
    end

    reg [NP-1:0]    ar_v_d, ar_r_d, aw_v_d, aw_r_d, w_v_d, w_r_d, w_last_d;
    reg [NP*3-1:0]  ar_id_d, aw_id_d;
    reg [NP*AW-1:0] ar_addr_d, aw_addr_d;
    reg [NP*8-1:0]  ar_len_d, aw_len_d;
    always @(posedge clk) begin
        ar_v_d <= c_arvalid;  ar_r_d <= c_arready;  ar_id_d <= c_arid;
        ar_addr_d <= c_araddr;  ar_len_d <= c_arlen;
        aw_v_d <= c_awvalid;  aw_r_d <= c_awready;  aw_id_d <= c_awid;
        aw_addr_d <= c_awaddr;  aw_len_d <= c_awlen;
        w_v_d <= c_wvalid;  w_r_d <= c_wready;  w_last_d <= c_wlast;
    end

    always @(posedge clk) begin
        if (f_live) begin
            for (d = 0; d < NP; d = d + 1) begin
                assume /* as_req_type */ (!req_vld[d]
                    || (p3(c_coh_req_type, d) == REQ_RNSD) || (p3(c_coh_req_type, d) == REQ_RU)
                    || (p3(c_coh_req_type, d) == REQ_CU)   || (p3(c_coh_req_type, d) == REQ_WB)
                    || (p3(c_coh_req_type, d) == REQ_WC));
                assume /* as_req_depth */ (!(req_vld[d] && !is_wr_pulse(p3(c_coh_req_type, d)))
                    || (q_cnt[d] < 3'd4) || c_ar_hs[d]);
                assume /* as_ar_head */ (!c_arvalid[d]
                    || ((q_cnt[d] != 3'd0)
                        && (line_of(pa(c_araddr, d)) == q_line[d][0 +: LINE_W])
                        && (p8(c_arlen, d) == (q_nd[d][0] ? 8'd0 : 8'd3))));
                assume /* as_ar_fresh */ (!c_arvalid[d] || !f_infl[d][p3(c_arid, d)]);
                assume /* as_ar_stable */ (!(ar_v_d[d] && !ar_r_d[d])
                    || (c_arvalid[d] && (p3(c_arid, d) == p3(ar_id_d, d))
                        && (pa(c_araddr, d) == pa(ar_addr_d, d))
                        && (p8(c_arlen, d) == p8(ar_len_d, d))));
                assume /* as_done */ (!done_vld[d]
                    || (f_infl[d][p3(c_coh_done_id, d)] && f_last[d][p3(c_coh_done_id, d)]));
                assume /* as_aw_stable */ (!(aw_v_d[d] && !aw_r_d[d])
                    || (c_awvalid[d] && (p3(c_awid, d) == p3(aw_id_d, d))
                        && (pa(c_awaddr, d) == pa(aw_addr_d, d))
                        && (p8(c_awlen, d) == p8(aw_len_d, d))));
                assume /* as_w_stable */ (!(w_v_d[d] && !w_r_d[d])
                    || (c_wvalid[d] && (c_wlast[d] == w_last_d[d])));
            end
        end
    end

    // ------------------------------------------------------------------
    // Snoop responder model (A-snoop; the safety set), per peer p
    // ------------------------------------------------------------------
    reg [1:0] sn_out  [0:NP-1];
    reg [7:0] sn_type [0:NP-1];   // 2 entries x ACSNOOP, head at [3:0]
    reg [2:0] cd_cnt  [0:NP-1];
    always @(posedge clk) begin
        if (!rst_n) begin
            for (p = 0; p < NP; p = p + 1) begin
                sn_out[p]  <= 2'd0;
                sn_type[p] <= 8'd0;
                cd_cnt[p]  <= 3'd0;
            end
        end else begin
            for (p = 0; p < NP; p = p + 1) begin
                if (cr_hs[p]) sn_type[p] <= {4'd0, sn_type[p][7:4]};
                if (ac_hs[p]) begin
                    if ((sn_out[p] - (cr_hs[p] ? 2'd1 : 2'd0)) == 2'd0)
                        sn_type[p][3:0] <= p4(s_acsnoop, p);
                    else
                        sn_type[p][7:4] <= p4(s_acsnoop, p);
                end
                sn_out[p] <= sn_out[p] + (ac_hs[p] ? 2'd1 : 2'd0) - (cr_hs[p] ? 2'd1 : 2'd0);
                if (cr_hs[p])      cd_cnt[p] <= 3'd0;
                else if (cd_hs[p]) cd_cnt[p] <= cd_cnt[p] + 3'd1;
            end
        end
    end

    reg [NP-1:0] cd_v_d, cd_r_d, cd_l_d;
    always @(posedge clk) begin
        cd_v_d <= s_cdvalid;  cd_r_d <= s_cdready;  cd_l_d <= s_cdlast;
    end

    reg [NP-1:0] f_supplying;
    always @(*) begin
        for (p = 0; p < NP; p = p + 1)
            f_supplying[p] = (sn_out[p] != 2'd0)
                             && (s_cdvalid[p] || (s_crvalid[p] && cr_dt[p]) || (cd_cnt[p] != 3'd0));
    end

    always @(posedge clk) begin
        if (f_live) begin
            for (p = 0; p < NP; p = p + 1) begin
                assume /* as_cr_outstanding */ (!s_crvalid[p] || (sn_out[p] != 2'd0));
                assume /* as_cd_outstanding */ (!s_cdvalid[p] || ((sn_out[p] != 2'd0) && (cd_cnt[p] < 3'd4)));
                assume /* as_cd_last */ (!s_cdvalid[p] || (s_cdlast[p] == (cd_cnt[p] == 3'd3)));
                // the CD-before-CR contract, both halves made exact (the
                // safety harnesses' form leaves two gaps the liveness run's
                // N=3 counterexamples used, recorded with the results):
                //  - a DT CR comes after the 4th CD beat is TRANSFERRED (it may
                //    share the CR's cycle only if it handshakes there; reading
                //    s_cdvalid lets the CR retire the snoop while its last beat
                //    is refused, and that beat is never written);
                //  - a non-DT CR carries no CD beat, not even in its own cycle
                //    (cd_cnt counts only the earlier beats, so a beat beside a
                //    non-DT CR slipped through: a data beat for a slot nobody
                //    supplied, and a second supplier for it after)
                assume /* as_cr_cd_pairing */ (!s_crvalid[p]
                    || (cr_dt[p] ? ((cd_cnt[p] == 3'd4) || ((cd_cnt[p] == 3'd3) && cd_hs[p]))
                                 : ((cd_cnt[p] == 3'd0) && !s_cdvalid[p])));
                // a refused CD beat is held (VALID until READY)
                assume /* as_cd_stable */ (!(cd_v_d[p] && !cd_r_d[p] && (sn_out[p] != 2'd0))
                    || (s_cdvalid[p] && (s_cdlast[p] == cd_l_d[p])));
                assume /* as_cr_pd_dt */ (!s_crvalid[p] || !cr_pd[p] || cr_dt[p]);
                assume /* as_cr_mi_nodt */ (!(s_crvalid[p] && (sn_type[p][3:0] == ACSNOOP_MAKE_INVALID))
                    || !cr_dt[p]);
                assume /* as_one_supplier */ (!((s_cdvalid[p] || (s_crvalid[p] && cr_dt[p])) && (sn_out[p] != 2'd0)
                                                && obs_dt[p2(obs_sni_head_f, p)]));
                for (q = 0; q < NP; q = q + 1)
                    if (q != p)
                        assume /* as_one_supplier_now */ (!((s_cdvalid[p] || (s_crvalid[p] && cr_dt[p]))
                                                            && (sn_out[p] != 2'd0) && f_supplying[q]
                                                            && (p2(obs_sni_head_f, p) == p2(obs_sni_head_f, q))));
            end
        end
    end

    // ------------------------------------------------------------------
    // IO master model (A-io; the safety set)
    // ------------------------------------------------------------------
    reg        f_io_wr;
    reg [1:0]  f_io_wlen;
    reg [1:0]  f_io_wbeats;
    reg        io_ar_v_d, io_ar_r_d, io_aw_v_d, io_aw_r_d, io_w_v_d, io_w_r_d, io_w_last_d;
    reg [2:0]  io_ar_id_d, io_aw_id_d;
    reg [AW-1:0] io_ar_addr_d, io_aw_addr_d;
    reg [7:0]  io_ar_len_d, io_aw_len_d;
    reg [1:0]  io_ar_dom_d, io_aw_dom_d;
    always @(posedge clk) begin
        if (!rst_n) begin
            f_io_wr <= 1'b0;  f_io_wlen <= 2'd0;  f_io_wbeats <= 2'd0;
        end else begin
            if (io_aw_hs) begin
                f_io_wr <= 1'b1;  f_io_wlen <= io_awlen[1:0];  f_io_wbeats <= 2'd0;
            end
            if (io_w_hs) begin
                f_io_wbeats <= f_io_wbeats + 2'd1;
                if (io_wlast) f_io_wr <= 1'b0;
            end
        end
        io_ar_v_d <= io_arvalid;  io_ar_r_d <= io_arready;  io_ar_id_d <= io_arid;
        io_ar_addr_d <= io_araddr;  io_ar_len_d <= io_arlen;  io_ar_dom_d <= io_ardomain;
        io_aw_v_d <= io_awvalid;  io_aw_r_d <= io_awready;  io_aw_id_d <= io_awid;
        io_aw_addr_d <= io_awaddr;  io_aw_len_d <= io_awlen;  io_aw_dom_d <= io_awdomain;
        io_w_v_d <= io_wvalid;  io_w_r_d <= io_wready;  io_w_last_d <= io_wlast;
    end

    always @(posedge clk) begin
        if (f_live) begin
            as_io_ar_shape: assume (!io_arvalid
                || ((io_arsize == 3'd2) && (io_arburst == 2'b01) && (io_arlen <= 8'd3)
                    && ({1'b0, io_araddr[OFF_W-1:2]} + io_arlen[2:0] <= 3'd3)
                    && (io_arsnoop == 4'h0)));
            as_io_aw_shape: assume (!io_awvalid
                || ((io_awsize == 3'd2) && (io_awburst == 2'b01) && (io_awlen <= 8'd3)
                    && ({1'b0, io_awaddr[OFF_W-1:2]} + io_awlen[2:0] <= 3'd3)
                    && (io_awsnoop <= 3'd1)));
            as_io_ar_stable: assume (!(io_ar_v_d && !io_ar_r_d)
                || (io_arvalid && (io_arid == io_ar_id_d) && (io_araddr == io_ar_addr_d)
                    && (io_arlen == io_ar_len_d) && (io_ardomain == io_ar_dom_d)));
            as_io_aw_stable: assume (!(io_aw_v_d && !io_aw_r_d)
                || (io_awvalid && (io_awid == io_aw_id_d) && (io_awaddr == io_aw_addr_d)
                    && (io_awlen == io_aw_len_d) && (io_awdomain == io_aw_dom_d)));
            as_io_w_stable: assume (!(io_w_v_d && !io_w_r_d) || (io_wvalid && (io_wlast == io_w_last_d)));
            as_io_w_after_aw: assume (!io_wvalid || f_io_wr);
            as_io_w_last: assume (!io_wvalid || (io_wlast == (f_io_wbeats == f_io_wlen)));
        end
    end

    // ------------------------------------------------------------------
    // Memory model (A-mem; the safety set) + F-mem's in-order return: the
    // reads issued, in AR order (slot ids, head at [1:0])
    // ------------------------------------------------------------------
    reg [3:0] mo;
    reg [7:0] mbeat;
    reg [7:0] mlen;
    reg       wo;
    reg [7:0] mq;          // 4 x slot id, head at [1:0]
    reg [2:0] mq_cnt;
    reg       mr_v_d, mr_r_d, mr_last_d;
    reg [2:0] mr_id_d;
    reg [31:0] mr_data_d;
    reg [1:0] mr_resp_d;
    wire      mr_done = mr_hs && mem_rlast;
    // F-mem-ilv: other reads' beats taken while read s is outstanding
`ifndef K_ILV
`define K_ILV 8
`endif
    localparam integer K_ILV = `K_ILV;
    reg [4:0] f_movt [0:SLOTS-1];
    always @(posedge clk) begin
        if (!rst_n) begin
            for (s = 0; s < SLOTS; s = s + 1) f_movt[s] <= 5'd0;
        end else begin
            for (s = 0; s < SLOTS; s = s + 1)
                if (!mo[s] || (mr_hs && (mr_slot == s))) f_movt[s] <= 5'd0;
                else if (mr_hs && (f_movt[s] != 5'h1F)) f_movt[s] <= f_movt[s] + 5'd1;
        end
    end
    always @(posedge clk) begin
        if (!rst_n) begin
            mo <= 4'd0;  mbeat <= 8'd0;  mlen <= 8'd0;  wo <= 1'b0;
            mq <= 8'd0;  mq_cnt <= 3'd0;
        end else begin
            if (mar_hs) begin
                mo[mem_arid[1:0]] <= 1'b1;
                mbeat[mem_arid[1:0]*2 +: 2] <= 2'd0;
                mlen[mem_arid[1:0]*2 +: 2] <= mem_arlen[1:0];
            end
            if (mr_hs) begin
                mbeat[mr_slot*2 +: 2] <= mbeat[mr_slot*2 +: 2] + 2'd1;
                if (mem_rlast) mo[mr_slot] <= 1'b0;
            end
            if (mw_hs && mem_wlast) wo <= 1'b1;
            if (mb_hs) wo <= 1'b0;
            // the AR-order queue: pop the finished head, push the new AR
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
            as_mr_last: assume (!mem_rvalid || (mem_rlast == (mbeat[mr_slot*2 +: 2] == mlen[mr_slot*2 +: 2])));
            as_mr_stable: assume (!(mr_v_d && !mr_r_d)
                || (mem_rvalid && (mem_rid == mr_id_d) && (mem_rdata == mr_data_d)
                    && (mem_rresp == mr_resp_d) && (mem_rlast == mr_last_d)));
            as_mb_outstanding: assume (!mem_bvalid || wo);
            // F-mem: in AR order (a narrowing of A-mem's free interleave)
`ifndef F_MEM_ILV
            as_mr_inorder: assume (!mem_rvalid || ((mq_cnt != 3'd0) && (mr_slot == mq[1:0])));
`else
            // F-mem-ilv: bursts may interleave, but an outstanding read is
            // overtaken by at most K_ILV beats of other reads.  Only
            // handshakes count, so a stalled memory R (a held beat) never
            // makes a trace inadmissible: a deadlock stays reachable.
            for (s = 0; s < SLOTS; s = s + 1)
                assume /* as_mr_ilv_fair */ (f_movt[s] < K_ILV);
`endif
        end
    end

    // ------------------------------------------------------------------
    // Fairness layer (F-*), every wait bounded by E.  Each counter counts
    // consecutive cycles of the wait; the assumption forbids the E+1-th.
    // ------------------------------------------------------------------
    // per cache: AR after arready, rready, W beats after the AW, bready;
    // the W model (owed after the AW, WLAST on the 4th)
    reg [2:0] f_arw  [0:NP-1];
    reg [2:0] f_rrs  [0:NP-1];
    reg [2:0] f_cwg  [0:NP-1];
    reg [2:0] f_cbs  [0:NP-1];
    reg       f_cwo  [0:NP-1];
    reg [1:0] f_cwb  [0:NP-1];
    reg [15:0] f_rt  [0:NP-1];   // per ID: cycles since its last beat without a retire (2 bits each)
    always @(posedge clk) begin
        if (!rst_n) begin
            for (d = 0; d < NP; d = d + 1) begin
                f_arw[d] <= 3'd0;  f_rrs[d] <= 3'd0;  f_cwg[d] <= 3'd0;  f_cbs[d] <= 3'd0;
                f_cwo[d] <= 1'b0;  f_cwb[d] <= 2'd0;  f_rt[d] <= 16'd0;
            end
        end else begin
            for (d = 0; d < NP; d = d + 1) begin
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
                                          && !(done_vld[d] && (p3(c_coh_done_id, d) == i)))
                                         ? f_rt[d][i*2 +: 2] + (f_rt[d][i*2 +: 2] != 2'h3) : 2'd0;
            end
        end
    end

    // overdue retires per cache (F-done)
    reg [NP*8-1:0] f_od;   // port d's overdue IDs at [d*8 +: 8]
    always @(*) begin
        for (d = 0; d < NP; d = d + 1)
            for (i = 0; i < 8; i = i + 1)
                f_od[d*8 + i] = f_infl[d][i] && f_last[d][i] && (f_rt[d][i*2 +: 2] >= E);
    end

    // per peer: AC acceptance, responder idle (F-snoop)
    reg [2:0] f_acs [0:NP-1];
    reg [2:0] f_sng [0:NP-1];
    always @(posedge clk) begin
        if (!rst_n) begin
            for (p = 0; p < NP; p = p + 1) begin
                f_acs[p] <= 3'd0;  f_sng[p] <= 3'd0;
            end
        end else begin
            for (p = 0; p < NP; p = p + 1) begin
                f_acs[p] <= (s_acvalid[p] && !s_acready[p]) ? f_acs[p] + (f_acs[p] != 3'h7) : 3'd0;
                f_sng[p] <= ((sn_out[p] != 2'd0) && !s_cdvalid[p] && !s_crvalid[p])
                            ? f_sng[p] + (f_sng[p] != 3'h7) : 3'd0;
            end
        end
    end

    // memory and IO
    reg [2:0] f_mars, f_maws, f_mws, f_mrg, f_mbg, f_iorr, f_iobr, f_iowg;
    always @(posedge clk) begin
        if (!rst_n) begin
            f_mars <= 3'd0;  f_maws <= 3'd0;  f_mws <= 3'd0;  f_mrg <= 3'd0;  f_mbg <= 3'd0;
            f_iorr <= 3'd0;  f_iobr <= 3'd0;  f_iowg <= 3'd0;
        end else begin
            f_mars <= (mem_arvalid && !mem_arready) ? f_mars + (f_mars != 3'h7) : 3'd0;
            f_maws <= (mem_awvalid && !mem_awready) ? f_maws + (f_maws != 3'h7) : 3'd0;
            f_mws  <= (mem_wvalid && !mem_wready)   ? f_mws  + (f_mws  != 3'h7) : 3'd0;
            f_mrg  <= ((mq_cnt != 3'd0) && !mem_rvalid) ? f_mrg + (f_mrg != 3'h7) : 3'd0;
            f_mbg  <= (wo && !mem_bvalid)            ? f_mbg  + (f_mbg  != 3'h7) : 3'd0;
            f_iorr <= (io_rvalid && !io_rready)      ? f_iorr + (f_iorr != 3'h7) : 3'd0;
            f_iobr <= (io_bvalid && !io_bready)      ? f_iobr + (f_iobr != 3'h7) : 3'd0;
            f_iowg <= (f_io_wr && !io_wvalid)        ? f_iowg + (f_iowg != 3'h7) : 3'd0;
        end
    end

    // first presentation of a cache AW (not one held from the cycle before)
    wire [NP-1:0] f_aw_first = c_awvalid & ~(aw_v_d & ~aw_r_d);
    // A-wb-coh's IO-read case: cache d has first-presented a write-back to
    // the line of IO read slot s since the slot's grant ([s*NP + d])
    reg  [SLOTS*NP-1:0] f_rowb;
    always @(posedge clk) begin
        if (!rst_n) f_rowb <= '0;
        else begin
            for (s = 0; s < SLOTS; s = s + 1)
                for (d = 0; d < NP; d = d + 1) begin
                    if (dbg_grant && (dbg_grant_slot == s))
                        f_rowb[s*NP + d] <= 1'b0;
                    else if (f_aw_first[d] && dbg_slot_vld[s] && f_io_ro(s)
                             && (line_of(pa(c_awaddr, d)) == sl_line(s)))
                        f_rowb[s*NP + d] <= 1'b1;
                end
        end
    end
    // a cache write in flight: AW taken, BRESP not yet (A-one-wr)
    reg  [NP-1:0] f_cwout;
    always @(posedge clk) begin
        if (!rst_n) f_cwout <= '0;
        else        f_cwout <= (f_cwout | c_aw_hs) & ~(c_bvalid & c_bready);
    end

    always @(posedge clk) begin
        if (f_live) begin
            for (d = 0; d < NP; d = d + 1) begin
                assume /* as_f_ar */ (!c_arready[d] || c_arvalid[d] || (f_arw[d] < E));
                assume /* as_f_rr */ (!c_rvalid[d] || c_rready[d] || (f_rrs[d] < E));
`ifdef A_ONE_WR
                assume /* as_one_wr */ (!(f_aw_first[d] && f_cwout[d]));
`endif
                assume /* as_f_wb_len */ (!c_awvalid[d] || (p8(c_awlen, d) == 8'd3));
                assume /* as_f_w_aw */ (!c_wvalid[d] || f_cwo[d]);
                assume /* as_f_w_last */ (!c_wvalid[d] || (c_wlast[d] == (f_cwb[d] == 2'd3)));
                assume /* as_f_w_gap */ (!f_cwo[d] || c_wvalid[d] || (f_cwg[d] < E));
                assume /* as_f_br */ (!c_bvalid[d] || c_bready[d] || (f_cbs[d] < E));
                assume /* as_f_done */ ((f_od[d*8 +: 8] == 8'd0)
                                    || (done_vld[d] && f_od[d*8 + p3(c_coh_done_id, d)]));
                // A-wb-coh (MESI): see the header
                for (s = 0; s < SLOTS; s = s + 1)
                    assume /* as_wb_coh_ro */ (!(f_aw_first[d] && dbg_slot_vld[s] && f_io_ro(s)
                                                 && f_rowb[s*NP + d]
                                                 && (line_of(pa(c_awaddr, d)) == sl_line(s))));
                for (s = 0; s < SLOTS; s = s + 1)
                    assume /* as_wb_coh */ (!(f_aw_first[d] && dbg_slot_vld[s] && obs_gathered[s]
                                         && !((sl_dir(s) == d) && obs_rack[s]) && !f_io_ro(s)
                                         && (line_of(pa(c_awaddr, d)) == sl_line(s))));
            end
            for (p = 0; p < NP; p = p + 1) begin
`ifdef F_CW
                // F-cw (onyx ISSUE-006): the caches' commit window.  amber
                // TASK-009 / jet / jet-prime grant no snoop from a fill's
                // first landed beat to its last, so while port p is
                // mid-fill its responder may refuse AC and withhold CD/CR
                // without bound; outside the window F-ac / F-snoop as before
                assume /* as_f_ac */ (!s_acvalid[p] || s_acready[p] || (f_acs[p] < E) || (|f_mid[p]));
                assume /* as_f_snoop */ ((sn_out[p] == 2'd0) || s_cdvalid[p] || s_crvalid[p] || (f_sng[p] < E) || (|f_mid[p]));
`else
                assume /* as_f_ac */ (!s_acvalid[p] || s_acready[p] || (f_acs[p] < E));
                assume /* as_f_snoop */ ((sn_out[p] == 2'd0) || s_cdvalid[p] || s_crvalid[p] || (f_sng[p] < E));
`endif
            end
            as_f_mar:  assume (!mem_arvalid || mem_arready || (f_mars < E));
            as_f_maw:  assume (!mem_awvalid || mem_awready || (f_maws < E));
            as_f_mw:   assume (!mem_wvalid || mem_wready || (f_mws < E));
            as_f_mr:   assume ((mq_cnt == 3'd0) || mem_rvalid || (f_mrg < E));
            as_f_mb:   assume (!wo || mem_bvalid || (f_mbg < E));
            as_f_iorr: assume (!io_rvalid || io_rready || (f_iorr < E));
            as_f_iobr: assume (!io_bvalid || io_bready || (f_iobr < E));
            as_f_iow:  assume (!f_io_wr || io_wvalid || (f_iowg < E));
            // A-io-nsh: see the header
            for (s = 0; s < SLOTS; s = s + 1)
                assume /* as_io_nsh */ (!(io_awvalid && !(io_aw_v_d && !io_aw_r_d)
                                     && !(io_awdomain[0] ^ io_awdomain[1])
                                     && dbg_slot_vld[s]
                                     && (line_of(io_awaddr) == sl_line(s))));
        end
    end

    // =========================================================================
    // Liveness: the wait counters
    // =========================================================================
    // a cache's request candidate (the onyx_ccu w_cand_vld term): its
    // pending-queue head, else the live allocating pulse
    wire [NP-1:0] f_cand;
    wire [NP-1:0] f_gnt;
    generate
        for (genvar g = 0; g < NP; g = g + 1) begin : g_cand
            assign f_cand[g] = dbg_pend_vld[g]
                               | (c_coh_req_valid[g] & !is_wr_pulse(c_coh_req_type[g*3 +: 3]));
            assign f_gnt[g]  = dbg_grant && (dbg_grant_dir == g);
        end
    endgenerate

    reg [7:0] f_l1   [0:NP-1];     // L1: cache d's candidate waiting for its grant
    reg [7:0] f_l4   [0:NP-1];     // L4: cache d's AW waiting for its handshake
    reg [7:0] f_age  [0:SLOTS-1];  // L2 / L3: cycles since the slot's grant
    reg [3:0] f_cdst [0:NP-1];     // L3: peer p's CD beat refused
    reg [7:0] f_l1io, f_l4io;      // L1 / L4: the IO's AR / AW waiting
    always @(posedge clk) begin
        if (!rst_n) begin
            for (d = 0; d < NP; d = d + 1) begin
                f_l1[d] <= 8'd0;  f_l4[d] <= 8'd0;  f_cdst[d] <= 4'd0;
            end
            for (s = 0; s < SLOTS; s = s + 1) f_age[s] <= 8'd0;
            f_l1io <= 8'd0;  f_l4io <= 8'd0;
        end else begin
            for (d = 0; d < NP; d = d + 1) begin
                f_l1[d]   <= (f_cand[d] && !f_gnt[d]) ? f_l1[d] + (f_l1[d] != 8'hFF) : 8'd0;
                f_l4[d]   <= (c_awvalid[d] && !c_awready[d]) ? f_l4[d] + (f_l4[d] != 8'hFF) : 8'd0;
                f_cdst[d] <= (s_cdvalid[d] && !s_cdready[d] && (sn_out[d] != 2'd0))
                             ? f_cdst[d] + (f_cdst[d] != 4'hF) : 4'd0;
            end
            for (s = 0; s < SLOTS; s = s + 1) begin
                if (dbg_grant && (dbg_grant_slot == s)) f_age[s] <= 8'd1;
                else if (dbg_slot_vld[s])               f_age[s] <= f_age[s] + (f_age[s] != 8'hFF);
                else                                    f_age[s] <= 8'd0;
            end
            f_l1io <= (io_arvalid && !io_arready) ? f_l1io + (f_l1io != 8'hFF) : 8'd0;
            f_l4io <= (io_awvalid && !io_awready) ? f_l4io + (f_l4io != 8'hFF) : 8'd0;
        end
    end

    // =========================================================================
    // Bounds of the stage and e2e properties (derived; see the "Bounds"
    // block for T_AC / T_SN / T_W / T_R / D_B3).  The asserted value is the
    // derived one + ~20 % (B = D + (D+4)/5) unless marked exact.
    // =========================================================================
    // L4.rr -- a write-back AW that stays a write-port candidate (presented
    // and not held: no younger yield, no gather / absorption hold) is
    // accepted within: the burst in flight (<= T_W - 1), at most NW-1
    // candidates ahead of it in the round-robin (a candidate's rank only
    // improves while it stays one: each selection is of a candidate ahead
    // of it), each a full burst T_W, then its own IDLE select + AW (2+E).
    localparam integer D_L4RR  = NW * T_W + 2 + E;
    localparam integer B_L4RR  = D_L4RR + (D_L4RR + 4) / 5;
    // the three slot picks' overtake bounds (onyx BUG-007 / BUG-008, the
    // hybrid pick, T = SLOT_PICK_T): lowest-first by default; the turn-holder
    // (first eligible at/after the pick's pointer) is forced once T takes
    // went elsewhere; the pointer advances past the turn-holder only when it
    // is taken.  A continuously eligible slot is overtaken at most
    // (T+1)*(SLOTS-1) times -- the rds-rtl-review's exhaustive model of the
    // pick (worst case reached exactly; the memory AR's held AR does not
    // raise it).  The RTL header's (T+1)*SLOTS - 1, and a first draft here,
    // are upper bounds: they count a final T overtakes that cannot follow
    // the SLOTS-1 advances in full.  Counted per CONTINUOUS ELIGIBILITY with
    // the RTL's own notion of a take: the absorption selected (count resets
    // when w_absc_elig[s] falls -- an old write-back on the line), the
    // replay LOADED (eligibility only falls on its load), the memory AR
    // handshaken (resets through the BUG-002 hold).  No margin.  Tightness
    // (T=1, N=2): the absorption count reaches the bound (step 55; T=2:
    // step 83); the memory-AR and replay counts reach bound-1 (5, at E=4,
    // steps 21 / 24) and the bound itself is unreached to depth 90 -- so
    // for those two picks the bound is sound but not shown exact.
    // T = `LIVE_T must equal the flat's SLOT_PICK_T.  The properties are
    // parametric in T and are checked at T = 1 and 2 only; the shipped
    // default T = 64 gives 195 at SLOTS = 4, past any BMC depth here.
    // Counters are 8 bits, saturating at 255 > 195.
    localparam integer T_PICK    = `LIVE_T;
    localparam integer B_OVT_ABS = (T_PICK + 1) * (SLOTS - 1);   // max overtakes allowed
    localparam integer B_OVT_RPL = (T_PICK + 1) * (SLOTS - 1);
    localparam integer B_OVT_MAR = (T_PICK + 1) * (SLOTS - 1);
    // L2.mar -- a slot whose memory AR is due (AR taken, data, no DT, every
    // AC accepted, not issued) presents and hands it over within: the
    // write-port bursts to its own line (w_wfly, BUG-002's hold).  While the
    // slot gathers every write-back to the line is held; once gathered the
    // coherence assumptions leave the writes FIRST presented before (the
    // burst in flight, the NP caches' drains, the IO's one write) and, for an
    // IO read slot only, one write-back per cache after (ReadOnce leaves an
    // Exclusive holder free to store and evict once): 2*NP+2 bursts of T_W.
    // Then the hybrid AR pick (BUG-007) passes it over at most B_OVT_MAR
    // times per continuous-eligibility interval, each <= 1+E, + 1 for the
    // handshake.  (History: NP+1 missed the IO's earlier write; NP+2 missed
    // the IO-read case's post-gather write-backs -- ap_mard_bursts N=2
    // step 34, an IO read slot whose line both caches wrote back twice.)
    localparam integer D_L2MAR = (2 * NP + 2) * T_W + (B_OVT_MAR + 1) * (1 + E) + 1;
    localparam integer B_L2MAR = D_L2MAR + (D_L2MAR + 4) / 5;
    // L2.mr -- a memory beat for a slot whose gather is complete (forward
    // or drop) waits at most for one replay line to the same requester:
    // a replay that took priority (onyx BUG-006, r_rpl_prio: it lost a
    // cycle to memory) goes out whole, FB beats at 1+E; the next replay
    // can take priority only after it too has lost a cycle to memory, so
    // the two do not chain.  Plus the requester's rready stall (E): FB*(1+E)
    // + E -- 4 at E = 0.  EXACT, no margin.  (Before BUG-006 memory always
    // won: 0 at E = 0.)
    localparam integer D_L2MR  = FB * (1 + E) + E;
    // L2.rpl -- a slot due its replay (gathered, AR taken, DT or no-data,
    // not an IO write, not yet replayed) has its last replay beat taken
    // within (onyx BUG-006, the K-burst rule, K = RPL_PRIO_BURSTS = 4 in the
    // flat): a loaded replay yields to its requester's memory stream for the
    // rest of the burst running when it loaded (that burst never counts)
    // plus K whole bursts (each counted at its RLAST once its first beat was
    // taken while the replay waited); r_rpl_prio then arms and the replay
    // goes out whole -- per line (K+1) bursts of FB beats + its own FB beats
    // = (K+2)*FB beats at 1+E; at most B_OVT_RPL other slots' lines ahead
    // of it in the engine (the hybrid pick, BUG-008) plus its own, + the
    // engine's pick and the done flag (2).  (Under the pure rotation it was
    // SLOTS lines: 98 at K = 4, E = 0.)  (The K=1 rule gave
    // SLOTS*2*FB*(1+E)+2 = 34; before BUG-006 the wait was unbounded --
    // finding F3.)
    localparam integer K_RPL   = `LIVE_K;  // the flat's RPL_PRIO_BURSTS (Makefile --param; 4 ships)
    localparam integer D_L2RPL = (B_OVT_RPL + 1) * (K_RPL + 2) * FB * (1 + E) + 2;
    localparam integer B_L2RPL = D_L2RPL + (D_L2RPL + 4) / 5;
    // L2.abs -- a gathered PassDirty slot's absorption lands (BRESP) within
    // (onyx BUG-007's hybrid absorption pick: a due absorption is
    // overtaken by at most B_OVT_ABS others): the burst in flight, then for
    // itself and each absorption ahead of it (<= B_OVT_ABS+1) a write-port
    // turn of at most NW selections, plus the old write-backs its line waits
    // for (<= NP, each at most NW selections): (1 + (B_OVT_ABS+1)*NW +
    // NP*NW) bursts of T_W, + 1 for the done flag -- far past an affordable BMC
    // depth, so L2.abs is CLAIMED by its decomposition: ap_l2_absrr (the
    // current candidate is selected within the L4.rr bound) + ap_l2_absovt
    // (<= B_OVT_ABS overtakes) + L4.rr / L4.yield (the old write-backs).
    // (History: 2*NW bursts under-counted the absorptions queued ahead;
    // before BUG-007 their number was unbounded -- finding F6.)
    localparam integer D_L2ABS = (1 + (B_OVT_ABS + 1) * NW + NP * NW) * T_W + 1;
    localparam integer B_L2ABS = D_L2ABS + (D_L2ABS + 4) / 5;
    // L2.rplline -- a LOADED replay (r_rpl_vld) goes out within the rest of
    // the memory burst running when it loaded + K whole bursts + its own FB
    // beats, at 1+E each, + its done flag: (K+2)*FB*(1+E) + 1 -- 25 at K=4,
    // E=0.  With ap_l2_rplovt (<= B_OVT_RPL lines ahead under BUG-008's
    // hybrid pick) it composes to D_L2RPL.
    localparam integer D_L2RPLLINE = (K_RPL + 2) * FB * (1 + E) + 1;
    localparam integer B_L2RPLLINE = D_L2RPLLINE + (D_L2RPLLINE + 4) / 5;
    // L1b -- the same-line age order (onyx BUG-004, per-entry ages with the
    // IO read and the IO write as separate entries, NA = NP + 2): a waiting
    // candidate defers to every same-line entry first presented before it
    // and every later one defers to it, so it is overtaken on its line at
    // most once by each entry presented before it -- and an overtaking entry
    // that presents again is younger.  Per entry kind (EXACT, no margin):
    //   cache: the other NP-1 caches + the IO read + the IO write = NP+1
    //          overtakes; asserted < B_L1B = NP+2;
    //   IO read: the NP caches (the IO write cannot pass it: the IO's
    //          candidate is its read whenever both are presented) = NP;
    //   IO write: the NP caches = NP, its own IO reads EXCLUDED -- by design
    //          the IO read never defers to its own write (cover
    //          cp_l1b_iow_own records whether that can repeat).
    // Candidates and grants are computed here from the ports, independent
    // of the RTL's age table, so a mutant that drops an entry's age cannot
    // empty the property.  (Pre-fix: N overtakes for a cache, the bound
    // that F1 broke; the IO had one entry.)
    localparam integer B_L1B   = NP + 2;
    localparam integer B_L1B_IO = NP + 1;
    // e2e (composition of the stages; far past any affordable BMC depth at
    // this geometry -- recorded, not claimed): a slot's lifetime is its
    // gather, its memory AR, the in-order memory draining up to SLOTS
    // reads of FB beats (each beat 2+2E with a replay beat ahead), its
    // absorption and its retire (2+E).
    localparam integer D_B2    = D_B3 + D_L2MAR + SLOTS * FB * (2 + 2 * E) + D_L2ABS + 2 + E;
    localparam integer B2      = D_B2 + (D_B2 + 4) / 5;
    // a write-back AW: one gather hold on its line, that slot's absorption
    // (if the AW is not old), one older same-line write-back ahead, its own
    // round-robin
    localparam integer D_B4    = D_B3 + D_L2ABS + 2 * D_L4RR;
    localparam integer B4      = D_B4 + (D_B4 + 4) / 5;

    // ---- stage counters
    reg [7:0] f_l4c  [0:NP-1];       // L4.rr: a candidate AW waiting
    reg [3:0] f_byp  [0:NP-1];       // L1b: same-line overtakes in one wait
    reg [3:0] f_bypr, f_bypw, f_bypw_own;  // ... of the IO read / IO write (and by its own reads)
    // the IO's two candidates (onyx w_io_rd_cand / w_io_wr_cand) and grants
    wire f_io_rd_cand = io_arvalid && !obs_ior_busy;
    wire f_io_wr_cand = io_awvalid && (io_awdomain[0] ^ io_awdomain[1]) && !obs_iow_busy;
    wire f_gnt_io     = dbg_grant && (dbg_grant_dir == IO);
    wire f_gnt_iord   = f_gnt_io && f_io_rd_cand;
    wire f_gnt_iowr   = f_gnt_io && !f_io_rd_cand;
    wire f_gl_rd      = dbg_grant && (line_of(dbg_grant_addr) == line_of(io_araddr));
    wire f_gl_wr      = dbg_grant && (line_of(dbg_grant_addr) == line_of(io_awaddr));
    reg [7:0] f_mar  [0:SLOTS-1];    // L2.mar
    reg [7:0] f_rpl  [0:SLOTS-1];    // L2.rpl
    reg [7:0] f_abs  [0:SLOTS-1];    // L2.abs
    reg [3:0] f_mr;                  // L2.mr
    wire [SLOTS-1:0] f_mar_due, f_rpl_due, f_abs_due;
    generate
        for (genvar g = 0; g < SLOTS; g = g + 1) begin : g_due
            assign f_mar_due[g] = dbg_slot_vld[g] && obs_ar_taken[g] && !obs_nodata[g]
                                  && !obs_mem_issued[g] && !obs_dt[g] && obs_ac_all[g];
            assign f_rpl_due[g] = dbg_slot_vld[g] && obs_gathered[g] && obs_ar_taken[g]
                                  && (obs_dt[g] || obs_nodata[g]) && !obs_iow[g] && !obs_rpl_done[g];
            assign f_abs_due[g] = dbg_slot_vld[g] && obs_gathered[g] && obs_pd[g] && !obs_abs_done[g];
        end
    endgenerate
    wire f_mr_due = mem_rvalid && (obs_gathered[mr_slot] || obs_dt[mr_slot]);
    always @(posedge clk) begin
        if (!rst_n) begin
            for (d = 0; d < NP; d = d + 1) begin
                f_l4c[d] <= 8'd0;  f_byp[d] <= 4'd0;
                f_bypr <= 4'd0;  f_bypw <= 4'd0;  f_bypw_own <= 4'd0;
            end
            for (s = 0; s < SLOTS; s = s + 1) begin
                f_mar[s] <= 8'd0;  f_rpl[s] <= 8'd0;  f_abs[s] <= 8'd0;
            end
            f_mr <= 4'd0;
        end else begin
            for (d = 0; d < NP; d = d + 1) begin
                f_l4c[d] <= (c_awvalid[d] && !obs_wb_blocked[d] && !c_awready[d])
                            ? f_l4c[d] + (f_l4c[d] != 8'hFF) : 8'd0;
                if (!f_cand[d] || f_gnt[d])
                    f_byp[d] <= 4'd0;
                else if (dbg_grant && (line_of(dbg_grant_addr) == line_of(obs_cand_addr_f[d*AW +: AW]))
                         && (f_byp[d] != 4'hF))
                    f_byp[d] <= f_byp[d] + 4'd1;
            end
            // the IO entries' same-line overtakes in one wait
            if (!f_io_rd_cand || f_gnt_iord)               f_bypr <= 4'd0;
            else if (f_gl_rd && (f_bypr != 4'hF))          f_bypr <= f_bypr + 4'd1;
            if (!f_io_wr_cand || f_gnt_iowr)               f_bypw <= 4'd0;
            else if (f_gl_wr && !f_gnt_iord && (f_bypw != 4'hF)) f_bypw <= f_bypw + 4'd1;
            if (!f_io_wr_cand || f_gnt_iowr)               f_bypw_own <= 4'd0;
            else if (f_gl_wr && f_gnt_iord && (f_bypw_own != 4'hF)) f_bypw_own <= f_bypw_own + 4'd1;
            for (s = 0; s < SLOTS; s = s + 1) begin
                f_mar[s] <= (f_mar_due[s] && !(mar_hs && (mem_arid[1:0] == s)))
                            ? f_mar[s] + (f_mar[s] != 8'hFF) : 8'd0;
                f_rpl[s] <= f_rpl_due[s] ? f_rpl[s] + (f_rpl[s] != 8'hFF) : 8'd0;
                f_abs[s] <= f_abs_due[s] ? f_abs[s] + (f_abs[s] != 8'hFF) : 8'd0;
            end
            f_mr <= (f_mr_due && !mem_rready) ? f_mr + (f_mr != 4'hF) : 4'd0;
        end
    end

    // =========================================================================
    // Assertions (groups selected per sby task)
    // =========================================================================
    // violation / witness vectors (bit = the slot or port), asserted zero
    // once each so a counterexample names the offender
    reg [SLOTS-1:0] v_l3, v_l2mar, v_l2rpl, v_l2abs, v_l2slot;
    reg [SLOTS-1:0] w_l3, w_l2mar, w_l2rpl, w_l2abs;
    reg [NP-1:0]    v_l3cd, v_l1b, v_l4y, v_l4rr, v_l4aw;
    reg [NP-1:0]    w_cd, w_byp1, w_byp2, w_l4rr, w_l4y, w_l4old, w_l4blk;
    // per port: a same-line presented write-back of another port that is
    // not itself yielding
    reg [NP-1:0] f_ytgt;
    always @(*) begin
        for (d = 0; d < NP; d = d + 1) begin
            f_ytgt[d] = 1'b0;
            for (q = 0; q < NP; q = q + 1)
                if ((q != d) && c_awvalid[q] && !obs_aw_younger[q]
                    && (c_awaddr[q*AW + OFF_W +: LINE_W] == c_awaddr[d*AW + OFF_W +: LINE_W]))
                    f_ytgt[d] = 1'b1;
        end
    end

    always @(*) begin
        for (s = 0; s < SLOTS; s = s + 1) begin
            v_l3[s]     = dbg_slot_vld[s] && !obs_gathered[s] && (f_age[s] >= B3);
            v_l2mar[s]  = (f_mar[s] >= B_L2MAR);
            v_l2rpl[s]  = (f_rpl[s] >= B_L2RPL);
            v_l2abs[s]  = (f_abs[s] >= B_L2ABS);
            v_l2slot[s] = dbg_slot_vld[s] && (f_age[s] >= B2);
            w_l3[s]     = dbg_slot_vld[s] && !obs_gathered[s] && (f_age[s] > 8'd12);
            w_l2mar[s]  = (f_mar[s] > 8'd3);
            w_l2rpl[s]  = (f_rpl[s] > FB + 1);
            w_l2abs[s]  = (f_abs[s] > T_W);
        end
        for (d = 0; d < NP; d = d + 1) begin
            v_l3cd[d]  = (f_cdst[d] >= B_CD);
            v_l1b[d]   = (f_byp[d] >= B_L1B);
            v_l4y[d]   = c_awvalid[d] && obs_aw_younger[d] && !f_ytgt[d];
            v_l4rr[d]  = (f_l4c[d] >= B_L4RR);
            v_l4aw[d]  = (f_l4[d] >= B4);
            w_cd[d]    = (f_cdst[d] != 4'd0);
            w_byp1[d]  = (f_byp[d] == 4'd1);
            w_byp2[d]  = (f_byp[d] == 4'd2);
            w_l4rr[d]  = (f_l4c[d] > T_W);
            w_l4y[d]   = c_awvalid[d] && obs_aw_younger[d];
            w_l4old[d] = c_awvalid[d] && obs_aw_old[d];
            w_l4blk[d] = c_awvalid[d] && obs_wb_blocked[d] && (f_l4[d] > 8'd8);
        end
    end

    // Lemma (per group): no wait counter exceeds the cycles since time 0.
    // Trivially inductive (a counter steps by at most one a cycle, the time
    // counter by exactly one); it hands the solver the arithmetic the
    // bounded properties would otherwise refute by counting below step
    // 2 + B (handbook formal note, "a round bound costs the solver more than
    // a derived one").  smtbmc assumes it at the earlier steps.  Per group,
    // so a task's model carries only its own counters.
    // L3d / L2.absrr support
    reg [NP-1:0] v_l3d_acv, v_l3d_crr, v_l3d_cnt;
    always @(*) begin
        for (p = 0; p < NP; p = p + 1) begin
            v_l3d_acv[p] = (obs_snq_cnt_f[p*3 +: 3] != 3'd0) && (obs_sni_cnt_f[p*2 +: 2] < 2'd2) && !s_acvalid[p];
            v_l3d_crr[p] = (sn_out[p] != 2'd0) && !s_crready[p];
            v_l3d_cnt[p] = (sn_out[p] != obs_sni_cnt_f[p*2 +: 2]);
        end
    end
    // f_absrr: cycles the CURRENT absorption candidate (one slot: the pick is
    // the lowest due slot) has waited -- restarts when the candidate slot
    // changes (a lower slot became due, or this one was selected).
    // f_absovt[s]: absorptions of OTHER slots selected while slot s's own is
    // due (gathered, PassDirty, not issued) -- the lowest-index pick's
    // fairness: at most SLOTS-1 if no slot can overtake twice.
    reg [7:0] f_absrr;
    reg [1:0] f_absc_slot_d;
    reg       f_absc_vld_d;
    reg [7:0] f_absovt [0:SLOTS-1];
    wire [SLOTS-1:0] f_abs_due_s = dbg_slot_vld & obs_gathered & obs_pd & ~obs_abs_issued;
    // an absorption selection: the write FSM leaves IDLE for AW with the
    // absorption selected (r_w_slot names its slot) -- counted per selection,
    // so a slot absorbed twice counts twice
    reg  [1:0]       f_wstate_d;
    wire             f_abs_go  = (obs_wstate == 2'd1) && (f_wstate_d == 2'd0) && (obs_w_sel == NP);
    wire [SLOTS-1:0] f_abs_sel = f_abs_go ? (4'd1 << obs_w_slot) : 4'd0;
    always @(posedge clk) begin
        if (!rst_n) begin
            f_absrr <= 8'd0;  f_absc_slot_d <= 2'd0;  f_absc_vld_d <= 1'b0;  f_wstate_d <= 2'd0;
            for (s = 0; s < SLOTS; s = s + 1) f_absovt[s] <= 8'd0;
        end else begin
            f_absc_slot_d <= obs_absc_slot;  f_absc_vld_d <= obs_absc_vld;  f_wstate_d <= obs_wstate;
            f_absrr <= (obs_absc_vld && (!f_absc_vld_d || (obs_absc_slot == f_absc_slot_d)))
                       ? f_absrr + (f_absrr != 8'hFF) : (obs_absc_vld ? 8'd1 : 8'd0);
            for (s = 0; s < SLOTS; s = s + 1)
                // per continuous eligibility (an old write-back on the line
                // makes the slot ineligible and restarts the count)
                if (!obs_absc_elig[s])  f_absovt[s] <= 8'd0;
                else if (((f_abs_sel & ~(4'd1 << s)) != 0) && (f_absovt[s] != 8'hFF))
                    f_absovt[s] <= f_absovt[s] + 8'd1;
        end
    end
    reg [SLOTS-1:0] v_absovt;
    always @(*) for (s = 0; s < SLOTS; s = s + 1) v_absovt[s] = (f_absovt[s] > B_OVT_ABS);
    // replay and memory-AR overtakes: LOADS of OTHER slots' replays by the
    // same requester's engine while slot s's replay is due (r_rpl_vld rising,
    // r_rpl_slot naming the slot); memory AR handshakes of OTHER slots while
    // slot s's AR is eligible
    reg [7:0] f_rplovt [0:SLOTS-1];
    reg [7:0] f_marovt [0:SLOTS-1];
    reg [NRQ-1:0] f_rpl_vld_d;
    reg [SLOTS-1:0] f_rpl_fin;   // slot q's replay was LOADED this cycle (by its requester's engine)
    always @(*) begin
        f_rpl_fin = '0;
        for (d = 0; d < NRQ; d = d + 1)
            if (obs_rpl_vld[d] && !f_rpl_vld_d[d]) f_rpl_fin[obs_rpl_slot_f[d*2 +: 2]] = 1'b1;
    end
    always @(posedge clk) begin
        if (!rst_n) begin
            f_rpl_vld_d <= '0;
            for (s = 0; s < SLOTS; s = s + 1) begin f_rplovt[s] <= 8'd0; f_marovt[s] <= 8'd0; end
        end else begin
            f_rpl_vld_d <= obs_rpl_vld;
            for (s = 0; s < SLOTS; s = s + 1) begin
                if (!f_rpl_due[s]) f_rplovt[s] <= 8'd0;
                else begin
                    for (q = 0; q < SLOTS; q = q + 1)
                        if ((q != s) && f_rpl_fin[q] && (obs_dir_f[q*RQW +: RQW] == obs_dir_f[s*RQW +: RQW])
                            && (f_rplovt[s] != 8'hFF))
                            f_rplovt[s] <= f_rplovt[s] + 8'd1;
                end
                // PER CONTINUOUS-ELIGIBILITY INTERVAL (the rds-rtl-review's
                // point): the AR's eligibility toggles through the BUG-002
                // write-in-flight hold, and each hold restarts the rotation's
                // lap, so the count restarts whenever slot s is held by a
                // write burst to its own line.  Within one interval the
                // rotating pick overtakes s at most SLOTS-1 times; the number
                // of intervals is bounded by ap_mard_bursts (<= 2*NP+2 bursts to
                // the line while due, so <= 2*NP+3 intervals), giving at most
                // (2*NP+3)*(SLOTS-1) overtakes over the whole wait.
                if (!f_mar_due[s] || ((obs_wstate != 2'd0) && (obs_wfly_line == sl_line(s))))
                    f_marovt[s] <= 8'd0;
                else if (mar_hs && (mem_arid[1:0] != s) && (f_marovt[s] != 8'hFF))
                    f_marovt[s] <= f_marovt[s] + 8'd1;
            end
        end
    end
    reg [SLOTS-1:0] v_rplovt, v_marovt;
    always @(*) for (s = 0; s < SLOTS; s = s + 1) begin
        v_rplovt[s] = (f_rplovt[s] > B_OVT_RPL);
        v_marovt[s] = (f_marovt[s] > B_OVT_MAR);
    end
    // L2.rplline: cycles each requester's LOADED replay has been loaded
    reg [7:0] f_rline [0:NRQ-1];
    // L2.mard: d1 -- a due AR not held by a burst to its own line, with no
    // AR already held, is presented this cycle; d3 -- the write port's
    // consecutive non-IDLE cycles (one burst is AW 1+E, FB W beats, B: at
    // most T_W-1); d4 -- per slot, write bursts SELECTED to its line while
    // its AR is due (at most 2*NP+2: see D_L2MAR -- the drains and the IO's
    // write first presented before, the burst in flight, and for an IO read
    // slot one write-back per cache after)
    reg [SLOTS-1:0] f_mar_free;
    reg [7:0] f_wbusy;
    reg [3:0] f_mbur [0:SLOTS-1];
    reg [1:0] f_wst_d2;
    always @(*) for (s = 0; s < SLOTS; s = s + 1)
        f_mar_free[s] = f_mar_due[s] && !((obs_wstate != 2'd0) && (obs_wfly_line == sl_line(s)));
    always @(posedge clk) begin
        if (!rst_n) begin
            f_wbusy <= 8'd0;  f_wst_d2 <= 2'd0;
            for (d = 0; d < NRQ; d = d + 1) f_rline[d] <= 8'd0;
            for (s = 0; s < SLOTS; s = s + 1) f_mbur[s] <= 4'd0;
        end else begin
            for (d = 0; d < NRQ; d = d + 1)
                f_rline[d] <= obs_rpl_vld[d] ? f_rline[d] + (f_rline[d] != 8'hFF) : 8'd0;
            f_wbusy  <= (obs_wstate != 2'd0) ? f_wbusy + (f_wbusy != 8'hFF) : 8'd0;
            f_wst_d2 <= obs_wstate;
            for (s = 0; s < SLOTS; s = s + 1)
                if (!f_mar_due[s]) f_mbur[s] <= 4'd0;
                else if ((obs_wstate == 2'd1) && (f_wst_d2 == 2'd0) && (obs_wfly_line == sl_line(s))
                         && (f_mbur[s] != 4'hF))
                    f_mbur[s] <= f_mbur[s] + 4'd1;
        end
    end
    reg [NRQ-1:0]   v_rline;
    reg [SLOTS-1:0] v_mard_pres, v_mbur;
    always @(*) begin
        for (d = 0; d < NRQ; d = d + 1) v_rline[d] = (f_rline[d] >= B_L2RPLLINE);
        for (s = 0; s < SLOTS; s = s + 1) begin
            v_mard_pres[s] = f_mar_free[s] && !obs_mar_vld && !mem_arvalid;
            v_mbur[s]      = (f_mbur[s] >= 2 * NP + 3);
        end
    end
    reg f_lem_ok;
    always @(*) begin
        f_lem_ok = 1'b1;
`ifdef P_L3D
        for (d = 0; d < NP; d = d + 1)    f_lem_ok = f_lem_ok && (f_cdst[d] <= f_past_valid);
`endif
`ifdef P_L3
        for (s = 0; s < SLOTS; s = s + 1) f_lem_ok = f_lem_ok && (f_age[s] <= f_past_valid);
        for (d = 0; d < NP; d = d + 1)    f_lem_ok = f_lem_ok && (f_cdst[d] <= f_past_valid);
`endif
`ifdef P_L2
`define P_L2_ANY
`endif
`ifdef P_L2_MAR
`define P_L2_ANY
`endif
`ifdef P_L2_RPL
`define P_L2_ANY
`endif
`ifdef P_L2_ABS
`define P_L2_ANY
`endif
`ifdef P_L2_ANY
        f_lem_ok = f_lem_ok && (f_mr <= f_past_valid);
        for (s = 0; s < SLOTS; s = s + 1)
            f_lem_ok = f_lem_ok && (f_mar[s] <= f_past_valid) && (f_rpl[s] <= f_past_valid)
                       && (f_abs[s] <= f_past_valid);
`endif
`ifdef P_L4
        for (d = 0; d < NP; d = d + 1)    f_lem_ok = f_lem_ok && (f_l4c[d] <= f_past_valid);
`endif
`ifdef P_L4RR
        for (d = 0; d < NP; d = d + 1)    f_lem_ok = f_lem_ok && (f_l4c[d] <= f_past_valid);
`endif
`ifdef P_L2ABSRR
        f_lem_ok = f_lem_ok && (f_absrr <= f_past_valid);
`endif
`ifdef P_L2RPLLINE
        for (d = 0; d < NRQ; d = d + 1) f_lem_ok = f_lem_ok && (f_rline[d] <= f_past_valid);
`endif
`ifdef P_L2MARD
        f_lem_ok = f_lem_ok && (f_wbusy <= f_past_valid);
`endif
`ifdef P_E2E
        for (s = 0; s < SLOTS; s = s + 1) f_lem_ok = f_lem_ok && (f_age[s] <= f_past_valid);
        for (d = 0; d < NP; d = d + 1)    f_lem_ok = f_lem_ok && (f_l4[d] <= f_past_valid);
`endif
    end
    always @(posedge clk) begin
        if (f_live) ap_lemma_time: assert (f_lem_ok);
    end

    always @(posedge clk) begin
        if (f_live) begin
`ifdef P_L3
            // L3: every slot's gather completes within B3 of its grant
            ap_l3_gather: assert (v_l3 == 0);
            // L3: a CD beat is refused at most SIG cycles in a row (the
            // per-buffer round-robin over its writers) -- EXACT
            ap_l3_cd:     assert (v_l3cd == 0);
`endif
`ifdef P_L1B
            // L1b: fair rotation per line -- EXACT
            ap_l1b_overtake: assert (v_l1b == 0);
            ap_l1b_io_rd:    assert (f_bypr < B_L1B_IO);
            ap_l1b_io_wr:    assert (f_bypw < B_L1B_IO);
`endif
`ifdef P_L4
            // L4: deadlock freedom of the younger-same-line yield, as safety:
            // a yielding write-back always has a same-line write-back to
            // yield TO that is not itself yielding (two that yield to each
            // other stay presented and blocked forever: AXI cannot withdraw
            // an AW -- finding F2, the pre-BUG-005 re-armed yield flag)
            ap_l4_yield:  assert (v_l4y == 0);
`endif
`ifdef P_L4
`define P_L4RR_ON
`endif
`ifdef P_L4RR
`define P_L4RR_ON
`endif
`ifdef P_L4RR_ON
            ap_l4_rr:     assert (v_l4rr == 0);
`endif
`ifdef P_L2
`define P_L2_MAR
`define P_L2_RPL
`define P_L2_ABS
`endif
`ifdef P_L2_MAR
            ap_l2_mar:    assert (v_l2mar == 0);
            ap_l2_mr:     assert (f_mr <= D_L2MR);
`endif
`ifdef P_L2_RPL
            ap_l2_rpl:    assert (v_l2rpl == 0);
`endif
`ifdef P_L2_ABS
            ap_l2_abs:    assert (v_l2abs == 0);
`endif
`ifdef P_L3D
            // L3 decomposed (the gather bound's DUT obligations; the rest of
            // the B3 arithmetic is the environment's T_AC / T_SN and the
            // queue's FIFO order, with ap_snq_count / ap_peer_shadow from the
            // safety units):
            // G1: a peer with a queued AC and fewer than SNOOP_INFLIGHT (2)
            //     outstanding presents it (no wait at all);
            ap_l3d_acv:   assert (v_l3d_acv == 0);
            // G2: a CR is accepted whenever a snoop is outstanding at the peer;
            ap_l3d_crr:   assert (v_l3d_crr == 0);
            // lemma (strengthens G2 for k-induction): the responder model's
            // outstanding count is the DUT's r_sni_cnt
            ap_l3d_cnt:   assert (v_l3d_cnt == 0);
            // G3: a CD beat is refused at most SIG cycles in a row (= ap_l3_cd)
            ap_l3d_cd:    assert (v_l3cd == 0);
`ifdef P_L3D_LEM
            // lemmas (strengthen G3 for k-induction; no new claim): every
            // slot's requester index names a real requester (< NP+1); every
            // slot in a peer's AC or outstanding-snoop queue is live, belongs
            // to another requester, and appears once; a slot's CRs owed equal
            // its queue entries; the IO's read slot is r_ior_slot; the IO
            // write slot register names a live, undelivered IO write slot
            // while the IO write port is busy, and an IO write on the write
            // port holds the port busy and, for that slot, follows its gather
            ap_l3d_dir:   assert (f_dir_ok);
`endif
`endif
`ifdef P_L2RPLLINE
            // L2.rpl decomposed: a loaded replay completes within D_L2RPLLINE
            ap_l2_rplline: assert (v_rline == 0);
`endif
`ifdef P_L2MARD
            // L2.mar decomposed (d2 is ap_l2_marovt, task prove_l2ovt / MAR)
            ap_mard_pres:  assert (v_mard_pres == 0);
            ap_mard_wbusy: assert (f_wbusy < T_W);
            ap_mard_bursts: assert (v_mbur == 0);
`endif
`ifdef P_L2ABSRR
            // L2.abs decomposed: the absorption, while it stays a write-port
            // candidate, is selected within the L4.rr bound (the same round-
            // robin argument as a cache write-back: NW*T_W + 2 + E); the old
            // write-backs it waits for are cache candidates (L4.rr, L4.yield)
            ap_l2_absrr:  assert (f_absrr < B_L4RR);
`endif
`ifdef P_L2OVT
            // the three lowest-index-first picks (absorption, a requester's
            // replay, the memory AR) let no slot be overtaken by more than
            // the SLOTS-1 others while it is due -- an overtake count above
            // that means a lower slot came back for a second turn, the
            // pattern that starves the higher slot without bound (EXACT)
`define P_OVT_ABS
`define P_OVT_RPL
`define P_OVT_MAR
`endif
`ifdef P_OVT_ABS
            ap_l2_absovt: assert (v_absovt == 0);
`endif
`ifdef P_OVT_RPL
            ap_l2_rplovt: assert (v_rplovt == 0);
`endif
`ifdef P_OVT_MAR
            // d2 of L2.mar (onyx BUG-007's hybrid AR pick).  History: on the
            // lowest-index pick it failed at N=2/3/4 step 16 -- a lower slot
            // re-due after its short lifetime won an IDLE window -- without
            // starving the slot (issued 7 cycles after due).
            ap_l2_marovt: assert (v_marovt == 0);
`endif
`ifdef P_E2E
            ap_l2_slot:   assert (v_l2slot == 0);
            ap_l4_aw:     assert (v_l4aw == 0);
`endif
        end
    end

    // =========================================================================
    // Covers: every antecedent is reached and every tolerated wait occurs
    // (per slot / port where the index matters)
    // =========================================================================
`ifdef P_COVER
    always @(posedge clk) begin
        if (f_live) begin
            cp_l3_wait:       cover (|w_l3);
            cp_l3_wait_s3:    cover (w_l3[3]);          // the table full, the last slot gathering
            cp_l3_cd_refused: cover (|w_cd);
            cp_l2_mar_wait:   cover (|w_l2mar);
            cp_l2_rpl_wait:   cover (|w_l2rpl);
            cp_l2_abs_wait:   cover (|w_l2abs);
            cp_l2_mr:         cover (f_mr_due);
            cp_l1b_overtake1: cover (|w_byp1);
            cp_l1b_overtake2: cover (|w_byp2);
            // L1 starvation keeps accumulating: six same-line overtakes of
            // one waiting request (the L1b counterexample's period repeated)
            // the L1b bounds are tight: a cache overtaken NP+1 times, the IO
            // write NP times, in one wait; and whether the IO write can be
            // overtaken by its own reads more than once (the exemption)
            cp_l1b_max:       cover ((f_byp[0] == NP + 1) || (f_byp[1] == NP + 1));
            cp_l1b_iow_max:   cover (f_bypw == NP);
            cp_l1b_iow_own:   cover (f_bypw_own >= 4'd2);
            // the memory-AR overtake count within one eligibility interval:
            // does it reach 2 and SLOTS-1 (the bound) at all?
            cp_marovt2:       cover ((f_marovt[0] >= 4'd2) || (f_marovt[1] >= 4'd2) || (f_marovt[2] >= 4'd2) || (f_marovt[3] >= 4'd2));
`ifdef P_COVER_OVT
            // the overtake bounds are tight: each pick's count reaches its bound
            // (only at small T -- the T=1 / T=2 cover units define this; at T=64
            // the bound, 195, is past any cover depth)
            cp_marovt_max:    cover ((f_marovt[0] >= B_OVT_MAR) || (f_marovt[1] >= B_OVT_MAR) || (f_marovt[2] >= B_OVT_MAR) || (f_marovt[3] >= B_OVT_MAR));
            cp_absovt_max:    cover ((f_absovt[0] >= B_OVT_ABS) || (f_absovt[1] >= B_OVT_ABS) || (f_absovt[2] >= B_OVT_ABS) || (f_absovt[3] >= B_OVT_ABS));
            cp_rplovt_max:    cover ((f_rplovt[0] >= B_OVT_RPL) || (f_rplovt[1] >= B_OVT_RPL) || (f_rplovt[2] >= B_OVT_RPL) || (f_rplovt[3] >= B_OVT_RPL));
`endif
            // tightness witness for L4.rr: a candidate AW waits >= 3/4 of
            // the derived bound D_L4RR
            cp_l4_rr_deep:    cover ((f_l4c[0] >= (3 * D_L4RR) / 4) || (f_l4c[1] >= (3 * D_L4RR) / 4));
            cp_l4_rr_wait:    cover (|w_l4rr);
            cp_l4_younger:    cover (|w_l4y);
            cp_l4_old:        cover (|w_l4old);
            cp_l4_blocked:    cover (|w_l4blk);
            cp_io_ar_wait:    cover (f_l1io > 8'd8);
            cp_io_aw_wait:    cover (f_l4io > 8'd8);
        end
    end
`endif

    // ------------------------------------------------------------------
    // MF (onyx ISSUE-006, the fabric half of N3 liveness): a cache that is
    // mid-fill gets its fill's next beat within B_MF cycles.  With F_CW the
    // responder of a mid-fill cache answers nothing, so MF is what bounds
    // the commit window: if MF holds, F-cw collapses to F-snoop with E' =
    // E + the window, and the L-bounds above apply at E'.  A counterexample
    // is a deadlock: onyx holds the fill's beats behind a snoop answer the
    // cache cannot give.  F_MEM_ILV lifts F-mem's in-order narrowing (AXI
    // lets memory interleave read bursts across IDs).
    // ------------------------------------------------------------------
`ifndef B_MF
`define B_MF 16
`endif
`ifdef P_MF
    localparam int B_MF = `B_MF;
    reg [6:0] f_mfw [0:NP-1];
    reg [NP-1:0] w_mf_hs;
    always @(*) begin
        for (d = 0; d < NP; d = d + 1)
            w_mf_hs[d] = c_r_hs[d] && f_mid[d][p3(c_rid, d)];
    end
    always @(posedge clk) begin
        if (!rst_n) begin
            for (d = 0; d < NP; d = d + 1) f_mfw[d] <= 7'd0;
        end else begin
            for (d = 0; d < NP; d = d + 1)
                f_mfw[d] <= ((|f_mid[d]) && !w_mf_hs[d])
                            ? f_mfw[d] + (f_mfw[d] != 7'h7F) : 7'd0;
        end
    end
    always @(posedge clk) begin
        if (f_live) begin
            for (d = 0; d < NP; d = d + 1)
                assert /* ap_mf_beat */ (f_mfw[d] < B_MF);
        end
    end
    always @(posedge clk) begin
        if (f_live) begin
            // non-vacuity: a mid-fill cache with a snoop outstanding that
            // it is withholding (the F-cw case), and a mid-fill wait
            cp_mf_cw:   cover ((|f_mid[0]) && (sn_out[0] != 2'd0) && !s_crvalid[0] && (f_sng[0] > E));
            cp_mf_wait: cover ((f_mfw[0] >= 7'd4) || (f_mfw[1] >= 7'd4));
`ifdef F_MEM_ILV
            // the memory really interleaves: a read overtaken by two beats
            cp_mf_ilv:  cover ((f_movt[0] >= 5'd2) || (f_movt[1] >= 5'd2) || (f_movt[2] >= 5'd2) || (f_movt[3] >= 5'd2));
`endif
        end
    end
`endif

endmodule

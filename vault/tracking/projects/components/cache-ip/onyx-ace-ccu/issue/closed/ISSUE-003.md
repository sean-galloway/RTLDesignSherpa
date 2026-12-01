# ISSUE-003: the gather bound G3 (a CD beat refused at most SIG cycles) is BMC-clean but not proven

**Priority:** P3
**Status:** CLOSED 2026-12-01 -- G3 proven by k-induction at N = 2, 3, 4 with three IO write-port lemmas; no RTL change; the three-IO-slot state is unreachable
**Owner:** TBD
**Filed:** 2026-11-30 (onyx TASK-001, the closing formal run)

## Observed

The liveness units (`formal/onyx/onyx_ccu{,_n3,_n4}_live`, task
`prove_l3d`) split the gather's end-to-end bound into G1, G2 and G3:
- G1: a queued AC is presented.
- G2: a CR is accepted while a snoop is out.
- G3: a CD beat is refused at most SIG cycles in a row (`ap_l3d_cd`).

G1, G2 and the count lemma are proven unbounded by k-induction (k = 12)
at N = 2, 3 and 4. G3 is not proven. All results are on onyx_ccu.sv md5
cd5fdea7:
- **BMC (boolector):** no failure through steps 34 / 21 / 20 at
  N = 2 / 3 / 4, in 28 h; stopped with no exit code.
- **k-induction, k = 16:** rc=4 at every N. The induction step fails from
  an unreachable state; the base case is clean to 16.
- **k-induction with strengthening lemmas** (scratch copy only, not in
  the wrapper): still rc=4. The remaining counterexample has
  `r_iow_slot_vld` dropping while the IO write slot still owes a CR.
- **abc pdr:** no verdict in 18 h.
- **Mutant:** with the CD pointer frozen, G3 fails at step 8, so the
  property can fail.

## The open question

Can three IO-owned slots owe CRs at the same time? If they can, three
writers share the IO's single snoop-data buffer and G3's SIG = 1 bound
breaks at N = 3. A cover for that state was still unreached through
step 19 at N = 3 when it was stopped. That does not rule it out.

## To resolve

Settle the question first, with a deeper cover or an invariant on the IO
write slot's CR bookkeeping. The invariant would also be the missing
lemma for the k-induction. The outcome is one of:
- an RTL bug, if the state is reachable;
- a proven G3, if the invariant holds.

## Closed (2026-12-01)

G3 is proven by k-induction (k = 16) at N = 2, 3 and 4, in 44 s, 135 s
and 367 s, all rc=0. The proof uses the committed wrapper with
`-DP_L3D_LEM` in the `prove_l3d` task. There is no RTL change.

The earlier strengthening attempt was missing three facts about the IO
write port. Each is checked as part of `ap_l3d_dir`:

1. While `r_iow_slot_vld` is set, `r_iow_slot` names a live IO write slot
   whose `r_iow_done` is low, and `r_iow_busy` is set.
   - The induction counterexample started from a stale `r_iow_done`, which
     freed the slot early. The RTL clears that flag at every grant.
2. An IO write on the write port (`r_wstate != IDLE`, `r_w_sel == W_IO`)
   implies `r_iow_busy`.
   - The second counterexample had an IO write in flight while the IO port
     showed not busy.
3. If that write belongs to the slot, the slot's `r_cr_left` is 0.
   - `w_io_w_slot` selects the slot's write only once the slot is
     gathered, and `r_cr_left` never rises after the grant.
   - So `r_iow_slot_vld` can only drop, at that write's BRESP, after every
     CR is in. That is the step the agent's counterexample needed to
     break.

**Answer to the open question.** At any moment at most two IO-owned slots
are ungathered: the IO read slot (`r_ior_busy`) and the IO write slot
(`r_iow_slot_vld`).
- The harness allows one supplier per slot.
- The CD beats arrive before the CR, so a supplier is mid-CD only on an
  ungathered slot.

So at most two peers write the IO's buffer, and the per-beat round-robin
(`r_cd_rr`) refuses a beat at most once. SIG = 1 holds at every N; the
state with three IO-owned slots owing CRs cannot occur.

**The proof can still fail.** On the committed harness with the lemmas,
the frozen-CD-pointer mutant fails `ap_l3d_cd` at step 8 (rc=2, 234 s).

**Cost.** Each proof run took under 7 minutes. The 28 h of BMC and 18 h of
pdr before this were the wrong tool for an induction gap, and were not
needed.

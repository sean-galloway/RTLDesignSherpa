# ISSUE-003: the gather bound G3 (a CD beat refused at most SIG cycles) is BMC-clean but not proven

**Priority:** P3
**Status:** open (filed 2026-11-30)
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

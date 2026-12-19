# ISSUE-001: the MSHR, victim and write-response time bounds (PRD criterion 3, T6) are not yet proven

**Priority:** P2
**Status:** closed (2026-12-18, the Micro Architect): all three bounds proven in `formal/basalt/basalt_top_bounds`
**Owner:** TBD

Filed 2026-12-02 from basalt TASK-001 step 4 (`formal/basalt/basalt_top`).

## What is missing

PRD criterion 3 asks for a write's `BRESP` bounded with `s_axi_rready`
unconstrained (T6), and bounded MSHR retire and victim drain with derived
bounds. Step 4 proves the overtake bound (`ap_park_ovt`) and the memory-R
side of T6 (`ap_mem_r_why`, `ap_mem_r_free`), but not these three.

## Why BMC does not reach them

Each bound needs fairness on memory (ready and response delays bounded by
some `E`) and on upstream W: a pass write holds the victim sequencer for
its upstream W beats (a recorded v1 limit), so a victim's drain waits on
upstream W. Even with every delay at its smallest, a victim's path is an
8-beat copy, up to 8 beats of a pass write ahead of it, its AW, 8 W beats
and B, and the bound must cover the MSHR that waits on it. That is longer
than the depth the harness's BMC reaches per property group in its time
box at this geometry (the step 4 record has the depths), and a bound
property checked below its bound proves nothing.

`s_axi_rready` unconstrained is only safe for pass reads of at most 8
beats (MAS 2.8, "What waits on what"): a longer pass read with upstream R
stalled holds memory R, so a fill behind it and a write to its line wait
without bound. The harness shows it (`cp_long_pass_hold`, and
`ap_mem_r_free` carries the limit explicitly); the bound properties must
state the same limit.

## Ways forward

- k-induction (sby `prove` mode) on one bound at a time, with the
  strengthening invariants the counterexamples ask for, in a data-free
  harness (the data shadows are irrelevant to the bounds).
- A shorter victim path for the proof only: `VICTIM_DEPTH 1` already; an
  upstream W fairness bound of 1 and memory `E = 1` minimise the bound.
- Or close it by measurement instead: the rig sweeps' per-transaction
  latency histograms (step 6) give the observed tails.

## Progress (2026-12-12): write-response bound, partly proven

A data-free harness, `formal/basalt/basalt_top_bounds`, uses the same flat as `basalt_top` (md5 a7e5cd97). Its sby header holds every run, the derivation of N with file:line references, and the mutants. All proofs are k-induction (smtbmc bitwuzla, depth 4), run together with every basalt_top helper invariant.

Environment (BOUND section):
- Upstream reads are at most 8 beats (the MAS 2.8 limit).
- Upstream W and BREADY are fair with bound 1.
- Memory is fair with E = 1, and R and B come back in AR and AW order. In-order R and B is a restriction beyond plain fairness.
- The environment is not vacuous: cp_b is reached at step 13 and cp_b_lat at step 20.

**Proven, unbounded:**
- **The reduction (b_red).** If P1 holds (the oldest write's own service time is at most T1), every write's BRESP is within N = 3·T1 − 2. Proven at T1 = 100, where N = 298 passes and N = 297 fails the induction. The argument does not depend on T1 while the 9-bit counters do not saturate.
- **P1's post-verdict stages for a pass write (b_tail).** W_ISSUE ≤ 10, M1 ≤ 5, a memory W beat at least every 3 cycles with at most 24 beats (M2 ≤ 75), M3 ≤ 7, and W_B ≤ 4. That is about 101 cycles in all. Each stage is asserted; the sum is not.
- **Strengthening invariants S1 to S10a,** each proven: W order, queue equivalence, skid ready equals not full, and W beat accounting through the skid.

**Open: P1 itself.** It needs:
1. A stage-composition invariant.
2. Stage bounds for W_ARR (the hit-job fence, the copy-out follow, the write port against fills) and for W_LOOK / W_WALK (MSHR-retire and victim-drain time-to-go, the other two bounds in this issue).
3. A bound on lookup re-blocking. **This is the real risk.** `cp_ws_relost` is reached at step 17: a read wins the lookup race against a waiting write, allocates in that write's set, and the write gets WAIT again. Only reads and the read-slot turn can keep winning that race. Whether the number of WAIT rounds is bounded at all is a design question for the Micro Architect, and it should be answered before more invariant work is done.

With one WAIT round, T1 is about 350 and N about 1048 by hand. That is beyond the 9-bit counters, so no single N is proven yet.

Mutants:
- Killed: BVALID withheld in lookup cycles (ab_lb fails at step 17), and the pass write's W withheld in compare cycles (ab_lm_gap fails at step 23).
- Not killed, because the bound has slack or the case is not reached within depth 24: W_B tightened to 3, the B handoff one cycle late, and the held hit event waiting out the compare cycle.
- W_ISSUE and M1 are not mutation-checked.

## Ruling (2026-12-14)

The Micro Architect chose option (a): a guard in the RTL so a write that has been sent back to WAIT wins the next lookup, which bounds lookup re-blocking at one round. Then P1 is provable: T1 about 350, N about 1,048 by hand, so the bound counters widen from 9 to 11 bits. Order: sim, then board with timing, then the formal bound.

## Work (2026-12-15): the guard

Pick priority alone does not bound re-blocking. `cp_ws_relost` counts a read that allocates in the write's set at any point between two WAIT verdicts, and two cases escape a pick rule:
- a read can fill the set while the write is still waiting on something else;
- a read verdict can still be in flight when the write wakes.

So the guard in `basalt_ctrl` has two parts, and the MAS 2.2 text ("A waiting write keeps its claim") matches the RTL:
- **G1, pick:** a write slot that was told WAIT takes the next pick once its wait clears. The slot picked is that write's own, not an older walking slot's.
- **G2, verdict:** while that write holds a claim, a read-table lookup that would do any of the following is told WAIT on the write's claim bit instead:
  - reserve a way in the write's set;
  - take a victim entry the write waits for;
  - take the read slot over the write's range;
  - take the read slot for an end-point read while the write waits for victims.

The busy vector gains one claim bit per write slot: NB = M + V + 2 x WR_SLOTS + 1.

**Rules for the claim:**
- Only read-table entries wait on a claim. A parked entry holds nothing.
- No owner ever waits on a claim: not the read slot's walk, not a walking write.
- No claim is held while the write waits on another write slot, or after a DEFER. Both of those waits end on upstream W, and a claim there would make reads wait on upstream W through the write.

**Independent review:** two rounds by `rds-rtl-review`.
- Round 1 found a hard deadlock. I had made the read slot's walk wait on a claim while the write waited on the read slot (B_RS). It also found three leaks:
  - pass and end-point reads re-taking the read slot;
  - G1 handing the pick to an older walking slot;
  - a stale claim across a DEFER.

  All four are fixed.
- Round 2 found no wait cycle inside basalt. It found:
  - a remaining dependency of reads on an older write's upstream W, fixed by holding no claim during write-slot waits;
  - two leaks that each cost at most one round: a victim entry needed only after the first wait clears, and a fresh epoch after a DEFER. Both are stated in the bound.

**The bound, as built:** "one round" is too tight a statement. After the claim is taken, every further WAIT comes from one of three sources:
- an owner, reservation or walk already in place;
- one victim round;
- a fresh epoch after the one DEFER, or after a wait on one of at most WR_SLOTS - 1 older slots.

So the rounds are bounded, and the P1 derivation must count these terms. The ruling's T1 of about 350 and N of about 1,048 assumed exactly one round, so the counter width may need more than 11 bits. The formal run will set it.

**Left on purpose:** the guard is conservative. It also holds back reads in the set of a write that will turn out to pass rather than allocate.

### Sim (2026-12-15)

- basalt component suite, FULL from clean: 396 passed, 0 reruns.
- Rig sims, FULL from clean: Genesys2 basalt 7/7, Genesys2 ref 30/30,
  NexysA7 basalt 3/3.
- Next: board with timing (Genesys2 basalt A-B-A against task007b, ref
  SEL 6 against b14), then the formal bound.

### Board and timing (2026-12-15)

Results: projects/fpga-systems/Genesys2/cache-ip/basalt/build-gabbro/results/issue001_2026-12-15/README.txt.

- basalt rig (t5v8, Explore): WNS +0.855 ns, WHS +0.008 ns. The worst hold
  path is the harness engine skid buffer.
- basalt_top 10,014 LUT / 6,335 FF: +43 LUT and +52 FF against task007b.
- The basalt A-B-A against task007b is neutral. Every row is within
  run-to-run spread, with 0 failed rows and 0 mismatched beats.
- ref SEL 6 onyxl2: WNS +0.402 ns, WHS +0.051 ns.
- onyxl2 against b14:
  - 585 cells, every CRC identical, 0 errors.
  - 21 dual disjoint64k_we64 cells move by at most 0.29% either way.
- Next: the formal bound.

### Formal (2026-12-15)

The flats were regenerated: md5 5b99456a, the same in both basalt_top and
basalt_top_bounds.

- Regression:
  - The ten basalt_top unbounded groups all PASS (2,421 s wall).
  - The bound's b_red PASS (620 s) and b_tail PASS (1,088 s). Same N and T1.
- New task b_claim, k-induction with the helpers: PASS in 528 s.
  - ab_claim_set: while a write holds its claim, no read lookup allocates a
    way in its set.
  - ab_claim_st: a claim is held only in W_LOOK.
  - Mutant: removing the RT ALLOC claim wait makes b_claim_bmc FAIL
    ab_claim_set at step 14.
- cp_ws_relost stays a cover. It counts waits on write-slot bits, which by
  design take no claim.
- P1 is still open. The claim bounds how often reads can re-block the
  oldest write. T_look still needs:
  - the owners' completion bounds: fill, drain and the read-slot walk;
  - the W_WALK and W_ARR stage bounds;
  - the composition of the stages;
  - counters wider than 9 bits, because N includes the bound's extra
    terms.

## Work (2026-12-15, evening): the plan, a directed test, and the sticky wake

The Micro Architect asked for three steps, in order:
1. A directed sim test for re-blocking.
2. P1 proven with the owners' completion bounds as assumptions.
3. Each of those assumptions proven as its own lemma.

ISSUE-001 closes after step 3, on the Micro Architect's word.

### Step 1: test_basalt_reblock

- **New files:** `dv/tests/test_basalt_reblock.py` and `dv/tbclasses/basalt_reblock_tb.py`.
- **Geometry:** the 16-set formal geometry, with memory delay 16 so fills stay in flight.
- **Set trials (32):** readers send back-to-back read misses into one set while both of its ways wait on fills. One allocating line write to that set starts at a swept delay.
- **End-point trials (64):** a Device read walks a range in the read slot, and a write to a line in that range waits on the slot. One more Device read is swept one cycle at a time across the slot's release.
- **Checks, every write:**
  - no read ALLOC in the write's set while the write waits (the sim form of ab_claim_set);
  - at most 3 WAIT rounds.
- **Check, every cycle:** a write slot or read-table entry whose wait has cleared stays offered until its own lookup starts.
- **The RTL before the claim (7736c12d6) fails the set trials.** 10 of 32 writes lose their set to a read while waiting. Each of those writes gets its BRESP 27 cycles later (aw_b 74 against 47).

### The hole the claim left, and the fix

A cover added for step 2 found a write that was woken and then sent back to waiting before its lookup:

- `cp_cand_lost`: a claimed write is a pick candidate, then is not, and no lookup of it has started.
- It is reached at step 15 on efca479a7.
- The trace:
  1. A write waits on the read slot (B_RS).
  2. In the cycle the slot frees, a read lookup already in flight gets TAKE_EP for a range that does not overlap the write, and takes the slot.
  3. B_RS is busy again, so the write is no longer a candidate and is never looked up.
- The race can repeat without bound. A read in another set taking a freed MSHR is the same race.
- G2 does not stop either case, because neither new owner blocks the write. The write's wait vector only names a bit, not which owner holds it.
- The end-point trials fail on efca479a7: woken write slots go back to waiting before their lookup.

**Fix: the sticky wake.** A waiting slot becomes a pick candidate from the first cycle in which any bit it waits on is clear, and stays one until its next verdict.
- `basalt_ctrl`: `r_ws_wk` for the write slots, `r_rs_wk` for the read slot's walk.
- The re-lookup checks the real state. A new owner that would block the write is one G2 already holds back.
- The claim is unchanged: it still lasts until the next verdict.

**The same gap in the read table.** An independent rds-rtl-review of the fix found it.
- A parked read waiting on the read slot or an MSHR can be passed over without bound.
- The `cp_rt_lost` cover is reached at step 15 without the fix. In the trace, an in-flight PASS verdict takes the read slot in the cycle it frees.
- Fixed the same way: `basalt_rtab` `r_wk`.
- Sim never reaches this case: 0 lost wakes in every run, with or without the fix. Formal is the evidence for this one.

The review found no defect in the change. It noted that the W_IDLE->W_LOOK clear of `r_ws_wk` is required: without it a stale wake could reach the slot's next write.

**Bounded checks (BMC cover, depth 30) on the new flat (md5 9135e86a):**
- cp_cand_lost: unreached through depth 30. Before the fix it was reached at step 15.
- cp_rt_lost: unreached through depth 30. Without the fix it was reached at step 15.

These are bounded checks only. The unbounded statement is part of step 2.

**MAS:**
- 02_lookup.md: "The wake sticks".
- 01_architecture.md: owners and waits.
- 00_document_info.md: the wait vector.
- 01_simulation.md: the test.
- The basalt_rtab header.

### Sim (2026-12-15, evening)

- basalt component suite, FULL from clean: 403 passed, 0 reruns (396 + the 7 reblock cells).
- Rig sims, FULL from clean: Genesys2 basalt 7/7, Genesys2 ref 30/30, NexysA7 basalt 3/3, 0 reruns.
- Next: board with timing (Genesys2 basalt A-B-A against efca479a7's run, ref SEL 6 onyxl2 against b14), then formal (regression, then P1 step 2).

### Board and timing (2026-12-15, evening)

Results: projects/fpga-systems/Genesys2/cache-ip/basalt/build-gabbro/results/issue001b_2026-12-15/README.txt.

- basalt rig (t5v8, Explore), built from a56f7e495:
  - WNS +0.588 ns, WHS +0.050 ns.
  - basalt_top 10,011 LUT / 6,350 FF. The wake costs +15 FF.
- basalt A-B-A against task007b:
  - neutral, with 0 failed rows and 0 mismatched beats;
  - the worst seq row where both new runs are worse is +0.26%;
  - against the claim-only build, +0.19%.
- ref SEL 6 onyxl2:
  - WNS +0.378 ns, WHS +0.048 ns.
  - 585 cells, CRC-identical to b14 and to b1, 0 errors.
  - Only the dual disjoint64k_we64 cells move, by at most 0.56% either way.
- Next: formal.
  - The regression: every basalt_top group, b_red, b_tail and b_claim on the
    new flat (md5 9135e86a).
  - Then P1 step 2.

### Formal regression (2026-12-15, evening)

- Flats regenerated: md5 9135e86a in both basalt_top and basalt_top_bounds.
- All ten basalt_top unbounded groups PASS.
- b_red, b_tail and b_claim PASS.
- Next: P1 step 2.

### P1 step 2, time box 1 (2026-12-15, night): lemmas A and B

Task b_p1a in formal/basalt/basalt_top_bounds (k-induction depth 4, flat
9135e86a). PASS. Notes are in the sby.

- Lemma A (ab_p1a, ab_p1a_rk), wake to pick.
  - Claim: during its phase, the oldest write in W_LOOK that is ready (not
    waiting, or woken) is picked within 25 cycles.
  - Proof: a ranking over the cycles that can still hold the pick off:
    - the lookup in flight;
    - errored-fill invalidations, at most one per busy MSHR;
    - round-robin turns, which count only without the claim, since G1
      gives the claimed write the pick.
  - No owner assumptions.
- Lemma B (ab_p1b, ab_p1b_age), one wait.
  - Claim: a wait of the oldest write that has not woken lasts at most
    T_OWN = 40 cycles.
  - Assumed: each MSHR, the victim entry and the read slot is busy fewer
    than 40 consecutive cycles (ap_own_*). Step 3 discharges these.
  - Invariant: each owner the write waits on has been busy at least as
    long as the wait.
- Helpers (all proven):
  - ab_p1h_young: no younger slot is past W_LOOK while an older one is in
    it.
  - ab_p1h_noclaim: no write slot waits on a claim bit.
  - ab_p1b_nz: a waiting slot's vector is never empty.
  - ab_p1b_bits: the oldest write waits only on MSHR, victim and read-slot
    bits.
- Non-vacuous: cp_p1a_long is reached at step 11 and cp_p1b_long at step
  16, both under the same assumptions.
- Mutation-checked:
  - G1 removed: ab_p1a_rk fails.
  - The sticky wake taken out of write-slot candidacy: ab_p1a_rk fails.
  - T_OWN = 20: ab_p1b fails.
- Next: lemma C, the WAIT rounds (scoped below), then the W_WALK and W_ARR
  stage bounds and the composition with b_tail.
- Lemma C scope, from the verdict: within its phase the oldest write has
  no DEFER and no older slot. Its remaining WAIT causes are:
  - owners of its line (MSHR, victim entry, read slot over its range);
    new ones are held off by the claim;
  - every way of its set reserved; new read reservations are held off;
  - no free victim entry; reads yield entries to it.

  The one source the claim does not stop is a read-slot walk already in
  progress, which takes one victim entry per dirty line in its range. The
  ranking is a potential over these blockers.

### P1 step 2, time box 2 (2026-12-16): lemma C and the W_LOOK stage

Task b_p1a: PASS, with lemmas A, B and C and L_L together. Notes are in the
sby.

- Lemma C (ab_p1c), the WAIT rounds.
  - Claim: during its phase, the oldest write gets at most 72 WAIT
    verdicts in W_LOOK.
  - At most one of them is unclaimed: the first in the phase, whose vector
    may still name an older slot.
  - T1, claimed waits on owners. The claim admits no new blocker, so a
    potential over the blockers only falls, and each round ends with one
    of them released. The blockers are:
    - MSHRs that own, or are still waited on, in its set;
    - the victim entry in its set;
    - the dirty lines in its set;
    - the read slot over its range.
  - T2, a run of waits for a free victim entry. While the run lasts no
    read takes the entry and no new walk starts. Only a walk already going
    can retake the entry, once per dirty line left in its range.
  - Six helpers, all proven. They are listed in the sby.
- L_L (ab_p1l): the oldest write spends at most 5,183 cycles in W_LOOK per
  phase.
  - That is 73 rounds of at most 71 cycles each: the wait, one cycle while
    the wake registers, the pick, and the lookup.
  - The bound is loose. It is the product of the worst cases.
- Covers (depth 30):
  - a claimed owner round and two rounds in one phase are reached at step
    21;
  - a claimed victim-entry round (cp_p1c_vic) is unreached. T2 is proven
    but its run is not yet shown reachable. Still open.
- Mutations:
  - without G2's set rule (reads do not yield the set), T1 fails;
  - without G2's victim rule, T2 fails.
- Remaining in step 2:
  - W_ARR: the fence (unfinished read-hit jobs), the victim's copy-out
    and the fill/write grant. Each needs its own bound, as an assumption
    or a lemma.
  - W_WALK: a walking write holds no claim. A read with a dirty victim can
    take the entry ahead of it, so the bound rests on the dirty lines,
    which are finite: those in the cache and those the younger writes add.
  - The composition with b_tail. r_ph and the reduction's counters are
    9 bits, and L_L alone is 5,183, so they must be widened.

### W_WALK claim (2026-12-16, Micro Architect ruling)

- Ruling: a walking write gets the victim part of the claim (the option (a)
  ruling extended to walking writes), then W_ARR. Order: sim, board plus
  timing, then formal.
- RTL (basalt_ctrl): w_wpw[q] = W_WALK && r_ws_wt && the wait names a
  victim entry && no write-slot bit. w_wp = w_wpl | w_wpw is the whole
  claim (busy bit B_WP + q, G1, the victim rule); w_wpl, the W_LOOK claim,
  alone guards the set and the range (a walk owns its range already).
- Deadlock: a walking write with the claim waits only on owners and victim
  entries; only parked read-table entries wait on the claim.
- MAS 2.2 updated.
- test_basalt_reblock, new `walk` cells: a Device write walks two dirty
  lines while reads evicting dirty lines race it for the victim entries.
  - New RTL: 40 walks over 2 cells, 36 waited for an entry, vlost 0, max
    victim waits 1 per walk.
  - Mutant (w_wpw = 0): the gate cell fails, 2 walks lose the entry to a
    read (vrounds 2, vlost 1).
- Sim: basalt FULL 406/406; rigs Genesys2 basalt 7/7, Genesys2 ref 30/30,
  NexysA7 basalt 3/3, all from clean. Committed b0580ca47.
- Board (Genesys2, results/issue001w_2026-12-16):
  - basalt t5v8: WNS +0.705 / WHS +0.050 ns; basalt_top 10,006 LUT / 6,350
    FF (no new flops).
  - A-B-A against task007b: 0 failed rows, 0 mismatched beats. Neutral:
    worst seq row +0.62% in both new runs.
  - onyxl2: WNS +0.331 ns. 585 cells, CRCs identical to b2 and b14, and
    cycle-identical to b2.
- Next: W_ARR formal, with the harness updated for the walking claim.

### P1 step 2, time box 3 (2026-12-16): formal for the W_WALK claim; W_ARR

- Flats regenerated, md5 188e832c. b_red, b_tail and b_p1a PASS unchanged.
- b_claim: the claim properties now cover walking writes. New ab_claim_vic:
  no read verdict takes a victim entry while a walking write holds the
  claim. PASS.
- L_W (ab_p1w), proven by k-induction (b_p1a PASS): the oldest write
  spends at most 105 cycles in W_ARR per phase.
  - Each cycle is one of: the fence, a victim stall, a fill winning the
    port, or a beat granted. There are no W stalls: the phase starts at
    WLAST, so every beat is already in the buffer.
  - The fence is bounded by the hit jobs' queue time. That is a new
    assumption, ap_own_hq (< 30 cycles), for step 3; the hit engine never
    stalls, so it should be provable outright.
  - The victim stall is bounded by the victim's busy age (ap_own_v).
  - Fills win at most 8 times per burst.
- Covers reached: a loss at step 16, the fence at step 24, a victim stall
  at step 26.
- Mutation: with r_wp_prio never set, ab_p1w_sum fails.
- Remaining in step 2: the W_WALK stage bound (now with the claim) and the
  composition with b_tail.

### W_WALK: younger writes took the victim entry (2026-12-17, Micro Architect: option c)

- Found scoping the W_WALK lemma: the walking claim (b0580ca47) held reads
  off the victim entries but not younger write slots. A younger write
  whose lookup is in flight when the entry frees takes it (an ALLOC with a
  dirty victim, or its own walk's dirty line) ahead of the claimed walk.
  Its slot is then refilled by a new AW that can do the same again, so the
  W_WALK stage had no bound. (In W_LOOK no younger slot is picked while an
  older one is there, so lemma C was not affected.)
- Reachability: the cover cp_p1k_vw (the oldest walks holding the claim)
  is reached at step 26. cp_p1k_steal is unreached through step 44 at a
  3 h box. In sim, a new walkw cell (younger writes race the walk) saw no
  steal in 720 walks: every younger lookup landed while the entry was
  still busy. So the race is shown by the mutant below, not by a trace.
- RTL (a8e667523): a write verdict that would take a victim entry waits on
  the older slots that hold a victim claim (w_wpb_old, bits B_WP + q). A
  slot waiting on a claim holds none itself. Acyclic: the older slot's
  next verdict waits only on victim entries and the owners of its own
  range, which no younger slot can be. MAS 2.2 updated.
- Sim, from clean: basalt FULL 408/408 (the walkw cells included);
  Genesys2 basalt rig 7/7, Genesys2 ref 30/30, NexysA7 basalt 3/3, 0
  reruns.
- Board (Genesys2, build-gabbro/results/issue001y_2026-12-17):
  - basalt t5v8: WNS +0.187 / WHS +0.008 ns. The worst 20 paths are one
    gabbro reset net (read converter reset sync to start_reg CLR, 98%
    route); no basalt path among them. Inside the placement spread:
    recorded, not claimed as closure. basalt_top 10,077 LUT / 6,350 FF (no
    new flops).
  - A-B-A against task007b: 0 failed rows, 0 mismatched beats; worst seq
    row +0.51% in both new runs (16k_d4_counter).
  - onyxl2: WNS +0.547 ns; 585 cells, CRCs and cycles identical to w1.
- Formal (flat a3a3ee1a): ab_claim_vic now also covers younger write
  verdicts; ab_p1h_noclaim relaxed to "no own claim bit; an unwoken
  W_LOOK / W_WALK wait names only older claims". b_claim, b_p1a, b_red,
  b_tail and every basalt_top group PASS. Mutation: the same harness on
  the pre-fix flat fails ab_claim_vic (induction).
- Next: the W_WALK stage bound, then the composition with b_tail.

### W_WALK stage bound; G1 takes the walk (2026-12-17 evening, Micro Architect: walker wins the slot)

- Lemma K (formal, ab_p1k*): the oldest write's verdicts in W_WALK during
  its phase are at most 116. A walk owns its range, so what is left of it
  (per line: the visit, each MSHR and victim entry holding it, 2 if dirty)
  never grows outside its own verdicts, and each verdict but a victim wait
  spends some; victim-wait runs are held by the claim, as in lemma C.
- Gap found extending lemma A (wake to pick) to the walk: G1 took the
  oldest *claimed* candidate, so a walk woken without a claim (after an
  MSHR wait, or between steps) lost the pick to a younger W_LOOK slot whose
  claim woke in the same cycle, bounded only by those slots' rounds. Cover
  cp_p1k_g1 reached it from reset at step 23 (6.5 min).
- RTL (26c199d9a; built and board-run as 9175b5716 before a rebase onto
  main, identical cache-ip files): under G1 the slot taken is the oldest candidate that is
  claimed or walking. Walking slots are always older than W_LOOK slots, so
  a candidate walk is never passed over; reads are unaffected. MAS 2.2.
- Sim: new g1 cells in test_basalt_reblock (two fills reserve a set, the
  walk waits on one MSHR unclaimed, a younger whole-line write waits on
  both claimed; both wake together). Old RTL: a pass-over in every trial.
  New: g1pass 0, g1walk 22 / 54. From clean: basalt FULL 410/410,
  Genesys2 basalt 7/7, Genesys2 ref 30/30, NexysA7 basalt 3/3, 0 reruns.
- Board (Genesys2, build-gabbro/results/issue001g_2026-12-17, 9fbd66729):
  basalt WNS +0.843 / WHS +0.013 ns, 10,115 LUT / 6,350 FF; A-B-A against
  task007b 0 failed rows, 0 mismatched beats, worst seq row +0.61% (the old
  run's rd1 was the outlier). onyxl2 WNS +0.432 ns, 585 cells CRC- and
  cycle-identical to y1.
- Formal (flat 4c8b31b2): lemmas A and B cover W_WALK; L_K: the oldest
  write is in W_WALK at most 8307 cycles of its phase (under ap_own_*).
  Full suite PASS (b_claim, b_red, b_tail, b_p1a, every basalt_top group).
  Mutation: the harness on the pre-change flat fails ab_p1a_rk. Covers
  cp_p1k_rdy step 9, cp_p1k_two step 19.
- Every pre-B stage of the oldest write now has a lemma: W_LOOK (L_L
  5751), W_WALK (L_K 8307), W_ARR (L_W), W_ISSUE / W_MEMB / W_B (b_tail).
- Next: compose them with b_tail into P1 (r_ph and the reduction counters
  widen past 9 bits), then step 3: discharge ap_own_* and ap_own_hq.

### P1 composed: the write bound at T1 = 14167 (2026-12-17 night)

- Within a phase the oldest write's state only moves forward (LOOK, WALK,
  then ARR or ISSUE -> MEMB, then B), so its phase is the sum of its
  cycles per state, each capped by that state's lemma. New task b_comp
  (BOUND_COMP, ab_cp*) assumes the stage lemmas (b_p1a, b_tail) and the
  helpers, and proves P1 at T1 = L_L 5751 + L_K 8307 + max(L_W 105,
  L_I 10 + L_M 87) + L_B 4 = 14167. The oldest never sits in W_IDLE during
  its phase (ab_cp_idle).
- b_redc: the reduction at that T1. **Every write's BRESP comes within
  N = 3 * 14167 - 2 = 42499 cycles of its WLAST**, given the owner bounds
  still assumed (ap_own_*, ap_own_hq*).
- r_ph / r_bage widened to 16 bits. Found on the way: ab_lm_beats summed in
  8 bits and wrapped (a saturated gap count passed it); now 9 bits.
- Full bounds suite on the final harness: b_claim, b_red, b_tail, b_p1a,
  b_comp, b_redc PASS (basalt_top groups unchanged since 8c3c23e88).
  b_comp without the W_WALK lemmas fails ab_cp_c2; a probe asserting the
  oldest never reaches W_B with phase >= 5 fails at step 13 (the assumed
  lemmas block no real path).
- Step 2 is done, conditional on the owner bounds. Next, step 3: discharge
  ap_own_* (an MSHR, the victim entry, the read slot busy at most T_OWN =
  40 cycles; owner slots at most T_OWN) and ap_own_hq* (hit job queued
  < T_H = 30).

### Step 3, part 1: owner lemmas (2026-12-18)

- New task b_own (BOUND_OWN, P1 off, so no ap_own_* in it) proves the owner
  bounds as lemmas (ab_ow_*, 89), assuming the stall lemmas (b_tail) and
  the invariants (b_ind, basalt_top). PASS 143 s, 984853da3.
  - L_H: a queued hit job is done within 26 cycles.
  - L_V: the victim entry is busy at most 206 cycles.
  - L_R: an AR is answered within 284 cycles.
  - L_F: an MSHR is busy at most 626 cycles.
- Still open: L_RS, the read slot's busy time. Scoping it found the hole
  below.

### The read slot's walk lost victim entries (2026-12-18, Micro Architect: RS victim claim)

- A read-slot walk step that finds a dirty line with no free victim entry
  waits on the victim entries. Nothing held the freed entry for it: a read
  (or a write) whose lookup was in flight when the entry freed took it
  ahead of the walk, at every round. Under steady read traffic the read
  slot, and so every write waiting on it, had no bound (ap_own_rs false).
- Sim first: new reblock cell `rswalk` (the walk trials with a Device read
  walking). On the old RTL, delay 34 lost the entry twice (vrounds 3,
  vlost 2).
- Ruling: the read slot holds a victim claim, mirroring the W_WALK claim.
- RTL (basalt_ctrl, bd3b09f4a): r_rs_vc is set by a walk verdict that
  waits for a free victim entry (w_why_vic). While it holds (w_rsc):
  - other lookups that would take a victim entry (a dirty-victim ALLOC, a
    write walk's dirty line) wait on the victim entries (w_rs_vblk);
  - the read slot takes the next pick once a candidate, ahead of a claimed
    write slot.
  The wait after a dirty line's own copy (A_WALK_DIRTY) holds no claim.
  MAS lookup chapter: the pick order and the claim.
- Sim, FULL from clean, 0 reruns:
  - rswalk delay 34: vrounds 1, vlost 0;
  - basalt component suite: 411 passed;
  - Genesys2 basalt 7/7, Genesys2 ref 30/30, NexysA7 basalt 3/3.
- Board and timing (f4589657e,
  projects/fpga-systems/Genesys2/cache-ip/basalt/build-gabbro/results/issue001r_2026-12-18/README.txt):
  - basalt t5v8: WNS +0.567 ns, WHS +0.029 ns; 10,071 LUT / 6,351 FF
    (+1 FF).
  - A-B-A against task007b: 0 failed rows, 0 mismatched beats. Neutral:
    the worst seq row where both new runs are worse is +0.41%.
  - ref SEL 6 onyxl2: WNS +0.391 ns, WHS +0.054 ns. 585 cells,
    CRC-identical and cycle-identical to g1.
- Next, formal:
  - regenerate the flats;
  - L_RS in b_own;
  - re-run the step-2 lemmas (a claimed write can now lose one pick to the
    read slot's claim) at the proven owner constants;
  - then the full suite.

### The read slot lost its turn to claimed writes (2026-12-18, Micro Architect: RS keeps its turn)

- Scoping L_RS found a second hole. A claimed write slot took the pick
  ahead of the round robin (G1). A chain of claimed writes, each handing
  the turn to the read slot and then taking the next pick anyway, kept a
  read-slot walk from being picked, so ap_own_rs had no bound.
- Sim first: new reblock cell `rsturn` (sets 3 and 9 alternated over 64
  trials). On the old RTL the read slot lost 16 of 104 turns; probe
  counters rs_turn / rs_turn_lost.
- Ruling: the read slot keeps its turn.
- RTL:
  - b451696d7: a claimed write is not picked on the read slot's turn while
    the read slot is a candidate.
  - bc50dcd7f: the pick kind as one flat priority (the read slot on its
    claim or its turn, then a claimed write, then the round robin), and
    the read slot's wake leaves out the claim bits (it never waits on
    one). b451696d7 alone built at basalt WNS +0.126 ns (17 levels,
    read-table eligibility through the pick kind to the tag address); it
    was not run on the board.
- Sim at bc50dcd7f, FULL from clean, 0 reruns:
  - rsturn: 88 turns, 0 lost;
  - basalt component suite: 412 passed;
  - Genesys2 basalt 7/7, Genesys2 ref 30/30, NexysA7 basalt 3/3.
- Board and timing (2cfefc016,
  projects/fpga-systems/Genesys2/cache-ip/basalt/build-gabbro/results/issue001t_2026-12-18/README.txt):
  - basalt t5v8: WNS +0.705 ns, WHS +0.040 ns (worst path r_ws_st to
    r_rs_st, 15 levels); 9,996 LUT / 6,348 FF.
  - A-B-A against task007b: 0 failed rows, 0 mismatched beats. Neutral:
    the worst seq row where both new runs are worse is +0.09%.
  - ref SEL 6 onyxl2: WNS +0.561 ns, WHS +0.047 ns. 585 cells,
    CRC-identical and cycle-identical to issue001r.

### Step 3, part 2: L_RS, and the write bound with no assumed owner bound (2026-12-18)

Notes in formal/basalt/basalt_top_bounds/basalt_top_bounds.sby (the
2026-12-18 part 2 section).

- L_RS (b_own): the read slot is busy fewer than 6778 cycles.
  - Walk: 626 + 234 x 25.
  - ISSUE: 18.
  - DATA: L_R's 284.
- The owner bounds are shared constants. b_own proves them (MSHR 626,
  victim 206, read slot 6778, hit job 26), and P1's ap_own_* assume
  exactly those values. b_own assumes no P1 lemma.
- The step-2 lemmas did not hold as written for the new RTL. Fixed in the
  harness; no RTL change:
  - Lemma A: a claimed write can lose 2 picks to the read slot (its turn,
    then the claim that pick's verdict may take), an unclaimed one up to
    4. LA_N goes from 25 to 41.
  - Lemmas C and K: a write verdict held off by the read slot's claim is
    a victim round, paid by phi2 (which now counts the claim). RC2 goes
    from 7 to 10.
- Result: every write's BRESP comes within N = 3 x 1,822,546 - 2 =
  5,467,636 cycles of its WLAST.
  - T1 = 757,575 (W_LOOK) + 1,064,700 (W_WALK) + 267 + 4.
  - The bound is loose. Every wait round is charged the slowest owner's
    6778 cycles. It is a derived bound, not a latency estimate.
- Full suite on flat af8a736b: b_own, b_comp, b_claim, b_red, b_redc,
  b_tail and b_p1a all PASS. basalt_top: init, prove (10 groups) and
  prove_cold (2) all PASS. Covers at the 5400 s time box: warm 26/33
  (step 24), cold 29/33 (step 43). This matches the earlier run: the same
  four deep covers (cp_fill_stall, cp_long_pass_hold, cp_ovt_max,
  cp_vict_err) are reached by neither.
- Mutants (b_own): M1, the read slot's victim claim removed, and M2, the
  turn rule reverted. Each fails at ab_ow_swcp.

## Closed (2026-12-18)

The Micro Architect closed the issue once step 3 was in (1e5c52982).
Under the bounds harness's fair environment (R8, FW, FB, EM), at
`WR_SLOTS` 3, k-induction proves:

- an MSHR is busy fewer than 626 cycles;
- the victim entry is busy fewer than 206 cycles;
- the read slot is busy fewer than 6778 cycles;
- every write's BRESP comes within 5,467,636 cycles of its WLAST.

That is PRD criterion 3's T6, MSHR retire and victim drain, each with a
derived bound. MAS 5.2 and 2.8 now state this.

The RTL changes this issue made, each a Micro Architect ruling:
- the write claim and sticky wake (2026-12-15);
- the W_WALK victim claim (2026-12-16);
- the younger-write yield (2026-12-17);
- G1's walk slot (2026-12-17);
- the read slot's victim claim and turn (2026-12-18).
Each change passed sim, board and timing on every rig.

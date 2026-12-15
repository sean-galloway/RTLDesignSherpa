# ISSUE-001: the MSHR, victim and write-response time bounds (PRD criterion 3, T6) are not yet proven

**Priority:** P2
**Status:** active (the Micro Architect ruled option (a), 2026-12-14: bound the WAIT rounds in RTL)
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

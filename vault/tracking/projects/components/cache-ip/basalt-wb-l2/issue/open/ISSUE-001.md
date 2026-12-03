# ISSUE-001: the MSHR, victim and write-response time bounds (PRD criterion 3, T6) are not yet proven

**Priority:** P2
**Status:** open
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

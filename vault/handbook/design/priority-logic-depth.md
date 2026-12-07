---
title: Priority logic depth
summary: Serialized scans synthesize to chains; write parallel selects.
---

# Priority logic depth

A loop with an early-exit flag
(`for(r) for(i) if (!found && ...) begin ... found=1; end`)
is functionally fine and synthesizes to a PRIORITY CHAIN: every iteration
in series. Real case: pick_oldest in axi_monitor_trans_mgr - N=36 gave
242 logic levels, ~125 ns data path, WNS -120 ns; sim passed, formal (BMC
at N=2..4) passed, first synthesis run died.

Rules:
- Any selection over a MAX_*-sized structure is written as a PARALLEL
  reduction: `win[i] = cand[i] && !(exists j: better(j,i))` - O(N^2) area,
  O(log N) depth, each output independent.
- Check logic depth for looped code before calling it done; synthesis is a
  separate gate no sim/formal result covers ([[formal]] states this too).
- Ties break by index to keep behavior bit-exact with the scan it replaces.
Fix reference: commit 08f6c18e.

## Second case: a running max is a chain too (bridge_cam, 2026-09-11)

`for (n) if (match[n] && count[n] > max) max = count[n];` -- no early-exit
flag, but every iteration's compare depends on the previous max, so it is
the same serial chain. In `bridge_cam` Mode 2 that scan over 16 entries hung
off the crossbar's arbitrated ARID: 40 LUT levels, 32 ns data path, WNS
-22 ns at 10 ns on an Artix-7 -1, the whole generated bridge capped at ~31
MHz. Every functional test passed; the first out-of-context synthesis run
(HAS 6.4) found it in minutes.

The fix was not a tree-max. The counts of one tag are always `0..k-1`, so
the max is `popcount(match) - 1` -- an adder tree, a few levels. Likewise
"the matching entry with count 0" is one-hot by construction, so its index
and its data are OR-reductions, not a last-match-wins priority chain.

- **Before writing a reduction, ask what invariant the structure keeps.**
  A max, a search, a priority pick often collapses to a popcount or a
  one-hot OR once the invariant is named -- shallower than any tree and
  cheaper than the O(N^2) parallel select.
- **Any block with a for-loop feeding a flop goes through synthesis before
  it is called done.** `projects/components/fabric-gen-ip/bridge/fpga/` runs a whole
  bridge out of context in minutes; a component without such a flow has no
  timing gate at all.

## Third case, same week: the author of the second case wrote a fourth chain

`axi_monitor_lite` (rtl/amba/monitors TASK-001, 2026-09-25) needed "the oldest entry whose ID
matches". The first draft was `for (i) if (match[i] && age[i] > best) best =
age[i]` -- a running max, written the day after the bridge_cam entry above
was added to this note. It simulated, proved, and synthesized to **89 LUT
levels and -51 ns** at sixteen slots. The tournament rewrite (pair up
neighbours span 1, 2, 4, 8; each level independent of the last) is log2(N)
compares deep and identical in function.

Knowing the rule is not the check. The check is the synthesis run, and
`projects/components/fabric-gen-ip/bridge/fpga` makes one cost minutes: anything with a
`for` whose body reads what an earlier iteration wrote goes through it
before it is called done -- the comment in the RTL now says so at the
function that had the chain.

The tournament was not the end of it either. The same block went through
three more synthesis passes (per-slot arithmetic, then a subtract in front
of every compare, then the whole event tail in the attribution cycle) before
the ordering compare disappeared altogether: same-ID entries keep a linked
list, and "the oldest with this ID" is the one flagged as that list's head.
The cheapest max is the one you never compute -- see
[[area-measure-by-hierarchy]] for how the reports steered each pass.

## A running max in a loop is a ripple chain (pumice ISSUE-027, 2026-11-03)

    best = '0;
    for (int i = 0; i < N; i++)
        if (mask[i] && (q[i] > best)) best = q[i];

reads like a parallel reduction and synthesizes as N compare-selects in series,
because each `best` depends on the one before. In `mc_cmd_arb_frfcfs`'s QoS filter
(N = 16, at the end of the classify cone) it was 2.15 of the 3.27 ns worst path
in ASAP7 and the last ~15 LUT levels of the path that took pumice off its 50 MHz
board clock (-2.84 ns). It was there whether or not QoS was enabled, because the
enable is a runtime CSR. A balanced pairwise tree (clog2 N levels, masked-out
entries entering as the identity) is the same function. Prove the swap with a
SAT miter (yosys `miter -equiv` + `sat -verify -prove-asserts`), and mutate the
tree once to see the miter fail. Results: arbiter 1.83 ns / 62 cells; board
+0.057 ns.

**Grep for the shape:** a variable assigned from itself inside a `for` in an
`always_comb` or function (`best = ... best ...`, `acc = acc + ...` with a
compare in it). Every one is a chain of depth N; ask whether N is small
enough to keep.

## A min-search over four values is a tournament, not a walk (2026-11-08)

`for (i) if (v[i] < min) begin min = v[i]; pick = i; end` over four 8-bit
slots is three compares IN SERIES, each on the previous one's result: in
`mc_global_timers`' tFAW slot search it was 12 LUT levels with three carry
chains end to end, closing a `r_slot_pick -> r_slot_pick` loop at -0.264 ns
on the granite 100 MHz board build (memory-controllers MC-011). The
tournament form -- compare 0/1 and 2/3 in parallel, then the two winners --
is two compares deep and gives the SAME answer when the tie-break is
written down: keep the left (lower) index at both levels, and carry the
exclusion as the key's top bit so an excluded slot sorts above every value.
Keep the serial walk's quirks too (here: nothing beats the 8'hFF starting
minimum, so an all-8'hFF set reads slot 0) or the equivalence proof says
no; `formal/mc_common/mc_global_timers` task `equiv` is that proof.

## An encoded pick followed by a payload mux is another serial cone (2026-11-21)

`chi_monitor_lite` registered 22 event candidates, then encoded the highest
set bit and used that index in a 22-way payload case statement. The path was
candidate flop -> priority encoder -> payload decoder/mux -> two-bank output
FIFO. Replacing the index with a highest-priority one-hot and each packet with
an OR of its selected constant-index entries preserved both picks and tie order.
RNF moved from 4,647 LUT / 3,480 FF / -0.365 ns to 4,338 / 3,096 / +0.065 ns
on Artix-7; HNF saved 340 LUT and 384 FF. Its residual miss moved elsewhere
(response matching into a counter), which is the evidence that the original
cone was actually removed. Check the new path, not just the intended edit.

## The same after a parallel argmax, at twice the pool (pumice FR-FCFS, 2026-11-30)

The argmax itself was written the parallel way (`is_old[i] = mask[i] &&
!exists j older`), but its result was then ENCODED to a slot number and the
winner's bank / row / col read back through an N:1 mux by that slot -- and a
second test ("is the winner the youngest same-row entry?") compared every
entry against the muxed fields. Each step waits for the one before: argmax
-> encode -> mux -> compare -> reduce. At NUM_ENTRIES 8 it met 75 MHz by
+0.17 ns; at 16 the same RTL missed by 1.49 ns, 17 levels, with the select
cone also growing the scheduler by ~2,900 LUT
(memory-controllers MC-031).

Fixes, both cycle-identical except where noted:
- Take the winner's fields off the one-hot vector by AND-OR
  (`f |= v[i] & {W{oh[i]}}`), and encode the slot in parallel for the
  consumers that need a number. Isolate the lowest set bit first
  (`x & (~x + 1)`) so a non-one-hot vector still names the entry the old
  priority encode named.
- Do not hang a second N-wide compare off the muxed winner. If a later stage
  already decides the same thing on live state (here the fire stage's
  `w_ap_sibling`), drop the early hint; if not, precompute the per-entry
  answer in parallel and select it with the same one-hot.

After both, 16 entries closed at +0.092 ns under the 0.2 ns budget.
Selection depth is the pool size's tax: when a pool grows, re-time the
select before assuming it scales.

## A compare hung off a late pick: compare every candidate, let the pick choose (scoria FR-FCFS, 2026-12-06)

The classify's speculative row hit asked "is the ACT being picked THIS cycle
to my bank and row?" by muxing the pick's bank and row (main lane, then the
row lane's pick through its priority encode) and comparing every entry
against the result. The pick depends on the pre-pick registers and the CAM's
live age flags; the 15-bit compare then waited for it, and the column mask,
the order-mode overlay and the QoS filter sat behind the compare: 29 levels,
-2.35 ns at 100 MHz on the Genesys2 (directives moved it 0.12 ns).

The pick only ever chooses between two candidates (the pre-pick's read and
write ACT), so compare each entry against BOTH from registers, in parallel,
and let the late pick select the two results: `pick_rd ? eq_rd[e] : eq_wr[e]`.
Same for the lane's bank one-hot: when the lane's candidate set is known by
construction (one pair per direction, same-direction only), take the bank
from the direction, not from the lane's encode.

The same cone ended in a QoS max tree over MASKED values (mask -> 4-bit
compare-select levels -> equality). "At the maximum" is "no masked entry is
higher": precompute `qgt[i][j] = q[j] > q[i]` from the stored levels and the
late mask meets one AND-OR per entry, `mask[i] && !|(mask & qgt[i])`.

Both are cycle-identical; mc_cmd_arb_frfcfs FAST_CLASSIFY carries them and
`formal/mc_common/mc_cmd_arb_frfcfs` `make equiv_fast` proves the two
settings equal (unbounded, at 8 entries; the 16-entry run outlasts a 2 h
time-box; an inverted-select mutant fails). Result: WNS
-2.348 -> +0.026 ns under the 0.2 ns budget (ExtraTimingOpt -0.043, so
still thin), 587 fewer LUT. The next cone is the same shape one step
earlier: the lane's ride direction comes from a live age flag muxed by a
pre-pick slot, and everything after it (lane ride, class, load) could be
computed for both directions and selected at the end.

# ISSUE-028: test_pumice_core_refresh_credit's "continuous demand" stretch has idle gaps; it passed only because open rows delayed the refresh

**Priority:** P2
**Status:** CLOSED 2026-12-04 -- the stimulus fixed (test-only); the assertion kept
**Owner:** TBD

## Observation

With `PP_OPEN_DRAIN_ARM` on (memory-controllers MC-035: page mode 0 closes a
bank on drain where the page policy's predictor has armed it),
`test_pumice_core_dfi.py::test_pumice_core_refresh_credit` fails at the
default geometry, arm B:

    AssertionError: postpone=7 leaked 4 REFs into a demand stretch of ~5 ticks
    (backlog below the limit)

The board geometry passes. With the knob off (15de10d5a) it passes.

## What the probe shows

A probe on the refresh controller during arm B (scratch tree, the test
unmodified otherwise) sees `demand_i` low for 16 cycles -- the idle
confirmation -- once per stimulus batch, in BOTH builds: `_demand_n` issues
2-16 writes, waits for every B, then starts the next batch, and the CAM
empties in between. So the stretch the test calls continuous demand has an
idle-confirmed gap every ~100 cycles regardless of the RTL.

- Knob off: the idle-confirmed refresh is requested, but the written rows are
  still open (open page), so the refresh branch must drain-PRE them first;
  demand returns before it can, the postpone gate closes again, and the
  backlog only grows (pending 1, 2, 3, 5; 0 REFs). The test passes.
- Knob on: the rows were auto-precharged on drain, every bank is already
  closed, and the REF is granted within three cycles of the idle
  confirmation (4 REFs). Refreshing during a confirmed-idle gap is what
  `mc_xddr2_refresh_ctrl` is specified to do.

## Question

The assertion ("zero REFs while demand is continuous") is right; the stimulus
does not deliver continuous demand. Either the stretch needs to keep the CAM
occupied across batch boundaries (issue the next batch before the previous
one's B responses return), or the arm should count REFs only inside the
demand-high intervals. Not changed by MC-035 (a failing test is a finding).

## Resolution (2026-12-04, memory-controllers MC-034 step 2)

Decision: fix the stimulus, keep the assertion. Test-only change in
`test_pumice_core_dfi.py`; no RTL touched.

- **Overlapped batches.** `_demand` now issues batch k+1 as soon as batch k's
  AW and W beats have left the master (its Bs still outstanding), and waits
  for batch k's Bs only before batch k+2. At most two batches are in flight,
  on disjoint AXI id halves (0-7, 8-15), so each batch's B accounting in the
  engine runner sees only its own responses. `_write_many` takes an
  `axid_fn` for that.
- **The stimulus checks its own claim.** Over arm B's zero-REF stretch the
  test counts the refresh controller's idle confirmations (`r_idle_cnt`
  reaching 16) and fails if there is any: a confirmed-idle gap inside the
  stretch would make a REF there legal, and the zero-REF check would not be
  testing the postpone gate.
- **Onset grants excluded.** The stretch starts from confirmed idle, and the
  controller sees demand only once the first write is schedulable, several
  cycles after its AW. A tREFI tick landing in those cycles is granted,
  legally, before any demand exists. The per-bank CAM store's timing (MC-034,
  `test_pumice_core_bank_cam`) put one there: one REF at cycle 10 of the
  stretch, granted with the idle count still at 16 and the controller's demand
  rising that same cycle. Grants while the opening idle is still confirmed are
  counted and taken out of the check.
- **Assertion kept:** `refs_b1 == 0` with postpone 7, over every REF granted
  once the controller has seen the demand.

Results (`PP_OPEN_DRAIN_ARM` on, as in the worktree):

| build | default geometry | board geometry |
|---|---|---|
| fixed test, RTL as is | pass (REFs: strict 5, postpone 0, forced 7, drained 26, pull-in 12 / 0, disarm 7) | pass (disarm 10) |
| mutation A: postpone gate removed (`r_pending > w_post_eff` -> `> 0`) | FAIL: "postpone=7 leaked 6 REFs" (pooled CAM store); 5 REFs + 1 onset grant excluded (per-bank CAM store) | FAIL: 6 (pooled), 5 (per-bank) |
| final test, both stores (pooled FR-FCFS; per-bank CAM store depth 4, BANK_PICK) | pass | pass |
| mutation B: idle confirmation 16 -> 3 cycles | pass | pass |
| old stimulus (wait for every B) + the new self-check | FAIL: "confirmed idle 4 times inside the demand stretch" | pass (no 16-cycle gap at this geometry, as before) |

Mutation B passing is the point of the fix: with overlapped batches demand
never drops for even three cycles in the stretch, so no idle-confirmation
length can release a postponed REF there. The old-stimulus row shows the
self-check catches exactly the four gaps that let ISSUE-028's four REFs in.

The per-bank CAM store cells (memory-controllers MC-034,
`test_pumice_core_bank_cam`) run this test too.

# ISSUE-033: scheduler register fields that are false paths and can be written under traffic

> Raised 2026-12-28 by the RTL review of MC-063. Plausible, not reproduced.

**Priority:** P3
**Status:** closed 2026-12-28 (fixed in the board constraint files)
**Owner:** TBD
**Affects:** pumice (already), scoria, granite and gabbro (since MC-063)

## What

Two things share one cause: a configuration register is a false path in the
board constraints, so a write that lands in the same cycle as the logic using
it is not timed.

1. `SCHED_POLICY.fast_rd_release` and `fast_rearm_span` feed the arm term of
   `mc_cmd_release` combinationally, and that term drives the token shift
   register, the token count and the fast flag in the same cycle. A write
   under traffic in a cycle where a command is pushed could let them disagree:
   a token lost (a command held until the next push, the BUG-033 symptom on
   pumice) or doubled (a command released without its lead). MC-063 made these
   two fields live registers on granite and gabbro and `fast_rearm_span` on
   scoria; pumice had both.
2. Once the knob latch is quiet it copies its inputs every idle cycle. If
   demand arrives within the settle time of a register write, the latch can
   freeze a mixed value.

## Options

- Treat these fields as static: write only when idle, and say so in the
  register chapters (not done yet; Table SR.13 of the shared register chapter says
  the two fast-release bits take effect directly and gives no idle-only rule).
- Time the two fast-release bits in the constraint files instead of leaving
  them under the `SCHED_POLICY` false path.
- Register the knob inputs once before the latch.

## Resolution (2026-12-28, ruled "fix" by the Micro Architect)

Fixed in the four board constraint files, no RTL change: configuration
registers stay false paths and these fields are timed.

- All four controllers: `SCHED_POLICY.fast_rd_release` and `.fast_rearm_span`.
- pumice and scoria: `SCHED_KNOBS`, `SCHED_FR_DIR`, `SCHED_DIR_RP` and
  `SCHED_POLICY.dir_mode` (the knob latch inputs).

Checked in the routed gabbro design: the two fast-release flops have timed
paths (3.8 ns slack); `dual_issue` has none. All five builds met timing
(pumice 75 +0.031, granite 75 +0.292, granite 100 +0.008, scoria +0.480,
gabbro +0.533 ns). Boards: 0 mismatches on all five; no bandwidth change.
The shared register chapter states which paths are timed.

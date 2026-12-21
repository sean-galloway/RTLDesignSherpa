# ISSUE-016: mc_rec_pick formal exact / noap never reach their depth (20) inside the 60-minute time box

> Source: MC-043 Phase D formal pass, 2026-12-13. Same on c30 and on c10
> (649922b62): not caused by MC-043's c13..c30 work.

**Priority:** P3 -- a coverage gap behind a "no failure" result: the bound
actually checked is lower than the .sby claims.
**Status:** open
**Owner:** TBD

## What was seen

`formal/mc_common/mc_rec_pick`, BMC from reset, `depth 20`, bitwuzla. Killed
at the 60-minute time box:

| task | c30 | c10 |
|---|---|---|
| exact | step 16 at 15 min, no step 17 in 60 | step 17 at 17 min, no step 18 in 60 |
| noap | step 13 at 17 min | step 13 at 14 min |

No assertion failed up to those steps. `lock` and `cover` finish and pass.

## Next

Either a smaller harness geometry (the record lengths or CAM size), an
abstraction of the timers, or k-induction for the properties that close at
register depth; then record the depth that actually completes in the .sby.

Status 2026-12-20: no change recorded since filing. Fits the single end-of-updates
formal pass, which has not run.

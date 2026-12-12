# ISSUE-030: BANK_PICK on the head-record CAM store stops issuing at NUM_ENTRIES 64 (windows mixed, open_page)

> Source: pumice TASK-063 round 10 (2026-12-09), the `NUM_ENTRIES` sweep for
> memory-controllers MC-043. Measurement run, no RTL change.

**Status:** open 2026-12-09, undiagnosed
**Where:** ddr2_char perf proxy, `windows`, `CHAR_FAMILIES=mixed`,
`--txn-scale 32`, 75 MHz, BANK_PICK on the head-record CAM store,
`WR_CAM_DEPTH` = 64 (`NUM_ENTRIES` = `N_SRAM_SLOTS` = 64), tree at 4f151edb5.

## Observed

- The `defaults` cell of the 3-config run finished (1024 ARs, 11.91 cycles
  per AR, worse than 11.33 at 32).
- The `open_page` cell then accepted no AR after cycle 246,651 and was
  killed by the 2-hour timeout (the whole 32-entry run took 25 minutes).
- `MC_HEAD_SLOT_W` is 8, so the slot handle is not the width limit.

## Not yet known

Hang or livelock; whether the per-entry arbiter at 64 does the same; which
width or count (`CNTW`, `PTRW`, the return ring's in-flight counter `INFLW`,
`RD_RET_DEPTH` = 32 below `CAM_N`) misbehaves at 64. Every config is
legal, so either the RTL rejects 64 at elaboration or it works there.

## Why it matters

MC-043 (the record store) and any deeper-pool build must not inherit it.
Repro artifacts: the session scratchpad `r10/` (AR logs, traces).

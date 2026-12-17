# ISSUE-023: maintenance on BANK_PICK -- no drain of its own, and refresh is not held off during ZQ or DQ calibration

> Filed 2026-12-17, found during the BUG-015 fix (LPDDR2 calibration tests).

**Priority:** P3 -- LPDDR2 only (both Nexys A7 board builds compile
`HAS_LPDDR2` 0); pre-existing on the FR-FCFS core too.
**Status:** open
**Owner:** Micro Architect (decision)

## Observation

- A maintenance request (ZQ, DQ calibration) waits until every bank is
  closed (`w_maint_safe` needs `w_all_act_ready`) but does nothing to close
  them: no drain or forced PRE, so under steady row hits it waits on demand
  traffic to go idle or the page policy to close rows.
- Refresh is not blocked inside a ZQ hold or a DQ-calibration sequence, so a
  REF can land between the calibration's commands.

## Question

Whether maintenance should claim the bus (stop new ACTs, close rows) the way
refresh does, and whether refresh must defer to an in-progress calibration
(JEDEC LPDDR2 allows REF during neither ZQCAL nor the MRR training
sequence's timing windows).

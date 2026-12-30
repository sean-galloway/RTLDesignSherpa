# ISSUE-038: diorite: ZQCS is starved under open-page (hybrid) paging

**Priority:** P2
**Status:** open 2026-12-29 (found in the DDR4 review, not fixed)
**Owner:** TBD
**Filed:** 2026-12-29 (review of the uncommitted DDR4 work: shared `mc_xddr4_*` blocks, andesite and diorite tops, MC-066)
**Affects:** diorite (seen in the top suite; andesite not checked)

## Observed

diorite top suite, hybrid (open-page) paging with the ZQ interval set to 150
controller cycles: 2 ZQCS in 2,553 cycles of traffic, where the interval asks
for about 17. The likely shape: the periodic ZQCS waits for a point where the
rows are closed, and with pages held open under continuous traffic that
point almost never comes. That is a reading, not a diagnosis.

## Open question

Not diagnosed. Candidates: the ZQ client's demand deferral (`zq_placement`)
with no overdue bound taking effect, the maintenance request not forcing the
rows closed on this plane (the LPDDR2 ruling ISSUE-023 made a maintenance
request close the rows itself), or the scheduler's page hold winning over the
request. JESD79-4 does not fix a ZQCS period, so this is a calibration-drift
risk, not a protocol violation; refresh is the one to check for the same
shape (not checked here).

## Not done

Nothing changed. No test holds a ZQCS rate under open-page paging; the number
above is from the review's run and is not in a committed check.

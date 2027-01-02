# ISSUE-038: diorite: ZQCS is starved under open-page (hybrid) paging

**Priority:** P2
**Status:** closed 2027-01-02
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

## Cause and fix, 2027-01-02

The pick core (`mc_cmd_arb_bank`) served a ZQ request only when every bank was
already closed. A refresh and an LPDDR2 maintenance request close the rows
themselves (ISSUE-023); the DDR3 / DDR4 ZQ port had been left out. Shared code, so
gabbro, scoria and andesite had it too.

The Micro Architect ruled 2027-01-02 that a ZQ request does the same: it holds off
new demand and closes the open rows. A command in flight is never cut.

**What it cost.** Not starvation. An all-bank refresh closes every row and a waiting
ZQCS follows it, so the request was late by up to about one tREFI: harmless on
DDR3 and DDR4 at a real interval of about 128 ms. With per-bank refresh (LPDDR) no
such moment is guaranteed, which is why ISSUE-023 changed the LPDDR2 port.

Wait from request to grant, diorite core, tREFI 1,560 cycles, interval 300:

| Paging | Longest before | Mean before | Longest after | Mean after |
|---|---|---|---|---|
| always open | 1,347 | 1,243 | 88 | 33 |
| hybrid | 1,324 | 1,240 | 22 | 10 |

The committed cells turn refresh off in the window, which isolates the drain:

| Paging | ZQCS before | ZQCS after |
|---|---|---|
| always open, `zq_open` | 0 in 2,673 cycles | 8 in about 3,000 |
| hybrid, `zq_hybrid` | 2 in 2,546 cycles | 8 in about 3,000 |

Suites: shared scheduler bench 344 passed, 1 skipped, 6 xfailed; top / macro
gabbro 45 / 4, scoria 16 (11 skipped) / 16, andesite 17 / 20, diorite 14 / 5.

Bitstreams with the fix, 100 MHz: gabbro `232d8af56b131e7d` WNS +0.627, scoria
`46df0890eb4cde8d` WNS +0.656. Board runs on the Genesys2, 289 cells
each, 0 mismatches: against the previous build the mean change is within 0.1 %.
With periodic ZQ on at one per 100 us (far above a real rate) the mean cost is 0.2 %
(gabbro -0.24 / -0.20 %, scoria -0.23 / -0.23 %, write / read) and the ZQCS
count is within 0.3 % of the elapsed time over the interval.

Not done: the `mc_cmd_arb_bank` proofs (formal runs last).

# ISSUE-023: maintenance on BANK_PICK -- no drain of its own, and refresh is not held off during ZQ or DQ calibration

> Filed 2026-12-17, found during the BUG-015 fix (LPDDR2 calibration tests).

**Priority:** P3 -- LPDDR2 only (both Nexys A7 board builds compile
`HAS_LPDDR2` 0); pre-existing on the FR-FCFS core too.
**Status:** active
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

## Status 2026-12-21: the legality half is settled, one choice is left

From JESD209-2F:

- **REF inside a ZQ hold is illegal.** Only NOP is allowed during tZQINIT and
  tZQCS, and no bus activity during tZQCL (5.13.4, Figures 87 and 88, note 1).
  The RTL permits it: `w_ref_safe` has no term for the LPDDR2 hold
  (`maint_busy_i`), and `w_zq_busy` covers only the DDR3 port. Seen in
  simulation: with tREFI 150 and tZQCS 200 cycles, 13 REFs in 13 holds on
  pumice and 14 on granite. This half is a defect.
- **REF between the two MRRs of a DQ calibration is legal**, outside tMRR and
  once tRFC has passed, and the grant already waits for tRFC.

The choice left: should maintenance close the rows itself, or keep waiting for a
refresh or the page policy to do it? With all-bank refresh the wait is about one
tREFI at most (by reading, not by a run). With per-bank refresh every bank may
never be idle together, so maintenance could starve.

Recommendation: hold REF during the ZQ hold, and let maintenance stop ACTs and
close rows the way refresh does.

## Ruled and changed 2026-12-21

The Micro Architect took the recommendation. On BANK_PICK:

- a maintenance request blocks demand on every bank and closes the open rows
  through the refresh drain's PRE search. The wait for a grant with rows open
  and no refresh due was still not over after 4,001 cycles; it is now at most
  26 on pumice and 25 on granite in the tests;
- no command of any kind issues from the ZQ grant to the end of its hold
  (`maint_hold_i`, and the two cycles behind each grant);
- the command release line does not re-arm its zero-delay path during the hold
  or for `CMD_DELAY` cycles after it. An independent review found that the
  hold, timed at the pick, could otherwise come out short on the wire;
- the ZQ command (an MRW) waits 24 cycles after a read, covering
  RL + tDQSCK + BL/2.

A refresh may still issue between the two MRRs of a DQ calibration, which JEDEC
allows. The FR-FCFS research core is unchanged, and so is the DDR3 ZQ port
(`zq_req_i`). Tests: cells `zq_ref`, `cal_drain` and `cal_zq` on both
controllers, failing on the RTL before the change.

## Results 2026-12-21

Final RTL (BUG-012, BUG-019, BUG-021, ISSUE-023 together):

- Suites, clean, 0 reruns: pumice 308 passed; common-ip fub 276, macro 55;
  granite 49; gabbro 39; scoria gate 7.
- Builds, all met: granite 75 MHz WNS +0.233, 100 MHz +0.117; pumice 75 MHz
  +0.014; gabbro 100 MHz +0.577. No Synth 8-7137 in any of them.
- Sim perf (`pumice_char_perf.py`, HEAD against the final RTL): pumice and
  granite CSVs byte-identical, 285 cells each.
- Boards, all cells clean (0 bad), against the last runs: gabbro 193 cells,
  wr 1.0008x / rd 1.0022x; granite 75 MHz 289 cells, 1.0001x / 1.0003x; granite
  100 MHz 289 cells, 1.0008x / 1.0001x; pumice 75 MHz 289 cells, 1.0001x /
  1.0000x. The cells outside 1% are the ISSUE-019 swing cells, both directions.
  CSVs `*b21_*_2026-12-21.csv`.
- Formal: held 2026-12-21 by the Micro Architect until MC-054 settles, so the
  single pass covers both. Run before the hold: mc_cmd_arb_bank (all 16 tasks but
  equiv), mc_streak_rec, mc_cmd_release span / idle / both covers, mc_dir_adapt
  (all but serve, serve_drain) and mc_rec_pick lock / covers pass; every
  mutant fails as it must, including two new ones against P4 `a_hold` (no
  hold; hold without its CMD_DELAY tail). `c_hold` is reached (step 26 of
  28, new task `span_ready1_cover`). Not yet run: arb_bank equiv,
  cmd_release span_ready1 / idle_ready1, dir_adapt serve / serve_drain,
  rec_pick exact / noap / *_hr, mc_row_lane nolane (the pair now wires
  `maint_hold_i`).

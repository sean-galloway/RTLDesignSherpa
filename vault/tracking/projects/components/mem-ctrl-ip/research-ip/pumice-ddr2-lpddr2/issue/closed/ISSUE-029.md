# ISSUE-029: BANK_PICK on the head-record CAM store misses three core perf floors the per-entry arbiter meets

> Source: pumice TASK-063, the default switch (Micro Architect 2026-12-08:
> BANK_PICK on the head-record CAM store is pumice's default). The first
> regression of the new default, 2026-12-08.

**Status:** CLOSED 2026-12-09 -- fixed (the Micro Architect's ruling (a): fix it, keep the floors). Root cause: BANK_PICK's unconditional drain close with the page policy off; `DRAIN_CLOSE_ARMED` gates it on the predictor's arm as the per-entry arbiter does. The three cells run on the default and meet their original floors.
**Where:** `dv/tests/top/test_pumice_core_dfi.py` -- the core perf
micro-benchmarks, whose floors were measured on the per-entry arbiter.

## Observed

Default configuration (BANK_PICK, the pooled CAM store with lagged head
records, the row-hit lookup lane), pumice core bench:

| cell | measured | floor (per-entry arbiter) |
|---|---|---|
| `perf_write_ceiling` | W stalled 328 cycles after the opening bursts, max run 3 | budget 16 |
| `perf_read_inflight` | 0.83 beats/cycle (default geometry), 0.23 (board geometry) | 0.85, 0.24 |
| `perf_paging_sweep` | W data not back to back: max run 36 of 192 beats in `build_default` | >= 70 % of beats |

These three cells are pinned to the per-entry arbiter (`_FRFCFS`), where
their floors were calibrated, so they keep measuring what they were written
for. The BANK_PICK-store numbers above are the open question: whether the
write stall is the store's admission or the pick's direction switch, and
whether the read in-flight gap is the lagged records' pop shadow.

## Not yet known

- Whether the board shows it. The board A/B of the new default against
  fr38r7c is in TASK-063; the proxy and board profiles are what the default
  was judged on.
- The mechanism (no trace taken yet).

## Next

Trace the write-ceiling cell on the default (the W channel's ready against
the store's admission and the pick's direction), then decide whether a fix
or new per-core floors are right. The Micro Architect's call.

## Root cause (2026-12-09)

Not the store's data path: a row-closing rule. Board geometry,
`perf_write_ceiling` on the new default against the per-entry arbiter:

| | per-entry arbiter | BANK_PICK on the store |
|---|---|---|
| W stall cycles | 1 | 328 (218 of them with AW also held) |
| ACTs for 256 page-hit bursts | 8 (one per bank) | 256 |
| explicit PREs | 0 | 0 |
| WR column gaps | 1 | alternating 1 and 4 |

Every burst auto-precharged its row, and the next one to the bank paid
ACT + tRCD. The core bench leaves `page_mode_i` at 0, the build default:
the runtime page policy is off (`ap_mode_en_i = 0`).

- In that branch `mc_cmd_arb_bank` closed every drained bank
  unconditionally: `k_close_on_drain && !behind_same_row`.
- The perf cells stream across banks through an 8-entry CAM, so no same-row
  entry is ever visible behind a column.
- The per-entry arbiter closes on drain only where the page policy's
  predictor has armed the bank (`drain_close_ok_i`), and nothing arms in
  mode 0. That is why pumice's "build default = open page" held there.

The board was not exposed: `PAGE_POLICY_CFG.policy_mode` resets to 3, where
the armed rule (`AP_DRAIN_ARMED`, on with the store) already applies. The
read in-flight and paging sweep cells are the same mechanism; paging sweep
fails in its `build_default` mode.

## Fix

`mc_cmd_arb_bank` `DRAIN_CLOSE_ARMED`, default 0 (bit-identical): with the
runtime policy off, the close-on-drain auto-precharge also needs
`drain_close_ok_i` -- the FR-FCFS rule. It applies at both AP decisions
(the fire stage's `w_sel_ap` and the speculation's `w_win_ap_policy`).
Plumbed as `mc_scheduler_plane` `BANK_DRAIN_CLOSE_ARMED`; `pumice_core`
sets it with the head-record store (`BP_DRAIN_CLOSE_ARMED =
HEAD_REC_STORE`). granite, gabbro and scoria keep 0.

## Verification

The three cells are un-pinned and run on the default against the unchanged
floors.

| cell | default geometry | board geometry |
|---|---|---|
| write ceiling | 100 %, 0 stall cycles | 100 %, 0 stall cycles |
| read in-flight | 0.85 (floor 0.85) | 0.25 (floor 0.24) |
| paging sweep | all 4 modes 100 % | all 4 modes 100 % |

The board-geometry write probe: 0 stall cycles, 8 ACTs.

Formal, `mc_cmd_arb_bank` task `drain_armed`, property `a_drain_armed`: with
the runtime policy off and the page policy not CLOSE, an auto-precharging
column fires only on an armed bank.
- PASS, unbounded.
- The mutant without the gate in `w_sel_ap` fails at step 4.
- The cover is reached at step 4.

Equivalence (Yosys; the plane at HEAD d86eca38c against the new plane, with
`BANK_DRAIN_CLOSE_ARMED` at its default 0) is PROVEN:

| configuration | `$equiv` cells |
|---|---|
| BANK_PICK, DUAL_ISSUE, fast release, `CMD_DELAY` 13 (granite / gabbro) | 13,697 |
| FR-FCFS, the same (scoria) | 8,492 |
| the plane defaults | 12,589 |
| the streak cap on an exact store with lookup (scoria's) | 15,424 |

granite, gabbro and scoria are unchanged.

pumice 75 MHz with the fix and the span rule's CSR reset on
(`ddr2_char_pumice_sku75_i29_2026-12-09.bit`):
- WNS +0.068 / WHS +0.017 ns, under the XDC's 0.2 ns uncertainty.
- 51,871 LUT / 39,726 FF (bpdef 51,922 / 39,726).
- The worst path is the write CAM's drain-queue full flag into BANK_PICK's
  batch and class registers, a cone already in bpdef (+0.291 there); the
  margin is lower.

## A checker blind spot the fix exposed (2026-12-09)

The first full-level regression with the fix failed one cell:
`test_pumice_core_head_rec[bank_mix-head_rec_nolu]` (the exact store without
lookups). Both checkers stopped on "REFab issued with bank 7 ROW OPEN (ACT 14
cyc ago, no PRE)": first the TB's scheduler-side `mc_cmd_history_checker`,
then the DFI-wire copy in `mc_dfi_cmd_path` (`CMD_HISTORY_EN`). It failed
with the fix on and passed with it off (private A/B); deterministic across
seeds.

Trace (fire order): ACT bk7, ACT bk5, RD bk7, then RD bk5 with the
DUAL_ISSUE row lane carrying PRE bk7 in the same word; then PRE bk5 for the
refresh, and REF. At the DFI the lane PRE lands 6 cycles before REF (more
than tRP). The JEDEC-timed DFI slave saw no violation: the traffic is legal.

Both checkers tapped only the main command, never the row lane, so a lane
PRE was invisible to them. With rows auto-precharged on every drain (the
old mode-0 rule) a lane PRE before a refresh almost never happened; with
rows kept open it does.

Fix: `mc_cmd_history_checker` takes the lane as an optional second command
(`cmd2_valid_i` / `cmd2_op_i` / `cmd2_bank_i`, tied off = as before),
recorded beside the main command. The lane is always another bank, proven
by `dual` `a_other_bank`. It is wired in the pumice core TB and in
`mc_dfi_cmd_path` (decoded from the word's top bits). Simulation-only
checkers; no synthesized logic changes. The cell passes at both seeds.

## Board (2026-12-09)

`ddr2_char_pumice_sku75_i29_2026-12-09.bit` (this fix plus the span rule's
CSR reset on; Nexys A7, 75 MHz, `--txn-scale` 4000, the same level cache).

| against | ALL 189 cells | integrity | txn mismatches |
|---|---|---|---|
| fr38r7c | 0.995 (profiles 0.961 .. 0.999) | 189 / 189 ok | 0 |
| bpdef | 1.000 (worst cell 0.990) | 189 / 189 ok | 0 |

Windows mixed, thread 4, against fr38r7c: close_page 0.889 (unchanged),
open_page 0.923 (was 0.891), defaults 0.927 (unchanged).

The board barely moves, as expected:
- `policy_mode` resets to 3 there, where the armed drain rule already
  applied;
- the profiles are dense streams, in which the release never re-arms.

The open TASK-063 gap (windows mixed at about 0.9) is where it was: the
next perf target.

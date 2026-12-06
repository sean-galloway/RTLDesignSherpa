# TASK-012: scoria settings as config bits; scoria's own module id

> Filed 2026-12-06 (Micro Architect): "We should use config bits as much as
> possible for settings." Same day: MC-037 gets "a cfg bit for this, defaulting
> to your recommendation"; scoria's ID register must be unique (0xD4); and
> "add the FR-FCFS restart quiesce too, default off; pumice should have any
> programming guards that scoria is getting" (the common-ip side is
> memory-controllers MC-041).

**Priority:** P1
**Status:** open 2026-12-06; built 2026-12-06, uncommitted, awaiting the
Micro Architect's review
**Owner:** TBD
**Depends on:** scoria TASK-010.

## Scope

1. Every behavioural `scoria_core` knob a CSR, reset = its old build value,
   through a default-off common-ip runtime parameter; structural knobs stay
   parameters, passed through `scoria_top` and `scoria_top_geared`.
2. MC-037 as redefined: one cfg bit, streak cap + AXI-id fairness (reset) or
   BC4 on the fly.
3. `ID.module_id` 0xD2 -> 0xD4 (pumice and granite 0xD2, gabbro 0xD3), field
   desc and every doc / host / test reference.
4. The runtime init restart quiesces on scoria's FR-FCFS core (and BANK_PICK),
   behind a CSR enable.

## Knob table

Runtime = CSR through `mc_scheduler_plane RUNTIME_POLICY_KNOBS = 1`, which
latches the knobs only at a quiescent point (no store entry valid or pending
and no command offered, 512 consecutive cycles: every knob changes what the
core picks AND how its fire stage holds what it picked, e.g. REF_EARLY's
fire-stage tRFC check, CLOSE_ON_DRAIN's ACT hold behind an AP, so a switch
under a command in flight is unsafe; at the quiet point nothing is in the
pipe and every 8-bit row-close window has expired).

| knob (old `scoria_core` parameter) | now | CSR field, reset |
|---|---|---|
| CLOSE_ON_DRAIN | runtime | SCHED_KNOBS.close_on_drain, 1 |
| PREPICK_AP_LAST | runtime | SCHED_KNOBS.fr_prepick_ap_last, 0 |
| AP_NEXT_ROW_EARLY | runtime | SCHED_KNOBS.fr_ap_next_row_early, 1 |
| AP_GUARD_SAME_ROW | runtime | SCHED_KNOBS.fr_ap_guard_same_row, 1 |
| PRE_EARLY | runtime | SCHED_KNOBS.fr_pre_early, 1 |
| AP_ON_CONFLICT | runtime | SCHED_KNOBS.fr_ap_on_conflict, 1 |
| FR_AP_DRAIN_OPEN | runtime | SCHED_KNOBS.fr_ap_drain_open, 0 |
| FR_ANRE_LANE | runtime | SCHED_KNOBS.fr_anre_lane, 1 |
| FR_REF_EARLY | runtime | SCHED_KNOBS.fr_ref_early, 1 |
| FR_PRE_HOLD_HIT | runtime | SCHED_KNOBS.fr_pre_hold_hit, 1 |
| FR_RD_PRIO | runtime | SCHED_KNOBS.fr_rd_prio, 1 |
| PP_OPEN_DRAIN_ARM | runtime (mc_page_policy RUNTIME_OPEN_DRAIN_ARM) | SCHED_KNOBS.pp_open_drain_arm, 1 |
| BANK_AP_DRAIN_ARMED | runtime | SCHED_KNOBS.bank_ap_drain_armed, 0 |
| BANK_AP_SIBLING_HOLD | runtime | SCHED_KNOBS.bank_ap_sibling_hold, 0 |
| BANK_ROW_FIRE_STALE | runtime | SCHED_KNOBS.bank_row_fire_stale, 0 |
| BANK_DIR_OWNS_ROWS | runtime | SCHED_KNOBS.bank_dir_owns_rows, 0 |
| BANK_RD_PRIO | runtime (HAS_RD_PRIO now built; was already a runtime input) | SCHED_KNOBS.bank_rd_prio, 0 |
| BANK_DIR_HOLD_IDLE | runtime | SCHED_KNOBS.bank_dir_hold_idle, 0 |
| FR_WR_STARVE / FR_WR_BURST / FR_DIR_IDLE | runtime | SCHED_FR_DIR.wr_starve 512 / wr_burst 128 / dir_idle 32 |
| BANK_WR_STARVE / BANK_WR_BURST | runtime | SCHED_BANK_DIR.wr_starve 512 / wr_burst 128 |
| MC-037 mode / enable / cap | runtime (not latched: safe any time) | SCHED_FAIR_CFG.bc4_otf 0 / streak_en 1 / streak_cap 16 |
| restart quiesce | runtime, sampled at the restart edge | CTRL.restart_quiesce_en, 0 |
| SCHED_CORE | parameter | selects which pick core is built |
| DUAL_ISSUE, FAST_RD_RELEASE | parameter (runtime enables already in SCHED_POLICY) | builds the row lane / fast release |
| RUNTIME_PICK_MODES | parameter | turns the SCHED_POLICY pick knobs into constants (the SKU fold) |
| ROW_HIT_HELD | parameter | a structure (per-slot hit bit, `mc_row_hit_track`), proven equal to the compare: no behaviour to switch |
| HEAD_HIT_FIRST, BANK_CAM_DEPTH, BANK_CAM_WR_POOL | parameter | store structure / head-record build (not a pick-core knob; changes queue order inside the store) |
| HAS_SNARF, NARROW_EN, WR_MERGE_EN, RD_MERGE_EN, WR_B_AW_ORDER | parameter | AXI-plane / store structures and ordering semantics |
| HAS_STREAK_CAP, RESTART_QUIESCE | parameter (new; scoria builds both) | build the MC-037 plane logic / the quiesce path |
| widths, depths, NUM_ENTRIES, RD_RET_DEPTH, AGE_WIDTH, CMD_DELAY, DFI_*_FIFO_DEPTH, DFI_CDC_EN, HAS_MON / MON_*, CMD_HISTORY_EN / HIST_* | parameter | structural / DV |

Newly passed through `scoria_top` and `scoria_top_geared`: AGE_WIDTH,
ROW_HIT_HELD, HEAD_HIT_FIRST, BANK_CAM_DEPTH, BANK_CAM_WR_POOL,
HAS_STREAK_CAP, RESTART_QUIESCE, WR_B_AW_ORDER, DFI_CMD_FIFO_DEPTH,
DFI_WD_FIFO_DEPTH, DFI_RD_FIFO_DEPTH.

No CSR field was removed (the dead-field list in the MAS stands).

## New CSR registers (scoria_csr, regenerated through bin/peakrdl_generate.py)

- `CTRL.restart_quiesce_en` [8], reset 0 (RSVD_30_8 -> RSVD_30_9).
- `SCHED_KNOBS` @ 0x1A0, `SCHED_FR_DIR` @ 0x1A4, `SCHED_BANK_DIR` @ 0x1A8,
  `SCHED_FAIR_CFG` @ 0x1AC (fields and resets in the table above).
- `ID.module_id` = 0xD4.

## Restart quiesce on scoria

`RESTART_QUIESCE = 1` in `scoria_core` (both cores; MC-041 for the common
side): `mc_xddr3_init_sequencer RESTART_QUIESCE` with the runtime enable,
gabbro's in-flight counters for `quiesce_done`, the enable latched at the
restart edge for the core. CSR reset 0 = the old unquiesced restart.

## Verification (2026-12-06)

See the TASK-012 progress note below and memory-controllers MC-041.
`dv/tests/top/test_scoria_core_modes.py`: `fair_streak_cap` (both cores),
`restart_quiesce` (both cores), `restart_legacy_idle`, `knobs_alt` (both
cores: every knob flipped from its reset value, traffic clean). The restart
cell kills the mutant with `restart_quiesce_en` = 0 (a bank left open in the
DFI model when init completes again).

## Not done here

- The PDFs (unreleased books stay at one rev; the Micro Architect handles them).
- scoria's `scoria_csr.rdl` is not in `bin/check_rdl_regen.py`'s MANIFEST (a
  `bin/` edit, outside this item's file set).
- Formal flats of the touched common-ip modules (`formal/mc_common/...`) are
  stale against the RTL and need a re-flatten.

## Done when

Committed after the Micro Architect's review, the knob CSRs exercised on the
Genesys2 board host (`scoria_g2.py`) at least once.

## Progress 2026-12-06 (uncommitted)

Regression and equivalence results are recorded in memory-controllers MC-041
(scoria gate + func from clean all green, top 16 / 16 including the seven new
`test_scoria_core_modes.py` cells; Genesys2 scoria sim gate 1 / 1). MC-037
measurement: 4 stream row hits pass a waiting read with the cap on (cap 4),
27 with it off or with `bc4_otf` = 1.

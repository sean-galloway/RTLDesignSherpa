<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

> **Common-ip block.** The RTL is `mc_global_timers` (`common-ip/rtl/fub/mc_global_timers.sv`), built as `u_global_timers` inside `mc_scheduler_plane` (`mc_scheduler_plane.sv:1002-1008`). Its general description is owned by [common_mas Chapter 4 — Scheduler Plane and Pick Machinery](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md); [ch02/19](19_global_timers.md) is this book's companion page for the same block. This chapter keeps the pumice provenance and measured history.

# Global Timers (`mc_global_timers`)

**Module:** `mc_global_timers.sv`
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parent macro:** `mc_scheduler_plane`
**Status:** Implemented (per-rank tFAW/tRRD; global tWTR/tRTW/tCCD; strict-flop outputs)

> **Replaces the retired cross-bank timer block.** The original `xbank_timers`
> FUB owned a mix of per-bank AND cross-bank counters. That mix has been split:
>
> - **Per-bank** timing (tRCD, tRP, tRAS, tRC, tWR/tRTP) moved into
>   [`mc_bank_timer`](09_bank_machine.md), stamped per (rank, bank) by
>   `mc_bank_timers`.
> - **Cross-bank / channel-wide** turnaround (tFAW, tRRD, tWTR, tRTW, tCCD)
>   lives here in `mc_global_timers`.
>
> The retired block's cross-rank extras (`tRTRS`, `tCS`, the `last_rd_rank` /
> `last_cmd_rank` chains, and the wide `blocks_*[NR][NB]` broadcast) are **not**
> in the live RTL. `mc_global_timers` emits compact per-rank / global `*_window_ok`
> readiness bits that the arbiter ANDs with `mc_bank_timer`'s `safe_*` outputs.

---

## Purpose

`mc_global_timers` holds the controller-wide DRAM constraints that span banks and
therefore cannot live inside a single bank's timer:

- **tFAW** — no more than four ACT commands within a rolling `t_faw_i` window.
  Tracked **per rank** (each rank has its own 4-deep sliding window) so a
  multi-rank build enforces the device-local four-activate limit independently.
- **tRRD** — minimum cycles between any two ACTs, **per rank**.
- **tWTR** — cycles since the last WR (global; the DQ bus is shared).
- **tRTW** — cycles since the last RD (global; shared DQ bus).
- **tCCD** — cycles since the last column command (global; paces back-to-back
  RD/WR across banks on the shared DQ bus).

The arbiter reads five readiness outputs — `tfaw_window_ok_o[r]`,
`trrd_window_ok_o[r]` (per rank), and `twtr_global_ok_o`, `trtw_window_ok_o`,
`tccd_window_ok_o` (global) — and ANDs the relevant subset into its eligibility
decision alongside the per-bank `safe_*` bits.

---

## Constraint Scope

| Constraint | Scope            | Why                                                                 |
|------------|------------------|---------------------------------------------------------------------|
| `tFAW`     | per rank         | Four-Activate-Window — device-local thermal/power limit             |
| `tRRD`     | per rank         | Minimum ACT-to-ACT stagger inside one DRAM device                   |
| `tCCD`     | global (channel) | Column-to-column pacing on the shared DQ bus                        |
| `tWTR`     | global (channel) | Write → read turnaround on the shared DQ bus                        |
| `tRTW`     | global (channel) | Read → write turnaround on the shared DQ bus                        |

There is **no cross-rank (tRTRS / tCS) tracking** in the live module. `NUM_RANKS`
only sizes the per-rank tFAW/tRRD arrays; for `NUM_RANKS == 1` those arrays are a
single element and the per-rank outputs collapse to a single bit. The DQ-bus
turnaround counters (tWTR/tRTW/tCCD) are single global counters shared across all
ranks because the DQ bus is physically shared.

---

## Synthesis Parameters

| Parameter    | Default            | Effect                                                    |
|--------------|--------------------|-----------------------------------------------------------|
| `NUM_RANKS`  | 1                  | Number of per-rank tFAW windows and tRRD counters         |
| `NUM_BANKS`  | 8                  | Present for interface symmetry; not used to size counters |
| `RKW`        | `clog2(NUM_RANKS)` | Width of `evt_act_rank_i` (min 1)                         |
| `BKW`        | `clog2(NUM_BANKS)` | Bank-select width (interface symmetry)                    |
| `NUM_BG`, `BGW`, `HAS_LS_PAIRS` | 4, 2, 0 | DDR4 long/short pairs and bank-group windows; with `HAS_LS_PAIRS = 0` (pumice) those counters are not built and their readiness outputs are constant 1 |

All timing reload values are runtime CSR-backed 8-bit inputs (`t_faw_i`,
`t_rrd_i`, `t_wtr_global_i`, `t_rtw_i`, `t_ccd_i`) — not parameters.

---

## Per-Rank Trackers

### tFAW window — `r_faw_slots[NUM_RANKS][4]`

Each rank owns a 4-deep pool of 8-bit down-counters (`logic
[NUM_RANKS-1:0][3:0][7:0]`). Every cycle each non-zero slot decrements. On an
ACT to a rank, the slot named by the registered pick `r_slot_pick[k]` is
reloaded with `t_faw_i`. The pick is computed a cycle ahead: the slot with the
smallest remaining count (lowest index on a tie), by a two-level tournament
`f_argmin4` (memory-controllers MC-011); in the cycle of an ACT the next pick
excludes the slot being reloaded (`mc_global_timers.sv:176-240`):

```systemverilog
// next state (one function, shared with the readiness below)
w_faw_nxt[k][i] = (r_faw_slots[k][i] > 0) ? r_faw_slots[k][i] - 1 : 0;
if (w_act_rank[k]) w_faw_nxt[k][r_slot_pick[k]] = t_faw_i;
// the pick for the next ACT
r_slot_pick[k] <= w_act_rank[k] ? w_pick_other[k] : w_pick_all[k];
```

The window is "OK" (an ACT may issue) when at least one of the rank's four
slots will be free; see "Readiness Outputs" below for the exact next-state form.

The "pick smallest count" load policy is equivalent to "replace the oldest
entry," which is the correct rolling-window behavior. It avoids a timestamp FIFO
(which would need a subtractor at check time). Where two slots tie at 0 the
registered pick may name either; both are free, so the published windows are
the same (proved in `formal/mc_common/mc_global_timers`).

### tRRD — `r_trrd_cnt[NUM_RANKS]`

One 8-bit down-counter per rank, reloaded with `t_rrd_i` on each ACT to that rank
(see the ACT block above). `trrd_window_ok_o[r]` is registered from the counter's
NEXT value, as `w_act_rank[r] ? (t_rrd_i <= 1) : (r_trrd_cnt[r] <= 2)`, which keeps the late
`evt_act_i` on a one-bit mux select (see "Readiness Outputs" for why `<= 1` / `<= 2`). It is **not** `(r_trrd_cnt[r] == 0)`: that
was the old form, and flopping it left the gate open for a cycle after the ACT
that should have closed it (pumice ISSUE-018).
An ACT on rank 0 does not affect `r_trrd_cnt[1]`.

---

## Global Trackers (channel-wide)

Three single 8-bit counters shared across all ranks:

| Counter      | Reload trigger        | Reload value       | Drives                |
|--------------|-----------------------|--------------------|-----------------------|
| `r_twtr_cnt` | `evt_wr_i` (WR event) | `t_wtr_global_i`   | `twtr_global_ok_o`    |
| `r_trtw_cnt` | `evt_rd_i` (RD event) | `t_rtw_i`          | `trtw_window_ok_o`    |
| `r_tccd_cnt` | `evt_wr_i` OR `evt_rd_i` (any column command) | `t_ccd_i` | `tccd_window_ok_o` |

```systemverilog
if (evt_wr_i) begin r_twtr_cnt <= t_wtr_global_i; r_tccd_cnt <= t_ccd_i; end
if (evt_rd_i) begin r_trtw_cnt <= t_rtw_i;        r_tccd_cnt <= t_ccd_i; end
```

Each `*_ok` output is asserted when its counter is 0. tCCD reloads on **either** a
read or a write, so it paces every column-to-column gap on the shared bus. tWTR
loads on writes and gates reads; tRTW loads on reads and gates writes.

At DDR2-800 tRTW is typically 0 cycles, but the counter is still synthesized for
parameter consistency and forward-compatibility with DDR3+ where tRTW matters.

> **Note on the tWTR trigger.** In the live RTL, tWTR reloads on the WR
> *command* event (`evt_wr_i`), not on a separate last-write-data-beat strobe.
> The CSR-supplied `t_wtr_global_i` value therefore carries whatever additional
> WL+BL/2 offset the timing programming folds in; there is no data-path
> `wr_last_beat` input to this module.

---

## Readiness Outputs (strict-flop)

The `*_window_ok_o` outputs are **registered** (strict-flop house style), from the
same next-state function the counters load (`mc_global_timers.sv:242-290`). Each
is written so the late `evt_*` strobe drives only a one-bit mux select:

```systemverilog
// next(c) <= 1   <=>   event ? (reload <= 1) : (c <= 2)
w_trrd_ok_nxt[k] = w_act_rank[k] ? (t_rrd_i <= 1)        : (r_trrd_cnt[k] <= 2);
w_twtr_ok_nxt    = evt_wr_i      ? (t_wtr_global_i <= 1) : (r_twtr_cnt    <= 2);
w_trtw_ok_nxt    = evt_rd_i      ? (t_rtw_i <= 1)        : (r_trtw_cnt    <= 2);
w_tccd_ok_nxt    = w_evt_col     ? (t_ccd_i <= 1)        : (r_tccd_cnt    <= 2);
// tFAW: some slot frees next cycle; on an ACT, one other than the slot it claims
w_tfaw_ok_nxt[k] = w_act_rank[k] ? (any_free_other || (t_faw_i <= 1)) : any_free_all;
```

"`<= 1`", not "`== 0`": the gate for cycle C+1 opens when the count will be at
most 1 at C+1, so a window loaded with N on the event at cycle E opens at E + N,
exactly N cycles of spacing (memory-controllers BUG-004; the `== 0` form enforced
N + 1). Registering from the current count instead left every gate open for one
cycle after the command that should have closed it (pumice ISSUE-018).

Out of reset, every `*_ok` output is driven to its permissive value (`'1` /
`1'b1`) so the arbiter is not spuriously blocked before any command has issued.

## Advisory lookahead — `safe_{act,rdwr,pre}_la_o`

These outputs belong to `mc_bank_timer` ([ch02/09](09_bank_machine.md)), not to `mc_global_timers`; the section is kept here because this is where it was first written up.

Added 2026-09-25 for the per-entry arbiter. Its pick pipeline decides on a **registered** bank image and
the command fires four register stages later (`r_bank_*_ready` -> STAGE-1a ->
pre-pick -> output), so a bank inside a tRCD/tRP/tRAS window read as not-ready
even when that window would have closed before the command reached the DRAM.
The arbiter idled through the latency instead of pipelining into it.

Every constraint here is a **saturating down-counter** that decrements once per
cycle, so `r_X <= LA` is exactly "reaches 0 within LA cycles" — the lookahead
is the same AND tree with a different comparator threshold, not a second timer.
`BANK_LA` is the select-to-fire stage count: the plane sets it to 4 for the per-entry arbiter and to 2 for BANK_PICK (`BANK_LA_EFF`, `mc_scheduler_plane.sv:947`), so pumice builds `LA = 2`.

These outputs are **ADVISORY**. A reload can only come from a command the
scheduler itself issues, so the prediction can be wrong; the scheduler's final
stage re-checks the LIVE `safe_*` before anything leaves (see
[ch02/26](26_cmd_arb_bank.md)). A lookahead that guessed wrong therefore costs one dropped
pick, never a JEDEC violation.

Two terms are deliberately **not** extrapolated, and both omissions are
conservative — they can only under-report safety:

- `r_row_valid` is set by an ACT and cleared by a PRE that the scheduler
  itself issues. Predicting it would mean predicting the scheduler from inside
  the timer.
- The auto-precharge self-close **is** autonomous, but it RELOADS tRP when it
  fires, so `r_rp <= LA` is wrong for an AP-pending bank — the true condition
  is `max(preblk, ras) + 1 + t_rp <= LA`. An arm for this was built and
  measured: it changed nothing at any LA, because that ETA (5–7 cycles) exceeds
  the select-to-fire distance (3–4), so it predicts readiness LATER than the
  command arrives and the pick is dropped. Reverted then, on the per-entry
  arbiter. It returned later as `mc_bank_timer` `LA_AP`, which BANK_PICK builds
  (`BANK_LA_AP = 1`): `safe_act_la_o` also asserts for an AP-pending bank whose
  self-close plus `tRP_AP` falls within `LA`, so an RDA/WRA row switch requests
  its ACT exactly tRP after the internal close (`mc_bank_timer.sv:396-425`).
  Pumice builds it.

`LA=0` collapses each term to its `safe_*_o` twin exactly, which is how the
plumbing was gated before the depth was turned up.

**Measured on silicon** (per-entry arbiter, isolated A/B, same bitstream, only `BANK_LA` 0 -> 4):
close-page reads +32.8%, page-hostile col_major +19.2%, streaming +0.5%. The
gain lands where bank timers bind and nowhere else, which is the mechanism.

---

## Observability

All observability outputs are combinational "counter non-zero" flags:

| Signal            | Width | Meaning                          |
|-------------------|-------|----------------------------------|
| `obs_faw_nz_o`    | NR    | Rank's tFAW window currently full (`!w_tfaw_ok[r]`) |
| `obs_trrd_nz_o`   | NR    | `r_trrd_cnt[r] != 0`             |
| `obs_twtr_nz_o`   | 1     | `r_twtr_cnt != 0`               |
| `obs_trtw_nz_o`   | 1     | `r_trtw_cnt != 0`               |
| `obs_tccd_nz_o`   | 1     | `r_tccd_cnt != 0`               |

---

## Interface

### Clocks / Reset

| Signal       | Direction | Description               |
|--------------|-----------|---------------------------|
| `mc_clk`     | input     | Controller clock          |
| `mc_rst_n`   | input     | Active-low async reset    |

### Timing config (CSR-backed)

| Signal            | Width | Constraint          |
|-------------------|-------|---------------------|
| `t_faw_i`         | 8     | tFAW                |
| `t_rrd_i`         | 8     | tRRD                |
| `t_wtr_global_i`  | 8     | tWTR                |
| `t_rtw_i`         | 8     | tRTW                |
| `t_ccd_i`         | 8     | tCCD (CAS-to-CAS)   |

### Events from the arbiter

| Signal            | Width | Description                       |
|-------------------|-------|-----------------------------------|
| `evt_act_i`       | 1     | ACT issued this cycle             |
| `evt_act_rank_i`  | RKW   | Rank of the ACT (selects tFAW/tRRD) |
| `evt_rd_i`        | 1     | RD issued this cycle              |
| `evt_wr_i`        | 1     | WR issued this cycle              |

### Readiness to the arbiter

| Signal               | Width | Description                          |
|----------------------|-------|--------------------------------------|
| `tfaw_window_ok_o`   | NR    | Per-rank: rank may issue another ACT |
| `trrd_window_ok_o`   | NR    | Per-rank: tRRD elapsed               |
| `twtr_global_ok_o`   | 1     | Global: tWTR elapsed (RD may follow WR) |
| `trtw_window_ok_o`   | 1     | Global: tRTW elapsed (WR may follow RD) |
| `tccd_window_ok_o`   | 1     | Global: tCCD elapsed (next column cmd OK) |

### Observability

`obs_faw_nz_o[NR]`, `obs_trrd_nz_o[NR]`, `obs_twtr_nz_o`, `obs_trtw_nz_o`,
`obs_tccd_nz_o`.

---

## Timing Budget

Event → readiness is single-cycle plus the output flop:

```
cycle T:   arbiter asserts evt_act_i, evt_act_rank_i = r
cycle T:   r_trrd_cnt[r] <- t_rrd_i; picked tFAW slot <- t_faw_i
cycle T+1: trrd_window_ok_o[r] = (t_rrd_i <= 1) (registered); with tRRD > 1 another ACT to rank r is blocked
```

The window-ok comparators are small constant compares (`<= 1` on the reload, `<= 2` on the count) behind a one-bit mux on the event, feeding the output
flop, so the path is short. The arbiter combines these with the per-bank
`safe_*` bits; the aggregate eligibility AND is the arbiter's own critical path
(§2.7), not this module's.

---

## Verification Notes (cocotb test plan)

| Scenario                                                            | What it proves                                  |
|---------------------------------------------------------------------|-------------------------------------------------|
| Two ACTs to same rank, gap < tRRD                                   | Second blocked; `trrd_window_ok_o[r]` low       |
| Two ACTs to same rank, gap == tRRD                                  | Second issues exactly at tRRD                   |
| Five ACTs to one rank inside tFAW window                            | Fifth blocked; all four slots non-zero          |
| Five ACTs spanning the tFAW boundary (4 in + 1 aged out)            | Fifth issues; oldest slot returned to 0         |
| Multi-rank: ACTs on rank 0 do not block ACTs on rank 1              | Per-rank tRRD / tFAW isolation                  |
| WR then RD before tWTR elapses                                      | RD blocked; `twtr_global_ok_o` low              |
| RD then WR before tRTW elapses                                      | WR blocked; `trtw_window_ok_o` low              |
| Back-to-back column commands before tCCD elapses                    | Second column blocked; `tccd_window_ok_o` low   |
| Reset → all `*_ok` outputs assert permissively                      | Reset default correctness                       |
| tFAW "pick smallest" evicts the oldest slot                         | Rolling-window load policy                      |

---

## Open Questions / Future Work

- **Cross-rank turnaround (tRTRS / tCS).** The live module has no rank-switch
  DQ-handoff or chip-select-setup tracking. On the DDR2/LPDDR2 board targets
  (single rank, or same-rank streaming) these are met by IOB margin. A true
  multi-rank DDR3/DDR4 build would add a `last_rd_rank` / `last_cmd_rank` pair
  and cross-rank gate here — reserved but not implemented.
- **tWTR from data-path event.** tWTR currently reloads on the WR command event,
  relying on the CSR value to fold in WL+BL/2. A more precise implementation
  would load from the last-write-data-beat strobe; add a `wr_last_beat_i` input
  if characterization shows the command-relative approximation costs bandwidth.
- **Bank-group tCCD (DDR4).** DDR4 splits tCCD into same-group (tCCD_L) vs
  different-group (tCCD_S). DDR2/LPDDR2 have no bank groups, so the single global
  tCCD is exact here; the DDR4 family controller adds per-group tracking.

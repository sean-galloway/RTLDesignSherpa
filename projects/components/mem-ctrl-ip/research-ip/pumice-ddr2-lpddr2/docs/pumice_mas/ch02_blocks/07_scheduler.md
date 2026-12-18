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

> **NOT BUILT IN PUMICE (since memory-controllers MC-043, 2026-12-10).**
> `mc_cmd_arb_frfcfs` is not part of any pumice build. `pumice_core` stops
> elaboration with `$error` when `SCHED_CORE` is anything but BANK_PICK
> (`pumice_core.sv:603-605`), and the record store does not carry the per-entry
> vectors this arbiter reads. Pumice's pick core is `mc_cmd_arb_bank`
> (BANK_PICK) on the record store's head records: see
> [ch02/26](26_cmd_arb_bank.md) for the pick core,
> [ch02/25](25_head_rec_store.md) for the head records, and
> [ch02 macro 02](../ch02_macros/02_command_scheduler_macro.md) for how
> `mc_scheduler_plane` is bound. The module still lives in common-ip
> (`common-ip/rtl/fub/mc_cmd_arb_frfcfs.sv`) for the other controllers that
> select it; [common_mas Chapter 4](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md)
> owns its description.
>
> **Everything below this banner is history:** the per-entry FR-FCFS core as
> pumice built it from 2026-10-22 to 2026-12-08 (and as the A/B reference until
> MC-043). Present-tense wording below describes that retired build, not
> the live pumice controller.

# Command Arbiter (`mc_cmd_arb_frfcfs`) -- history, not built in pumice

**Module:** `mc_cmd_arb_frfcfs.sv`
**Location:** `common-ip/rtl/fub/`
**Category:** FUB (the pick core)
**Parent:** `mc_scheduler_plane` (`g_arbiter`, built only when `SCHED_CORE` is FRFCFS; never in pumice)
**Status:** Not built in pumice since MC-043 (2026-12-10). Kept as the record of pumice's FR-FCFS build.

> **Rearchitected:** the SWAG `scheduler.sv` was a multi-mask priority-encoder
> pipeline (Stages 1–4) over a wide `txn_queue` snapshot with a column-op FSM
> (S_NEED_PRE → S_NEED_ACT → S_NEED_RDWR → S_DONE) and a round-robin W/R toggle.
> That block is retired. Its replacement in pumice was `mc_cmd_arb_frfcfs`, itself retired for pumice by MC-043 — a
> **pipelined, FSM-free** priority picker that reads the CAMs'
> per-entry schedulable vectors and the per-bank / global readiness inputs and emits ONE
> abstract DRAM command per cycle (with `DUAL_ISSUE`, plus one row-lane ACT/PRE
> to another bank). It is instantiated inside
> `mc_scheduler_plane` alongside the timers and refresh; pumice's init and
> mode-register shadow are in `mc_init_plane` (see [ch02/19](19_global_timers.md), [ch02/09](09_bank_machine.md),
> [ch02/11](11_refresh_mgr.md), [ch02/12](12_init_engine.md)).

---

## Purpose

`mc_cmd_arb_frfcfs` picks one abstract DRAM command each cycle and pushes it into
the scheduler → DFI command interface. It is PHY/nphases-agnostic
(the `DUAL_ISSUE` row lane is the one second command); JEDEC timing is enforced by the per-bank (`mc_bank_timers`) and
global (`mc_global_timers`) readiness inputs it consumes. Open-page vs auto-precharge
is decided **inline** from `page_policy_i` or, when enabled, from the per-bank
controls of the runtime page-policy engine `mc_page_policy` — there is no
standalone page predictor (see [ch02/08](08_page_policy.md)).

The enclosing `mc_scheduler_plane` macro wires the arbiter to those timers,
the refresh controller, the page-policy engine, the row-hit tracker, the init
command injection from `mc_init_plane`, and an output command FIFO; the CAM schedulable-entry / commit / issue
ports pass through to `mc_storage_plane`.

## Priority (each cycle)

The pick is a three-stage pipeline (classify and register, per-class select,
output register) whose final stage is an `if/else` cascade producing an abstract
command plus its side-effects (event strobes, CAM commit/issue, refresh grant),
all gated on the command sink accepting the push:

1. **INIT** (`!init_done_i`) — forward the init command verbatim
   (`init_cmd_op/bank/row`; in pumice from the `mc_xddr2_init_sequencer` inside
   `mc_init_plane`).
2. **REFRESH** (`refresh_req_i || refresh_drain_i`) — if any bank is active,
   precharge the lowest active, precharge-ready, un-guarded bank (one/cycle); once
   no bank is active, issue `OP_REF` and assert `refresh_grant_o`. The REF fires
   only under **`w_ref_safe`**: the registered view shows every row closed AND no
   row-affecting command is in flight or inside its 2-cycle guard window AND the
   previous REF's tRFC recovery has elapsed. The registered bank view alone is
   2-3 cycles stale, which let a REFab collide with a just-issued ACT (no PRE) —
   silicon-confirmed as refresh-rate-correlated row corruption. **Mission-mode
   tRFC** (`TIMINGS_RFC_REFI.tRFC` -> `t_rfc_i`) is enforced by an arbiter
   down-counter loaded on each fired REF; while non-zero, ACT picks and further
   REFs are blocked (init-time refreshes use `INIT_TIMING1.t_rfc_wait`
   separately). Column picks also carry a **PRE-only 3-cycle bank guard**
   (`w_pre_col_guard`): without it a conflict-PRE could fire in a
   column-readiness gap and a column then pick against the stale
   row-open image (up to 3 cycles end-to-end) — the RD lands on the just-closed row, its data never
   returns, and the rd reorder CAM's AR-order drain wedges behind it
   forever (found by the parked-victim pattern; latent since the
   bank-parallel refactor; PRE-only because the general `w_guarded` also
   covers RD/WR fires and would throttle same-bank column streaming).
   The `SCHED_POLICY.order_mode` overlay (Axis 1) NARROWS the FR-FCFS
   class masks before the pick. `1 in_order` keeps only each CAM's
   head-of-queue entry, so every channel is strictly FIFO; the arbiter's
   normal read-versus-write preference then chooses the side. `3
   age_threshold` narrows every class to aged entries whenever any exist
   (per-entry 1-bit flags from the CAMs at `SCHED_POLICY.age_thresh`, and
   those flags are registered inside the CAMs so the 16-bit age compare
   never enters the mask cone).

   **Build tier (2026-09-09).** Both modes are in the BASE build. What is
   gated on `+define+PUMICE_ENHANCED` is *global* in_order: comparing the two
   CAMs' oldest relative ages (`w_rd_head_wins`) so the younger head waits.
   That compare — CAM older-matrix, oldest select, 16-bit rel-age mux,
   export, compare, mask, pick — is the cone that misses 75 MHz by about
   20 ps, so it is compiled out by default and the export constant-propagates
   away. On a base bitstream in_order therefore orders *within* each channel
   and may issue a read behind a younger write at the arbiter's preference.
   AXI orders nothing between AR and AW and the read-after-write hazard is
   the write CAM's snarf, so this is a legal ordering; it is simply not the
   global one. Software cannot tell by readback — check the build.
   `SCHED_POLICY.qos_en` makes AxQOS the OUTER pick key: each class first
   narrows to its max-QoS candidates (the CAMs carry AxQOS per entry from
   the AR/AW handshake), then row_sel/col_sel and the oldest tie-break run
   inside that set.
   `SCHED_POLICY.prio_sub` selects the read-vs-write key WITHIN a class:
   0/2 load_over_store (default), 1 none (alternating direction toggle,
   flipped on each fired demand op), 3 age_boost (an age-boosted write
   winner outranks a non-boosted read winner — the `age_thresh` flags
   feed this directly).
   `SCHED_WR_WM` write batching: wr-CAM occupancy >= high_wm arms a
   registered drain in which WRITES outrank reads in every demand class,
   released at <= low_wm (high_wm = 0 disables — the default
   read-priority is bit-identical).
   `SCHED_POLICY.access_pref` reorders the demand-CLASS preference itself
   (0 = bank preparation, the default since TASK-045: after a column a ready
   row command takes the slot, after a row command columns -- the next
   bank's ACT rides inside the current column run; 1 column_first = the
   legacy order, 2 row_first, 3 precharge_first);
   the class is chosen from the possibly-narrowed per-class picks, then
   read-over-write applies within it.
   `SCHED_POLICY.dual_issue` (TASK-047, a `DUAL_ISSUE` build) removes the
   reason for that alternation: a ready demand ACT or PRE to another bank is
   loaded into a second, row-only output register beside the column and
   fires in the same DFI word on `DFI_PHASE.row_phase`, so a bank walk costs
   8 command slots per 8-column row instead of 9. Under bank preparation a
   row command that can ride the lane no longer takes the column's slot;
   one whose bank a column candidate holds still does. The
   row lane fires on the live bank image like the main lane, never beside a
   main-lane row command (so one word carries at most one ACT) and never to
   the main lane's bank; it holds while its bank is in the state it needs and
   is dropped otherwise, without blocking the main lane. Every in-flight and
   fired guard the main lane's ACT / PRE feeds, its fires feed too. The DFI
   command path drives it with its own formatter. Common MAS ch.4 has the
   detail.
   `SCHED_POLICY.row_sel/col_sel` further steer the SELECTION within the
   (possibly narrowed) activate/column classes: population-first
   (most/fewest schedulable entries sharing the candidate's {bank,row},
   an 8x8 match triangle per CAM) with oldest tie-break; 0 = pure oldest,
   and precharge picks are always oldest.
   `w_ref_safe` also carries **`!r_grant`**: the grant-to-
   request-drop round trip is 2 cycles, so without it the branch re-picked a
   SECOND REF while the first still sat in the output register and the
   refresh DOUBLE-ISSUED on the wire — a silent tRFC-between-REFs violation
   for REFab (present in every build before 2026-08-26), fatal for REFpb
   (each command advances the device's bank rotor). With `refresh_kind_i`
   set (REFpb, LPDDR2 `REF_CTRL.mode=2`) the branch instead precharges ONLY
   the device's rotor bank (`refresh_bank_i`, the controller's mirror of the
   device-internal counter) and issues `OP_REFPB` under `w_refpb_safe`
   (same terms, rotor-bank-scoped row check); the recovery counter loads
   `trfc_pb` instead of tRFCab, and the rank-wide ACT block during that
   (shorter) window also provides the JEDEC spacing between consecutive
   REFpb commands. The sequencing is audited by
   `common-ip/rtl/fub/mc_cmd_history_checker.sv` (generate-gated by `CMD_HISTORY_EN`
   inside the scheduler macro, `$fatal` on violation).
3. **COLUMN row-hit** — an issuable RD/WR to an open row.
   **READ-PRIORITY**: with `FR_RD_PRIO = 1` (pumice) a direction register
   gives the column bus to reads by default and hands it to writes when a
   write starves (`FR_WR_STARVE`), the reads run dry, or the holding direction
   stalls (`FR_DIR_IDLE`); the writes keep it for `FR_WR_BURST` columns. Only
   the holding direction's columns are candidates, and the other direction's
   row commands only on banks where the holding direction has no live entry. Without it a ready read wins over a
   ready write (`SCHED_POLICY.prio_sub`). Within each direction, **oldest** (by the
   CAM's age-order matrix) wins the tie-break.
4. **FALLBACK** — no ready row-hit: `ACT` the oldest pending op's row on an idle,
   act-ready, un-guarded bank; or `PRE` a bank that is open on the wrong row.

### Column issuability

The arbiter classifies every entry of both CAMs (a pool of `2 x NUM_ENTRIES`,
32 in pumice) each cycle as a column, ACT or PRE candidate. An entry is a column
candidate (`pool_col_m`) when it is schedulable (`*_sch_valid`), hits the open
row of its bank, and:

- **RD**: `bank_rdwr_ready && w_tccd_fwd_ok && twtr_ok && rd_issue_ready_i`,
  not already in the pick pipeline, and no turnaround block
- **WR**: `bank_rdwr_ready && w_tccd_fwd_ok && trtw_ok && wr_commit_ready_i`,
  same exclusions

A miss on an idle, act-ready bank is an ACT candidate; a miss on a bank open on
another row is a PRE candidate. The row hit is `rd_sch_hit_i` / `wr_sch_hit_i`
in pumice (below), or with `ROW_HIT_HELD = 0` the compare
`bank_row_active && row == bank_open_row[bank]` against the registered bank
image. A speculative hit (the entry's row is the one an ACT just picked or
fired) also classifies as a column; the fire stage re-checks the live row.

**The row hit is held, not compared (memory-controllers MC-033 cut 1,
`ROW_HIT_HELD = 1` in `pumice_core`).** The common arbiter classifies each
pool entry's hit as `bank_row_active && row == bank_open_row[bank]` against
its registered bank image: 2N 13-bit compares, each behind an 8:1 bank mux,
on the column classify cone that sets the 75 MHz floor. In pumice's build the
hit arrives instead as one flop per CAM slot from `mc_row_hit_track` in
`mc_scheduler_plane`: loaded from a compare of the AR / AW push the cycle
before the slot becomes visible, cleared when the slot's bank closes, and
recomputed when the bank opens a row, against one of two broadcast buses (the
bank timers open at most two rows a cycle). The held bit equals the compare
in every cycle (`formal/mc_common/mc_row_hit_track`), so the pick is
unchanged; the same tracker's next-state bit replaces the plane's own 2N
compares for the page policy's open-row demand. It needs `WR_MERGE_EN = 0`:
write combining's fill-time allocation loads a row the push never carried,
so `pumice_core` builds the tracker only without it.

plus three guards added with the 2026-09-08/09 bandwidth work:

- **Auto-precharge stale-image guard** — `!(w_ap_bank[b] && w_col_inflight_bank[b])
  && !r_ap_closing[b]`. A column to a bank with an auto-precharge column
  already in flight would be picked against a row image the AP is about to
  invalidate. The mask is gated on `w_ap_bank[b]` so it costs nothing when the
  access is not auto-precharging; an ungated version throttled same-bank
  column streaming. With `AP_NEXT_ROW_EARLY` (pumice's build, memory-controllers
  MC-032) the read side turns the row at the JEDEC floor (tRTP + tRP_AP +
  tRCD): the next row's ACT classifies from the RDA in the cycle it fires,
  a cycle ahead of `r_ap_closing`, when no column waits in the STAGE-1a
  snapshot (`w_col_pend`; an early ACT holds at the fire stage until tRP is
  met, and with other banks' columns ready that hold costs more than the
  cycle), and that row's speculative column is not
  held by the AP column guard, which protects the closing row; the fire
  stage still requires the live row (`w_col_row_ok`). Writes keep the later
  classify: an early write-side ACT holds behind tWR + tRP_AP and stalls the
  pipe.
- **Forward tCCD** — `w_tccd_fwd_ok` replaces the flopped global `tccd_ok` on
  the column masks. The counter reloads on column **selection** (not on fire)
  and compares `<= 1`, so the period is exactly tCCD. Stacking the old
  fire-reloaded gate on top of it made the period tCCD+4 and halved read
  throughput at tCCD=4.
- **Refresh column block** — `w_ref_col_block[b]`: columns to the banks a
  pending refresh is going to close are not selectable (all banks for REFab,
  the rotor bank for REFpb). Without it the x16 reorder case livelocked —
  refresh pending, bank 0 open, eight row-hit entries, and the pick pipeline
  re-selecting a bank-0 column every cycle whose in-flight guard blocked the
  very PRE the refresh was waiting for.

The candidate masks are registered (STAGE-1a), re-intersected with the live
`*_sch_valid`, and each class is reduced to one winner per direction (STAGE-1b):
the oldest entry by the registered age-order matrix (`*_sch_older`), or
population-first under `SCHED_POLICY.row_sel/col_sel`. Precharge picks are
always oldest. The output stage chooses the class by `SCHED_POLICY.access_pref`
(bank preparation by default) and applies the read-priority rule above within
it. History: the pumice-era arbiter instead drove `N_LU = NUM_BANKS` CAM lookups
with `{bank, open row}` and scanned the hits for the max `rd_lu_age`.

The output stage re-checks `wr_commit_ready_i`, `rd_issue_ready_i` and the ACT
gate **live**, because the pick pipeline is three stages deep and a readiness
that was true at selection can be false at issue. The ACT case was found by
probe: an ACT selected in the one cycle between a refresh's tRFC expiring and
the next pulled-in REF firing reached the output with `rfc_busy` set.

### Auto-precharge (inline page policy)

```
w_ap = (page_policy_i == PAGE_POLICY_CLOSE);
```

A column op becomes `OP_RDA` / `OP_WRA` when the auto-precharge decision is
set, else `OP_RD` / `OP_WR`; `evt_ap_o` tells the bank timers to model the
auto-precharge. The decision is the legacy flat `w_ap`
(`page_policy_i == CLOSE`) unless the runtime page-policy engine is active,
in which case it is per-bank (`ap_close[bank]`) and the engine may also
request idle-timeout closes as the arbiter's lowest-priority pick — see
[ch02/08](08_page_policy.md). (`PAGE_POLICY_HAPPY_HYBRID` was retired
2026-08-25; the enum encoding maps to build default.)

## The in-flight shadow, and where timing is actually enforced

Reworked 2026-09-25. The two paragraphs below describe **one** mechanism; they
used to be nine ad-hoc masks.

### Why any guard exists at all

`mc_bank_timer` is meant to BE the authority — its `safe_*` outputs are a
combinational AND of the counters, a single register stage, no FSM lag. But the
arbiter drives the `set_*` strobes at **FIRE** (`evt_act_o = w_fire_out &&
r_do_act`) while it **SELECTS** three to four registered stages earlier. So up
to four commands are in flight that the timers have never been told about, and
`safe_*` reports safe because it has not seen them. Every bank guard in this
block covers that single gap.

They were built in separate `always_comb` blocks spread over ~200 lines, which
hid the fact that they are the SAME QUESTION asked over different stage
subsets. They now derive from one matrix —
`w_if_{preact,col}_{sel,pre,out}` over the SEL / PRE / OUT stages — and the
composites (`w_prepick_guard`, `w_col_inflight_guard`, `w_preact_bank_guard`,
`w_guarded`) keep their exact previous subsets. Nothing downstream changed;
what changed is that "what is in flight" has ONE definition instead of nine.

### Final-stage timing authority

The op sitting in the output register is re-checked against the **LIVE**
`bank_*_ready_i`, and may not fire until that says safe:

```
w_out_safe   = live bank readiness for the op in the output register
w_out_hold   = r_pick_valid && !maint_busy && !zq_busy
               && (w_act_hold || w_col_hold || w_pre_hold)
w_out_reject = r_pick_valid && !w_out_safe && !w_out_hold
w_out_ready  = !r_pick_valid || (cmd_ready_i && !w_out_hold) || w_out_reject
w_fire_out   = r_pick_valid && cmd_ready_i && w_out_safe
```

A pick that is not safe is **dropped** unless it is one of the bounded holds:
an ACT waiting on tRP / tRC / tFAW / tRRD (or tRFC under `FR_REF_EARLY`), a
column whose live row matches and whose tRCD is within the timers' lookahead
(`bank_rdwr_ready_la_i`), or under `PRE_EARLY` a PRE whose tRAS / tRTP / tWR is
within the lookahead. An unbounded hold freezes `w_out_ready` and head-of-line
blocks the whole pipeline behind one bank — measured as a regression
(close-page 30.77% -> 28.57%) when an earlier speculative-column attempt did
exactly that, which is why every hold is bounded by a timer. Dropping is lossless: every CAM commit is qualified
by `w_fire_out` (`wr_commit_valid_o` / `rd_issue_valid_o`), so an unfired entry
stays schedulable and is simply re-picked. Refresh and init carry no bank and
are never gated here.

This is what makes the bank timers' **advisory lookahead** safe to act on (see
`10_xbank_timers.md`): the pick pipeline may decide optimistically on
`safe_*_la`, because the last stage enforces the truth. Rejects are attributed
to `stall_banktimer_o`, not `stall_bp_o`.

In practice the gate never rejects — the front end is conservative enough that
it measures zero on every workload run. That is the correct outcome, not a dead
path: it is what allows the front end to be relaxed at all.

---

## Per-bank ACT/PRE re-issue guard

Because `mc_bank_timers` register their readiness outputs (a 2-cycle latency
from an `evt` to `act/pre_ready` dropping), a purely combinational arbiter would
re-issue ACT/PRE to the same bank before the timers reflect it. The arbiter keeps
a **2-cycle per-bank guard** (`r_guard0`, `r_guard1`; `w_guarded = guard0 |
guard1`) set on any accepted **ACT, PRE or column**, and skips guarded banks in
the refresh-PRE and fallback paths. Columns are included because a column fired
<2 cycles ago has not yet dropped the bank's registered `pre_ready` (tRTP/tWR
load), so an unguarded PRE — normal or refresh-drain — could precharge on stale
readiness.

Column ops still need no guard **against each other**: both CAMs drop a
committed/issued slot from `*_sch_valid` the next cycle (`r_sched` on the write
side; the read entry is freed at issue), and the arbiter's per-entry in-flight
masks cover the cycles before that, so the arbiter never re-issues the same
slot. The shared-DQ-bus
occupancy (a BL burst owns the DQ bus for `BL/DFI_RATE` dfi cycles) is a
`dfi_clk`-domain constraint enforced **downstream** in `mc_dfi_cmd_path`
(`COL_BURST_CYC`), not here — the CDC decouples `aclk` command issue from
`dfi_clk` DQ timing.

## Write data must lead the command

**The command stream cannot be back-pressured to wait for write data.** JEDEC
spacing (tRFC, tRP, tCCD) is enforced by the timers at the arbiter, but the
command then crosses the in-order scheduler command FIFO and the command CDC.
Any stall downstream of the timers **compresses** the spacing of everything
already queued behind it: commands that the arbiter separated correctly arrive
at the DRAM bunched together. Holding a write command until its data showed up
is exactly such a stall, and it produced real tRFC and tRP violations.

So the invariant is inverted: the data is made to lead the command, and nothing
downstream ever has to wait. Four mechanisms, all landed 2026-09-09:

1. **Rate-matched commit.** `mc_wr_data_cam` only accepts a commit when the
   DFI write-data path has room for it, evaluated at **decision time** rather
   than after the fact (`WR_DRAIN_AHEAD`, with the occupancy counter
   registered). An earlier version predicated on the *current* occupancy and,
   with the one-cycle decision-to-fire latency, refused commits it had already
   promised — the CAM and the arbiter deadlocked for 29373 cycles.
2. **Fixed command delay.** The scheduler's command FIFO releases each command
   a fixed `CMD_DELAY` cycles after the arbiter's decision. Because *every*
   command is delayed alike, spacing is preserved exactly; only latency moves,
   by `+CMD_DELAY`. `CMD_DELAY = 0` selects the automatic
   `5 + 2 * BURST_WORDS`, which is the write-data lead a burst needs; a fixed 6
   was not enough at BL8.
3. **Staged-token gate as a checked invariant.** `mc_dfi_cmd_path` still
   holds a write command until its data is staged, but with (1) and (2) in
   place that gate should never engage. It is instrumented rather than trusted:
   the block counts the cycles it holds and the throughput tests assert the
   count is **zero**. A non-zero count means the lead has been lost upstream.
4. **Free at fetch-last.** The write CAM frees its entry when the data is
   *fetched* out, not when it is consumed at the DFI. With the command delayed,
   consume-last held each entry about 30 cycles, and eight entries cannot cover
   a burst every four — W back-pressured for 222 cycles in the write ceiling
   test. The B response rides the skid tag, so nothing needs the entry after
   the fetch.

This is structurally what LiteDRAM does: its multiplexer drives the DFI
directly and only chooses a write command once that write's data is at the head
of the write FIFO. There is no command queue downstream of the timing decision.

## Interface (arbiter)

| Group                     | Direction | Notes                                                        |
|---------------------------|-----------|--------------------------------------------------------------|
| `page_policy_i`           | in        | OPEN / CLOSE (HAPPY_HYBRID retired 2026-08-25)               |
| init passthrough          | in        | `init_done_i`, `init_cmd_{valid,op,bank,row}_i`             |
| refresh                   | in/out    | `refresh_req_i`, `refresh_drain_i`, `refresh_grant_o`       |
| per-bank readiness        | in        | `bank_{act,rdwr,pre}_ready_i`, lookahead `bank_{act,rdwr,pre}_ready_la_i`, `bank_row_active_i`, `bank_open_row_i` (`[NUM_RANKS][NUM_BANKS]`) |
| global readiness          | in        | `tfaw_ok_i`, `trrd_ok_i` (per-rank), `twtr_ok_i`, `trtw_ok_i`, `tccd_ok_i` |
| wr CAM entries + commit   | in/out    | `wr_sch_{valid,bank,row,col,older,pend,age_exceed,qos,head_rel}_i`, `wr_sch_hit_i` (`ROW_HIT_HELD`), `wr_commit_ready_i`, `wr_commit_{valid,slot}_o` |
| rd CAM entries + issue    | in/out    | `rd_sch_{valid,bank,row,col,older,pend,age_exceed,qos,head_rel}_i` (`rd_sch_pend_i` tied 0 in pumice), `rd_sch_hit_i` (`ROW_HIT_HELD`), `rd_issue_ready_i`, `rd_issue_{valid,slot}_o` |
| maintenance slot          | in/out    | `maint_{req,op,bank,row,col,extra,busy}_i`, `maint_grant_o` (training plane) |
| event strobes             | out       | `evt_{act,rd,wr,pre,ap}_o`, `evt_{rank,bank,row}_o` (to timers) |
| command push              | out/in    | `cmd_{valid,op,rank,bank,row,col,ap}_o`, `cmd_ready_i`      |

## Side-effects (all gated on `w_fire = w_valid && cmd_ready_i`)

- `evt_act/rd/wr/pre_o` — strobe the bank + global timers on an accepted issue.
- `wr_commit_valid_o` / `wr_commit_slot_o` — on an accepted WR/WRA, mark the wr
  CAM slot scheduled (enqueue to its drain FIFO).
- `rd_issue_valid_o` / `rd_issue_slot_o` — on an accepted RD/RDA, mark the rd CAM
  slot issued (enqueue to its issue FIFO).
- `refresh_grant_o` — on an accepted `OP_REF`.

`cmd_valid_o` is asserted whenever a command is picked; `cmd_rank_o` is tied to
rank 0 (`RK0`) — v1 is a single-rank pick.

## Pumice's FR-FCFS build (2026-12-05, history)

Between 2026-11-29 and 2026-12-05 the arbiter gained a set of build options that bring pumice level with granite's BANK_PICK core. Each defaults off in common-ip, so scoria and andesite are unchanged. [common_mas section 8.2](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md) describes each rule; this table records what `pumice_core` builds.

| Option (`pumice_core` name) | Pumice | Item | Effect in one line |
|----------------------------|-------------|---------------|--------------------------------------------|
| `NUM_ENTRIES` | 16 | MC-031 | 16 entries per direction in the pooled CAM store, a 32-entry pick pool |
| `PREPICK_AP_LAST` | 0 | MC-031 | close-on-drain decided at the fire stage alone; the pre-pick hint was the 75 MHz worst path at 16 entries |
| `TIMINGS_RP_AP` CSR | wired | MC-031 | the self-close tRP per column path (`t_rp_ap_rd_i`, `t_rp_ap_wr_i`) |
| `AP_NEXT_ROW_EARLY` | 1 | MC-032 | read row turn behind an RDA at tRTP + tRP_AP + tRCD |
| `ROW_HIT_HELD` | 1 | MC-033 cut 1 | row hit held per CAM slot (`mc_row_hit_track`); needs `WR_MERGE_EN = 0` |
| `AP_GUARD_SAME_ROW` | 1 | BUG-007 | a row's auto-precharge columns go back to back |
| `PRE_EARLY` | 1 | BUG-007 gap 1 | demand PRE classified against the pick, held at the fire stage |
| `AP_ON_CONFLICT` | 1 | BUG-007 gap 2 | a column auto-precharges when another row waits on its bank |
| `FR_AP_DRAIN_OPEN` | 0 | BUG-007 gap 2 | close on drain under page mode 0; measured, not taken |
| `FR_ANRE_LANE` | 1 | BUG-007 gap 3 | the early next-row ACT rides the row lane |
| `FR_REF_EARLY` | 1 | BUG-007 | refresh drain PRE and the ACT behind a REF held at the fire stage |
| `FR_RD_PRIO` (512 / 128 / 32) | 1 | BUG-007 gap 4 | read-priority direction register in place of the write-drain watermarks |
| `FR_PRE_HOLD_HIT` | 1 | ISSUE-012 | no demand PRE on a bank whose open row still has live demand |
| `PP_OPEN_DRAIN_ARM` | 1 | MC-035 | page mode 0 closes on drain where the page-policy predictor has armed the bank |

: Table 2.7.1: Pumice's FR-FCFS build options

The row lane also drops a held command while a refresh or ZQ request is pending (memory-controllers BUG-006; before the fix a lane command held through a refresh hung the board at four threads). On the Nexys A7 at 75 MHz the fr38 build (all of the above) is ahead of granite or within 2% of it on every characterization cell (granite never leads by more than 2%); see the DDR2 characterization comparison of 2026-12-05.

## v1 scope / TODO (history)

- **Single-rank** pick (`RK0 = 0`); multi-rank arbitration is memory-controllers MC-050 (open, 2026-12-17).
- `PAGE_POLICY_HAPPY_HYBRID` was retired 2026-08-25; per-bank auto-precharge comes from `mc_page_policy` (see [ch02/08](08_page_policy.md)).
- The write-drain watermarks exist in the arbiter; pumice builds `FR_RD_PRIO`, the read-priority direction register, in their place (table above). Powerdown is a TODO.
- The pumice-era unused CAM buses (`wr_lu_id_i`, `rd_lu_id_i`,
  `*_oldest_slot_i`) no longer exist; the common arbiter takes per-entry vectors.

## Enclosing macro: `mc_scheduler_plane` (history)

This table is the pre-MC-043 binding. The live pumice binding has no `u_hit_track` and no `u_arbiter`; it builds `g_bank_pick.u_bank_pick` and `u_cmd_release` instead (see [ch02 macro 02](../ch02_macros/02_command_scheduler_macro.md)).

In the pre-MC-043 pumice configuration (`HAS_INIT_SEQUENCER = 0`, `HAS_MODE_REGISTER = 0`; init and the MR shadow are in `mc_init_plane`) the macro instantiates, on a single `aclk`:

| Instance          | Module               | Role                                              |
|-------------------|----------------------|---------------------------------------------------|
| `u_refresh`       | `mc_xddr2_refresh_ctrl`       | tREFI + postpone; enabled after init              |
| `u_page_policy`   | `mc_page_policy`     | runtime auto-precharge / timeout-precharge engine |
| `u_bank_timers`   | `mc_bank_timers` | per-(rank,bank) safe timers + open-row            |
| `u_global_timers` | `mc_global_timers`      | tFAW/tRRD (per-rank), tWTR/tRTW/tCCD (global)     |
| `u_hit_track`     | `mc_row_hit_track`   | per-slot held row hit (`ROW_HIT_HELD`)            |
| `u_arbiter`       | `mc_cmd_arb_frfcfs` | the pick core (above)                             |
| `u_cmd_fifo`      | `gaxi_fifo_sync`     | output command FIFO, packs `{ap, col, row, bg, bank, rank, extra, op}` (`w_cmd_wr_data`; `extra` carries the MRR flag), depth `CMD_FIFO_DEPTH` (default 16) |

The arbiter pushes into `u_cmd_fifo`; the FIFO read side is the macro's
`cmd_*_o` command stream to the DFI plane. `busy_o` is
`!init_done || refresh_req || w_cmd_rd_valid || (|w_bank_row_active[0])`
(`mc_scheduler_plane.sv:1393-1394`): init not done, a refresh requested, a
command waiting at the FIFO read side, or any rank-0 bank open. In pumice
`init_done` is `init_done_i` from `mc_init_plane`, and `pumice_core` leaves
`busy_o` open.

Issue rate is **one command per `aclk`** (plus the `DUAL_ISSUE` row lane). The arbiter never sees the DFI
multi-phase dimension — the DFI plane packs phases downstream. Selection is
FR-FCFS: row hits first, then oldest by wrap-safe CAM age, with the options in
the table above. The runtime pick modes, AxQOS ordering included, are present
while `RUNTIME_PICK_MODES = 1` (the arbiter default) and tie off to plain
FR-FCFS at 0; `pumice_core` builds 0 on the FPGA SKU. The fire stage holds a pick that is ready within the timers'
lookahead rather than dropping it (common MAS section 8). There is no
`SCHEDULER_MODE` OOO/INORDER synthesis switch.

## References

- Rixner, Dally, Kapasi, Mattson, Owens, "Memory Access Scheduling," ISCA 2000. [PDF](../../../../../references/MemoryAccessScheduling__Rixner2000.pdf)

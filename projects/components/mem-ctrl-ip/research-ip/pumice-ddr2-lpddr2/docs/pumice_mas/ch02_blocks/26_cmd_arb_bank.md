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

> **Common-ip block.** The RTL is `mc_cmd_arb_bank` inside `mc_scheduler_plane`; its microarchitecture is owned by [common_mas chapter 4, section 8.3](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md). This page records pumice's configuration of it and the pumice measurements (TASK-063).

# BANK_PICK on the Head-Record CAM Store (`mc_cmd_arb_bank`)

**Module:** `mc_cmd_arb_bank.sv` (`g_bank_pick.u_bank_pick`)
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parent:** `mc_scheduler_plane`
**Status:** Implemented; selected by `SCHED_CORE = BANK_PICK` or forced by `HEAD_REC_STORE = 1`

## Purpose

Pumice carries two implementations of FR-FCFS: BANK_PICK on the head-record CAM store, the default since 2026-12-08 (the Micro Architect; pumice TASK-063's target), and the per-entry arbiter (`mc_cmd_arb_frfcfs`, [ch02/07](07_scheduler.md)), the A/B reference, `SCHED_CORE = 0`. BANK_PICK picks once per cycle among per-(bank, direction) candidates formed from the registered head records ([ch02/25](25_head_rec_store.md)), classifies each against the bank image, registers the winner and re-checks it at the fire stage on the live timers. On the CAM store it adds two features, each behind a parameter that defaults off (granite and gabbro are bit-identical; formal `equiv` passes):

- **`CAM_LOOKUP`**: the row-hit lookup lane overrides a pair's candidate when its head is absent or neither a row hit nor age-exceeded, a column instead of a PRE; after a column fired from the lane, the pair re-takes the lane the next cycle.
- **`DIR_ADAPT`**: the adaptive read / write switch, with its thresholds in `SCHED_DIR_ADAPT` / `SCHED_DIR_STARVE`.

`HEAD_REC_STORE = 1` also turns on MC-034's BANK_PICK knobs (`BANK_AP_DRAIN_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE`, `BANK_RD_PRIO`), the configuration that took BANK_PICK level with the per-entry arbiter on pumice. `DIR_OWNS_ROWS` and a fixed `DIR_HOLD_IDLE` are not taken: the adaptive switch's blocked-owner close replaces them (`DIR_OWNS_ROWS` cost the windows mixed cell 7 %).

### Figure 2.3: BANK_PICK on the head-record CAM store

![BANK_PICK on the head-record CAM store](../assets/graphviz/18_cmd_arb_bank.png)

**Source:** [18_cmd_arb_bank.dot](../assets/graphviz/18_cmd_arb_bank.dot) (derived from the common MAS figure, kept in step)

## The pair candidate and the lookup lane

| Pair state | Candidate |
|---|---|
| no shadow; head valid and a hit or age-exceeded | `head` |
| no shadow; lane valid; head absent or neither a hit nor aged | the lane (`w_cand_lu`) |
| pop shadow (`r_shadow`, lagged records: the pair fired a column last cycle) | `head2` |
| lane re-take (`r_shadow_lu`: that column came from the lane) | the lane if valid, else `head`; never `head2` |

: BANK_PICK pair candidate (pumice HEAD_REC_STORE, lagged records)

Before the re-take a lane column left its pair with no candidate for a cycle: on multigen incremental, where readers interleave rows in a bank, read columns issued every other cycle (990 two-cycle gaps against the per-entry arbiter's 3,770 one-cycle gaps), the reads hit the write-starvation bound sooner, and the cell ran at 0.825 / 0.840 of the per-entry arbiter. With the re-take: 0.978 / 0.984.

#### Waveform 2.2: CAM_LOOKUP lane fire and re-take on a lagged store (simulated)

![CAM_LOOKUP lane fire and re-take](../assets/waves/22_cam_lookup_lane_retake.png)

**Source:** `design/waves/22_cam_lookup_lane_retake.json` (Verilator run of the real `mc_bank_head_records`, `mc_bank_timers` and `mc_cmd_arb_bank`; settings in the figure). RD s0 fires from the head at cycle 10; at 11 the pop shadow offers `head2` (s1, a miss) and nothing fires, although the lane already shows s2; at 12 the lane overrides the "s1 miss" head and RD s2 fires; at 13 and 14 `r_shadow_lu` re-takes the fresh lane and RD s3, then RDA s4, fire: three lane columns on consecutive cycles.

## The adaptive read / write switch

Without `DIR_ADAPT` BANK_PICK turned the bus whenever the current direction had no column pending: 97 turns on the concurrent `col_major_interleaved` cell where the per-entry arbiter turned 10. A fixed hold of 8 cycles fixed that cell only, and the Micro Architect asked for an adaptive mechanism. The switch, ported from the per-entry arbiter's `RD_PRIO` register, lets the bus leave the owner only when the other side has live heads and the owner is dry, has fired no column for max(`idle`, tRTW or tWTR), the other side has waited `starve` cycles, write pressure crossed `wr_hi` (off at reset), or the write hold hit its cap. Every term is a flop or a registered compare.

**The 64-column runs.** With the switch but without the owner's close, the concurrent `col_major_interleaved` cell ran exactly 64 columns per direction and turned 58 times. A probe at every turn found the same state: the owner held heads in banks 0 and 1 only, both row misses, on rows the other direction held open with its own queued hits. The injector's 8-burst window wraps to bank 0 after one bank pass, the waiting side had opened bank 0, and BANK_PICK's precharge courtesy parked the owner until the stall term turned the bus. The fix lets a blocked owner close the other side's row (`close` = 0: at once, as the per-entry arbiter's owner does): read runs 434-494 / write 130 columns against the per-entry arbiter's 469-491 / 130, and 9 turns against 10.

| Measured alternative (proxy) | Result |
|---|---|
| `close` 1 / 2 / 4 idle cycles | 19 turns; 0.89 / 0.85 / 0.81x |
| `idle` 8 / 16 | worse on both losing cells |
| `wr_hi` 12 | no effect on the cell; multigen 0.85x; a bus turn every ~100 cycles on concurrent `col_major_interleaved` (0.69x) |
| store `age_exceed` as a starvation term | 58 turns: it is the short per-bank reorder bound; dropped |
| `close_excl` 1 | windows mixed 0.889 -> 0.915, concurrent `col_major_interleaved` 0.980 -> 0.933; rejected, resets 0 |

: DIR_ADAPT alternatives measured on pumice (TASK-063)

| Mixed-direction segment (turns, proxy) | per-entry arbiter | old rule | adaptive |
|---|---|---|---|
| concurrent seg 0..7 | 10 10 14 10 10 10 14 10 | 11 9 13 28 9 9 13 32 | 9 9 13 9 9 9 13 9 |
| multigen seg 0..7 (after the lane re-take) | 22 18 26 20 24 18 26 20 | -- | 22 17 25 21 22 17 25 23 |
| windows seg 0..2 (mixed) | 34 34 34 | -- | 35 35 35 |

: Bus turns per segment

#### Waveform 2.3: DIR_ADAPT turn on a stalled owner, then on a dry owner (simulated)

![DIR_ADAPT turn on a stalled owner](../assets/waves/21_dir_adapt_stall_turn.png)

**Source:** `design/waves/21_dir_adapt_stall_turn.json` (same bench; `dir_idle` 2, tRTW 6, tWTR 4). Reads own the bus; after RD s1 at 25 and a PRE at 27 the owner fires no column; `r_cur_idle` reaches max(2, tRTW 6) = 6 at 32, `r_stalled` and `w_adapt_go` rise at 33, and `r_dir` turns to writes at 34 (WR s0, s1 at 34 and 35). The writes run dry at 37 and the bus turns back to reads at 39, when the read column is ready after tRCD.

## CSRs

| Register | Fields (reset) |
|---|---|
| `SCHED_DIR_ADAPT` (0x1D0) | `en` (1), `close_excl` (0), `close` (0), `wr_hi` (0 = off), `wr_lo` (4), `idle` (32) |
| `SCHED_DIR_STARVE` (0x1D4) | `starve` (512; 0 = no bound) |

: BANK_PICK direction CSRs (read only on HEAD_REC_STORE builds)

The resets are the measured recommended values (the per-entry arbiter's `FR_DIR_IDLE` and `FR_WR_STARVE`). On a `HEAD_REC_STORE` build two write-starvation bounds coexist: `BANK_RD_PRIO`'s `wr_starve` (the read-priority register, checked first) and `SCHED_DIR_STARVE`.

## Measured against the per-entry arbiter

Board, Nexys A7 at 75 MHz, txn-scale 4000, against the per-entry arbiter's replay (`fr38r`): bitstream `hrcam13` reached **0.995 over 189 cells, every cell clean**: multigen 0.997 (0.924 before the work), concurrent 0.999, windows 0.960. Open: windows mixed (0.90-0.93) and random reads, where the per-entry arbiter opens rows about 11 cycles ahead of use and BANK_PICK just in time (2-4 cycles); an ACT lookahead in the row lane is diagnosed and not built. The per-entry arbiter stays pumice's default until BANK_PICK on the CAM store matches or beats it on every profile family with 0 mismatches; that call is the Micro Architect's.

## Verification

- Flip-bound test `test_ddr2_char_perf_dir_flip[frfcfs|head_rec|head_rec_lag]`: at most 16 turns per mixed segment, at most one per 8 columns, no same-direction gap over 768 cycles. Per-entry arbiter 10 turns, exact records 11, lagged 9; with `SCHED_DIR_ADAPT.en = 0` the mutant turns 91 times and fails.
- Formal `formal/mc_common/mc_cmd_arb_bank`: equiv (the default build against the reference), equiv_n4, dual, dual_mc034, zq, rdprio and their covers pass.
- Signal contracts: the switch decision (`w_adapt_go`, `w_xdir_ok`, `w_dir_nxt`, `w_own_blk`) and the candidate select (`w_cand`, `w_cand_lu`) are computed maps in `pumice_signal_contracts.xlsx` ("K-maps BANK_PICK", "K-maps CAM_LOOKUP").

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

> **Common-ip block.** The RTL is `mc_cmd_arb_bank` (`common-ip/rtl/fub/mc_cmd_arb_bank.sv`), instantiated as `g_bank_pick.u_bank_pick` inside `mc_scheduler_plane` (`mc_scheduler_plane.sv:1501-1527`). Its general microarchitecture is owned by [common_mas chapter 4](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md); the record-store additions are designed in `common-ip/docs/mc_record_store.md` section 5. This page records pumice's configuration of the core and the pumice-specific behaviour.

# BANK_PICK on the Record Store (`mc_cmd_arb_bank`)

**Module:** `mc_cmd_arb_bank.sv` (`g_bank_pick.u_bank_pick`)
**Location:** `common-ip/rtl/fub/`
**Category:** FUB (the pick core)
**Parent:** `mc_scheduler_plane` (`u_core.u_sched_plane`)
**Status:** Implemented; pumice's only pick core since memory-controllers MC-043 (2026-12-10)

## Purpose

BANK_PICK is the one scheduler pumice builds. `pumice_core` stops elaboration if `SCHED_CORE` asks for anything else (`pumice_core.sv:603-605`); the per-entry arbiter of [ch02/07](07_scheduler.md) is history for pumice. Each cycle the core picks among 2 x `NUM_BANKS` pairs (pair p = 2 x bank + direction, direction 0 = read), each pair's candidate formed from the registered head records of [ch02/25](25_head_rec_store.md), and issues one DRAM command, plus one row command on the `DUAL_ISSUE` row lane.

Three stages, every stage fed by flops (module header, `mc_cmd_arb_bank.sv:14-41`):

1. **DECODE** (per pair): classify the candidate against its bank. Row hit: column; open row, miss: PRE; closed: ACT. Each is gated by the bank timers' advisory lookahead with `LA` = the pipe depth, 2 (`BANK_LA_EFF`, `mc_scheduler_plane.sv:947`), and registered into `r_req` / `r_cls`.
2. **ARBITER**: round-robin rotor over the request bits with the age flag as a priority overlay, the row/column alternation and the direction register, registered as the winner (`r_win_*`).
3. **FIRE**: the JEDEC authority. It re-reads the live `safe_*` bits, the live row-active bit, the forward tCCD counter, the direction turnarounds and the refresh demand blocks; a winner waiting on a timer holds, a winner whose class no longer applies is released and re-arbitrated. A column fire is the record's issue (read) or commit (write) to the store.

### Figure 2.2: BANK_PICK on the record store

![BANK_PICK on the record store](../assets/graphviz/18_cmd_arb_bank.png)

**Source:** [18_cmd_arb_bank.dot](../assets/graphviz/18_cmd_arb_bank.dot)

## What pumice builds

| `mc_cmd_arb_bank` parameter | Pumice value | Where it is set |
|---|---|---|
| `EXACT_REC` | 1 | plane `HEAD_EXACT` <- `pumice_core` `HR_EXACT` |
| `REC_LOCK` | 1 | `pumice_core.sv`, `.REC_LOCK(1'b1)` on the plane |
| `CAM_LOOKUP` | `MC_LU_ROW_HIT` | `HR_LOOKUP` |
| `DIR_ADAPT` | 1 | `BP_DIR_ADAPT` (`pumice_core.sv:645`) |
| `HAS_RD_PRIO` | 1 | `BP_RD_PRIO` (`pumice_core.sv:641`) |
| `AP_DRAIN_ARMED`, `DRAIN_CLOSE_ARMED`, `AP_SIBLING_HOLD`, `ROW_FIRE_STALE` | 1, 1, 1, 1 | `BP_*` (`pumice_core.sv:635-640`) |
| `CLOSE_ON_DRAIN` | 1 | `pumice_core` parameter default |
| `DUAL_ISSUE` | 1 | runtime enable `dual_issue_en_i` |
| `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` | 0, 0 | `BANK_DIR_OWNS_ROWS` / `BANK_DIR_HOLD_IDLE`; replaced by the DIR_ADAPT blocked-owner close |
| `LA` | 2 | `BANK_LA_EFF` under BANK_PICK |
| `HAS_ZQ` | 0 | plane default (DDR2 board build); see BUG-014 below |
| `RESTART_QUIESCE` | `pumice_core` `RESTART_QUIESCE` | pass-through |

: Table 2.26.1: mc_cmd_arb_bank as pumice builds it

## The pair candidate on an exact store

On an exact store the pop shadow (`r_shadow`) and the lane re-take (`r_shadow_lu`) are constant 0 (`mc_cmd_arb_bank.sv:2583-2586`, both gated by `!EXACT_REC`): the records already describe the post-edge state. The candidate select (`mc_cmd_arb_bank.sv:606-644`) is then:

| Pair state | Candidate |
|---|---|
| head valid and (a row hit whose record is not same-id gated, or age-exceeded) | `head` |
| row-hit lane valid, and the head absent, a miss, or a gated hit | the lane (`w_cand_lu`) |
| otherwise | `head` |

: Table 2.26.2: BANK_PICK pair candidate (pumice, exact records)

A lane taken past a gated hit head (`w_lane_held`) never auto-precharges: an older record of that bank waits on the same row.

## The record lock (`REC_LOCK`)

A candidate is a record that issues one burst per column. Without the lock the rotor handed out columns one at a time, alternating pairs (the module header records about 6,500 single-column runs against the per-entry arbiter's 1,240 eight-column runs). With the lock (module header `mc_cmd_arb_bank.sv:132-153`; the lock register `g_rec_lock`, 2468-2476):

- after a column of a record with more bursts, the next search starts at the same pair (`r_win_lock`), and the column-to-column speculation fires that record's next column whatever else requests (`w_lk_spec`), one column per cycle at tCCD 1;
- the row lane keeps opening other banks' rows beside those columns;
- a column needs the record's column permission (`gated` clear); the decode may also request on the gate-soon hint (`gsoon`), the fire and the lock read only the gate. After a record switch since the decode, only an open gate counts (`w_req_col`, `mc_cmd_arb_bank.sv:1181-1182`);
- no column of a record with a burst behind it carries auto-precharge, under any page policy (`!w_cmore` in `w_win_ap_policy`).

The lock ends (`w_lk_end_core`, `mc_cmd_arb_bank.sv:2437`) at the record's last burst, an aged request of another pair, refresh request or drain, an override (init / restart quiesce), maintenance, ZQ when built, or the streak cap's lock break `rec_lock_brk_i`; and it holds only in the direction that owns the bus. Another pair's column therefore waits at most min(the record's remaining run, the streak cap, the batch cap) columns plus the pipe.

**Row tie-break.** The oldest live read record's ACT request (`r_oact`, `mc_cmd_arb_bank.sv:931`, from the read CAM's `MC_HX_OLDEST` flag) leads the row tie-break, so after a refresh the chain head's ACT is not handed to younger same-id-gated records first.

**Row being opened.** A read slot whose ACT fired (main lane or row lane) is flagged on `rd_opening_o` for two cycles (`r_rd_opening`, `mc_cmd_arb_bank.sv:2722-2737`). The rec plane feeds it to the read head records' gate-soon guard (`sch_opening_i`). The decode's `w_hit_dec` term (`mc_cmd_arb_bank.sv:2683-2694`) likewise treats a candidate whose own ACT has just opened its row as a hit, for ACTs of the pair's own direction only (`r_act_wr`).

**The issuing bank.** `cand_bank_o` (`mc_cmd_arb_bank.sv:2092`) is the winner pair's bank, a flop. Pumice builds the store with `ISS_FROM_BANK = 1`, so the head records derive the issuing record from this bank and their own record flops instead of decoding the issued slot.

**Drain hold.** `drain_hold_i` (per bank, registered in the plane) stops close-on-drain from closing a bank's row while a live record of the bank is held back by the streak-cap batch (`r_blk_live_bank`) or a request for its open row was refused at the record insert (`ins_hold_o` of the rec plane, `r_ins_hold`). In the plane, `w_drn_hold = r_blk_live_bank | ins_hold_i` under `REC_LOCK`.

## The streak cap and id fairness (in `mc_scheduler_plane`)

The MC-037 streak cap is always built on the record store (`HAS_STREAK_CAP = 1`, Micro Architect ruling Q6) and lives in the plane (`g_streak_cap`, `mc_scheduler_plane.sv:1142`):

- the plane keeps the AXI id beside each CAM slot, loaded from the push id;
- the streak counts serviced **records** on one (bank, row), with a column backstop (`STREAK_COL_N` = 2048, `mc_scheduler_plane.sv:171`);
- a batch triggers when the streak reaches `fair_cap_i` **and** a waiting record of another id has been in the store `FAIR_OLD_AGE` cycles (`REC_FAIR_AGE` = 2048 in pumice, `rd/wr_sch_old_i`), or the column backstop is hit with any waiter. Same-id-gated reads are not batch members (they cannot issue until their predecessor retires);
- during a batch only the batch members are schedulable; the mask is its own register under `REC_LOCK` (`g_blk_reg`) and reaches the head records as `blk_i` (applied in the store; the plane's `mc_sched_blk_mask` instance is built with `APPLY = 0`, `mc_scheduler_plane.sv:1471-1473`). The batch ends when its members are gone (a member firing its last column counts as gone that cycle) or on the escape count (`r_esc` = 0x3FF);
- a batch start or end raises the lock break to the pick core one cycle later (`r_brk`, registered from the trigger or the end) and the per-bank change masks to the store.

| Register | Fields (reset) |
|---|---|
| `SCHED_FAIR_CFG` (0x1AC) | `streak_en` [0] (1), `streak_cap` [15:8] (32; 0 = off) |

: Table 2.26.3: Streak cap CSR

## Direction: read priority and the adaptive switch

Two direction mechanisms are built. `HAS_RD_PRIO` (`g_rd_prio`, `mc_cmd_arb_bank.sv:2177`) turns the bus to the writes after a write head has waited `wr_starve_i` cycles (`BANK_WR_STARVE` = 512) and caps the write hold at `wr_burst_i` (`BANK_WR_BURST` = 128). `DIR_ADAPT` (`g_dir_adapt`, `mc_cmd_arb_bank.sv:2213`) decides when the bus may leave its owner:

`w_adapt_go = other side live && (owner dry || r_stalled || r_starved || (reads own && r_drain && !r_rd_turn) || (writes own && !r_drain && batch cap reached))` (`mc_cmd_arb_bank.sv:2301-2304`)

| Term | Meaning |
|---|---|
| `r_stalled` | the owner has fired no column for max(`idle`, tRTW leaving reads or tWTR leaving writes) cycles |
| `r_starved` | the other side has waited `starve` cycles with no column |
| `r_drain` | write depth (head + head2 records over all banks) reached `wr_hi`; clears at `wr_lo`; `wr_hi` = 0 disables it |
| `r_own_blk` | the owner has fired no column for `close` cycles: it may close a row the other side holds open |
| `r_rd_turn` | the bus turned to reads and no read column has fired since |

: Table 2.26.4: DIR_ADAPT terms

Two fixes changed this logic after the TASK-063 measurements below:

- **ISSUE-018** (closed): at a turn, `r_stalled`, `r_own_blk` and `r_starved` load the compare on the **cleared** counters under the new direction's threshold (`g_dir_adapt`, `mc_cmd_arb_bank.sv:2282-2290`), and `RD_PRIO`'s `r_wr_starved` is computed on the counter's next value (`g_rd_prio`, `mc_cmd_arb_bank.sv:2177-2210`). Before, the flags described the hold that had just ended and turned the bus straight back. Formal: `formal/mc_common/mc_dir_adapt` tasks `serve`, `serve_rp`.
- **ISSUE-020** (Micro Architect ruling 2026-12-16, starvation wins; fix committed bf0cfbf27, item still open in the tracker): `r_rd_turn` (declared and explained at `mc_cmd_arb_bank.sv:2219-2233`, loaded in the `g_dir_adapt` register block) keeps the write-drain term from undoing a starvation or stall turn to the reads before a read column fires. Formal: `mc_dir_adapt` tasks `serve_drain`, `serve_drain_cover`, `serve_drain_mutant`. The reach is a CSR write of `wr_hi`; it resets to 0, which disables `r_drain`.
- **BUG-020**: the starvation turn needs a column on the waiting side, and a side whose bank holds the other direction's row has only a PRE / ACT. Those never won: the owner's row commands were preferred and its short-hop hint chained rows until the batch cap, which DIR_ADAPT never reaches. `r_starved` now yields the row preference and the hint exactly as the batch cap does, when the starved side has no column request of its own (`w_row_yield = w_dir_batch_done || (w_adapt_starved && !w_oth_col_req)`, `mc_cmd_arb_bank.sv:1163-1180`; with a column request the starvation turn already serves it): the starved side's ACT opens its row, its first column fires and the cross-direction fire turns the bus. One writer and two readers on one bank (proxy `wrbound_r2`, `col_major_bl8`) held a write 6,509 cycles at every `starve`; with the yield the worst write is 483 cycles at `starve` 128. The price is the turns the bound now forces: on the `windows` `mixed_bl8` cell (a reader and a writer one row apart on each bank) the run takes 3.8% longer at `starve` 128 (18,913 against 18,224 cycles), where the reads used to run as one block while the writes waited about 8,200 cycles. That cell's union figure falls 837.7 to 684.7 MB/s because it adds each direction's rate over its own span, and the reads' span now covers the whole run.

| Register | Fields (reset) |
|---|---|
| `SCHED_DIR_ADAPT` (0x1D0) | `en` (1), `close_excl` (0), `close` (0), `wr_hi` (0 = off), `wr_lo` (4), `idle` (32) |
| `SCHED_DIR_STARVE` (0x1D4) | `starve` (128; 0 = no bound) |

: Table 2.26.5: BANK_PICK direction CSRs

## Defect fixes carried in the current RTL

| Item | Fix | Location |
|---|---|---|
| memory-controllers BUG-013 (closed) | the decode's pair-to-bank index is an unsigned variable; `BKW'(p >> 1)` on the `int` p was negative for the upper banks, so Vivado read the term as dead there | `mc_cmd_arb_bank.sv:2683-2694` |
| memory-controllers BUG-011 (open; fix committed bf0cfbf27, gates pending) | `r_rslot` (the record slot each pair's request was decoded for) moved to a clock-only `always_ff`; it is data qualified by `r_req` / `r_is_col` | `mc_cmd_arb_bank.sv:942-944` |
| memory-controllers BUG-014 (open; fix in the working tree, not yet committed) | with `HAS_ZQ = 0` the ZQ counters are tied off with `assign` (`g_no_zq`) instead of a reset-only flop block that yosys-slang would not elaborate; behaviour unchanged | `mc_cmd_arb_bank.sv:824-829` |

: Table 2.26.6: Fixes in mc_cmd_arb_bank since the record store

## Verification

- Formal `formal/mc_common/mc_cmd_arb_bank`, `mc_dir_adapt`, `mc_rec_pick` (the record lock), `mc_streak_rec` (the streak cap on records).
- `common-ip/dv/tests/macro/test_mc_rec_pick_lock.py`.
- Pumice: `test_pumice_core_streak_lane.py`, `test_pumice_core_rec_gate.py`, `test_pumice_core_rec_cap.py`; the char harness flip-bound test `test_ddr2_char_perf.py` (`dir_flip`) in `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/dv/tests/`.
- Signal contracts: the switch decision and candidate select K-maps in `pumice_signal_contracts.xlsx` ("K-maps BANK_PICK", "K-maps CAM_LOOKUP"). These were computed for the lagged-store candidate rule and the pre-ISSUE-018 switch.

## History: BANK_PICK on the lagged head-record store (pumice TASK-063)

Everything in this section predates the record store. It describes BANK_PICK on the pooled CAM store with lagged records (2026-12-08 default until MC-043), where the pop shadow and the lane re-take were live, and the direction switch before ISSUE-018 and ISSUE-020.

**Lane re-take.** On the lagged store a column fired from the lane left its pair with no candidate for a cycle: on multigen incremental read columns issued every other cycle (990 two-cycle gaps against the per-entry arbiter's 3,770 one-cycle gaps) and the cell ran at 0.825 / 0.840 of the per-entry arbiter; with the re-take, 0.978 / 0.984.

#### Waveform 2.1: CAM_LOOKUP lane fire and re-take on a lagged store (simulated, history)

![CAM_LOOKUP lane fire and re-take](../assets/waves/22_cam_lookup_lane_retake.png)

**Source:** `design/waves/22_cam_lookup_lane_retake.json` (Verilator run of the real `mc_bank_head_records`, `mc_bank_timers` and `mc_cmd_arb_bank`; settings in the figure). RD s0 fires from the head at cycle 10; at 11 the pop shadow offers `head2` (s1, a miss) and nothing fires, although the lane already shows s2; at 12 the lane overrides the "s1 miss" head and RD s2 fires; at 13 and 14 `r_shadow_lu` re-takes the fresh lane and RD s3, then RDA s4, fire: three lane columns on consecutive cycles.

**Why the adaptive switch.** Without `DIR_ADAPT` BANK_PICK turned the bus whenever the current direction had no column pending: 97 turns on the concurrent `col_major_interleaved` cell where the per-entry arbiter turned 10. A fixed hold of 8 cycles fixed that cell only, and the Micro Architect asked for an adaptive mechanism.

**The 64-column runs.** With the switch but without the owner's close, the concurrent `col_major_interleaved` cell ran exactly 64 columns per direction and turned 58 times. A probe at every turn found the same state: the owner held heads in banks 0 and 1 only, both row misses, on rows the other direction held open with its own queued hits. The injector's 8-burst window wraps to bank 0 after one bank pass, the waiting side had opened bank 0, and BANK_PICK's precharge courtesy parked the owner until the stall term turned the bus. The fix lets a blocked owner close the other side's row (`close` = 0: at once, as the per-entry arbiter's owner does): read runs 434-494 / write 130 columns against the per-entry arbiter's 469-491 / 130, and 9 turns against 10.

| Measured alternative (proxy) | Result |
|---|---|
| `close` 1 / 2 / 4 idle cycles | 19 turns; 0.89 / 0.85 / 0.81x |
| `idle` 8 / 16 | worse on both losing cells |
| `wr_hi` 12 | no effect on the cell; multigen 0.85x; a bus turn every ~100 cycles on concurrent `col_major_interleaved` (0.69x) |
| store `age_exceed` as a starvation term | 58 turns: it is the short per-bank reorder bound; dropped |
| `close_excl` 1 | windows mixed 0.889 -> 0.915, concurrent `col_major_interleaved` 0.980 -> 0.933; rejected, resets 0 |

: Table 2.26.7: DIR_ADAPT alternatives measured on pumice (TASK-063)

| Mixed-direction segment (turns, proxy) | per-entry arbiter | old rule | adaptive |
|---|---|---|---|
| concurrent seg 0..7 | 10 10 14 10 10 10 14 10 | 11 9 13 28 9 9 13 32 | 9 9 13 9 9 9 13 9 |
| multigen seg 0..7 (after the lane re-take) | 22 18 26 20 24 18 26 20 | -- | 22 17 25 21 22 17 25 23 |
| windows seg 0..2 (mixed) | 34 34 34 | -- | 35 35 35 |

: Table 2.26.8: Bus turns per segment

#### Waveform 2.2: DIR_ADAPT turn on a stalled owner, then on a dry owner (simulated 2026-12-08, history)

![DIR_ADAPT turn on a stalled owner](../assets/waves/21_dir_adapt_stall_turn.png)

**Source:** `design/waves/21_dir_adapt_stall_turn.json` (same bench; `dir_idle` 2, tRTW 6, tWTR 4). Reads own the bus; after RD s1 at 25 and a PRE at 27 the owner fires no column; `r_cur_idle` reaches max(2, tRTW 6) = 6 at 32, `r_stalled` and `w_adapt_go` rise at 33, and `r_dir` turns to writes at 34 (WR s0, s1 at 34 and 35). The writes run dry at 37 and the bus turns back to reads at 39, when the read column is ready after tRCD. The capture predates the ISSUE-018 and ISSUE-020 fixes and was taken on the lagged store.

**Measured against the per-entry arbiter (TASK-063).**

Board, Nexys A7 at 75 MHz, txn-scale 4000, against the per-entry arbiter's replay (`fr38r`): bitstream `hrcam13` reached **0.995 over 189 cells, every cell clean**: multigen 0.997 (0.924 before the work), concurrent 0.999, windows 0.960. Open: windows mixed (0.90-0.93) and random reads, where the per-entry arbiter opens rows about 11 cycles ahead of use and BANK_PICK just in time (2-4 cycles); an ACT lookahead in the row lane is diagnosed and not built. The Micro Architect made BANK_PICK on the CAM store pumice's default on 2026-12-08; MC-043 then replaced the store with the record store.


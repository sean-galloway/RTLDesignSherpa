# TASK-063: pumice on the head-record CAM store -- BANK_PICK with CAM lookups, toward one scheduler

> Filed 2026-12-06 (Micro Architect), carried over from scoria TASK-013
> (`vault/tracking/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/task/active/TASK-013.md`,
> the origin: the store, its formal proof and the scoria board run).
>
> "let's work on pumice only for now since we have deep understanding of its
> performance and we can ID issues asap."
>
> "having a common scheduler is what I have been systematically working for.
> However, ensure there is a param to use cam look ups when needed for the cam
> based store."
>
> "remove the bank info that might be floating around and not used."
>
> Same day, sharpened: "proceed with the new cam work on pumice along with
> unifying the arbiter/scheduler on bank-pick with optimizations using the cam
> if it is enabled/present."

**Priority:** P1
**Status:** active 2026-12-06
**Owner:** TBD
**Depends on:** scoria TASK-013 (the store), memory-controllers MC-034 (the
BANK_PICK knobs, the per-bank CAM store).

## Goal

ONE scheduler implementation. Every pumice, granite and gabbro controller is
FR-FCFS; they differ only in the hardware that implements it: the per-entry
arbiter (`mc_cmd_arb_frfcfs`) or BANK_PICK (`mc_cmd_arb_bank`). The target is
BANK_PICK on the head-record CAM store, with the CAM used wherever it buys
performance (`CAM_LOOKUP`, the per-bank counts). On the per-bank FIFO store
(granite, gabbro) BANK_PICK is exactly today's. The per-entry arbiter stays
intact and selectable as the A/B reference; pumice's default build keeps it
until BANK_PICK on the CAM store matches or beats it on every profile family
with 0 mismatches. Changing the default is the Micro Architect's call.

> 2026-12-07 (Micro Architect): "keep pursuing avenues to more effectively use
> the cam when it is there and get every percent of performance possible,
> since we are burning gates on the cam."

## Parameters (all default off; pumice / granite / gabbro defaults unchanged)

| where | parameter | default | what |
|---|---|---|---|
| `mc_common_pkg` | `MC_LU_ROW_HIT`, `MC_LU_N` | 0, 1 | the CAM lookup kinds (lane index, lane count) |
| `mc_bank_head_records` | `CAM_LOOKUP` (was `HEAD_HIT_REC`) | `'0` | lookup lanes `lu_o[kind][bank]`, every branch (exact, flat, per-bank CAM); ranks on a HELD per-slot hit |
| `mc_storage_plane` | `CAM_LOOKUP` | `'0` | passed down; `wr_lu_o` / `rd_lu_o` |
| `mc_scheduler_plane` | `CAM_LOOKUP`, `DIR_ADAPT` | `'0`, 0 | to BANK_PICK; `wr_lu_i` / `rd_lu_i`, `dir_*` ports |
| `mc_cmd_arb_bank` | `CAM_LOOKUP` | `'0` | the lookup consumer; on a lagged store a lane fire empties the pair one cycle (`r_shadow_lu`) |
| | `DIR_ADAPT` | 0 | the adaptive read / write switch (below) |
| `mc_bank_fifo_store` | `CAM_LOOKUP` | `'0` | `$error` if non-zero: no CAM to look up |
| `pumice_core` / `_top` / `_top_geared` | `HEAD_REC_STORE` | 0 | the configuration: BANK_PICK, the store, the lookups, the counts, MC-034's BANK_PICK knobs, `DIR_ADAPT` + `DIR_OWNS_ROWS` |
| | `HEAD_REC_EXACT` | 1 | exact records (scoria TASK-013) or lagged (0, the board choice: see Timing) |
| | `CAM_LOOKUP` | `MC_LU_ROW_HIT` | read with `HEAD_REC_STORE`; 0 = ablation |
| `pumice_top` / `_geared`, `ddr2_char_*` | `BANK_CAM_DEPTH` | 0 | plumbed to the board: > 0 = the per-bank CAM store |
| board (`create_project.tcl`) | `PUMICE_HEAD_REC`, `PUMICE_HEAD_REC_EXACT`, `PUMICE_CAM_LOOKUP`, `PUMICE_BANK_CAM_DEPTH` | unset | the bitstream knobs |

Why `CAM_LOOKUP` and not `HEAD_HIT_REC`: the parameter names a FAMILY of
questions the CAM can answer (oldest row hit today; next candidates: a second
hit per bank, a hit for a bank whose head is not ready, a same-row lookup for
the read / write turnaround). A bit mask over kinds keeps the port one packed
array `[MC_LU_N][NUM_BANKS]`; a new kind adds a lane and its consumer and
touches no other path. It is not tied to the exact records: the same lane runs
lagged on the pooled store and on the per-bank CAM store.

## Adaptive read / write switch (DIR_ADAPT)

> Micro Architect, 2026-12-06: "this needs to be fixed; we need to have an
> adaptive mechanism to handle this." (the cell that turned the bus 97 times
> where the per-entry arbiter turned 10; a fixed DIR_HOLD_IDLE of 8 got it to 0.98x and was
> rejected as one constant tuned to one cell).

Ported from the per-entry arbiter's RD_PRIO register (`mc_cmd_arb_frfcfs`, BUG-007 gap 4),
in the shared `mc_cmd_arb_bank` behind `DIR_ADAPT` (default 0: granite,
gabbro and pumice's default bit-identical; `equiv` PASS). The bus leaves the
owning direction only when the other side has work AND the owner is dry (no
schedulable head), or has fired no column of its own for max(`idle`, the
switch's turnaround: tRTW leaving reads, tWTR leaving writes), or the other
side starves (`starve` cycles with no column), or write pressure crosses
`wr_hi` (drain to `wr_lo`), or the write hold's batch cap. And the owner may
close a row the other direction holds open (`close`). Every term is a flop or
a registered compare; every threshold is a runtime CSR with the measured
recommended reset: `SCHED_DIR_ADAPT` 0x1D0 (`en` 1, `close` 0, `wr_hi` 0 =
off, `wr_lo` 4, `idle` 32), `SCHED_DIR_STARVE` 0x1D4 (`starve` 512).

**The 64-column runs (root cause).** With the adaptive switch but without the
owner's close, concurrent col_major_interleaved ran exactly 64 columns per
direction and turned 58 times. A probe at every turn showed the same state
each time: the owner held heads in two banks only (b0, b1), both row misses,
on rows the OTHER direction held open with its own queued hits ("b0:MhA
b1:MhA", the rest empty); `r_stalled` ended the run. The injector keeps 8
bursts in flight (8 banks x 8 columns): after one bank pass it wraps to bank
0, which the waiting side has meanwhile opened for its hits, and BANK_PICK's
precharge courtesy (no PRE on a row the other side's head hits) parks the
owner there until the stall term turns the bus. No depth, credit or counter of
the controller is involved. The per-entry arbiter's owner closes such a row. The fix is
that right for the owner (`close` = 0: at once): runs RD 434-494 / WR 130
against the per-entry arbiter 469-491 / 130, 9 turns against 10. Measured alternatives:
`close` 1 / 2 / 4 idle cycles before the owner may close: 19 turns, 0.89 /
0.85 / 0.81x; `idle` 8 / 16: worse on both losing cells; `wr_hi` 12: no
effect on the cell, multigen 0.85x; the store's age flag as a starvation
term: dropped (it is the short per-bank reorder bound).

Turns per mixed-direction segment (proxy, board presets, txn-scale 32; A =
the per-entry arbiter, "old" = BANK_PICK's column-pending rule, "adaptive" = final):

| profile / segment | per-entry arbiter | old rule (en=0) | adaptive |
|---|---|---|---|
| concurrent seg 0..7 | 10 10 14 10 10 10 14 10 | 11 9 13 28 9 9 13 32 | 9 9 13 9 9 9 13 9 |
| concurrent col_major_interleaved (losing cell, BANK_PICK before the store work: 97) | 10 | 28 / 32 | 9 / 9 |
| multigen seg 0..7 | 22 18 26 20 24 18 26 20 | -- | 30 17 25 21 30 17 25 23 (after T1: 22 17 25 21 22 17 25 23) |
| windows seg 0..2 (mixed) | 34 34 34 | -- | 35 35 35 |

Throughput against the per-entry arbiter (proxy, final RTL): concurrent geomean 0.997
(col_major_interleaved 0.980 / 0.988); multigen incremental 0.825 / 0.840,
everything else 0.98-1.01; windows mixed 0.889-0.899, random 0.960-0.973,
row_thrash 0.99-1.00. Open: multigen incremental (segments 0 / 4 turn 30 vs
22; `idle` is not the lever), windows mixed (the owner's close costs it: 1.01
without it), windows random reads (the per-entry arbiter opens rows ~11 cycles ahead of
use; BANK_PICK just-in-time, 2-4).

Flip-bound test: `test_ddr2_char_perf_dir_flip[frfcfs|head_rec|head_rec_lag]`
(the harness's own injectors, one writer and one reader at once on the same
banks): turns <= 16 per mixed segment, at most one per 8 columns, longest
same-direction gap <= 768 cycles. The per-entry arbiter 10, head-rec exact 11, lagged 9;
gaps <= 539. Mutant: the switch off at runtime (`SCHED_DIR_ADAPT.en` 0) turns
91 times and fails.

## CAM optimizations in BANK_PICK (gated; absent CAM = the plain record path)

| optimization | gate | status / measured |
|---|---|---|
| row hit beyond head / head2: the bank's OLDEST row-hit entry of the whole CAM (MC_LU_ROW_HIT lane) | `CAM_LOOKUP` (store + `mc_cmd_arb_bank`) | built; fires 92-127 of 384 columns in `bank_mix`; `$error` on the FIFO store |
| lane ranks on a HELD per-slot hit (the per-entry arbiter's MC-033 held hit) | with `CAM_LOOKUP` | built; took the 75 MHz lane cone from -0.29 ns to closed |
| age-correct oldest-first fallback | always | the heads are the CAM age matrix's oldest / second oldest; the lane only overrides a non-hit, non-age-exceeded head |
| owner closes the other side's open row (the per-entry arbiter's ownership) | `DIR_ADAPT` + `SCHED_DIR_ADAPT.close` | built; the 64-column-run fix above |
| adaptive direction from live state (dry / stalled past turnaround / starving / write pressure) | `DIR_ADAPT` + CSRs | built; tables above |
| CAM-wide per-bank counts feeding direction / drain | -- | NOT built: the counts are exposed (CSRs); the drain term they would refine is off by measurement (`wr_hi` 12 cost multigen 0.85x), so the depth measure stays the head records (works on both stores) |
| opportunistic opposite-direction hit service before a turn | -- | NOT built: the turn already serves the other side's queued hits; the measured need was the opposite (the owner closing those rows) |
| row-open lookahead (the per-entry arbiter opens rows ~11 cycles before use) | -- | NOT built; traced as the windows random-read gap |

## Timing / area (Nexys A7, 75 MHz, 0.2 ns budget in the XDC)

| bitstream | what | WNS / WHS ns | LUT / FF |
|---|---|---|---|
| fr38 (baseline) | the per-entry arbiter (fr38) | +0.037 / +0.018 | 44,392 / 34,714 |
| hrcam | exact records, first form | -1.130 | 55,941 / 37,922 |
| hrcam3 | exact, late-pop restructure | -0.286 | 48,508 / 37,901 |
| hrcam4 / hrcam5 | exact + held-hit lane (owns / not) | +0.002 / -0.835 | 48.5 k / 37.9 k |
| hrcam6 | lagged records | +0.410 / +0.011 | 53,707 / 38,156 |
| hrcam7 / hrcam8 | lagged, per-entry rank, adaptive | +0.226 / +0.251 | 47,444 / 38,145 |
| **hrcam10** | final (adaptive, owner close) | **+0.361 / +0.013** | **47,680 / 38,161** |

The exact records put the scheduler's fire -> CAM pop -> record next state in
one cycle; after two restructures it still swung +0.002 / -0.835 ns between
two builds of the same cone (placement noise), so the board configuration is
the lagged records (`HEAD_REC_EXACT` 0), formed from CAM flops only.

## Cleanup (bank info read by nothing)

| removed | file | why |
|---|---|---|
| `mc_head_rec_t.row`, `.col` (32 of 45 bits) | `mc_common_pkg.sv` | read by no RTL since pumice TASK-051 (payload by slot); the FIFO store left them 0 |
| `mc_store_ev_t.ins_col`, `MC_HEAD_COL_W` | `mc_common_pkg.sv`, both CAMs | fed only the record's col |
| `sch_col_i` port, `COL_WIDTH` / `PTRW` parameters | `mc_bank_head_records.sv` (+ 9 instance sites: storage plane, granite / gabbro cores, two TB tops, formal wrapper) | unused after the above |
| `r2_vld` | `mc_cmd_arb_bank.sv` | the row lane's valid, read by nothing |

Kept: `timeout_pre_bank_i` (the HAS_PAGE_POLICY=0 pass-through), the
scheduler plane's `rd/wr_push_bank/row_i` and `w_*_hit*` (read by the per-entry arbiter),
`refresh_bank_i` (gabbro reads it), `r_zqcs_cnt` (gabbro's ZQ), the lookup
lanes when a build has `CAM_LOOKUP` 0 (pruned, kept by design). The formal
harnesses' hard-coded record width (45 -> 13) followed the struct.

## Incremental tweaks (2026-12-07; Micro Architect: "continue with incremental tweaks now")

Proxy, board presets, txn-scale 32, against the per-entry arbiter (fA) and the adaptive
baseline (aF); one change at a time.

| tweak | change | target cell before -> after | everything else | verdict |
|---|---|---|---|---|
| T1 | the LAGGED lookup lane is formed without the entry the CAM pops this cycle (`ev_i.pop`), and after a lane column the pair takes the fresh lane (else its head, never head2) instead of idling a cycle | multigen incremental 0.825 / 0.840 -> **0.978 / 0.984**; turns seg 0 / 4: 30 / 30 -> 22 / 22 (the per-entry arbiter 22 / 24) | concurrent and windows identical to aF; multigen others unchanged | **kept** (no parameter: part of `CAM_LOOKUP` on a lagged store) |
| T2 | the owner closes the other side's row only while it has no column request in any bank (`SCHED_DIR_ADAPT.close_excl`) | windows mixed 0.889 / 0.899 / 0.894 -> 0.915 / 0.901 / 0.900 | concurrent col_major_interleaved 0.980 / 0.988 -> 0.933 / 0.869 (seg 7: 19 turns) | **rejected**; the bit stays, reset 0 |
| T3 | a LAGGED record's `behind_same_row` also counts the entry the CAM allocates at this edge (`ev_i.alloc`, as the exact records' `w_bsr_al`); built with the lookup lanes only | windows random 0.960 / 0.973 / 0.969 -> 0.963 / 0.975 / 0.974; split rows on random reads 92 -> 62 (the per-entry arbiter 31) | multigen incremental 0.978 / 0.984 -> 0.975 / 0.990; all else identical | **kept** (marginal; correct prediction; no parameter: `CAM_LOOKUP != 0`) |
| T3b | row-open lookahead in BANK_PICK's row lane | windows random | -- | **not built** (diagnosis below) |

T1's root cause, traced like the 64-column cap: a turn-cause probe on every
turn gave 13 write-batch caps, 10 write-starvation (512-cycle bound), 5 dry,
1 stall; the per-entry arbiter hits the same bounds, but its read runs are ~385 columns
against ours 145-300. Inside read runs the per-entry arbiter issued a read column every
cycle (3,770 one-cycle gaps) and the lagged build every other cycle (990
two-cycle gaps): the lagged lane's guard ("no candidate the cycle after a lane
fire") on a cell where readers interleave rows in a bank, so the reads hit the
starvation bound sooner. Mutation: with the pop mask removed the lane re-shows
the fired entry and `bank_mix` (board geometry) fails on both lagged cells.

T1's first cut masked the rank with the late pop and closed 75 MHz at
+0.006 ns (hrcam11: `r_shadow` -> fire -> CAM pop -> mask -> rank -> `lu_o`).
Kept form: each bank ranks its oldest (A) and second-oldest (B) held hit from
flops, and the pop only selects B when it takes A's slot. Cycle-identical to
the first cut on the multigen set; hrcam12 +0.487 ns (worst path back in the
existing row-lane pick). Mutant (no select): the core `bank_mix` cells hang
(B-wait timeout) on both lagged builds.

Windows random after T3 (read segment, proxy): 953 column-bus cycles lost
against the per-entry arbiter's 420. About 100 gaps are the next column waiting out tRCD
behind an ACT fired two cycles before it (the per-entry arbiter: ~9, its ACTs lead the
column by a median 11 cycles); same-bank tRTP + tRP waits are 73 against 34.
The fix is an ACT lookahead in BANK_PICK's row lane (open a queued bank's row
while other banks stream columns); not built in this pass.

Windows mixed is NOT a direction effect (35 vs 34 turns) and T2 shows the
owner's close is not its main cost; open.

## Board (Nexys A7, 75 MHz, txn-scale 4000, vs the fr38 replay `sku75fr38r`)

The fr38 replay reproduces the committed fr38 CSVs at 1.000 on every profile.

| profile | hrcam4 (exact, hold 8) | hrcam7 (adaptive, no owner close) | hrcam8 (adaptive + owns) | hrcam10 (adaptive + owner close) | hrcam11 (+ T1 first cut) | **hrcam13 (final: + T1 + T3)** |
|---|---|---|---|---|---|---|
| every | 0.997 | 0.996 | 0.997 | 0.997 | 0.996 | **0.997** |
| half_threads | 0.996 | 0.996 | 0.996 | 0.996 | 0.996 | **0.996** |
| concurrent | 1.001 | 0.912 | 1.002 | 0.999 | 0.999 | **0.999** |
| multigen | 1.018 | 0.893 | 0.927 | 0.924 | 0.996 | **0.997** |
| windows | 0.970 | 0.863 | 0.942 | 0.949 | 0.959 | **0.960** |
| half_burst | 1.000 | 0.999 | 0.999 | 0.999 | 0.999 | **0.999** |
| half_burst8 | 0.998 | 0.997 | 0.998 | 0.997 | 0.998 | **0.996** |
| half_gap | 1.001 | 1.000 | 1.000 | 1.000 | 1.000 | **1.000** |
| all (189 cells) | 0.997 | 0.982 | 0.992 | 0.992 | 0.995 | **0.995** |

Every bitstream: 189 / 189 cells ok, 0 mismatched. hrcam10's worst cells:
multigen incremental 0.722 (T1's target), windows mixed 0.86-0.89. hrcam13's
worst: windows mixed 0.895 / 0.898 / 0.926, multigen incremental 0.973 / 0.973,
windows random 0.977 (defaults).

| bitstream (`build-perf/fpga/bitstream/`, `git add -f`) | WNS / WHS (ns) | LUT / FF |
|---|---|---|
| fr38 (reference) | +0.037 / +0.018 | 44,392 / 34,714 |
| `ddr2_char_pumice_sku75_hrcam10_2026-12-06.bit` | +0.361 / +0.013 | 47,680 / 38,161 |
| `ddr2_char_pumice_sku75_hrcam11_2026-12-07.bit` (T1 first cut) | +0.006 / +0.027 (misses the 0.2 budget) | 49,024 / 38,152 |
| `ddr2_char_pumice_sku75_hrcam12_2026-12-07.bit` (T1 restructured) | +0.487 / +0.015 | 49,557 / -- |
| `ddr2_char_pumice_sku75_hrcam13_2026-12-07.bit` (final) | **+0.386 / +0.009** | 50,050 / 38,152 |

Reports: `build-perf/fpga/reports_sys75_hrcam*_2026-12-0{6,7}`. CSVs in
`ddr2-characterization/char_results/csv/` as
`char_pumice_sku75{fr38r,hrcam4,hrcam7,hrcam8,hrcam10}_*_2026-12-06.csv` and
`char_pumice_sku75{hrcam11,hrcam13}_*_2026-12-07.csv`.

## Round 4: every percent from the CAM (2026-12-07)

> Micro Architect, 2026-12-07: "keep pursuing avenues to more effectively use
> the cam when it is there and get every percent of performance possible,
> since we are burning gates on the cam."

Baseline: BANK_PICK on the head-record CAM store as of hrcam13 (adaptive
switch + T1 + T3), proxy run "T3"; reference the per-entry arbiter (fr38,
proxy "fA"). One change at a time, full proxy set (concurrent, multigen,
windows) with turn counts.

Diagnosis that led to R2 (storage-plane probe, windows random reads,
defaults): the per-entry arbiter issues 95 % of read columns strictly
oldest-first; BANK_PICK issues 29 % while an older read waits in another
bank (its rotor alternates columns between bursts). The CAM then holds 10.5
reads against 15.0 (median alloc -> issue 9 against 15 cycles) and 2.23 banks
have a queued read against 2.47: fewer reads in the store to open rows ahead.

### Where the windows loss is (proxy traces, before any round-4 change)

| segment | lost column cycles: per-entry arbiter | BANK_PICK (T3) | of which "next column waits tRCD behind its ACT" |
|---|---|---|---|
| windows random, read segment | 420 | 953 | ~100 gaps vs ~9 |
| windows mixed, write-fill segment (defaults / open / close) | 268 / 287 / 265 | 629 / 1,632 / 1,786 | 364 / 1,501 / 1,626 cycles vs 78 / 78 / 72 |

The mixed cell's write fill and the random reads lose to the same thing: the
ACT for the next bank is issued about when its column could go, not ahead of
it.

### Tweaks

| tweak | change | result | verdict |
|---|---|---|---|
| R1 | the row lane may load and HOLD an ACT for a bank still open but closing within the pipe (`closing_i` = open & `bank_act_ready_la`, as the per-entry arbiter's lane) | cycle-identical to T3 on all three sets: the lane re-picks the same ACT every cycle when it cannot hold, so holding changes nothing. Lane probe: in 1,399 of 1,631 cycles where a requested ACT's bank was ready, the lane was LOADING it that cycle, i.e. the ACT REQUEST itself appears only when the bank is ready | **rejected**, code removed |
| R2 | new lookup kind `MC_LU_OLDEST` (`CAM_LOOKUP` bit 1; runtime `SCHED_DIR_ADAPT.oldest`): the records mark the bank holding the direction's oldest schedulable entry (from `sch_valid` / `sch_older`, registered); BANK_PICK ranks that pair first inside every class (columns, rows, row lane), ahead of the rotor | windows mixed 0.867-0.871x, row_thrash 0.943-0.947x, random 0.963-0.968x vs T3 (mixed turns 35 -> 41); concurrent col_major_interleaved 0.983 / 0.985x; multigen 0.991-1.011x | **rejected** in this form: ordering the ROW commands by age serialises the ACT stream the rotor spread over the banks |
| R2b | `MC_LU_OLDEST` in the COLUMN sets only (rows and the row lane keep the rotor) | windows mixed 0.942-0.947x, row_thrash 0.944-0.945x, random 0.963-0.967x vs T3 (mixed turns 35 -> 37); concurrent col_major_interleaved 0.989 / 0.977x; multigen 0.990-1.010x | **rejected**; R2 / R2b code removed (`MC_LU_N` back to 1) |

Round-4 outcome: nothing kept. The worktree RTL and the generated CSR RTL
are byte-identical to hrcam13 (diffed against the committed snapshot), so
hrcam13's bitstream (+0.386 ns), its board A/B (0.995 vs the per-entry
arbiter (fr38), 189 / 189 clean) and the round-3 regressions and formal
stand. The only source change left from this round is the reworded
`SCHED_DIR_ADAPT.close` description.

Where the remaining gap is (windows, about 3-10 %): BANK_PICK holds fewer
reads in the CAM than the per-entry arbiter on the same closed-loop traffic
(10.5 against 15.0) while issuing them sooner, so by Little's law its reads
spend about 10 more cycles AFTER issue (rd_lat_max 89 against 76). With
fewer queued reads there are fewer banks to open ahead, and the next ACT is
requested only when its bank is ready (the lane probe: the request appears
the cycle the bank becomes ready in 1,390 of 1,405 cases). Oldest-first issue
(R2 / R2b) did not recover it, so the post-issue time is not the issue
order alone. Next step: probe the read return path (issue -> data -> AXI R
per id) on both implementations to find where BANK_PICK's reads wait after
issue; no lookahead or close variant can recover what the store never
receives.

Not measured this round: the two close variants (close after the waiting
side's turn; close weighted by the CAM counts) -- the windows mixed loss is
in its write-fill segment's tRCD waits (1,501 / 1,626 cycles against 78 /
72), not in turns (35 against 34), so a close rule cannot reach it; the
extra lookup kinds of avenue 3 and the count-weighted ACT order of avenue 4
(R2 showed that re-ordering the row commands costs the ACT spread).

## Round 5: the read return path (2026-12-07)

Probe (private worktree; nothing in the shared RTL): every read's return-ring
ticket alloc, column issue, DFI return (last beat), ring drain, admission
refusals and R backpressure, plus the read CAM's inserts with their AXI ID.
Windows random_bl8 and mixed_bl8, concurrent col_major_interleaved as the
control, defaults config, both implementations. Cycles are MC cycles.

**The proxy ran half the board's return ring.** `ddr2_char_uart_tb_top`
never passed `RD_RET_DEPTH`, so the proxy built the macro default of 32 while
the board build (`build-perf/rtl/ddr2_char_top.sv`) passes 64. Every proxy
number in this task before round 5 is at 32. Fixed in the TB (default 64,
`TEST_RD_RET_DEPTH` to override).

Windows random_bl8, ring 32 (as the earlier proxy ran):

| stage | per-entry arbiter median / p95 | BANK_PICK median / p95 |
|---|---|---|
| ticket alloc -> column issue | 15 / 23 | 10 / 25 |
| issue -> DFI return | 9 / 10 | 9 / 10 |
| DFI return -> ring drain | **7 / 8** | **14 / 26** |
| alloc -> drain | 32 / 36 | 32 / 48 |
| ring-full admission refusals | 0 | **679** |

Ring 64 (the board's depth):

| cell | stage | per-entry arbiter median / p95 (mean) | BANK_PICK median / p95 (mean) |
|---|---|---|---|
| windows random | alloc -> issue | 15 / 23 (16.2) | 16 / 32 (16.7) |
| | return -> drain | 7 / 8 (6.7) | **21 / 32 (20.0)** |
| | alloc -> drain | 32 / 36 (32.1) | 46 / 52 (45.9) |
| | mean ring occupancy at alloc | 30.1 | 41.6 |
| windows mixed | return -> drain | 3 / 11 (4.4) | 7 / 27 (10.0) |
| | alloc -> drain | 34 / 51 (41.2) | 38 / 62 (48.9) |
| concurrent col_major_interleaved (control) | return -> drain | 5 / 6 (5.1) | 12 / 24 (14.2) |

Issue -> return is identical on both. The extra time is spent AFTER the data
is back: `mc_rd_return_ring` drains in global AR order, so a read that
completes ahead of an older one waits at the ring head. Per AXI ID (the four
injectors, ids 0 / 64 / 128 / 192), reads waiting more than 8 cycles after
their return:

| cell (ring 64) | per-entry arbiter | BANK_PICK | excess wait cycles, BANK_PICK |
|---|---|---|---|
| windows random | 382 of 8,192 (all on other ids) | **7,210 on other ids**, 33 same id | 100,213 other id, 862 same id |
| windows mixed | 513 (other ids) | 2,235 (other ids) | 31,166 |
| concurrent control (one id) | 6 (same id) | 1,111 same id | 13,681 |

On the windows cells nearly every wait is for an older read of ANOTHER id,
which AXI does not require: a ring that released per id would free them. At
ring 32 those waiting reads filled the ring and refused admission (679 times),
which is why the CAM held 10.5 reads against 15.0; at 64 the proxy's ring no
longer fills (its DFI round trip is 9 cycles; the board's is ~49), but each
read still holds its ticket 14 cycles longer. In the single-id control the
waits are same-id (BANK_PICK's out-of-order issue inside one thread) and cost
nothing measurable (0.995x: DRAM-bound).

### Round-5 baselines at the board's ring depth (64), proxy

With the TB fixed the proxy tracks the board (hrcam13 vs the per-entry
arbiter (fr38r)): windows random 0.977 / 0.988 / 0.988 (board 0.977 / 0.988 /
0.989), windows mixed 0.901-0.904 (board 0.895-0.926), multigen incremental
0.965 / 0.959 (board 0.973), concurrent 0.996-1.008, multigen
col_major_interleaved 1.025 / 1.027. Turns: concurrent 9 9 13 9 9 9 13 9
against 10 10 14 10 10 10 14 10; windows mixed 35 against 34.

### Does ring capacity bind? Depth 128 on the board

`PUMICE_RD_RET_DEPTH=128` on hrcam13 (bitstream
`ddr2_char_pumice_sku75_hrcam13rr128_2026-12-07.bit`, WNS +0.423 / WHS +0.017,
50,720 LUT / 38,762 FF: +670 / +610 over 64), full 8-profile board run against
hrcam13 (ring 64): every 1.000, half_threads 1.000, concurrent 1.000, multigen
1.000, windows 0.999 (worst cell open_page mixed 0.987), all cells clean.
At the board's depth the ring does not limit throughput: BANK_PICK's reads
wait longer in it, which costs latency, not bandwidth. The CAM starvation
measured at depth 32 (10.5 reads against 15.0, 679 refusals) was the proxy's
half-size ring. Not kept (no gain, +670 LUT).

R2b (oldest-first column order via `MC_LU_OLDEST`) re-measured at depth 64,
against BANK_PICK at 64: windows 0.934-0.954x, concurrent and multigen
col_major_interleaved 0.950-0.965x. Rejected again.

### Per-AXI-id release (Micro Architect approved, 2026-12-07)

Built in a private worktree; NOT in the shared tree (rejected, below). The
patch is kept in the session scratchpad as `r5b/rd_per_id_round5.patch`
(15 files, +585 / -39).

Design: `mc_rd_return_ring` gains `PER_ID` (default 0: its AR-order logic is
untouched and its hierarchy, `u_axi_plane.u_rd_ring.r_head` and friends, is
unchanged); with 1 it instantiates a new `mc_rd_return_ring_id` and ties its
own logic off. The id core keeps allocation in AR order at the tail and adds,
per slot, the intake's order-FIFO word (agg, last, src, len, id), a pending
bit, a predecessor pointer (the youngest older same-id slot still pending at
allocation, found by one rotated priority search; cleared by broadcast when
that slot is chosen) and a "host burst fully allocated" bit. The choice is
the oldest slot with complete data, no pending predecessor and its whole host
burst allocated; a burst's later sub-reads follow it before anything else, so
two bursts never interleave on R; a burst starts only when all its sub-reads
hold tickets (otherwise a continuation could wait on an allocation that waits
on an undrained head: deadlock). Slots free out of order (done bits; the head
advances over them). `mc_rd_intake` `RD_PER_ID` frames R from the metadata
drained with each beat and builds no AR-order FIFO; needs `HAS_SNARF = 0`.
Read combining's shadow tickets and pinned source slot are carried over.
Plumbed `RD_PER_ID` through `mc_axi4_plane`, `pumice_core/top/top_geared`,
the char macro / harness / TB (`TEST_RD_PER_ID`) and the board top
(`PUMICE_RD_PER_ID`).

Result, proxy at ring 64, full set, against the same implementation with the
global ring:

| set | per-entry arbiter | BANK_PICK on the head-record CAM store |
|---|---|---|
| windows (9 cells) | 1.000 on every cell, 0 mismatched | 1.000 on every cell, 0 mismatched; command stream and turns identical (35 / 35 / 35) |
| concurrent (8) | 1.000 every cell | 1.000 every cell, turns identical |
| multigen (8) | not run (stopped: no effect elsewhere) | 1.000 every cell |

A probe on the id core confirmed it releases out of AR order (8,192 choices;
idle cycles with eligible data were burst continuations waiting for the next
sub-read). It changes when R beats leave, not what the DRAM does, and at the
board's depth the reads are not latency-bound (the 128-ring board run above
shows the same). **Rejected**: no gain on either implementation; no
bitstream, board run or R-path verification campaign was spent on it. Not
synthesised, so no LUT / FF figure.

### Round-5 conclusion

The "BANK_PICK's reads wait ~10 cycles after issue" finding is real (they wait
in the AR-order return ring for older reads of other ids), but it costs
latency, not bandwidth, at the board's ring depth of 64. The CAM-occupancy gap
(10.5 against 15.0 reads) was the proxy's half-size ring. Kept from round 5:
the proxy TB fix (`ddr2_char_uart_tb_top` `RD_RET_DEPTH = 64`,
`TEST_RD_RET_DEPTH`), so proxy numbers now match the board's configuration.
The remaining board gap is windows mixed (0.89-0.93 against the per-entry
arbiter); its loss is in the scheduler (the write-fill segment's tRCD waits
behind late ACTs, round 4), not in the return path.

## Budget-product notes (Micro Architect roadmap, 2026-12-07; notes only)

What a single-threaded store under the same BANK_PICK would drop, from this
task's builds (hrcam13 50,050 LUT against the per-entry arbiter's fr38
44,392):

- The pooled CAMs' per-entry age matrix (`sch_older`, N x N) and the per-entry
  row compares: everything in `mc_bank_head_records` that ranks entries
  (`ahead`, `f_therm`, the held-hit lane's A / B rank, `w_bsr`'s N x N
  same-bank-same-row compare) exists only because entries can be out of
  order. A FIFO-per-direction store has one candidate per bank and no rank.
- The lookup lanes (`CAM_LOOKUP`: row hit, oldest) and their arbiter
  consumers (`r_shadow_lu`, the lane retake, the age tie-break of R2):
  pruned with `CAM_LOOKUP = 0`.
- The per-bank count debug CSRs (`SCHED_BANK_CNT_*`) and their counters.
- `DIR_ADAPT`'s counters only matter with two live directions; a store that
  serialises the directions would not need the adaptive switch.
- The write and read combiners' (`WR_MERGE_EN` / `RD_MERGE_EN`) match logic is
  CAM-shaped too.

## Verification (final RTL: adaptive switch + T1 + T3, 2026-12-07)

| check | result |
|---|---|
| common-ip fub, func, from clean | 141 passed |
| common-ip macro, func, from clean | 55 passed, 6 xfail |
| gabbro gate | 5 passed |
| granite gate | 21 passed, 5 skipped, 1 xfail |
| pumice run-all-func, default geometry | fub 32, macro 78, top 270 + 4 skip, phy 32 + 4 skip |
| pumice run-all-func, board geometry | top 270 + 4 skip |
| ddr2-char board-sim gate (adaptive RTL, before T1/T3) | 224 passed, 5 skipped, 2 xfail |
| formal head_rec_store, rd_cmd_cam, wr_data_cam (f1-f3) | prove + cover PASS |
| formal cmd_arb_bank equiv, equiv_n4, dual, dual_mc034, zq, rdprio (+ covers) | PASS (equiv = the default build against the reference) |
| formal cmd_arb_bank_restart | FAIL, pre-existing: fails identically at HEAD in a clean worktree |
| CSR regen (`bin/peakrdl_generate.py -o`) + `check_csr_reset_parity` | PASS, 111 fields; checker self-test 15 passed |
| mutants | lane pop select removed -> `bank_mix` hangs on both lagged builds; adaptive switch off (en=0) -> flip test 91 turns, FAILS |

Gabbro and granite: every addition is behind `DIR_ADAPT` / `CAM_LOOKUP`, both
0 in those builds (`LAG_ALLOC_BSR` and the A/B lane select elaborate away);
cmd_arb_bank equiv and the gates pass.

## Debug CSRs

`SCHED_BANK_CNT_RD0..3` (0x1B0..0x1BC), `SCHED_BANK_CNT_WR0..3`
(0x1C0..0x1CC), the scoria TASK-013 block at the same addresses: an 8-bit
lane per bank, four banks per register, read-only, hw-written on aclk (the
CSR clock). Banks at or above NUM_BANKS and every lane on a build without
`HEAD_REC_STORE` read 0. Regenerated from clean with
`bin/peakrdl_generate.py -o regs/generated` (HTML and regmap included); the
TB / host regmap copy `dv/tbclasses/pumice_regmap.py` re-synced; read-only so
`dv/csr_reset_parity.py` gains a note, not an entry.

## Log

- 2026-12-06: worktree found coherent and green from clean (common-ip fub 137,
  macro 55 + 6 xfail; pumice gate 300 + 6 skipped; gabbro gate 5; granite
  gate 21 + 5 skipped + 1 xfail). Andesite's two edits are TASK-013 port
  follow-ups (empty connections; the scoria TASK-013 agent's transcript).
- 2026-12-06: `HEAD_HIT_REC` -> `CAM_LOOKUP` across the common path; lookup
  formation added to the lagged branches; `mc_bank_fifo_store` `$error`;
  pumice `HEAD_REC_STORE` + board plumbing; CSRs. fub test
  `test_mc_bank_head_records` gained lookup cells (pooled, per-bank CAM
  store), four mutants killed; pumice `test_pumice_core_head_rec` (pooled,
  per-bank CAM, no-lookup) incl. the new `bank_mix` cell (lane fires 92-127
  of 384 columns), `test_pumice_core_b_order[head_rec]`,
  `test_pumice_top_bank_cnt[store0/1]` (counts by name).
- 2026-12-07: incremental tweaks (Micro Architect: "continue with incremental
  tweaks now"). T1 kept (lagged lane excludes the popped entry; restructured
  to an A/B select for 75 MHz), T2 rejected (`close_excl`, reset 0), T3 kept
  (alloc-aware lagged `behind_same_row`), row-open lookahead diagnosed, not
  built. Final bitstream hrcam13 +0.386 ns; board 0.995 vs fr38, 189 / 189
  clean. Regressions, formal, CSR parity, ddr2-char gate (224 / 5 / 2 xfail,
  0 reruns) and the flip test (3 / 3) all pass on the final RTL. Not committed.

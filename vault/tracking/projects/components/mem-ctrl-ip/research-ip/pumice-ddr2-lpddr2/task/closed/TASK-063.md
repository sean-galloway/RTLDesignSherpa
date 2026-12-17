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
**Status:** closed 2026-12-16 (Micro Architect: "finish up all of ddr2"). Rounds 1-8 committed (ba8e813bf .. d86eca38c); BANK_PICK on the head-record CAM store became pumice's default and was carried into the record store by memory-controllers MC-043 (closed 2026-12-15). Open follow-ups live in their own items: pumice ISSUE-030, memory-controllers ISSUE-017 (closed), ISSUE-020.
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

## Round 6: reads leave on R as soon as their data is back (2026-12-07)

> Micro Architect: "reads should be able to proceed on the axi4 plane as soon
> as data is present" (no FSMs, the repo's rules), and "why can't the reads
> return in the order they come back? all ordering and id requirements are
> met at that point by definition." Judged on the return -> R wait first,
> bandwidth second (round 5 had judged per-id release on bandwidth alone).

Probe (private worktree, nothing in the shared tree): per read, the return
ring's ticket alloc, the last DFI beat's return, the fetch start, every drained
beat, and every R handshake at the plane's AXI port, paired beat for beat.
return -> R splits into HOL (return -> fetch start) and floor (fetch start ->
R). Proxy at the board's ring depth (64), defaults config.

What the 23-cycle BANK_PICK median is made of (windows random): the floor is
4 cycles on every variant and both implementations (BRAM read, skid, intake,
R skid); the rest is a STANDING QUEUE of complete reads waiting for the
one-beat-a-cycle drain -- a median 16 complete reads are ahead of a read when
it returns (per-entry arbiter: 4). DFI returns arrive at up to the drain's
rate, so a backlog built during one blockage never drains. Round 5's per-id
ring (B) did not shrink it because its no-interleave rule waits for a burst's
next sub-read (8 one-beat sub-reads per random_bl8 read on this geometry),
which BANK_PICK issues several cycles later.

Variants (all default off):
- **A: return-order release.** `mc_rd_cmd_cam` `ID_ORDER`: a read is
  schedulable only when no older read of its id is unissued (per entry, a
  pointer to the youngest older same-id entry still valid at insert, cleared
  by broadcast on issue; flops only). With that, DFI return order is
  AXI-legal, and the release is the head of a queue of tickets in completion
  order (`RET_ORDER`). A-strict keeps B's no-interleave rule instead.
- **B: the round-5 per-id ring** (no interleave of bursts).
- **B-int: per-id release, sub-read interleave.** B without the burst rules:
  a read leaves as soon as its data is back and every older read of its id
  has left. Sub-reads (DRAM bursts) of different ids may interleave on R; one
  sub-read's beats stay contiguous; a burst's sub-reads and all reads of an
  id keep AR order; RLAST rides the burst's last sub-read. No scheduler change.
- **C: `RD_RET_BYPASS` + `RD_RET_FALLTHRU`** on the AR-order ring (granite and
  gabbro run both).

| variant | impl | cell | return->R med/p95 | HOL med | floor med | alloc->R med/p95 | rd MB/s |
|---|---|---|---|---|---|---|---|
| base (global AR order) | per-entry | random | 9 / 10 | 5 | 4 | 34 / 38 | 569.1 |
| base (global AR order) | per-entry | mixed | 5 / 13 | 1 | 4 | 36 / 54 | 436.7 |
| base (global AR order) | per-entry | col_major_interleaved | 7 / 8 | 3 | 4 | 38 / 60 | 269.1 |
| base (global AR order) | BANK_PICK | random | 23 / 34 | 19 | 4 | 48 / 55 | 552.3 |
| base (global AR order) | BANK_PICK | mixed | 9 / 29 | 5 | 4 | 40 / 64 | 394.0 |
| base (global AR order) | BANK_PICK | col_major_interleaved | 14 / 26 | 10 | 4 | 45 / 77 | 267.7 |
| C: bypass + fallthrough | per-entry | random | 9 / 10 | 5 | 4 | 34 / 35 | 569.3 |
| C: bypass + fallthrough | per-entry | mixed | 2 / 12 | 0 | 2 | 33 / 50 | 436.8 |
| C: bypass + fallthrough | per-entry | col_major_interleaved | 6 / 7 | 2 | 4 | 38 / 59 | 269.1 |
| C: bypass + fallthrough | BANK_PICK | random | 22 / 33 | 18 | 4 | 47 / 53 | 552.4 |
| C: bypass + fallthrough | BANK_PICK | mixed | 9 / 28 | 5 | 4 | 40 / 63 | 394.0 |
| C: bypass + fallthrough | BANK_PICK | col_major_interleaved | 14 / 25 | 10 | 4 | 45 / 76 | 267.7 |
| B: per-id, no interleave | per-entry | random | 14 / 18 | 10 | 4 | 39 / 39 | 569.0 |
| B: per-id, no interleave | per-entry | mixed | 6 / 14 | 2 | 4 | 37 / 55 | 436.7 |
| B: per-id, no interleave | per-entry | col_major_interleaved | 8 / 9 | 4 | 4 | 39 / 61 | 269.1 |
| B: per-id, no interleave | BANK_PICK | random | 23 / 35 | 19 | 4 | 49 / 55 | 552.3 |
| B: per-id, no interleave | BANK_PICK | mixed | 10 / 22 | 6 | 4 | 41 / 61 | 393.9 |
| B: per-id, no interleave | BANK_PICK | col_major_interleaved | 15 / 27 | 11 | 4 | 46 / 78 | 267.7 |
| A-strict: id issue rule + B | per-entry | random | 27 / 69 | 23 | 4 | 76 / 106 | 234.3 |
| A-strict: id issue rule + B | per-entry | mixed | 27 / 72 | 23 | 4 | 85 / 250 | 175.9 |
| A-strict: id issue rule + B | per-entry | col_major_interleaved | 6 / 7 | 2 | 4 | 144 / 306 | 67.9 |
| A-strict: id issue rule + B | BANK_PICK | random | 18 / 48 | 14 | 4 | 60 / 90 | 295.3 |
| A-strict: id issue rule + B | BANK_PICK | mixed | 6 / 36 | 2 | 4 | 90 / 307 | 111.9 |
| A-strict: id issue rule + B | BANK_PICK | col_major_interleaved | 6 / 7 | 2 | 4 | 109 / 327 | 77.0 |
| A-int: id issue rule + return order | per-entry | random | 6 / 7 | 2 | 4 | 51 / 94 | 234.3 |
| A-int: id issue rule + return order | per-entry | mixed | 6 / 7 | 2 | 4 | 64 / 232 | 175.9 |
| A-int: id issue rule + return order | per-entry | col_major_interleaved | 6 / 7 | 2 | 4 | 144 / 306 | 67.9 |
| A-int: id issue rule + return order | BANK_PICK | random | 6 / 7 | 2 | 4 | 44 / 85 | 295.3 |
| A-int: id issue rule + return order | BANK_PICK | mixed | 6 / 7 | 2 | 4 | 86 / 297 | 111.9 |
| A-int: id issue rule + return order | BANK_PICK | col_major_interleaved | 6 / 7 | 2 | 4 | 109 / 327 | 77.0 |
| B-int: per-id, sub-read interleave | per-entry | random | 6 / 7 | 2 | 4 | 31 / 39 | 569.0 |
| B-int: per-id, sub-read interleave | per-entry | mixed | 6 / 7 | 2 | 4 | 37 / 55 | 436.7 |
| B-int: per-id, sub-read interleave | per-entry | col_major_interleaved | 8 / 9 | 4 | 4 | 39 / 61 | 269.1 |
| B-int: per-id, sub-read interleave | BANK_PICK | random | 6 / 8 | 2 | 4 | 31 / 47 | 552.8 |
| B-int: per-id, sub-read interleave | BANK_PICK | mixed | 6 / 7 | 2 | 4 | 37 / 58 | 394.1 |
| B-int: per-id, sub-read interleave | BANK_PICK | col_major_interleaved | 15 / 27 | 11 | 4 | 46 / 78 | 267.7 |


Read:
- **A is out**: return -> R falls to 6 / 7 everywhere, but serialising each
  id's issue removes the scheduler's bank parallelism -- read bandwidth 0.53x
  (windows random, BANK_PICK), 0.28x (mixed), 0.29x on the single-id
  concurrent cell; the per-entry arbiter loses the same (0.25x on the single-id
  cell). That is the trade the issue rule costs, and it is decisive.
- **C** trims one cycle where the queue is short (per-entry mixed 5 -> 2) and
  nothing where the backlog dominates (BANK_PICK).
- **B** does not help (its burst rule keeps the backlog) and costs the
  per-entry arbiter 5 cycles on random.
- **B-int wins**: return -> R 6 / 7-8 on windows on both implementations
  (BANK_PICK random 23 / 34 -> 6 / 8, mixed 9 / 29 -> 6 / 7; per-entry random
  9 / 10 -> 6 / 7), alloc -> R 48 -> 31 (BANK_PICK random), bandwidth unchanged
  on the full proxy set (every cell 1.000-1.001 on both implementations, turns
  identical in every segment, 0 mismatched). It leaves the single-id cell
  alone: those waits are same-id reads issued out of order inside one thread,
  which only the issue rule (A) removes (BANK_PICK concurrent
  col_major_interleaved stays 15 / 27; per-entry 7 -> 8, the choice register's
  one cycle).

**The R contract changes under B-int** (default off): the sub-reads of reads
of different ids interleave on R. AXI4 allows read data of different ids to
interleave; the char harness's reader matches every beat to its AR by RID in
hash mode (rtl/amba BUG-043, `data_mode` in the host flow); mc_rd_intake
frames per sub-read from the metadata the ring drains (`RD_PER_ID`). The
repo's no-interleave invariant for this port is relaxed ONLY when
`RD_PER_ID = 1`; the Micro Architect's call whether that is the contract.

### B-int: implementation, timing, verification

Shape (`mc_rd_return_ring_id`, built when `mc_rd_return_ring` `PER_ID = 1`;
`mc_rd_intake` `RD_PER_ID` frames R from the metadata drained with each beat;
plumbed `RD_PER_ID` through `mc_axi4_plane`, `pumice_core / top / top_geared`,
the char macro / harness / TB, `TEST_RD_PER_ID` and the board top's
`PUMICE_RD_PER_ID`). No FSM. Per slot: pending, done, data-ready, the
order-FIFO metadata, a predecessor pointer + valid, a "youngest pending of its
id" bit and an "order not yet known" bit. The predecessor of a new read is
found the cycle after its allocation, one-hot, from registers (the slot marked
youngest-pending of its id); successors are released by a registered
broadcast of last cycle's choice, and a predecessor equal to last cycle's
choice already counts as released in the eligibility. The choice is oldest
first without a rotation: the lowest eligible slot at or after the head, else
the lowest (two 64-bit lowest-set-bit extractions and a mux).

75 MHz closure on the Nexys A7 (BANK_PICK on the head-record CAM store,
lagged records, `PUMICE_RD_PER_ID=1`):

| build | change | WNS / WHS (ns) |
|---|---|---|
| hrcam13pid | first cut (the predecessor search excluded the slot chosen this cycle: two 64-wide priority chains in series) | -7.175 / +0.050 (1,285 failing) -- never board-run |
| hrcam13pid2 | the exclusion as a compare after both chains | -0.233 |
| hrcam13pid3 | the search pipelined a cycle (read the new id through `r_meta[r_nslot]`, a 64:1 mux) | -2.189 |
| hrcam13pid4 | the new id registered | +0.020 |
| hrcam13pid5 | one-hot predecessor (youngest-pending bit) + registered broadcast | +0.044 |
| **hrcam13pid6** | rotation-free oldest-first choice | **+0.373 / +0.013** |

Area, hrcam13pid6 against hrcam13 (both BANK_PICK, lagged records):
**51,522 LUT / 39,591 FF against 50,050 / 38,152: +1,472 LUT, +1,439 FF**
(per-read metadata and ordering state in flops); LUTRAM and BRAM unchanged.
A, B, C were not synthesised (rejected on the proxy).

Verification of the kept variant (final RTL):
- **Default builds unchanged, proven**: Yosys sequential equivalence of the
  committed RTL against the new at default parameters --
  `mc_rd_return_ring` (9,286 / 9,286 `$equiv` cells) and `mc_rd_intake`
  (5,969 / 5,969); the AR-order FIFO stays at module scope so the default
  hierarchy (`u_rd_ring.r_head`, `u_order_fifo`) is unchanged. Granite and
  gabbro instantiate these through `mc_axi4_plane` with `RD_PER_ID` at 0.
- **Formal** (`formal/mc_common/mc_rd_return_ring_id/`, new): an independent
  shadow model tags every read with its allocation sequence number; PER-ID
  ORDER and NO EARLY RELEASE hold to BMC depth 20 (PDR does not converge: the
  sequence counter); COVER reached at step 9 (two ids leave out of AR order,
  so the order property is not vacuous). Mutant (the "no pending same-id
  predecessor" term removed) fails the order assertion at step 9.
- **Simulation mutants**: the same mutant on the proxy (BANK_PICK, windows
  random) stops at the ring's own check ("chosen ahead of its same-id
  predecessor"); with that check disabled too, the char harness's
  RID-matched reader flags it independently (209 mismatched beats, rd_ok
  false).
- **R-path cells** (`test_pumice_top_rd_per_id`, new, 24 cells): 8-id random
  soak (random lengths, ids, QoS and delays under the profile's R
  backpressure), distinct-id out-of-order reads, back-to-back bursts and the
  mixed workload, each read checked against the golden model by its own
  address and id; per-entry arbiter, BANK_PICK, and read combining (shadow
  tickets + pinned source); default and board (x16 BL4, one beat per
  sub-read) geometry. 24 / 24 on every cut.
- Interleave is real: on the proxy, R switches id inside an open burst 5,883
  times on BANK_PICK windows random (2,890 mixed, 98 on the per-entry
  arbiter), 0 with the AR-order ring; every beat matched its AR.
- Write B order (BUG-034 class) is untouched by this change (the read return
  only); its tests run in the pumice func regression below.

### B-int on the board (Nexys A7, 75 MHz, txn-scale 4000)

`ddr2_char_pumice_sku75_hrcam13pid6_2026-12-07.bit` (BANK_PICK on the
head-record CAM store, lagged records, `PUMICE_RD_PER_ID=1`; WNS +0.373 /
WHS +0.013). Smoke: init, write/read and memtest PASS.

| profile | against hrcam13 (same scheduler, AR-order return) | against the per-entry arbiter (fr38r) |
|---|---|---|
| every | 1.000 | 0.997 |
| half_threads | 1.000 | 0.996 |
| concurrent | 1.000 | 0.999 |
| multigen | 1.000 | 0.997 |
| windows | 0.992 | 0.953 |
| half_burst | 1.001 | 1.000 |
| half_burst8 | 0.999 | 0.995 |
| half_gap | 1.000 | 0.999 |
| all (189 cells) | **0.999** | **0.995** |

189 / 189 cells clean, 0 mismatched: the board accepts interleaved R,
including the `every` profile's multi-id cells. The one cell below 0.99
against hrcam13 is windows defaults mixed (636.5 against 668.3 MB/s); B-int
reads 636.5 / 639.9 / 639.9 across defaults / open / close page, and
hrcam13's 668 was that cell's high mode (it has read 0.881-0.926 of the
per-entry arbiter across bitstreams: the per-programming bimodal cells,
ISSUE-009). Bandwidth is unchanged; the gain is latency, which the board
harness does not report per stage (the proxy's split above is the measure).

The like-for-like point (the per-entry arbiter + B-int,
`ddr2_char_pumice_sku75_fr38pid6_2026-12-07.bit`) closes 75 MHz at
+0.009 / +0.010 ns -- inside timing, outside the 0.2 ns budget -- and was not
board-run. The per-entry arbiter's own build (fr38) is at +0.037 ns: it was
already outside the budget without this change.

### Round-6 regressions and formal (final RTL, from clean)

| check | result |
|---|---|
| pumice run-all-func, default geometry | fub 32, macro 78, top 294 + 4 skip (270 + the 24 new per-id cells), phy 32 + 4 skip |
| pumice run-all-func, board geometry | top 294 + 4 skip |
| common-ip fub / macro | 141 / 55 + 6 xfail |
| gabbro gate / granite gate | 5 / 21 + 5 skip + 1 xfail |
| ddr2-char gate | 224 passed, 5 skipped, 2 xfail |
| formal mc_rd_return_ring (prove, data, cover) | PASS (the default path through the new wrapper) |
| formal mc_rd_return_ring_id (new) | BMC depth 20 PASS, cover step 9, final-version mutant fails at step 9 (the regression run's copy hit its 50-minute box under full machine load; the same RTL passed on its own) |
| formal mc_rd_cmd_cam, head_rec_store, cmd_arb_bank (equiv, equiv_n4, dual, dual_mc034, zq, rdprio, covers) | PASS |
| formal cmd_arb_bank_restart | FAIL, pre-existing (fails the same way at HEAD) |
| equivalence, default parameters | mc_rd_return_ring and mc_rd_intake proven equal to the committed RTL |

Kept from round 6 (default off, uncommitted): `RD_PER_ID` (B-int) and the
`RD_RET_BYPASS` / `RD_RET_FALLTHRU` plumbing for pumice (C: measured, not
enabled). Rejected: A (issue rule; code kept only as a patch,
`r6/variant_A_issue_rule_return_order.patch` in the session scratchpad), B
(burst-atomic per-id).

**For the Micro Architect:** (1) B-int changes this port's R contract when
enabled -- sub-reads of different ids interleave on R (AXI4-legal; the char
harness's reader and the pumice golden tests accept it). Default off keeps
the no-interleave invariant. (2) It costs +1,472 LUT / +1,439 FF on the
BANK_PICK build. (3) Single-id streams keep their BANK_PICK wait (same-id
out-of-order issue), which only an issue-side rule removes, at a bandwidth
cost measured here as 0.29x.

## Round 7: the per-id return ring becomes pumice's default (2026-12-08)

> Micro Architect, 2026-12-07: approved making `RD_PER_ID = 1` the pumice
> default; interleaving ids on R is legal AXI4.

**Default.** `RD_PER_ID = !HAS_SNARF` in `pumice_core`, `pumice_top`,
`pumice_top_geared`, `ddr2_char_macro`, `ddr2_char_harness` and
`ddr2_char_uart_tb_top` (so `TEST_RD_PER_ID` / `PUMICE_RD_PER_ID` unset =
per-id; `=0` = the AR-order ring); `pumice_top_csr_tb_top` 1. Derived rather
than a bare 1 so the research configuration (`HAS_SNARF = 1`) keeps the
AR-order ring with no change; an explicit `RD_PER_ID = 1` with snarf still
hits `mc_rd_intake`'s `$error`. Granite, gabbro and scoria never pass it.

**Timing.** The default board build (the per-entry arbiter) with the per-id
ring closed at +0.009 ns; its worst paths were NOT the ring but the
scheduler plane's open-row demand vector (the page policy's idle-timeout
veto: the open-row image fanned out to 32 entry row compares and OR-reduced
per bank in one cycle, 14-16 levels). Fix: `mc_scheduler_plane`
`DEMAND_PIPE` (default 0; pumice 1) -- per-entry demand bits with their
bank registered, then the per-bank OR (a two-cycle-old veto for an idle
timer). Proxy: cycle-identical to the per-entry baseline on the full set
(every cell 1.000, turns identical, 0 mismatched).

| build (75 MHz, Nexys A7, the default pumice SKU = per-entry arbiter) | WNS / WHS (ns) | LUT / FF |
|---|---|---|
| fr38 (committed default, AR-order ring) | +0.037 / +0.018 | 44,392 / 34,714 |
| fr38 + per-id ring (round 6) | +0.009 / +0.010 | -- |
| **fr38r7: per-id ring default + `DEMAND_PIPE`** | **+0.169 / +0.011** | see below |

The remaining worst paths are inside the per-entry arbiter (the column pick
registers `wr_col_f` / `wr_col_row` into the per-entry column requests
`r_rd_col_q` / `r_wr_col_q`), at +0.169 .. +0.29.

**On the 0.2 ns budget**: `build-perf/fpga/constraints/ddr2_char_top.xdc`
already carries it -- `set_clock_uncertainty -setup 0.200` on the sys clock,
with the Micro Architect's 2026-11-08 rule in the comment: a report is
"closed" only when WNS >= 0 UNDER this uncertainty (the path reports show
0.286 ns of clock uncertainty: the 0.2 ns budget plus jitter). By that
definition every build above is inside the budget and fr38r7 has 0.169 ns
of margin on top of it; reading the budget as WNS >= 0.2 on the report
counts the spread twice. The Micro Architect's call which reading holds.

Proxy, the new default (per-entry arbiter + per-id ring + `DEMAND_PIPE`),
return -> R median / p95: windows random 6 / 7 (was 9 / 10), mixed 6 / 7
(5 / 13), single-id concurrent col_major_interleaved 8 / 9 (7 / 8);
bandwidth 1.000 on every cell of the full set.

Equivalence (Yosys, committed HEAD against the new RTL at default
parameters): `mc_scheduler_plane` on the BANK_PICK core (granite, gabbro)
12,517 / 12,517 cells and on the per-entry core (scoria) 7,585 / 7,585
(the init sequencer off and the unchanged `mc_cmd_arb_frfcfs` black-boxed
on both sides: sv2v / Yosys cannot read them). The ring and intake are
unchanged since round 6 (proven then).

Tests at the new default: `test_ddr2_char_perf`'s hang snapshot also reads
the per-id core (`u_rd_ring.g_per_id.u_id.*`; the AR-order fields read 0
when it is built); `test_pumice_top_rd_per_id` gains an `ar_order` variant
(`RD_PER_ID = 0`) so pumice keeps covering the AR-order ring; every other
pumice test now runs the per-id ring. Docs: pumice HAS (block diagram, AXI
front end, the two diagram sources -- the rendered SVG / PDF not
regenerated), common MAS (the `PER_ID` section of the ring's ordering
contract), pumice CLAUDE.md (trap 7).

### Round 7, second pass: the read in-flight cell (2026-12-08)

The first pumice gate at the new default failed one cell:
`test_pumice_core_perf_read_inflight` (200-cycle strict DFI read latency,
page-hit stream, b2b sink) measured 0.84 beats/cycle against its 0.85
Little's-law floor; the same cell on the AR-order ring passes (the core TB
gained a `RD_PER_ID` parameter, default 1, to run it both ways). The floor
was not touched. Mechanism: the per-id ring held each read's slot two
cycles longer than the AR-order ring did -- a slot became choosable only
the cycle after its last beat landed (`r_ready`), and the head advanced over
it only the cycle after its last beat drained (`r_done`). With the issue
window bounded by ring occupancy, that is fewer reads in flight.

| variant | in-flight cell | 75 MHz WNS / WHS (ns) | kept |
|---|---|---|---|
| r7 first cut (round-6 ring) | 0.84, FAIL | +0.169 / +0.011 | -- |
| same-cycle fetch on idle (`w_cur` = in-progress slot or this cycle's choice) + same-cycle head free | PASS | +0.052: the choice drives the BRAM read address in one cycle (`r_tk` -> `r_mem` ADDRARDADDR, the six worst paths) | rejected (timing) |
| same-cycle head free only | 0.85 vs 0.85 floor, FAIL (rounding) | -- | rejected |
| **same-cycle head free + data-complete from the cycle the last beat is WRITTEN (registered terms only: `w_ret_fire && dfi_ret_last_i && issue-queue ticket == i`)** | **PASS** | **+0.111 / +0.011** | **yes** |

The kept form chooses a slot at the edge its data lands and fetches the
cycle after: the BRAM read sees the beat written at the edge before. Its
own new path (issue-queue read pointer -> `r_fptr`) has +0.134 ns of slack;
the worst paths are back in the per-entry arbiter and the page policy. The
+0.111 ns is on top of the 0.2 ns `set_clock_uncertainty` in the XDC (see
the budget note above).

Final default bitstream: `ddr2_char_pumice_sku75_fr38r7c_2026-12-08.bit`
(47,432 LUT / 39,388 FF; fr38 44,392 / 34,714: +3,040 LUT / +4,674 FF for
the per-id ring and `DEMAND_PIPE`). The intermediate fr38r7 / fr38r7b
bitstreams were deleted (superseded, never board-run).

Proxy, final RTL: return -> R median / p95 windows random 5 / 6, mixed
5 / 6, single-id concurrent col_major_interleaved 7 / 8 (the first cut:
6 / 7, 6 / 7, 8 / 9; head-of-line 2 -> 1 cycle, the 4-cycle fetch->R floor
unchanged); bandwidth 1.000 on every cell of windows / concurrent /
multigen against the first cut (itself 1.000 against the per-entry
AR-order baseline), 0 mismatched.

Board (Nexys A7, 75 MHz, same `--txn-scale` and level cache as fr38r),
fr38r7c against fr38r, 8 profiles: every 1.000, half_threads 1.000,
concurrent 1.000, multigen 1.000, windows 1.000, half_burst 1.000,
half_burst8 1.000 (min 0.992), half_gap 1.000; ALL 189 cells 1.000,
189 / 189 integrity ok, 0 txn mismatches. CSVs in
`ddr2-characterization/char_results/csv/char_pumice_sku75fr38r7c_*_2026-12-08.csv`.
(A first attempt programmed a mistyped bitstream tag, failed to program
and ran on the previous FPGA image; it was discarded and the runner now
aborts when programming fails.)

Formal, `mc_rd_return_ring_id` on the final RTL: cover PASS (step 8, was
9); BMC holds through step 20 (round 6's depth; step 21 was in progress
when the 60-minute box hit under full machine load); the same-id release
mutant fails at step 8. The `.sby` gained `memory_map` (the earlier ring
form tripped a smt2 logic-loop report on the `r_src` memory without it).

Regressions from clean, final RTL:

| suite | result |
|---|---|
| pumice run-all-gate | top 278 + 4 skipped, macro 39, fub 32, phy 16 + 2 skipped; 0 reruns |
| pumice run-all-func | top 302 + 4 skipped (default and board geometry), macro 78, fub 32, phy 32 + 4 skipped; 0 reruns |
| `test_pumice_top_rd_per_id` (func) | 32 passed (4 types x 4 cores incl. `ar_order` x 2 geometries) |
| common-ip fub / macro, func | 141 / 55 + 6 xfail |
| gabbro gate / granite gate | 5 / 21 + 5 skipped + 1 xfail |
| ddr2-char gate | 224 passed, 5 skipped, 2 xfail, 0 reruns |

Formal suite, once at the end (final RTL): `mc_rd_return_ring` prove / data
/ cover PASS; `mc_rd_cmd_cam` prove, cover, prove_bank, cover_bank PASS
(its bounded twin `prove_bmc` hit the 45-minute box; the unbounded `prove`
passed); `mc_head_rec_store` prove / bmc / cover PASS; `mc_cmd_arb_bank`
equiv, equiv_n4, cover, dual, dual_mc034, zq, dual_cover, rdprio,
rdprio_cover and **restart** all PASS -- restart, the known pre-existing
failure in the round-4..6 runs, now passes (round 7 does not touch
`mc_cmd_arb_bank`; it was fixed elsewhere). `mc_rd_return_ring_id` as
above.

## Round 8: three Micro Architect rulings (2026-12-08)

The fast-read re-arm fix that came first is memory-controllers BUG-009 (its
own file). The three rulings below followed it.

### A. "Fix the latent bug": the streak block on the lookup lanes

The defect: on a lagged store with `HAS_STREAK_CAP` and `CAM_LOOKUP`
together, `mc_scheduler_plane` masked the MC-037 streak block onto the
head / head2 records but passed `wr_lu_i` / `rd_lu_i` straight to
`mc_cmd_arb_bank`, so a streak-blocked entry could win as the lane's row-hit
candidate. No build sets the combination (scoria builds the cap on an EXACT
store; pumice never built the cap).

**Test first.** `pumice_core` gained `HAS_STREAK_CAP` (default 0, not
built) so it can be exercised. The new `test_pumice_core_streak_lane.py`
runs one id (A) streaming 64 reads to a row while two reads of another id
(B) to another row of the same bank wait behind A's first reads (cap 4).

| cell | today's RTL | fixed |
|---|---|---|
| lagged (the bug) | B's last R at cycle 309, A's at 296: B waited for the whole stream; FAIL | B 70, A 315 |
| exact (control) | B 67, A 316 | -- |

**Fix.** The block moved into a new fub, `mc_sched_blk_mask` (heads AND
every lookup lane; `APPLY = !HEAD_EXACT`, as before for the heads).

**Proof.** `formal/mc_common/mc_cmd_arb_bank`, new task `blk_lane`:
`mc_sched_blk_mask` feeds a lagged-store (`EXACT_REC 0`) `mc_cmd_arb_bank`
with the row-hit lane.
- `a_blk_masked_*`: no record the core reads -- head, head2 or lane -- is
  valid for a blocked slot. PASS (unbounded).
- The lane-unmasked mutant fails at step 1.
- The cover reaches a column under a block.
- Not asserted: the end-to-end form ("blocked for W cycles never fires").
  With fully free records a held winner can fire after its record drops
  `vld`; the trace is the same with or without the lanes. It is kept as a
  cover, and a store-contract environment would be needed to assert it.

**Visibility.** Plane equivalence at every current configuration, including
scoria's streak cap on the exact store with lookup (13,631 cells), is
PROVEN: the fix changes no build.

### B. "Make it error": `NARROW_EN = 1` with `RD_PER_ID = 1`

`mc_axi4_plane` now has an elaboration `$error` when both are set:
`mc_axi4_narrow_pack` replays R in AR order. It is visible to every
controller.
- The research configuration (`NARROW_EN = 1`, `HAS_SNARF = 1`, so
  `RD_PER_ID` derives to 0) and the default both elaborate clean.
- The new `test_pumice_core_elab_guards.py` (Verilator lint, 3 cells) passes
  3 / 3.
- With the guard removed, the bad pair elaborates (rc 0), so the test's bad
  cell would fail.

### C. pumice's default: BANK_PICK on the head-record CAM store

**Defaults** in `pumice_core`, `pumice_top`, `pumice_top_geared`,
`ddr2_char_macro`, `ddr2_char_harness`, `ddr2_char_uart_tb_top`, the core /
top / CSR TB tops and the board top:
- `SCHED_CORE = 1`;
- `HEAD_REC_STORE = (SCHED_CORE == 1)`;
- `HEAD_REC_EXACT = 0` (lagged, as on the board);
- `CAM_LOOKUP` = row hit and `BANK_CAM_DEPTH = 0` (unchanged).

That is the hrcam13 configuration with the per-id ring.

The store follows the core on purpose: `SCHED_CORE = 0` alone builds the
per-entry arbiter, so every existing per-entry pin keeps its meaning. A
plain-BANK_PICK cell (MC-034, the per-bank CAM store) must pin
`HEAD_REC_STORE = 0`. `create_project.tcl`'s banner and comments now name
the new default.

**Tests.**
- `_BANK_MC034` and `b_order`'s `bank_cam` pin `HEAD_REC_STORE = 0`.
- The head-record exact cells pin `HEAD_REC_EXACT = 1`.
- New `test_pumice_core_frfcfs` (6 basic core cells on the per-entry
  arbiter) and a `b_order` "default" cell.
- `test_pumice_top_rd_per_id`: `per_entry` and `combiner` pinned to
  `SCHED_CORE = 0`; `bank_pick` is now the default. The CSR TB gained a
  `SCHED_CORE` parameter, without which the pin did not elaborate (16 cells).
- The perf proxy defaults to `TEST_SCHED_CORE = 1`, and `dir_flip` spells
  out its three stores.
- Three core perf cells miss their floors on the new default and are pinned
  to the per-entry arbiter, where their floors were measured. The shortfall
  is pumice ISSUE-029:
  - write ceiling: W stalled 328 cycles against a budget of 16;
  - read in-flight: 0.83 / 0.85 at the default geometry, 0.23 / 0.24 at the
    board geometry;
  - paging sweep: W runs of 36 of 192 beats.

**Timing.** `ddr2_char_pumice_sku75_bpdef_2026-12-08.bit` (the default
configuration, with BUG-009 and A / B in):
- WNS +0.291 / WHS +0.019 ns, under the XDC's 0.2 ns uncertainty.
- 51,922 LUT / 39,726 FF (fr38r7c 47,432 / 39,388; hrcam13 50,050).

**Docs** (not re-rendered): pumice HAS ch03 scheduler (pick-core table,
`mc_cmd_release`) and ch05 parameters; MAS 26_cmd_arb_bank and the
scheduler macro (also `u_cmd_release`); pumice CLAUDE.md "Scheduler shape".

**Board** (Nexys A7, 75 MHz, `--txn-scale` 4000, the same level cache):
bpdef against fr38r7c (the per-entry default it replaces).

| profile | ratio | profile | ratio |
|---|---|---|---|
| every | 0.996 | half_threads | 0.996 |
| concurrent | 1.000 | multigen | 0.996 |
| windows | 0.959 | half_burst | 0.999 |
| half_burst8 | 0.996 | half_gap | 1.000 |

- ALL 189 cells 0.995, 189 / 189 integrity ok, 0 txn mismatches (hrcam13
  was also 0.995).
- Worst cells: windows mixed thr 4 at 0.889 / 0.891 / 0.927, the known open
  gap.
- CSVs: `char_pumice_sku75bpdef_*_2026-12-08.csv`.

**Regressions from clean** (the main tree with A + B + C and BUG-009, now
committed as 93c66f435; 0 failures, 0 reruns):

| suite | result |
|---|---|
| pumice gate | top 292 + 4 skipped (default and board geometry), macro 39, fub 32, phy 16 + 2 skipped |
| pumice func | top 316 + 4 skipped, macro 78, fub 32, phy 32 + 4 skipped |
| pumice full | top 621 + 4 skipped, macro 117, fub 32, phy 48 + 6 skipped |
| common-ip fub / macro (func) | 141 / 55 + 6 xfail |
| gabbro gate / granite gate | 7 / 23 + 5 skipped + 1 xfail (unchanged by C) |
| ddr2-char gate / full | 224 + 5 skipped + 2 xfail / 233 + 2 xfail |

The first pumice pass failed 19 cells: 16 per-id cells whose
`SCHED_CORE = 0` pin did not elaborate (the CSR TB had no `SCHED_CORE`;
fixed) and the 3 perf cells now pinned (ISSUE-029). The pumice numbers above
are the second pass, from clean.

**Formal, once at the end:**
- `mc_cmd_arb_bank`: equiv, equiv_n4, cover, dual, dual_mc034, zq,
  dual_cover, rdprio, rdprio_cover, restart, blk_lane and blk_lane_cover all
  PASS.
- `mc_cmd_release`: span, span_ready1, span_cover, idle, idle_ready1 PASS.
- `mc_rd_cmd_cam` (prove, cover, prove_bank, cover_bank), `mc_head_rec_store`
  (prove, bmc, cover) and `mc_rd_return_ring` (prove, data, cover) PASS.
- `mc_rd_return_ring_id`: cover PASS; prove_bmc hit its 60-minute box (as
  in round 7; clean through depth 20 there).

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
- 2026-12-08: round 7. `RD_PER_ID = !HAS_SNARF` default, `DEMAND_PIPE`,
  ring release a cycle sooner (head free + data-complete at write);
  fr38r7c +0.111 ns, board 1.000 vs fr38r on 189 / 189 cells; every
  regression and the formal suite green. Not committed.
- 2026-12-08: round 8. A (the streak block on the lookup lanes:
  `mc_sched_blk_mask`, test + formal + mutant), B (the NARROW_EN /
  RD_PER_ID elaboration error + test), C (BANK_PICK on the head-record CAM
  store is pumice's default: bpdef +0.291 ns, board 0.995 vs fr38r7c on
  189 / 189 clean cells, regressions green, ISSUE-029 filed for three core
  perf floors). BUG-009 committed first, on its own (93c66f435). A / B / C
  not committed.
- 2026-12-09: the Micro Architect accepts `mc_rd_return_ring_id` prove_bmc at
  its reached depth: BMC clean through step 20 on the final round-7 RTL
  (step 21 does not finish inside a 60-minute box). Recorded in the formal
  dir's Makefile and .sby; no longer run in the suite (`all` = prove,
  cover).
- 2026-12-09: Micro Architect rulings. ISSUE-029 fixed (ruling a: the
  floors kept). Mode-0 close-on-drain on BANK_PICK now needs the
  predictor's arming (`mc_cmd_arb_bank` DRAIN_CLOSE_ARMED, pumice only;
  equivalence proven at the granite / gabbro / scoria configurations). The
  three perf cells are un-pinned and pass on the default. The full level
  exposed a lane-blind `mc_cmd_history_checker` (a lane PRE before REF read
  as "no PRE"); the checker now takes the lane. The span rule is on by
  default for granite and pumice (CSR reset 1). Board: i29 vs fr38r7c 0.995,
  vs bpdef 1.000; granite n8rearm vs n8s4k 1.000. Regressions and the
  affected formal suite all green. Windows mixed thr 4 vs fr38r7c: 0.889 /
  0.923 / 0.927, unchanged as the next perf target. Not committed.
- 2026-12-16: closed. Every round is committed; the default it made (BANK_PICK on
  the head-record CAM store) was superseded by the record store
  (memory-controllers MC-043, closed 2026-12-15), which pumice ships.

# mem-ctrl recovery — Phase 3 report (2026-10-22)

Plan: `docs/superpowers/plans/2026-10-21-mem-ctrl-recovery.md` §3 Phase 3
(timing: 100 MHz the target, 75 MHz the floor; every claim names the clock,
the WNS, the failing-endpoint count and the total-endpoint count). Tree:
shared `main`, HEAD at start c8ea5d926 (Phase 2). Micro Architect's answers for this
phase: on a miss, clear the component's `debug/` folder and put the binned
timings xlsx there with separate rd / wr diagrams of the failing paths drawn
in red; pumice only, both cores, both clocks.

## 1. Where the Phase 2 text stood (the reason for this phase)

| build | clock | WNS (ns) | failing / total endpoints | of which in the controller |
|---|---|---|---|---|
| build-perf `PUMICE_SYS_75=1`, BANK_PICK (Phase 2 text) | `w_sys_i` 75 MHz | -3.175 | 122 / 77 059 | 17 (record slot -> pop-shadow slot compare -> record mux -> stale-winner mask -> arbiter -> winner register, 12.3 ns of route); the other 105 are the harness read engines |
| build-perf `PUMICE_SYS_100=1`, BANK_PICK (Phase 2 text) | `w_sys_i` 100 MHz | -6.672 | 11 899 / 77 058 | 5 492; 8 482 harness (hist_rd / hist_wr / gen engines) |
| build-perf `PUMICE_SYS_75=1`, FRFCFS (`PUMICE_SCHED_CORE=0`, control) | `w_sys_i` 75 MHz | +0.028 | 0 / 76 901 | - |
| build-perf `PUMICE_SYS_100=1`, FRFCFS (control) | `w_sys_i` 100 MHz | -2.555 | 6 296 / 77 003 | the harness dominates (hist_rd 1 002, hist_wr 866, gen write engines 404 + 312 ...) |

Two facts fall out of the control builds. The ddr2_char harness itself does
not close 100 MHz with either core, so a 100 MHz claim for the controller
can only come from an out-of-context implementation of `pumice_core`; and
the Phase 2 pick core, deeply pipelined as it is, failed 75 MHz on ONE
combinational arc that bypassed the pipeline: the fire cone (record mux,
hit compare, live timers) fed the winner register's load enable (hold on a
closed timer) and, through the stale-winner mask, the arbiter.

## 2. What changed (all in the scheduler / storage planes; no DFI-plane change)

| change | why | where |
|---|---|---|
| Record carries `hit`, classified at the storage edge against the scheduler plane's REGISTERED row image (`bank_row_active_i`, `bank_open_row_i` on `mc_bank_head_records`); one cycle stale by construction; the fire stage ANDs it with live row-active | the 16:1 record mux -> 14-bit row compare was on the arbiter path | `mc_common_pkg.sv`, `mc_bank_head_records.sv`, `mc_storage_plane.sv`, `pumice_core.sv`, `granite_core.sv` (scoria / andesite tie the new inputs off) |
| Pop shadow is one bit per pair, no slot compare | the slot compare was a record read on the arbiter path | `mc_bank_pick.sv` |
| The pick register loads every cycle; a winner waiting on a timer holds through a register-to-register mux (a registered "waiting" bit selects last cycle's effective winner over the fresh pick), bounded by the bank's lookahead bit; the search starts past the effective winner, and the effective winner's own pair is masked out of the pick for one cycle when its request cannot be its next command (a row command, or a column with nothing behind it). The mask is registered from next cycle's effective winner, which this cycle already knows: three sources (held winner, speculation, fresh pick as the arbiter's one-hot) registered separately and resolved by the registered hold / speculation bits, so it is one AND at the arbiter's root; computed live it sat at the root of the arbiter cone (14 levels, -1.7 ns at synthesis) | the Phase 2 hold put the fire cone on the winner register's load enable; the first Phase 3 form (no hold, search past the fresh pick every cycle) walked on under tCCD and fired whichever pair the rotor had reached (bank 0's second read before banks 1-3's first; the return ring then held slots for the out-of-order tickets: +20 cycles on `perf_read_inflight`); a rotor that moved only on a fire re-picked the fired pair in the fire cycle, before anything registered could mask it (bank-rotating single-entry writes at 50% at the board geometry); an unbounded hold starved the next requester behind a long-gated bank (contract bench `hold_on_gate_block`) | `mc_bank_pick.sv` |
| **Follow-up (same day, after the phase commit 5fc49292c):** the stale mask covers BOTH cycles the request register describes a fired entry. Cycle N (the fire) as above; cycle N+1 by a fourth registered source loaded from the column fire itself, keyed on the fired record's `behind_empty` (the same column-fire term the pop shadow loads from; the request register at N+1 was decoded from the record in the fire cycle, which still shows the entry) | with four generators per direction a column that emptied its pair was re-picked the cycle after it fired, failed its class at the fire stage, and the page policy's idle-timeout close (`tr_init` 2) took that free slot and closed another generator's open row: 187 closes in a 2 063-cycle trace, every one exactly two cycles after a column fire of the stale winner's pair; 199 ACTs against Phase 2's 21 in the same window. Phase 2 had the same timeout request asserted (1 926 of 2 063 cycles) and never served it, because its slot-compared shadow left no free slot. Keyed on `behind_empty` the mask is free (an empty pair has nothing to pick); keyed on "another row behind" and held two cycles it had cost the write PRE a cycle | `mc_bank_pick.sv` |
| Hint only when the hop equals the pipe depth; hops shorter than the pipe are speculated on the held winner from registers only (ACT->COL, PRE->ACT, last COL->PRE, COL->COL on the same row when no other pair asks); the COL->COL speculation requires the candidate's own recorded hit | the direct winner load from the hint was a fire-cone arc; the stale record hit after an ACT cost one cycle per row on col_major (gap 2 before every inter-row hop); keyed on `behind_same_row` alone the COL->COL speculation re-loaded a column for a pair whose next entry was a miss and the PRE never won (351k-cycle write hang on col_major) | `mc_bank_pick.sv` |
| Write sink: ONE register-only predicate from the CAM, `wr_commit_ready_now` (the CAM's own accept condition: queue ready and registered occupancy below `WR_DRAIN_AHEAD`; no commit_valid, no drain-pop term), gated at the arbiter and re-checked at fire | the earlier `commit_ready` was a function of commit_valid (loop); the interim acc / noacc split subtracted the drain pop, which reaches through the fetch arbitration to BOTH consumer readies (DFI `cm_rd_ready`, AXI `snarf_rd_ready`) -- the worst 100 MHz cone (AXI order FIFO -> drain pop -> arbiter -> winner, 18 levels, -2.5 ns) -- and it assumed the held winner would commit, which under tCCD gated every other request and cost one cycle per burst on `perf_write_ceiling` (83%) | `mc_wr_data_cam.sv`, `mc_xddr2_entry_store.sv`, `mc_storage_plane.sv`, `mc_scheduler_plane.sv`, `mc_bank_pick.sv`, both cores, the contract bench |
| Refresh grant pulses only after init (`init_done_i`) | the init sequence's two REFs pass through the same override and the refresh controller banks any grant with no backlog as a pull-in credit; two init-time credits consumed the first two tREFI ticks of every run (pumice ISSUE-022: exactly 2 tREFI soft violations per BANK_PICK run, none on FRFCFS) and left `refresh_credit`'s strict arm one REF short once the core ran its stretch faster (16.5 vs Phase 2's 27 cycles per burst) | `mc_bank_pick.sv`; ISSUE-022 closed |
| pumice `BOARD_GEOM` gets its own `SIM_BUILD_ROOT` | cocotb-test rebuilds only on source mtime, so the board geometry (a Verilator parameter) ran on the default geometry's models: 217 cells in 113 s, three failures against BL8 models, and the Phase 2 "216 passed at the board geometry" was the same reuse reporting green | `dv/tests/Makefile`; handbook `running-regressions` |
| `bin/vivado_timing_failures.py --xlsx` (sheets: cones by instance pair, bins, raw; negative slack in red); `bin/render_block_diagram.py` reports the title state | the Micro Architect's miss deliverable; the Micro Architect's bold-top-title rule (same day) | `bin/`, handbook `block-diagrams` |
| build-perf: `PUMICE_SYS_100=1` MMCM profile (VCO 800, sys 100, sys2x 200, idelay /4, `FPGA_CLK_HZ` 100e6) and `PUMICE_SCHED_CORE=0|1` define | the two clocks and the two cores from one flow | `ddr2_char_top.sv`, `fpga/tcl/create_project.tcl` |

Each bring-up finding above was caught by a regression cell or a perf
proxy on the way, never by inspection: the hang by the col_major proxy
(wr_ok false, 2 038 mismatches, WR gap histogram with one 351 627-cycle
entry), the per-burst write loss by `perf_write_ceiling` (208 stalls of
max run 1, fires every 5 cycles at tCCD 4 in the pick trace), the read
ordering loss by `perf_read_inflight` (R-channel burst cadence: Phase 2
248 x 4 + 7 x 10, the interim text 239 x 4 + 7 x 6 + 8 x 8 + one 20).

## 3. Timing, final text

### 3.1 `pumice_core` out of context (synth + opt + place + phys_opt + route, xc7a100t-1, `-mode out_of_context`, SCHED_CORE=BANK_PICK)

| clock | period | WNS (ns) | failing / total endpoints | worst cone (startpoint -> endpoint instance, count, logic / route ns) |
|---|---|---|---|---|
| aclk | 10 ns (100 MHz) | -0.611 | 156 / 16 387 | write CAM snarf match (registered probe row vs entries) -> read CAM: 83 endpoints at -0.33, 2.7 / 7.5; pick core refresh counter -> bank timer presets 49 at -0.32; drain occupancy -> write column gate -> the registered stale mask 14 at -0.61, 2.7 / 7.9; bank timer -> hold bit 7 at -0.29; request register -> arbiter -> pick register 2 at -0.36 |
| dfi_clk | 5 ns (200 MHz) | -2.358 | 485 / 2 767 | `mc_dfi_rd_aligner` age -> rd CDC FIFO write: 362 endpoints; aligner -> credit 31; CDC -> cmd formatter 33; wr serializer -> wd CDC 12 |

Synthesis estimate for the same run: aclk -0.383 (14 / 16 381), dfi_clk
-2.998 (404 / 2 763).

The follow-up text (second-cycle mask, section 2), same flow: aclk -0.777,
758 / 16 379 (synthesis -0.675 / 17): bank timer -> bank timer 435 at
-0.777, write CAM snarf -> read CAM 276 at -0.63, the pick core 13 at
-0.758 (hold bit -> arbiter root -> one-hot carry chain -> stale-mask
register, 2.8 ns logic / 7.8 ns route, 14 levels -- the same cone as the
-0.61 above, placed worse), bank timers -> decode 10 at -0.34; dfi_clk
-2.303, 526 / 2 767 (aligner -> CDC, unchanged). The two large cones are
untouched modules swinging with placement; the mask's fourth source is one
more input to the register mux at the arbiter's root (a single LUT6) and
adds no level. The aclk cones are route-dominated (2-3 ns of logic
in 7-8 ns of route on a 20%-full part placed with no floorplan), and
placements of near-identical text swung the post-route aclk WNS between
-0.19 and -0.71 ns across this phase. The number to believe is the
synthesis estimate plus the floorplan the harness build will impose. No
aclk cone crosses the storage / scheduler boundary any more except the
registered sink predicate into the registered mask, and no fire-cone arc
reaches a register's load enable. The dfi_clk cone is the one the plan
names as independent of the pick core (the parked plan's Task 5 skid); it
is unchanged by this phase.

Utilisation of the core: 12 420 LUT / 7 402 FF (Phase 2 text: 12 221 /
7 332).

The same OOC flow on the intermediate texts, for the record (aclk, 100 MHz,
post-route): Phase 2 text + record hit + one-hot shadow + every-cycle winner
load: -2.525, 1 057 / 16 323 (drain-pop cone); + `wr_commit_ready_now`:
-0.192, 116 / 16 319; + rotor-on-fire: -0.520, 23 / 16 320; + the hold mux:
-0.212, 4 / 16 323; + the grant gate: -0.708, 405 / 16 316; + the stale
mask computed live: -2.187, 1 332 (synthesis -1.67 / 330: the mask at the
arbiter's root); + the mask registered per source: -0.611, 156 (synthesis
-0.383 / 14).

### 3.2 build-perf board builds (ddr2_char harness + pumice, Nexys A7)

| build | clock | WNS (ns) | failing / total endpoints |
|---|---|---|---|
| `PUMICE_SYS_75=1`, BANK_PICK, final text | `w_sys_i` 75 MHz | +0.077 | 0 / 77 093 (the text before the stale mask: +0.102, 0 / 77 028; Phase 2 text: -3.175, 122) |
| `PUMICE_SYS_75=1`, BANK_PICK, follow-up text (second-cycle mask) | `w_sys_i` 75 MHz | +0.021 | 0 / 77 114 (hold +0.022, 0 failing) |
| `PUMICE_SYS_75=1`, pumice on its new FR-FCFS default (Micro Architect's core assignment, same text otherwise) | `w_sys_i` 75 MHz | +0.068 | 0 / 85 665 (the research core is the larger one; the floor holds on both) |
| `PUMICE_SYS_75=1`, pumice FR-FCFS, BUG-030 text (predictor, fire-side feed, explicit timeout flag, REGISTERED demand veto) | `w_sys_i` 75 MHz | +0.013 | 0 / 85 908 (the first build of the fix, with the veto live: -0.277, 15 / 86 116, the arbiter's pick cone) |
| `PUMICE_SYS_100=1`, BANK_PICK, follow-up text | `w_sys_i` 100 MHz | -2.716 | 2 553 / 77 114 (phase commit: -2.574, 3 463; hotspots read CAM 440, harness write engines 266 + 106 + 89 and W skid 252, read intake AR 133, the pick core 124, hist_rd 117 -- harness-dominated as before) |
| `PUMICE_SYS_100=1`, BANK_PICK, final text | `w_sys_i` 100 MHz | -2.574 | 3 463 / 77 128 (the text before the stale mask: -2.537, 3 062 / 77 056; Phase 2 text: -6.672, 11 899; FRFCFS control: -2.555, 6 296). Hotspots: read CAM 442, write CAM 247, the pick core 238, bank timers ~100 each, then the harness (APB converter 140, generators, trace RAMs) |
| `PUMICE_SYS_75=1`, FR-FCFS, TASK-044 forward paths, pick-cycle hints read from the pick comb | `w_sys_i` 75 MHz | -2.212 | 96 / 86 378 (arg_sel + pick mux + fire cone chained into the classify cone; 18 levels, 15.7 ns, 80 % route) |
| `PUMICE_SYS_75=1`, FR-FCFS, TASK-044 final text (hints rebuilt from the pre-pick registers) | `w_sys_i` 75 MHz | +0.001 | 0 / 86 323 (LUTs 42 822, FFs 33 985; text md5 verified against the built sources) |

The 75 MHz build is the gate (WNS >= 0 on `w_sys_i`): closed, +0.077. The
100 MHz board build misses by 2.6 ns; the harness alone cannot close it
(section 1). Its failing endpoints are binned in
`debug/timing_bins_board_100.xlsx`.

For the comparison the Micro Architect asked for, the LiteDRAM reference's read and
write paths from its AXI user port to the multiplexer's DFI command output
are drawn in the same style:
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/flows-litedram-uart/docs/graphviz/litedram_{rd,wr}_path.png`
(from the LiteX source; per-beat native commands, a 16-deep in-order
lookahead FIFO plus a one-deep head per bank, a five-state bank FSM with
one row register, two eight-way round-robins under global timers, and the
steerer's phase registers as the only flop between the bank FSMs and the
DFI).

### 3.3 The miss deliverable

`projects/components/mem-ctrl-ip/debug/` (gitignored) was cleared and
holds: `timing_bins_pumice_core_ooc_100.xlsx` (the OOC run of 3.1, sheets
cones / bins / raw), `timing_bins_board_100.xlsx` (the harness build of 3.2
at 100 MHz) and `rd_pick_path.png` /
`wr_pick_path.png` (+ `.dot`): the read and write command paths through the
storage records and `mc_bank_pick`, every register stage drawn, the failing
post-route cones in red with their WNS and endpoint counts.

## 4. Gates

| gate | result |
|---|---|
| contract bench, BANK_PICK (baseline, hold-on-gate-block: bank 1 fires while bank 0 is gated beyond the lookahead, bank 0 once within two cycles of the gate opening; zero-bubble, post-pop, override) + records fub test | 8 passed, 3 xfailed (the FRFCFS strict xfails), on the final text |
| pumice `perf_write_ceiling`, default geometry (t_ccd 4) / board geometry (one beat per burst) | 100.00% W utilisation, 0 backpressure / 99.61%, 1 stall (interim texts: 83.12% with 208 stalls; 50% at the board geometry) |
| pumice `perf_read_inflight` | R cadence 248 x 4 + 7 x 10, span 1 062 cycles -- identical to the Phase 2 text (interim: 1 082) |
| pumice `test_pumice_core_dfi.py`, all 16 cells, default geometry, on the final text | 16 passed |
| pumice `refresh_credit`, `refresh_collide`, `perf_write_ceiling`, `perf_paging_sweep`, `perf_read_inflight` at the board geometry, own build root | pass |
| pumice `make clean-all && make run-all-func-both` on the final text (board geometry in its own build root; its write-ceiling output reads 256 beats / 257 cycles, one beat per burst, so the models ARE the board geometry) | 216 passed / 1 skipped default geometry (244 s); 216 passed / 1 skipped board geometry (75 s, 107 fresh models) |
| granite `make clean-all && make run-all-func` (FRFCFS default, records wired, `wr_commit_ready_now` wired) | 6 passed, 1 xpassed (`top_geared[gate-8-12]`, non-strict xfail), as Phase 2 |
| follow-up text (second-cycle mask): contract bench + records fub | 8 passed, 3 xfailed |
| follow-up text: pumice `perf_write_ceiling`, `perf_read_inflight`, `refresh_credit`, `core_close*`, `core_waw`, `core_b2b`, default geometry, fresh build dirs | 6 passed; write ceiling 100.00% / 0 stalls (default geometry), 99.61% / 1 stall (board geometry, own build root); read in-flight 256 bursts, span 1 062 cycles, R cadence 248 x 4 + 7 x 10 -- all identical to the phase commit |
| follow-up text: granite `make clean-all && make run-all-func` | 6 passed, 1 xpassed |
| follow-up text: pumice `make clean-all && make run-all-func-both` | 216 passed / 1 skipped default geometry (238 s); 216 passed / 1 skipped board geometry, own build root (221 s fresh build, 69 s on the re-run the Makefile chains) |
| lint -Wall on `mc_bank_pick`, `mc_wr_data_cam`, `mc_xddr2_entry_store`, `pumice_core`, `granite_core`, `scoria_core`, `andesite_core` | clean apart from the pre-existing `cal_busy_o` UNDRIVEN, SYNCASYNCNET on the reset trees, PINCONNECTEMPTY / UNUSEDSIGNAL in untouched modules, and the pre-existing `rd_ret_busy_o` PINMISSING in `mc_dfi_3p1_plane` / `mc_dfi_4p0_plane` |

## 5. Performance (pumice-CAM perf proxy, board geometry, 75 MHz, tREFI 585)

> **Superseded for current figures (2026-11-29):** `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/compare_three_way_2026-11-29.md` measures all
> three controllers on the BOARD at 75 MHz (granite and LiteDRAM also at 100),
> with controller-only area from the routed checkpoints. The proxy numbers and
> the area tables below (5.1, 5.3, 5.9, 5.10) predate the granite FPGA SKU,
> the row lane on both controllers, MC-028 and BUG-006, and are kept as the
> record of 2026-10-22 / 23.

Programmed timings and floors as in the Phase 2 report §5 (col_major rd gap
6 -> 369.2 MB/s, wr gap 8 -> 319.9; streaming 599.9).

| run | Phase 2 text | Phase 3 final text |
|---|---|---|
| col_major, txn 256, wr / rd MB/s | 310.9 / 358.7 (txn 1024) | 310.0 / 355.6 (model violations: `tWR` 255, the Phase 0 §5 pre-existing note; no `tREFI` entry -- ISSUE-022 closed); follow-up text 310.0 / 355.6, identical (`tWR` 259; incremental, one generator, txn 256: 568.2 / 563.0) |
| col_major command gaps (RD / WR / ACT) | 1 and 6 / 1 and 8 / 13-15 | 1 and 6 (253 rows) / 1 and 8 (248) / 13-15 |
| col_major, tRTP=1 (LiteDRAM profile), wr / rd | 311.3 / 387.6 (txn 1024) | 311.1 / 383.3 (txn 256; rd inter-row gap 5 on 252 of 256 rows, the floor; LiteDRAM in this harness 304 / 386); follow-up text 311.1 / 383.3, identical |
| 4 wr + 4 rd generators, txn 256: incremental / row_major / col_ilv / col_major wr, rd | 566.8, 535.4 / 570.4, 531.5 / 536.3, 533.9 / 461.2, 460.3 | **follow-up text: 567.4, 568.4 / 568.4, 569.2 / 536.0, 534.1 / 461.0, 460.1** (mism 0; `tWR` 96, no `tREFI`; ACT 2 956 per run against 7 529). Phase commit: 461.0, 458.3 / 458.7, 458.3 / 477.6, 485.5 / 458.8, 459.0 (`tWR` 143; before the cycle-N mask: 420.2, 436.8 / 417.4, 435.0 / 453.2, 464.7 / 417.3, 434.6) |
| one generator, txn 1024: col_major / col_ilv / row_major wr, rd | 310.9, 358.7 / 459.0, 457.3 / 577.7, 576.9 | 310.8, 359.2 / 460.0, 459.1 / 576.3, 578.2 (mism 0; `tWR` only, no `tREFI`); follow-up text 310.8, 359.2 / 458.5, 457.6 / 576.3, 578.2 (col_major and row_major bit-identical; col_ilv 35 cycles in 10.7k) |
| **granite** (FRFCFS default, records + `wr_commit_ready_now` wired; `test_granite_char_perf.py`), txn 256: incremental / row_major / col_ilv / col_major wr, rd | 2026-10-20 baseline, txn 1024 (`reports/regr/pumice-100mhz-baseline-2026-10-20.md`): 556.1, 558.7 / 570.1, 568.7 / 307.2, 353.1 / 221.0, 245.2 | follow-up text, txn 256: 551.4, 556.4 / 570.9, 565.4 / 307.9, 350.4 / 221.4, 244.5 (mism 0); txn 1024: 556.1, 558.7 / 570.1, 568.7 / 307.2, 353.1 / 221.0, 245.2 -- bit-identical to the baseline. Granite's pick core is still FRFCFS, so the Phase 2 / 3 col_major gain is pumice-only until Phase 4 flips `SCHED_CORE` |

Before the stale-winner mask (the last change of the phase) the
many-requester families were below Phase 2: col_ilv 418 / 436 and the
four-generator streaming families 420 / 437, while single-bank, streaming
and the LiteDRAM profile were at parity. The loss predated the hold, the
sink and the grant changes (the first restructure step measured the same),
and raising `WR_DRAIN_AHEAD` to 3 (one more burst of drain slack, run once
as an experiment, text restored) left the four-generator numbers
bit-identical, so it was neither. The command-gap histogram on col_ilv
showed one 2-gap and one 3-gap per eight columns; `PERF_PICK_TRACE=1` on
the proxy (new) showed the mechanism in one screen: after a column the
class alternation prefers a row command, the only row request was the
stale request of the pair whose ACT was firing in that very cycle, so it
was re-picked and every row switch paid a bubble. Phase 2's stale-winner
mask had covered exactly that; it is back, from registers only, and
col_ilv measures 460.0 / 459.1 (Phase 2 459.0 / 457.3). With eight
generators the mask recovers col_major to parity (459 / 459) and lifts the
streaming families from 420 / 437 to 461 / 458, which was still 19% / 14%
below Phase 2's 567 / 535 at the phase commit. A wider mask (keyed on "no
same-row entry behind", held two cycles) measured worse on both counts
(col_major writes 291, eight generators 446) and was dropped.

**Follow-up, same day.** The Micro Architect's ruling after the phase report (100 MHz
is a future goal; each injector must run eight threads at once) made the
eight-generator loss the first item. Tracing the Phase 2 commit (in a
worktree, with the proxy's `PERF_PICK_TRACE` probe ported into its test
file) beside the phase text, both with the page policy's timeout fields in
the probe: the two cores have the same ~80 free slots per 2 063 cycles and
the same idle-timeout request asserted almost always (Phase 2: 1 926
cycles, with a pre-ready bank for 806 of them), yet Phase 2 fires 0 timeout
PREs and 21 ACTs where the phase text fires 187 and 199. Every one of the
187 sits exactly two cycles after a column fire of the pair the stale
winner names, with that pair's request gone (`req` bit 0, class mismatch,
`cls_ok=0`): the request register describes a fired entry for TWO cycles
(decoded from the record one cycle before the pick, and again from the
record in the fire cycle, which still shows the entry while the pop shadow
re-aims only the candidate), the cycle-N mask covered the first, and the
re-pick at N+1 reached the fire stage with an empty candidate. That free
slot satisfied `w_to_pre`, which closed the lowest expired open row -- a
different generator's -- and the next access to it paid PRE + ACT + tRCD.
The timeout PRE itself fires by design (fixed_open, `tr_init` 2); the slot
was the bug. The second-cycle mask (section 2) removes it: 567.4 / 568.4
streaming, 568.4 / 569.2 row_major, 536.0 / 534.1 col_ilv, 461.0 / 460.1
col_major with four generators per direction -- at Phase 2 on writes and
above it on reads (Phase 2's reads were 535 / 532), ACTs per run 7 529 ->
2 956 (the remaining ones are col_major's row walks). The one-generator
table is unchanged to the cycle on col_major and row_major and within 35
cycles on col_ilv. The harness caps `NUM_GEN` at 4 per direction (the GO
register's start bits): pumice TASK-043 carries the eight-injector point;
`NUM_GEN` is plumbed through the sim top, the harness and the proxy
(`"NUM_GEN": max(4, TEST_NUM_GEN)`) so `TEST_NUM_GEN=8` reaches the
engine block the day the register widens.

### 5.1 Controller x family x threads (Micro Architect's request, 2026-10-22)

**Core assignment (Micro Architect, the same evening): granite, the product, carries
the BANK_PICK core; pumice, the research controller, carries FR-FCFS.** The
defaults flipped in `granite_core` / `pumice_core` and every pumice harness,
sim top and proxy default followed; both cores stay selectable through
`SCHED_CORE`. The table's main columns are the shipping defaults ON THE
BUG-030 TEXT (section 5.2); the fourth column is pumice FR-FCFS as it
measured before BUG-030's fix, and the fifth the BANK_PICK cross-control on
pumice (same day, before the flip), kept because they show the result
follows the CORE, not the backend.

All three controllers through the SAME injectors, observers and host
program, in simulation: pumice and granite on their char-harness sim tops,
LiteDRAM on `litedram_char_uart_tb_top` (the A/B flow's `char_engine_harness`
driving LiteX's `litedram_core_sim`: LiteDRAMCore + SDRAMPHYModel + VexRiscv
BIOS; new this day, `test_litedram_char_perf.py`). Threads = generators per
direction, one bank apart, write phase then read phase, AXI burst 8 beats of
64 bits, txn 256 per generator, 75 MHz, board geometry (BL4 x16), peak 600
MB/s; LiteDRAM as `litedram_hp.yml` (cmd_buffer_depth 16, ROW_BANK_COL,
auto-precharge lookahead). Every cell is integrity-clean (0 mismatched
beats, both engines completed). The LiteDRAM one-thread column sits within
1-2% of its 2026-09-10 board matrix at the same operating point (554 / 557
vs 554 / 564 incremental, 302 / 382 vs 304 / 386 col_major), the sim
proxy's calibration against silicon.

Eight per direction needed the harness widened (pumice TASK-043, sim side):
`chargen_regs.rdl` WR_GEN / RD_GEN arrays 4 -> 8 (the global block moved
0x400 -> 0x600; hosts address by name), GO gained wr_go4..7 / rd_go4..7,
`char_engine_block` gathers eight, the granite harness / sim top / perf
proxy carry `NUM_GEN`. The LiteDRAM sim core must be regenerated with its
BIOS (`flows-litedram-uart/regen.sh --bios`; three LiteX-venv patches,
recorded in that flow's tooling notes).
**1 thread per direction**

| family | LiteDRAM | granite (BANK_PICK) | pumice (FR-FCFS) | pumice FR-FCFS before BUG-030 | control: pumice BANK_PICK |
|---|---|---|---|---|---|
| incremental | 554 / 557 | 568 / 568 | 551 / 550 | 551 / 550 | 568 / 563 |
| row_major | 560 / 571 | 576 / 572 | 564 / 565 | 564 / 565 | 571 / 572 |
| col_ilv | 275 / 280 | 461 / 451 | 306 / 350 | 308 / 350 | 458 / 455 |
| col_major | 302 / 382 | 311 / 358 | 195 / 194 | 195 / 194 | 310 / 357 |

**2 threads per direction**

| family | LiteDRAM | granite (BANK_PICK) | pumice (FR-FCFS) | pumice FR-FCFS before BUG-030 | control: pumice BANK_PICK |
|---|---|---|---|---|---|
| incremental | 408 / 416 | 572 / 566 | 544 / 551 | 556 / 558 | 572 / 566 |
| row_major | 409 / 416 | 570 / 569 | 556 / 556 | 565 / 565 | 574 / 571 |
| col_ilv | 376 / 380 | 511 / 507 | 396 / 436 | 398 / 436 | 508 / 506 |
| col_major | 269 / 274 | 420 / 459 | 307 / 350 | 266 / 289 | 420 / 459 |

**4 threads per direction**

| family | LiteDRAM | granite (BANK_PICK) | pumice (FR-FCFS) | pumice FR-FCFS before BUG-030 | control: pumice BANK_PICK |
|---|---|---|---|---|---|
| incremental | 402 / 410 | 567 / 566 | 520 / 531 | 306 / 353 | 567 / 568 |
| row_major | 403 / 411 | 570 / 568 | 523 / 534 | 307 / 353 | 568 / 569 |
| col_ilv | 366 / 373 | 529 / 536 | 368 / 401 | 307 / 353 | 536 / 534 |
| col_major | 271 / 277 | 461 / 460 | 307 / 354 | 307 / 353 | 461 / 460 |

**8 threads per direction**

| family | LiteDRAM | granite (BANK_PICK) | pumice (FR-FCFS) | pumice FR-FCFS before BUG-030 | control: pumice BANK_PICK |
|---|---|---|---|---|---|
| incremental | 391 / 399 | 557 / 555 | 464 / 493 | 307 / 354 | 557 / 556 |
| row_major | 392 / 400 | 558 / 557 | 464 / 492 | 307 / 354 | 558 / 557 |
| col_ilv | 375 / 381 | 534 / 526 | 393 / 425 | 307 / 354 | 538 / 529 |
| col_major | 277 / 280 | 459 / 458 | 307 / 354 | 307 / 354 | 459 / 458 |

Reading it: the BANK_PICK core (granite) holds 93-95% of peak on the
streaming families at every thread count and climbs with threads on the
bank-interleaving families (col_ilv 461 -> 534, col_major 311 -> 459: more
banks in flight hide the row walks); its 8-thread streaming cells sit 10
MB/s under the 4-thread ones (not the page policy: unchanged with the timer
off). The FR-FCFS core (pumice) matches it on streaming at one and two
threads, holds 520 / 531 at four and 464 / 493 at eight on the fixed policy
(it read 307 / 354 at both before BUG-030; the gap to the 554 / 553
timer-off ceiling is the mistake predictor's re-learning after each real
conflict clears a bank's mark, section 5.2); its single-thread col_major is
the 195 / 194 of the Phase 0 baseline (inter-row gap 17 against the JEDEC
floor of 6 / 8). LiteDRAM matches both on streaming at one thread and falls
to ~400 / 410 from two threads up (per-bank round-robin paying turnaround
and bank switches per request); its col_major is flat ~270-300 and its
col_ilv ~375. Gates on the shipping text: pumice `run-all-func-both` 216
passed / 1 skipped at both geometries; granite `run-all-func` 6 passed /
1 xfailed (the `top_geared[gate-8-12]` cell, whose DFI loopback model is
order-coupled to the FR-FCFS interleave: it xpassed on FR-FCFS and fails as
its marker says on a per-bank core; the board bench is its real check);
common-ip contract bench 8 passed / 3 xfailed.

### 5.2 Why FR-FCFS collapsed from four threads up (pumice BUG-030)

The first §5.1 table showed FR-FCFS at a pattern-independent 307 / 354 from
four threads per direction, two threads still at 556 / 558. A flat number
across incremental, row_major, col_ilv and col_major cannot be DRAM timing,
so it was traced rather than explained.

| evidence (FR-FCFS, row_major, txn 256) | 2 threads | 4 threads |
|---|---|---|
| wr / rd MB/s | 561.6 / 561.2 | 306.5 / 353.0 |
| ACTs (write + read phase) | 36 | 2 099 for 16 384 columns: one per 8-column burst |
| ACT cadence | - | 15 cycles (the single-bank row-walk floor) |
| page stats (write phase) | miss 17, empty 1, hits 4 078 / 4 096 | miss 1 049, empty 3, hits 7 154 / 8 192 |
| DFI trace | - | every bank on row 0 throughout; each PRE in the slot between two bursts, 16 cycles after that bank's last column; the next ACT reopens row 0 |
| same run, `PAGE_TIMEOUT_CFG.tr_init = 0` | - | **554.2 / 553.3, 128 ACTs** (refresh reopenings) |

The closer is the page policy's fixed_open idle timer (`mc_page_policy`,
common-ip): reset policy_mode 3 / tr_init 2, "the measured optimum" of
2026-09-26 on single-thread row walks. It expires a bank whose row has seen
no COMMAND for tr_init cycles, with no view of the window, and the arbiter
serves the PRE as its lowest-priority pick, in any free slot. Four threads
one bank apart leave every bank idle for three bursts between visits, so
every bank is expired almost always and the first free slot closes a row
whose next burst is already queued; the ACT round trips create more free
slots. BANK_PICK hid it by leaving no free slot while streaming (the
four-generator loss fixed earlier today was this same policy taking the
stale-pick slot); two FR-FCFS threads happen to fill every slot.

Two instruments lied on the way. The perf proxy's `TEST_PAGE_POLICY` writes
the legacy `REFRESH_TUNING.page_policy_or`, not `PAGE_POLICY_CFG.policy_mode`,
so the "static_open was bit-identical" statements earlier in this report
(section 6 as first written, and this section's own first pass) never
turned the timeout off; `TEST_PAGE_MODE` and `TEST_TR_INIT` now reach the
engine. And the page stats classified these closes as conflict misses
(`w_pre_was_timeout` read `r_expired` after the row image had already cleared
it), which pointed the investigation at the row-hit logic for an hour.

Fix (BUG-030): the scheduler plane computes a per-bank "a queued column
wants this bank's open row" from whichever storage view the core consumes
(the records' head hit on BANK_PICK; a compare of the flat vectors against
the registered row image on FR-FCFS); `mc_page_policy` treats it as activity
(re-warms the idle timer) and as a live veto on the close request. The
telemetry keeps a two-cycle shadow of the expired flags so a timeout close
classifies as one. **The veto alone does not move the matrix**: re-run with
it in place, both cores are bit-for-bit the pre-veto table (FR-FCFS 306 /
353 at four threads). With four or more generators in a 16-entry window a
bank's next burst is usually not admitted yet when its last column fires,
so the policy sees no queued demand and the 2-cycle timer wins; the veto
stays as the correct, free guard for the case where demand is visible, and
the lever is the timer value (BUG-030 carries the tr_init sweep: 32
restores four-thread streaming to 554 / 557 and keeps the one-thread
col_ilv benefit at 306 / 349; 128 keeps streaming and loses col_ilv to
247 / 261; and at eight threads 32 and 64 both still thrash, 307 / 352,
because the eight-bank revisit interval is ~70 cycles -- no single value
serves every thread count). So the policy also gained a per-bank MISTAKE
PREDICTOR: a timeout close whose row the next ACT to that bank reopens marks
the bank keep-open until a conflict precharge clears it; a stream pays one
reopen per bank, a row walk never trips it. The predictor was inert until a
third defect fell: the policy consumed the plane's command-FIFO READ side
while the bank image updates at the cores' FIRE into that FIFO, so every
command reached it late, the expired flag was already cleared (the
telemetry mislabel above, beyond any shadow's reach), the timer re-warmed
late and the predictor never armed. Fed from the fire side and classified on
the cores' own flag (next paragraph), FR-FCFS reads 520 / 531 incremental
and 523 / 534 row_major at four threads (307 / 353 before; ceiling with the
timer off 554 / 553), 464 / 493 at eight (307 / 354 before), 368 / 401
col_ilv at four; one thread keeps col_ilv at 306 / 350 and col_major at
195 / 194; the page stats call the closes timeouts. The residual against
the ceiling is the predictor re-learning a bank after each real conflict
clears its mark, largest at eight threads; a two-state mark or a larger
tr_init default would narrow it and is left as the Micro Architect's tuning call. One more: in the full-family run col_ilv read
254 / 298 after the streaming families, because the policy inferred
"timeout close" from its own expired flag, which is also true for a demand
conflict on an idle bank, so the keep-open marks left by the stream were
never cleared. The cores now export which branch fired
(`cmd_timeout_pre_o`) and the policy classifies on that. The first board
build of all this missed the 75 MHz floor (-0.277 ns, 15 endpoints, the
FR-FCFS arbiter's pick cone): the policy's request had grown live terms
that feed the arbiter's timeout branch; the demand vector is registered in
the plane now, and the build on that text is in section 3.2. The reset
default stays tr_init 2 in this commit: at one thread the
early close is worth 308 / 350 against 238 / 260 on col_ilv on FR-FCFS and
458 / 455 against 423 / 456 on BANK_PICK (bank-interleaved row walks, where
the next access to a bank is a different row and the veto does not apply)
and nothing on col_major on either core; whether the default is right is
the Micro Architect's call, the veto makes it safe under streaming either way. The
new `TEST_PAGE_MODE` knob is verified against the engine: four-thread
FR-FCFS under policy_mode 1 (static_open) with the veto in place reads
543 / 547 with 37 ACTs at txn 64. The
8-thread BANK_PICK streaming cells (557 vs 567 at four) are NOT this policy:
unchanged at tr_init 0.

### 5.3 Area: LUT / FF / BRAM / DSP for the three controllers (Micro Architect's request, 2026-10-23)

Two views, because they answer different questions. "Standalone" is the
controller synthesized out of context on xc7a100t-1 through one flow
(synth, opt, place, phys_opt, route; `-flatten_hierarchy rebuilt`) at the
configuration the perf table was measured at: 16 entries, RD_RET_DEPTH 64,
32-bit beat, x16 device, BL4, 13 row bits, 8 banks, AXI id 8, sys 75 MHz /
dfi 150 MHz. "On the board" is the same block read out of the routed
Nexys A7 checkpoint, where Vivado has pruned everything the
characterization harness ties off. LiteDRAM is one flat LiteX module
(controller + a7ddrphy + VexRiscv BIOS + CSR); its controller-only line is
a partition of the routed board checkpoint by the generator's signal
prefixes (`main_litedramcore_*` plus the bankmachine / roundrobin /
multiplexer glue), raw cells, so it is an estimate. Recipes and reports:
`scratchpad/area/{pumice_board,granite_board,litedram_ooc,board_pumice_deep,board_litedram_cells}`.

| item | LiteDRAM | granite BANK_PICK | pumice FR-FCFS |
|---|---|---|---|
| standalone controller, LUT | ~1 200 (est.) | 22 471 | 19 982 |
| standalone controller, FF | ~1 000 (est.) | 6 621 | 7 864 |
| standalone controller, BRAM36 | 0 | 2 | 2 |
| standalone controller, DSP | 0 | 0 | 0 |
| standalone, 75 MHz WNS (aclk) | n/a (unconstrained) | +0.268, 0 / 13 091 | -29.603, 4 208 / 16 573 |
| standalone LiteX core incl. PHY + CPU + CSR, LUT / FF | 4 576 / 3 360 | - | - |
| standalone LiteX core, BRAM36 + BRAM18 / DSP | 13 + 9 (BIOS ROM 8, SRAM 2, CPU 1 + 8) / 4 | - | - |
| on the board, controller LUT | 2 435 (leaf = controller + PHY + CSR) | 8 340 (Oct 17, FR-FCFS core, not timing clean) | 8 235 |
| on the board, controller FF | 2 069 | 4 062 | 5 530 |
| on the board, controller BRAM36 | 12 (10 are BIOS ROM / SRAM) | 2 | 2 |
| on the board, controller DSP | 0 | 0 | 0 |
| on the board, CPU (VexRiscv) LUT / FF / BRAM / DSP | 1 924 / 1 279 / 1+8 / 4 | - | - |
| on the board, PHY LUT / FF | ~500 / 496 (inside the leaf) | 420 / 509 (a7ddrphy) | 421 / 509 (a7ddrphy) |
| on the board, controller + csr + DFI shims, LUT / FF | - | 8 870 / 5 871 | 9 158 / 7 383 |
| whole bitstream, LUT (% of 63 400) | 28 427 (44.8) | 35 359 (55.8, placed Oct 17) | 41 063 (64.8) |
| whole bitstream, FF | 24 826 | 29 053 | 33 753 |
| whole bitstream, BRAM36 tiles / DSP | 17.5 / 20 | 2 / 16 | 2 / 16 |
| generators per direction in that bitstream | 4 | 4 | 8 |

Standalone split, board geometry (LUT): granite = entry store 16 562 +
scheduler plane 3 040 (bank pick 745, bank timers 1 912) + AXI plane 1 436
+ DFI plane 430; pumice = scheduler plane 9 443 (arbiter 7 265, bank
timers 1 547) + storage plane 8 127 (wr CAM 4 574, rd CAM 3 554) + AXI
plane 1 501 + DFI plane 435. At the cores' default geometry (64-bit beat,
BL8, 8 entries, RD_RET 32, 75 MHz) they are 11 598 / 6 671 (granite,
+0.691) and 10 833 / 7 079 (pumice, -10.568); at 16 entries 23 614 /
7 938 and 20 075 / 9 113. Both window structures grow roughly with the
square of NUM_ENTRIES (granite's entry store 4.7k at 8, 16.6k at 16).

Three things the table says beyond the numbers. (1) Standalone, the
FR-FCFS arbiter does not close 75 MHz at 16 entries (-29.6 ns on a
7 265-LUT pick cone); it closes on the board (+0.013) only because the
harness constants let Vivado remove ~60 % of the core (19 982 to 8 235 on
identical parameters). BANK_PICK closes standalone at the same
configuration. (2) The pumice-vs-granite in-context numbers are within
2 % of each other in LUTs; FR-FCFS carries 36 % more flops. The granite
board figure is the Oct 17 FR-FCFS placed build (a peer's active area, no
BANK_PICK bitstream exists yet). (3) LiteDRAM's controller proper is about
one seventh of either; what it does not have is the window (CAMs / entry
store) and the runtime policy engine, which is where the 2x concurrent-load
advantage of section 5.1 comes from.

### 5.4 Why BANK_PICK still beats FR-FCFS at one thread (measured, 2026-10-23)

Section 5.2 is the multi-thread story (the page policy). The one-thread
gaps are the pick core itself. Both cores were traced on the same proxy,
one generator, txn 256, with every scheduler fire logged
(`PERF_CMD_TRACE=1`, histograms of fire-to-fire gaps per command kind;
`scratchpad/gaps/core{0,1}_{incremental,col_ilv,col_major}.json.gaps.json`).
Floors from the test's own JEDEC model at this point: a same-bank row
switch costs 6 cycles between reads and 8 between writes, i.e. 13 / 15
cycles per 8-column row on col_major.

| item | granite BANK_PICK | pumice FR-FCFS |
|---|---|---|
| col_major, ACT-to-ACT gap (cycles per 8-column row) | 13 / 15 (251 / 250 of 518) | 24 (490 of 518) |
| col_major, column gap at the row switch (rd / wr) | 6 / 8 = the floor | 17 / 17 |
| col_major, MB/s wr / rd | 310 / 356 | 194 / 194 |
| col_ilv, ACT-to-ACT gap | 9 / 10 / 11 (162 / 213 / 114) | 13 / 15 (248 / 248) |
| col_ilv, column gaps | 1 (1570) and 2 (472): a row command slips between columns | 1 (1791) then 6 / 8 (250): the stream stops for the row commands |
| col_ilv, MB/s wr / rd | 459 / 451 | 306 / 353 |
| incremental, gap at each row change | 2 | 6 / 8, PRE and ACT as separate transits (PRE-to-ACT 3) |
| incremental, MB/s wr / rd | 568 / 563 | 551 / 550 |

Reading. On col_major BANK_PICK sits exactly on the JEDEC floor: the last
column of a row carries auto-precharge (CLOSE_ON_DRAIN is exact: no
same-row entry behind it), the next-op hint lands the ACT and the first
column as soon as tRP / tRCD open, so a row costs 13 (reads) or 15
(writes) cycles. FR-FCFS pays 24: pumice carries CLOSE_ON_DRAIN=0
(BUG-027: the arbiter's AP term treats the youngest in-window column as
the last demand and chopped page-hit streams every NUM_ENTRIES bursts), so
every row close is an explicit PRE, and each dependent hop (column to
PRE, PRE to ACT, ACT to column) transits the three-stage pick pipeline
with no lookahead: 11 cycles over the floor per row, pattern-independent.
On col_ilv the banks are independent, and BANK_PICK's ACT/PRE-versus-column
alternation issues the next bank's row commands inside the current bank's
column run (gaps of 2 instead of 6 / 8), so a row costs 9 to 11 cycles;
FR-FCFS runs the columns, stops, does the row commands, resumes: 13 / 15,
the same bill it pays on col_major. Incremental is the same mechanism at
a 1-in-85 row-change rate, hence 3 %.

None of this is the page policy and none of it changes with tr_init. It is
the design difference the Phase 2 core was built to remove (its header:
"Without the hint every hop pays one cycle of pipeline latency (gap 9 vs
the floor of 6 on col_major reads)"). Two levers exist for FR-FCFS if the
research SKU is to keep that core: an exact close-on-drain predicate (the
one BANK_PICK uses, "no same-row entry behind this column", instead of
"youngest in window") so BUG-027 does not return, and a next-op hint /
lookahead decode in `mc_cmd_arbiter`. Filed as pumice TASK-044.

### 5.5 TASK-044: the FR-FCFS core on the JEDEC floor (2026-10-23)

Section 5.4 measured the gap; this is the fix. Three changes in the
arbiter, one in the page policy, one in the DV framework's DRAM model, and
pumice's close-on-drain default back on. Design note:
`vault/handbook/design/dependent-hops-forward-the-pick.md`.

**Arbiter (`mc_cmd_arbiter`).** (1) The close-on-drain predicate counts a
pending same-row entry (allocated, data not landed: the write CAM's
`sch_pend_o`, now exported by the storage plane as `wr_sch_pend_o`) as
demand, in the pre-pick last-column detect and the fire-stage sibling
re-check -- the predicate BUG-027 lacked. (2) Dependent hops classify
against the command being picked this cycle (`w_act_pick` / `w_pre_pick`),
the one in the output register, or the one fired last cycle, instead of
the two-cycle-stale bank image: a column is a hit behind its ACT, an ACT a
candidate behind its PRE (`r_pre_closing`, the demand twin of
`r_ap_closing`), and ACT candidates are guarded against ACTs only. (3) The
fire stage is the only JEDEC authority: a column fires only onto the LIVE
open row equal to its own (`w_col_row_ok`), and HOLDS, bounded, for tRCD
(when the lookahead says it is within reach); an ACT holds while its bank
is closed inside tRP / tRC or still draining an auto-precharge. A
speculation whose premise never fired is dropped there.

**Page policy (`mc_page_policy`).** The exact predicate still cannot see a
burst whose AW has not arrived; a just-in-time stream lost a row per burst
and six BUG-027 cells failed again (write ceiling: W channel stalled 98
cycles; read-in-flight 0.81 beats/cycle). The close is now ARMED PER BANK
(`drain_close_ok_o`): an ACT to a different row after a short-lived
previous row (at most `DRAIN_ARM_MAX_COLS` = 8 columns) arms it, an ACT
reopening the closed row disarms it, evidence is gathered only in the
fixed_open timer mode (a close-page mode leaves every row "short", and the
board-geometry paging sweep lost 17 % of its 8-bank window to one
auto-precharge per bank before that gate), and RDA / WRA count as
predicted closes for the BUG-030 mistake predictor.

**DRAM model (RDS-DV 92ec9bd).** `_pending_auto_pre` called `on_precharge`
at the column's own cycle and reported one phantom tRTP / tWR per RDA /
WRA; `on_auto_precharge` now records the device's internal close at the
earliest legal instant and times the next ACT's tRP against it. The
write-side `tWR` / `tRP` counts that remain are the uncalibrated
write-recovery anchor, pumice ISSUE-023 (256 per col_major run on BOTH
cores before this work; reads are clean).

**Hop by hop (col_major, one generator, cycles; floor = tRTP or tWR, tRP,
tRCD = 2 / 4, 2, 2):**

| hop | floor | before | exact close-on-drain | + forward paths | + pick-cycle classify (final) |
|---|---|---|---|---|---|
| last column to row close | 4 (wr) | 6 (PRE) | AP on the column | AP | AP |
| close to ACT | tRP 2 (6 after the last WR with AP) | 6 | 9 | 8 | 6 |
| ACT to first column | 2 | 5 | 5 | 3 | 2 |
| row period rd / wr | 13 / 15 | 24 / 24 | 19 / 21 | 16 / 18 | 13 / 15 |

**Same injectors and observers, pumice FR-FCFS, MB/s wr / rd, peak 600
(granite BANK_PICK from 5.1 for reference):**

| threads | family | pumice before (488a9654c) | pumice TASK-044 | granite BANK_PICK |
|---|---|---|---|---|
| 1 | incremental | 551 / 550 | 560 / 559 | 568 / 568 |
| 1 | row_major | 564 / 565 | 568 / 569 | 576 / 572 |
| 1 | col_interleave | 306 / 350 | 383 / 457 | 461 / 451 |
| 1 | col_major | 195 / 194 | 309 / 351 | 311 / 358 |
| 2 | incremental | 544 / 551 | 564 / 563 | 572 / 568 |
| 2 | row_major | 556 / 556 | 571 / 569 | 570 / 571 |
| 2 | col_interleave | 396 / 436 | 459 / 508 | 511 / 507 |
| 2 | col_major | 307 / 350 | 384 / 456 | 420 / 459 |
| 4 | incremental | 520 / 531 | 541 / 556 | 567 / 566 |
| 4 | row_major | 523 / 534 | 544 / 558 | 570 / 568 |
| 4 | col_interleave | 368 / 401 | 441 / 488 | 537 / 535 |
| 4 | col_major | 307 / 354 | 384 / 459 | 461 / 460 |
| 8 | incremental | 464 / 493 | 510 / 538 | 557 / 555 |
| 8 | row_major | 464 / 492 | 511 / 539 | 558 / 557 |
| 8 | col_interleave | 393 / 425 | 469 / 508 | 538 / 532 |
| 8 | col_major | 307 / 354 | 385 / 460 | 460 / 458 |

col_major at one thread is on the floor (13 / 15 cycles per row; the first
row per bank still closes by the timer while the predictor gathers
evidence). What is left against BANK_PICK: col_interleave writes (the
per-bank core slips the next bank's row commands inside the column run;
the arbiter's column-first class priority does not, and an alternation
would chop the write runs pumice's perf-shape cells pin), and the
multi-thread streaming residual (BUG-030's predictor re-learning after a
real conflict, improved from 464 to 510 at eight threads by the faster
hops, not closed).

**Gates on the final text:** pumice 217 / 217 at both geometries (the
close-drain probe no longer skips), the six BUG-027 cells and
`test_pumice_close_drain` at both geometries, granite 6 / 1 xfailed,
common-ip fub + macro 25 / 3 xfailed, formal `mc_cmd_arbiter` prove PASS,
Verilator clean on pumice / scoria / andesite (area lint) and granite
(elaborates, warning count unchanged at 200), RDS-DV `test_dfi_dram_state`
46 / 46. Board (3.2): the first build of the forward paths missed the 75 MHz
floor by 2.212 ns with the pick-cycle hints read from the pick comb; rebuilt
from the pre-pick registers the floor holds at +0.001, 0 / 86 323, on the
committed text (the thin positive margin is the design point).

### 5.6 TASK-045: bank preparation -- the FR-FCFS core matches the per-bank core on the streams (2026-10-23)

The Micro Architect, after 5.5: "Pumice is supposed to be the research uber performant
model ... every vendor and many research papers say FR-FCFS is highest
performing. So either our FR-FCFS design is broken or everyone is wrong",
and, on the first answer, "your reasoning on why per bank is better on the
existing traffic is flawed. In these cases FR-FCFS should match per bank."
Correct on both counts. What follows was measured on the isolated core
bench first (`dv/tests/top/test_pumice_core_bankprep.py`: pumice_core +
the JEDEC-timed DFI slave, AXI BFMs, one 8-column row per burst hopping
banks, every scheduler fire logged, 40 s a run, and a per-cycle arbiter
trace that lists the same-row siblings the fire stage sees), then on the
proxy. The bench is where the mechanisms were found; the proxy only sees
bandwidth.

**What was wrong, in command slots per 8-column row on the bank walk
(col_interleave, one thread, writes):**

| text | slots per row | ACT period | explicit PRE per row | read rows left open |
|---|---|---|---|---|
| TASK-044 (column-first) | 12: ACT, tRCD bubble, 8 columns, close, tRP bubble | 12 | 1 | -- |
| row_first (`access_pref` 2) | 9 | 9 | 0 | 52 of 128 (reads) |
| alternation, pre-pick held while a row class takes the slot | 9 wr / 11 rd | 9 / 11 | 0 / 115 | 115 of 128 |
| alternation + close decided at the fire stage (SHIPPED, `access_pref` 0) | 9 / 9 | 9 / 9 | 0 / 0 | 0 |
| column-first kept as `access_pref` 1 | 12 | 12 | 1 | -- |

Column-first is textbook FR-FCFS and free exactly when the command bus has
slack. At the board point (BL4 on x16, DFI 1:2, one command per cycle)
one column per cycle fills the data bus AND the command slot, tCCD is 1,
and every row command costs a column slot; column-first spent it after the
run, with tRCD in the open. The per-bank core's alternation spends it
inside the column's own dead time: after a column a ready row command (an
ACT to an idle bank, the demand PRE of a drained one), after a row command
columns, one class pending falls through. That is now the FR-FCFS default
class priority (`mc_cmd_arbiter`, `r_last_was_col`); it never takes a
column's ELIGIBLE slot, which is what row_first does (TASK-002's "one slot
in five"), and at tCCD >= 2 it measures the same as column-first because
the ACT already landed in the dead time. Column-first stays reachable as
encoding 1 and is now a row of the paging-sched cross gate.

**The trap it uncovered.** The close-on-drain candidate was the
age-youngest same-row column, the last one only while columns issue
strictly oldest-first. Once a row command can interpose, the column in the
pre-pick drops back to classify (its slot is masked as in flight, so the
STAGE-1b selection is already the next column) and re-issues behind its
younger sibling: the candidate fires with a sibling in the window (demoted,
correctly) and the true last column carries no flag -- 61 of 128 read rows
stayed open and were closed by a demand PRE two slots later. Holding the
pre-pick column made it worse (the refused 1b selection was masked all the
same: 115 rows). The fix is the fire stage owning the close: a column with
no same-(bank,row) entry anywhere in the live window, valid or pending,
either direction, on a bank the page policy has armed, closes
(`w_ap_last`; promote as well as demote; `cmd_op_o` follows). Handbook:
`vault/handbook/design/dependent-hops-forward-the-pick.md`.

**Also landed, measured inert on these shapes but kept as correct:** the
page policy's idle-timeout veto counts a write allocated at AW whose data
has not landed (`wr_sch_pend_i`) as demand for its row (`mc_scheduler_plane`
FR-FCFS branch); drain-close arms on a demand precharge followed by an ACT
to a different row as well as on a short row (`mc_page_policy`,
`!r_to_closed`): 305 fewer explicit PREs per eight-thread run, bandwidth
within 3 MB/s either way.

**Perf proxy, board geometry, 75 MHz, txn 256, blen 8, wr / rd MB/s (BANK_PICK = granite, 5.1):**

| threads | family | pumice TASK-044 | pumice TASK-045 | granite BANK_PICK |
|---|---|---|---|---|
| 1 | incremental | 560 / 559 | 564 / 559 | 568 / 568 |
| 1 | row_major | 568 / 569 | 568 / 568 | 576 / 572 |
| 1 | col_interleave | 383 / 457 | 458 / 501 | 461 / 451 |
| 1 | col_major | 309 / 351 | 309 / 351 | 311 / 358 |
| 8 | incremental | 510 / 538 | 539 / 560 | 557 / 555 |
| 8 | row_major | 511 / 539 | 539 / 561 | 558 / 557 |
| 8 | col_interleave | 469 / 508 | 516 / 537 | 538 / 532 |
| 8 | col_major | 385 / 460 | 459 / 507 | 460 / 458 |

Reads are at or above the per-bank core on every family and thread count
(col_major eight threads 507 vs 458). Writes match at one thread (within
1.4 percent) and trail by 3-4 percent at eight (539 vs 557, 516 vs 538).
The eight-thread write residual is NOT the arbiter: on the incremental
trace the FR-FCFS core issues 761 ACTs per 16 384 columns against the
per-bank core's 523, each paired with a precharge, where the address walk
needs one row per 2 048 columns -- the 2-cycle idle timer (`tr_init` 2,
tuned on one thread, 5.2 / section 6) closing banks whose generator has
nothing in the 16-entry window (eight generators, two bursts fit), and the
per-bank core merely presenting fewer free slots to the timeout branch.
Timer sweep at eight threads on this text: `tr_init` 8 is identical to 2 (539 / 560, 540 / 562, 516 / 538), `tr_init` 0 (timer
off) gives 555 / 560, 556 / 561, 524 / 540, 458 / 507 -- the streaming writes
land on the per-bank core's 557 / 558 and col_interleave closes to 524 vs
538. So the FR-FCFS core matches at eight threads too once the idle close
is not taking its free slots; what the default should be above one thread
is the policy question already filed in section 6.

**The family where the window matters (TASK-046, `mixed`):** generators
paired on a bank one row apart, each row_major inside its row, reads and
writes concurrent from one GO, read region pre-written so the data check
holds (`perf_mixed_family.py`, shared by both proxies). Same harness,
eight generators:

| core | total MB/s | wr / rd | mean latency wr / rd (cycles) | mismatched |
|---|---|---|---|---|
| FR-FCFS (TASK-045 text) | 311.3 | 155.6 / 155.7 | 112 / 190 | 0 |
| BANK_PICK | 81.9 | 41.0 / 41.0 | 687 / 423 | 0 |

The per-bank head record is the oldest schedulable entry of the bank and
the pair's bursts interleave in age, so it alternates the two rows on every
column (PRE + ACT per column, ~15 cycles a column); the FR-FCFS core picks
the oldest READY column across the window and a thread's eight same-row
columns leave together. 3.8x. So the ruling stands on evidence now: the
product core is the right one for streams and costs nothing there; the
research core is the one that earns its window.

**Gates on the final text:** pumice `make clean-all && make run-all-func-both`
218 / 218 at both geometries (the bench is the 218th), the TASK-002 cross
gate with column-first as its 11th scheduling row, the six BUG-027 cells
and `test_pumice_close_drain` at both geometries, granite 6 / 1 xfailed,
common-ip fub + macro 25 / 3 xfailed, formal `mc_cmd_arbiter` prove PASS
(from clean), Verilator clean on pumice / scoria / andesite area lint,
pumice CSR block regenerated (docs only changed). Board: the arbiter-only
text built to -0.156 ns on w_sys_i (15 endpoints: 7 on the arbiter's
r_rd_pop -> arg_sel -> r_bank path, 80 percent route, 8 on harness
rd_engine paths that were clean before), LUT 42 842 / FF 33 956 against
TASK-044's 42 822 / 33 985 (+0.001); the complete text -0.200 ns, 15 endpoints, bit-identical on a second build
(the flow is deterministic; LUT 42 833 / FF 34 000). An out-of-context run at
the board generics (same flow as 5.3) of the TASK-044 text and this text put
the arbiter's `r_rd_pop -> r_bank` path at 20 LUT levels / 3.40 ns logic
against 19 / 3.08 ns -- the new text did not deepen it; the loss was
placement of a cone at the knife edge. The cure is a shorter cone: the pick
comb's idle-timeout close branch now reads a guard built from the pre-pick
and output-register shadows only (`w_guarded_to`), not the STAGE-1b
selection of the same cycle (safe for that branch: an ACT is selected at 1b
for an open bank only while it is closing, which a timeout target is not;
a column or demand PRE for the named bank meets the closed row at its fire
stage and is rejected there); refresh and ZQ drain guards keep the full
vector. Every gate above re-run on that text with identical results (proxy
numbers bit-identical). Board on the shipped text: +0.019 ns on w_sys_i, 0 / 108 344 failing endpoints (0 / 86 406 on the 75 MHz
group), LUT 42 888 / FF 34 026, built text == committed text (md5 of the
pumice_core filelist, 0 mismatches). The thin positive margin is the design
point.

### 5.7 TASK-048: the idle timer above one thread (2026-10-23)

Owner: "Do 1." Timer on (`tr_init` 2, the 2026-09-27 reset) against timer
off (`tr_init` 0), FR-FCFS core, TASK-045 text, wr / rd MB/s:

| threads | incremental | row_major | col_interleave | col_major |
|---|---|---|---|---|
| 1, tr 2 / tr 0 | 564 / 559, 564 / 565 | 568 / 568, 574 / 562 | 458 / 501, 457 / 501 | 309 / 351, 309 / 348 |
| 2, tr 2 / tr 0 | 566 / 564, 569 / 568 | 571 / 569, 568 / 569 | 506 / 525, 498 / 524 | 458 / 504, 458 / 502 |
| 4, tr 2 / tr 0 | 557 / 566, 565 / 566 | 559 / 569, 567 / 568 | 495 / 522, 497 / 523 | 458 / 506, 457 / 505 |
| 8, tr 2 / tr 0 | 539 / 560, 555 / 560 | 539 / 561, 556 / 561 | 516 / 537, 524 / 540 | 459 / 507, 458 / 507 |
| 8, `mixed` total | 311 vs 319 with the knob written over APB; 311.3 again at the shipped reset path (the 8 is the concurrent start moving with the extra register write, not the timer) | | | |

Never more than 8 MB/s worse in a cell, up to 17 better at eight threads,
a tie at one; `tr_init` 8 is identical to 2 at eight threads, so the
timer's length is not the variable, its existence is. The September board
result that introduced it (+41 percent col_interleave at one thread) was
measured before close-on-drain existed; the armed auto-precharge now does
that job. Shipped: `tr_init` resets to 0 under `policy_mode` 3 (which keeps
the drain-close arming, so this is open page plus the armed close, not open
page). The proxy at the reset defaults, the pumice regression at both
geometries and the board build on that text: proxy at the reset path (no CSR write) one thread 564 / 559, 568 / 568,
457 / 501, 309 / 351 and eight threads 554 / 561, 556 / 562, 524 / 540,
458 / 507 (mismatched 0 everywhere); pumice `make clean-all && make
run-all-func-both` 218 / 218 at both geometries; pumice area lint clean;
board 75 MHz +0.019 ns, 0 / 108 344 endpoints, LUT 42 888 / FF 34 026 (a
reset constant moves no logic), built text == committed text.

### 5.8 TASK-049: the injectors learn the window families (2026-10-23)

Owner: "Can the injectors be updated to create those?" The address generator
under both injectors was always two-dimensional; the injectors fed the
transaction counter to one dimension and held the other at zero. Two fields
in `AXI_ATTR` now shape the index first: `idx1_shift` splits it between the
two dimensions (one thread can alternate rows inside a bank), `addr_lfsr`
replaces the counter with a 16-bit LFSR (a pseudo-random walk inside the wrap
region; the paths step their own copies in lockstep, a reader with the
writer's seed reads the writer's sequence, repeats validate under the
address-hash data mode). Framework doc:
`projects/fpga-systems/rtl/mem_char_framework/docs/address_modes.md`.

| family | threads | FR-FCFS (TASK-048 text) | BANK_PICK | mean latency wr / rd (cycles) |
|---|---|---|---|---|
| `row_thrash` (one bank, two rows, a 2-beat burst to each in turn) | 1 | 269.4 / 302.9 | 128.7 / 142.9 | 49 / 65 vs 95 / 95 |
| `row_thrash` | 8 | 285.5 / 286.1 | 283.0 / 280.5 | 49 / 51 vs 51 / 51 |
| `random` (LFSR over two rows by eight banks per thread, 8-beat bursts) | 1 | 460.1 / 490.8 | 471.1 / 484.3 | 51 / 50 vs 51 / 50 |
| `random` | 8 | 430.6 / 479.3 | 406.3 / 444.0 | 54 / 55 vs 53 / 56 |

Mismatched 0 in every cell. `row_thrash` at one thread is the textbook case:
eight 2-beat bursts in the 16-entry window, the window serves the four A
hits then the four B hits (two activates per eight bursts), the per-bank head
record alternates rows (eight), 2.1x. At eight threads a bank holds at most
two of its own bursts in the window and the cores meet. `random` ties at one
thread and gives the window 6-8 percent at eight. Together with `mixed` (5.6,
3.8x) these are the shapes that justify the research core; the streams (5.5)
are where it had to stop losing.

The read engine's error-bit popcount (`$countones` of a 64-bit XOR) is now
registered in two stages: the eight-injector board build (TASK-043, the
harness at 85 percent of the part) had it as the worst path, -0.442 ns with
59 of 89 failing endpoints in the read engines (20 in the arbiter, congestion).
Default build (four injectors) on the new text: first -0.118 ns on the
arbiter's `r_wr_pop -> column select -> timeout-PRE guard -> r_bank` path
(the guard still carried the STAGE-1b column shadow through
`w_col_inflight_guard`; dropped, the guard is registered shadows only), then
+0.014 ns, 0 / 112 789 endpoints, LUT 44 887 / FF 35 593 (+2 000 LUT for
the address LFSRs and index shaping). Gates: val/amba injector tests (the 7
`fill_mismatch_err_bits` cells caught the two-stage accumulate landing one
cycle after done; done settles two cycles now) 159 / 159 on the corrected
read-injector and pair files, mem_char_framework dv 17 / 17, framework
functional suite 222 / 2 xfailed (a loaded-machine run failed 10 cells that
pass 10 / 10 alone: ISSUE-024, the engine wait is wall-clock), pumice 218 /
218 both geometries, granite 6 / 1 xfailed, common-ip 25 / 3 xfailed, formal
PASS, lints clean.
Eight-injector build on the new text: -0.212 ns, 36 failing endpoints (19 arbiter, 17 read engine 4), LUT 57 642 / FF 46 059 -- 91 percent of the xc7a100t; the popcount cone is gone from the list and what fails now is congestion. Eight injectors do not close 75 MHz on this part; the shipped harness default goes back to four (`CHAR_NUM_GEN` build knob for eight).

### 5.9 The whole grid: every address mode, 1 / 2 / 4 / 8 threads, three controllers (2026-10-23, committed text ca751b408)

Micro Architect's request. One text, one harness family per controller (the pumice
proxy with the FR-FCFS core, the granite proxy with BANK_PICK, the LiteDRAM
proxy -- the LiteDRAM proxy gained the three window families for this),
board geometry, 75 MHz, txn 256, 8-beat bursts except `row_thrash` at 2
beats (eight bursts in a 16-entry window), tREFI 585. wr / rd MB/s over each
direction's own window; `mixed` is the union-window total with the two
directions in parentheses. Mismatched beats were 0 in all 45 cells. Peak
is 600.

| family | controller | 1 thread | 2 threads | 4 threads | 8 threads |
|---|---|---|---|---|---|
| incremental | pumice FR-FCFS | 564 / 559 | 566 / 564 | 565 / 568 | 554 / 561 |
| incremental | granite BANK_PICK | 568 / 568 | 572 / 566 | 567 / 566 | 557 / 555 |
| incremental | LiteDRAM | 554 / 557 | 408 / 416 | 402 / 410 | 391 / 399 |
| row_major | pumice FR-FCFS | 568 / 568 | 571 / 569 | 566 / 569 | 556 / 562 |
| row_major | granite BANK_PICK | 576 / 572 | 570 / 569 | 570 / 568 | 558 / 557 |
| row_major | LiteDRAM | 560 / 570 | 409 / 416 | 403 / 411 | 392 / 400 |
| col_ilv | pumice FR-FCFS | 457 / 501 | 495 / 526 | 497 / 523 | 524 / 540 |
| col_ilv | granite BANK_PICK | 461 / 451 | 511 / 507 | 529 / 536 | 534 / 526 |
| col_ilv | LiteDRAM | 275 / 280 | 376 / 380 | 366 / 373 | 375 / 381 |
| col_major | pumice FR-FCFS | 309 / 351 | 458 / 504 | 458 / 506 | 458 / 507 |
| col_major | granite BANK_PICK | 311 / 358 | 420 / 459 | 461 / 460 | 459 / 458 |
| col_major | LiteDRAM | 302 / 382 | 269 / 274 | 271 / 277 | 277 / 280 |
| row_thrash | pumice FR-FCFS | 269 / 303 | 231 / 229 | 283 / 282 | 286 / 286 |
| row_thrash | granite BANK_PICK | 129 / 143 | 193 / 242 | 284 / 257 | 283 / 282 |
| row_thrash | LiteDRAM | 126 / 190 | 104 / 106 | 105 / 106 | 106 / 108 |
| random | pumice FR-FCFS | 460 / 491 | 430 / 475 | 429 / 477 | 431 / 479 |
| random | granite BANK_PICK | 478 / 482 | 453 / 464 | 444 / 456 | 442 / 453 |
| random | LiteDRAM | 329 / 337 | 293 / 307 | 286 / 298 | 282 / 293 |
| mixed | pumice FR-FCFS | n/a | 243 (147/122) | 334 (200/167) | 311 (156/156) |
| mixed | granite BANK_PICK | n/a | 332 (166/346) | 331 (166/262) | 98 (49/49) |
| mixed | LiteDRAM | n/a | 248 (124/124) | 237 (119/119) | 239 (120/120) |

Reading it: on the streams the two cores are within a few percent of each
other and LiteDRAM falls to ~400 from two threads up (its per-bank FSM has
no window to hide the switches). On the window families the research core
is the one that earns its depth at one thread (`row_thrash` 2.1x over the
per-bank core, 2.1x over LiteDRAM); at two threads BANK_PICK's exact,
unarmed close beats the FR-FCFS core on `mixed` (332 vs 243) and on
`random` throughout (its close is free, the FR-FCFS core's armed close
needs evidence), and at eight threads on `mixed` the per-bank head record
alternates rows every column and collapses to 98 while the window holds
311. `row_thrash` at two threads dips on both cores (231 / 229, 193 / 242):
two banks, four rows, and a 16-entry window that now holds four bursts of
each bank -- the next thing to trace.
### 5.10 Area, product against reference: granite BANK_PICK vs LiteDRAM (2026-10-23, ca751b408)

Owner: "what are the latest lut/flop/ram comparisons?", "why are we 5x
bigger than litedram -- we have a lot of waste somewhere", and "keep the
comparison on granite and litedram only, otherwise it all gets muddy". So:
the product core against the open-source reference, both in context on the
same board family at 75 MHz with four injectors. Granite is the first
BANK_PICK bitstream of the granite target (`targets/granite`, +0.106 ns,
0 failing endpoints, 44 214 LUT / 34 932 FF whole bitstream); LiteDRAM is
the September board leaf, unchanged since. Pumice (the research core) is
not in this table on purpose; its in-context core is 10 020 LUT, within one
percent of granite's, and the same structural reading applies.

| granite_core block | LUT | FF | LiteDRAM equivalent |
|---|---|---|---|
| core, in context | 9 956 | 5 160 | ~1 200 LUT controller proper inside a 2 435 / 2 069 leaf (controller + PHY + CSR) |
| entry store (the 16-entry window) | 4 785 | 1 094 | eight 16-deep per-bank command FIFOs |
| head records (per-bank oldest / second-oldest, same-row flags) | 442 | 496 | the FIFO head |
| pick core | 698 | -- | the round-robin multiplexer |
| bank timers (CSR-programmed, lookahead) | 1 003 | -- | per-bank timers against constants |
| page policy, refresh, global timers | 330 | -- | refresher |
| AXI plane: intakes 667, write splitter 300, read return ring + issue queue 427 | 1 302 | 1 172 | in-order return, no ring |
| DFI plane (aclk / dfi_clk crossing, three async FIFOs) | 413 | 398 | none: one clock domain |
| init | 150 | 28 | similar |
| RAMB36 / DSP | 2 / 0 | | 2 + ROM and SRAM / 0 |
| out of context, board generics (closes, +0.390 ns) | 23 657, of which entry store 16 807 | 7 939 | 4 576 incl. VexRiscv, BIOS, PHY |

The 8x over LiteDRAM's controller proper is architecture, not dead logic,
and most of it is one block. The picker is LiteDRAM-sized at 698 LUT and
reads only each bank's head; under it sits 4 785 LUT of entry store (16 807
out of context: the per-entry compares against every other entry grow as
N-squared, 4.7 k at 8 entries, 16.6 k at 16) holding a window the picker
never uses. The grid in 5.9 says the same thing from the other side: the
per-bank core gains nothing from depth on the streams and collapses on
`mixed` at eight threads. The next 1.7 k is the out-of-order read return
(ring and issue queue) plus the clock crossing to the PHY domain, both of
which LiteDRAM avoids by construction; then CSR-programmed timings
against constants.

| | change | saves | perf cost |
|---|---|---|---|
| 1 | per-bank FIFO backend for the entry store (recovery plan Phase 4; the plane contract was built for it) | most of 4 785 in context, 12-15 k out of context | none the per-bank picker can see |
| 2 | compile the LPDDR2 training plane out of DDR2 builds (pumice carries 231 LUT / 518 FF of it; granite's DDR2 build should be checked the same way) | up to 231 / 518 | none |
| 3 | compile-time JEDEC timings behind a parameter, CSR override off | a few hundred in the timers | none for a one-part product |
| 4 | one same-bank-same-row match matrix per cycle shared by the records and the close logic | a few hundred | none |
| 5 | an 8-entry window variant | halves the entry store | measure first: the eight-thread streams lean on 16 |

### 5.11 The 5.10 list, done: FIFO store, LPDDR2 out, fixed timings, window knobs (2026-10-23, pumice TASK-050)

Owner: "please do 1/2/3/4 try 5 and see if it works out." All five are in;
the honest headline is that **item 1 did not buy the area 5.10 promised**,
because the entry store's 4 785 LUT was never the N x N age matrix, and the
measurement says what it was instead.

**What landed.** (1) `mc_bank_fifo_store`, granite's storage backend
(`STORE_BACKEND = 1`; the entry store + records stay behind 0 for A/B):
slots in a pool, one circular FIFO of slot pointers per (direction, bank),
head records read off the queue fronts, the same-row-behind flag a stored
bit per queue position compared once at push. (2) `HAS_LPDDR2 = 0` on both
DDR2 board tops: the training plane (239 LUT / 518 FF) is gone from the
granite build. (3) `FIXED_TIMINGS`: the scheduler's timers compare against
`T_*` constants (the 75 MHz board set) and the TIMINGS CSRs are ignored.
(4) falls out of (1): no match matrix exists in the default build. (5)
`NUM_ENTRIES` / `STORE_BACKEND` / `BANK_FIFO_DEPTH` / `FIXED_TIMINGS` are
knobs on the harness, the UART TB top and the perf proxy, with `GRANITE_*`
build defines. Seeds: one source (`perf_mixed_family.PERF_SEED`) for the
pumice, granite and LiteDRAM proxies, recorded in every result record,
parity-checked by the grid summary (Micro Architect: "ensure all three agents are
seeded the same").

**The cap that was not a knob.** The first cut capped each bank queue at 4
to keep the record loops short. At the board geometry (BL4 x16) one 8-beat
AXI burst chops into 8 same-bank entries, so the cap blocked the single
in-order address channel half way through every burst -- for every other
bank too:

| granite, FIFO store cap 4 vs entry store, wr / rd MB/s | 1 thread | 8 threads |
|---|---|---|
| incremental | 564 / 566 vs 568 / 568 | 429 / 476 vs 557 / 555 |
| col_ilv (bank-rotating, new row per visit) | 385 / 416 vs 461 / 451 | 414 / 458 vs 534 / 526 |
| random | -- | 370 / 407 vs 442 / 453 |
| mixed (two threads per bank) | -- | did not complete (DRAM silent 15 600 cycles) vs 98 |

Pool-deep queues with the stored flag fixed all of it; the lesson is in the
handbook (`design/per-bank-queues-admit-from-the-pool.md`): behind one
in-order address channel, admission is the pool's or it is head-of-line
blocking.

**The grid on the shipped store** (granite proxy, 75 MHz, board geometry,
mismatched 0 everywhere; "same" = equal to the entry store's number to the
decimal, in every cell the same cycle counts):

| family | 1 thread | 2 threads | 4 threads | 8 threads |
|---|---|---|---|---|
| incremental | 568.2 / 567.5 same | 571.7 / 566.0 same | 567.4 / 566.4 same | 556.9 / 555.3 same |
| row_major | 576.5 / 572.2 same | 570.4 / 568.6 same | 570.3 / 567.7 same | 557.6 / 557.2 same |
| col_ilv | 460.8 / 451.2 same | 511.4 / 506.8 same | 529.3 / 535.6 same | 533.5 / 525.9 same |
| col_major | 311.1 / 357.7 same | 420.4 / 459.3 same | 461.3 / 460.2 same | 459.0 / 457.7 same |
| row_thrash (2-beat) | 128.7 / **162.9** (entry 142.9) | -- | -- | 283.0 / 282.0 same |
| random | 478.2 / 482.0 same | -- | -- | 442.1 / 452.9 same |
| mixed (union MB/s) | n/a | 331.6 same | 331.3 same | 98.1 same |

The one difference is a gain: the stored flag means "the NEXT entry shares
my row", so the last column of a row takes the auto-precharge the entry
store withheld whenever any later entry shared the row; on the one-thread
row conflict that is 14 percent on reads. The `mixed` cell failed twice
under three to five parallel proxies with the entry store's exact cycle
counts in its record and passed alone: ISSUE-024's wall-clock wait, third
instance; the granite proxy now dumps engine done/error bits and the
store's registered state on a failed cell.

**Area, granite board build (Nexys A7, 75 MHz, four injectors, LUT / FF;
sub-block rows are Vivado's post-route attribution and move a little with
their neighbours -- the core total is the number):**

| build | granite_core | storage (store + records) | sched plane (timers, pick) | LPDDR2 training | WNS |
|---|---|---|---|---|---|
| 5.10 baseline, entry store, LPDDR2 in (ca751b408) | 9 956 / 5 160 | 4 785 + 1 040 / 1 094 + 992 | 2 031 (1 003, 698) | 239 / 518 | +0.106 ns |
| FIFO store, cap 4, LPDDR2 out | 8 501 / 4 724 | 5 035 / 2 234 | 1 642 (582, 720) | 0 | +0.385 ns |
| FIFO store, pool-deep, pack-on-pop queues, LPDDR2 out | 9 214 / 5 268 | 5 822 / 2 778 | 1 588 (663, 590) | 0 | +0.143 ns |
| FIFO store, pool-deep, circular queues, LPDDR2 out (shipped) | **7 403 / 5 316** | 3 894 / 2 826 | 1 728 (565, 783) | 0 | +0.304 ns |
| the same text rebuilt for the committed reports (quiet machine) | 7 409 / 5 316 | 3 895 / 2 826 | -- | 0 | +0.545 ns |
| shipped + FIXED_TIMINGS | 7 283 / 5 305 | 3 867 / 2 826 | 1 559 (443, 489) | 0 | +0.042 ns |
| shipped at NUM_ENTRIES 16 | 10 901 / 6 982 | 7 385 / 4 492 | 1 650 (613, 697) | 0 | **-0.896 ns, 147 endpoints** |
| **shipped + payload by slot (pumice TASK-051, the committed text)** | **6 634 / 4 580** | 3 096 / 2 090 | 1 671 (522, 797) | 0 | +0.194 ns |

Read across the storage column: the entry store plus its records were
5 825 LUT; a per-bank FIFO store that presents the same records is 5 035
with shallow packed queues and 5 822 with pool-deep packed queues. The age
matrix (64 bits at N = 8) was never the cost. What the two designs share,
and what the number is, is the **materialisation of 32 head records per
cycle** -- four records per bank, each carrying row, column and slot
selected from the slot fields by a pointer, so 32 x ~27 bits of 8:1 muxes,
plus the write-beat data path (the 144-bit BRAM write, the 2-deep skid, the
drain queue). The pack-on-pop network for pool-deep queues added ~800 LUT
on top; the circular form (a pop is a pointer increment, because the pick
core always fires the head -- `mc_bank_pick` reads the second record only
in the one-cycle shadow after a pop) takes that back and then some: the
shipped store is 3 894 LUT, a third under the entry store with its records,
and granite_core lands at 7 403 LUT, 26 percent under the 5.10 baseline
(the store, the training plane, and the timers' LPDDR2 maintenance paths).
The shipped text was built twice (rows 4 and 4b, identical sources by md5):
7 403 vs 7 409 LUT and +0.304 vs +0.545 ns, so this flow is NOT bit-identical
run to run as the 2026-10-23 pumice pair was; the committed `fpga/reports`
are the second build's, and a thin positive WNS is the design point either
way. Fixed timings
(row 5) are worth 120 LUT on the core total -- the comparators against
registers were never the bulk of the timers either -- and cost 0.26 ns of
slack on this run, so they stay a build option, not the default. Item 5
(row 6): a 16-slot window is 3 500 LUT more store (the slot muxes double) and
misses 75 MHz by 0.9 ns on this part; the grid in this section was taken at
8 and equals the entry store's 8-thread numbers, so 8 is granite's design
point and 16 is not a variant worth carrying. The lever
after that was the plane contract itself, and it is in (row 7, TASK-051):
the pick core reads the command's row and column by SLOT from the backend's
slot fields (`wr_slot_row_i` and friends, one lookup per direction in the
fire payload, keyed by the registered winner), and the FIFO store's records
carry no row or column at all. granite_core goes 7 403 -> 6 634 LUT and
5 316 -> 4 580 FF, the store 3 894 -> 3 096; every perf cell measured
(8-thread standard families, mixed) is cycle-identical, the contract battery
and both suites pass, pumice passes at both geometries on the shared plane,
and the board closes at +0.194 ns. Against the 5.10 baseline the product
core is now a third smaller (9 956 -> 6 634) at the same bandwidth on every
family. What is left in the store is the write-beat data path and the slot
fields themselves; the next structural step would be records without the
slot-indexed age flag, or a single head record per bank (LA = 1), each a
measured trade against the picker's post-pop streaming.

**Gates.** granite suite 6 / 1 xfailed on the FIFO store (both queue forms),
on the entry store, and with `FIXED_TIMINGS = 1`; common-ip storage contract
battery with `entry` / `fifo` cells 12 passed / 3 strict xfailed (the
research core's by-design cells); pumice `run-all-func-both` 218 / 218 at
both geometries on the `HAS_LPDDR2` plumbing; lint of granite_core at
FIXED 0 / 1 and N 1 / 8, whole-harness lint of `granite_char_top` default
and with FIXED + N 16 (0 errors); filelist registry PASS; framework
functional suite (`run-all-func-parallel`; the plain `run-all-func` target names
a test id that no longer exists) 222 passed / 2 xfailed. The first B / C board builds of this
section were byte-identical to the default because the granite target's
`create_project.tcl` had no `GRANITE_*` hook (the pumice target's did); the
hook is in both now and rows 5 / 6 are from the rebuild.

### 5.12 The second record's hit is a stored bit; one record per bank measured (2026-10-24, pumice TASK-052)

Report 5.11 closed with two named trades: records without the slot-indexed
age flag, or a single head record per bank. The measurement found a third,
cheaper move first, and it is the one that landed.

**What landed.** `mc_bank_fifo_store`'s second record (`head2`) takes its
`hit` from the stored same-as-previous bit of its queue position instead of a
row compare against the open-row image. The argument is the pick core's own
contract: it reads head2 only under the one-cycle pop shadow, the cycle after
it fired the head as a column command. The record it reads then was formed
while that column was firing, against an image showing the head's row open
(a column fires only against a live-valid row the record classified as a hit;
a PRE in the cycle before clears row_valid, an ACT in the cycle before needs a
closed bank whose record could not have been a hit). So "head2's row == the
open row" is "head2's row == head's row", the bit pushed with head2.
Auto-precharge on that column does not enter: the image predates it. Sixteen
records lost a 14-bit 8:1 row mux and a 14-bit compare each; the head's hit
keeps the compare, since the row it meets is set by whatever ran before it,
including the other direction.

**Area, granite board build (Nexys A7, 75 MHz, four injectors, LUT / FF):**

| build | granite_core | store | sched plane (pick, timers) | WNS |
|---|---|---|---|---|
| 5.10 baseline (ca751b408) | 9 956 / 5 160 | 5 825 (+ records) | 2 031 (1 003, 698) | +0.106 ns |
| 5.11 TASK-051 (payload by slot) | 6 634 / 4 580 | 3 096 / 2 090 | 1 671 (797, 522) | +0.194 ns |
| **TASK-052, head2 hit from the stored bit (the committed text)** | **6 105 / 4 572** | 2 627 / 2 082 | 1 665 (769, 507) | +0.268 ns, 0 / 109 381 |
| + `HEAD2_EN = 0`, one head record per bank | 5 824 / 4 452 | 2 207 / 1 962 | 1 802 (929, 501) | +0.195 ns, 0 / 109 145 |

The product core is 39 percent under the 5.10 baseline at identical
bandwidth.

**Perf (granite proxy, board geometry, 75 MHz, wr / rd MB/s, mismatched 0
everywhere; "identical" = the committed grid's number to the decimal with the
same cycle counts):**

| family | threads | stored-bit hit (committed) | one head record per bank |
|---|---|---|---|
| incremental / row_major / col_ilv / col_major | 1 | identical | 292.1 / 292.5, 288.7 / 287.7, 408.8 / 453.0, 212.4 / 231.7 |
| incremental / row_major / col_ilv / col_major | 8 | identical | 410.7 / 445.5, 409.8 / 441.4, 392.5 / 425.8, 414.3 / 457.4 |
| row_thrash, 8-beat bursts | 1 | 310.0 / 354.6 | 211.9 / 231.5 |
| row_thrash, 2-beat bursts | 1 | identical (128.7 / 162.9, 2 386 / 1 886 cycles) | 116.6 / 142.4 |
| random | 8 | identical (442.1 / 452.9) | 357.5 / 402.4 |
| mixed (two threads per bank) | 8 | identical (98.1, 200 290 / 200 299 cycles) | 98.3, 199 914 / 199 909 cycles (flat: that family is turnaround-bound, not shadow-bound) |

**One head record per bank is a no at this geometry**, and not a one-thread
corner: at BL4 x16 an 8-beat AXI burst is eight same-bank entries, so the pop
shadow is the common case. The variant halves the single-bank stream and
loses 20 to 26 percent at eight threads for 281 LUT off the core (the pick
core's attribution grew by 160 with a constant-zero second record). It stays
a knob (`HEAD2_EN`, `GRANITE_HEAD2_EN`, `TEST_HEAD2_EN`) so the number can be
retaken, default on.

**The age flag was assessed, not taken.** Sixteen 16-bit timestamps, sixteen
subtract-compares against `sched_age_thresh`, thirty-two 1-bit lookups: of
the order of 250 FF and 200 LUT. It is the `SCHED_POLICY.order_mode =
age_threshold` anti-starvation hook, a CSR-visible product feature, so a
compile-out would be another default-on knob, worth a build if the Micro Architect wants
the number.

**Gates.** Contract battery 12 / 3 strict xfailed; granite suite 6 / 1
xfailed on the FIFO store, with `HEAD2_EN = 0`, and on the entry store; lint
of granite_core (default, `HEAD2_EN = 0`, `STORE_BACKEND = 0`, `NUM_ENTRIES =
1`) and of the whole harness (default, `HEAD2_EN = 0`), 0 errors. Pumice does
not instantiate the FIFO store and the plane and pick core are untouched.
The board build's `mc_bank_fifo_store.sv` md5 equals the committed text.
The committed text was built twice (the measurement build and the one that
wrote `fpga/reports`, 42 minutes apart, same machine load pattern): 6 105 /
4 572 and +0.268 ns both times, 109 381 endpoints both times, so the 5.11
run-to-run difference (6 LUT, 0.24 ns) did not recur here.

### 5.13 DFI plane: the crossing is a generate; same-clock form on the boards (2026-10-24, pumice TASK-053)

The Micro Architect, on the 5.12 table: the DFI-plane CDC cells should be a generate,
skipped when there is no crossing. Both Nexys A7 macros tie `dfi_clk` to
`mc_clk`, so the five Gray-pointer async FIFOs of `mc_dfi_cdc` were
crossing one clock to itself. `DFI_CDC_EN` (default 1, the untouched async
form) now builds the same FIFOs as `gaxi_fifo_sync` at the same depths and
the init tokens as sticky levels; the granite macro, harness, UART tb top
and perf proxy default to 0 because the macro is where the clocks are
tied, the component suites keep 1 because they drive dfi_clk at twice aclk.

| | async crossing (5.12 text) | same clock |
|---|---|---|
| granite_core, board LUT / FF | 6 105 / 4 572 | 6 090 / 4 417 |
| u_cdc, board | 347 / 210 | 304 / 55 |
| WNS | +0.268 ns | +0.367 ns, 0 / 109 139 |
| granite_core, ASAP7 comb / flops | 24 337 / 4 699 | 24 078 / 4 525 |
| proxy 1 thread, rd cycles inc / row_major / col_ilv / col_major | 2 165 / 2 147 / 2 723 / 3 435 | 2 159 / 2 141 / 2 717 / 3 429 (wr identical) |
| proxy 8 threads std / random / mixed, 2-beat row_thrash | grid | std 8 threads: wr identical, rd 557.4 / 557.4 / 543.8 / 458.4 vs grid 555.3 / 557.2 / 525.9 / 457.7 (col_ilv reads +3.4 percent) / random 8 threads: 442.1 / 453.0 (grid 442.1 / 452.9), rd 21 697 cycles (was 21 703) / mixed 8 threads: 98.1 (grid 98.1), 200290 / 200293 cycles (was 200290 / 200299) / row_thrash 2-beat: 128.7 / 163.4, rd 1 880 cycles (was 1 886) |

The pointer synchronizers and Gray counters were 43 LUT and 155 FF of the
block; the remaining 300 LUT are the FIFO storage as LUTRAM at unchanged
depths (rd 32 x 67, wd 32 x 73, cmd 8 x 34). On ASAP7 the swap halves
u_cdc (560 -> 304 cells). Reads shorten by the crossing latency, six cycles
per family; the crossing-on proxy cell reproduces the grid to the cycle.
The next DFI lever is the depth of the read and write FIFOs in the
same-clock form (the read FIFO is sized to the whole return window), a
measured lane not run here.

**Gates.** granite suite 6 / 1 xfailed; pumice 218 / 218 both geometries;
formal `mc_dfi_cdc` prove + cover PASS; lint 0 errors on granite_core,
pumice_core, the harness (both values), scoria_core, andesite_core. Found
on the way: the scoria and andesite DFI planes had not built since
e95df1694 (2026-10-15) added `rd_ret_busy_o` to the read aligner without
connecting it in the 3p1 / 4p0 planes; tied off here, andesite
`dfi_plane_smoke` 1 / 1 and scoria `test_scoria_core` 4 / 4 again. Their
bank-timer and scheduler-plane cells still fail on timing checks with no
DFI in their closure, which is those lanes' business.

### 5.14 Granite storage and AXI planes: the six reductions (2026-10-24, pumice TASK-054)

The Micro Architect, on the 5.12 proposals: "Do all 6." Two land in the FIFO store with
no knob (both cycle-identical by construction and measured so), four land
as knobs on `mc_axi4_plane` whose granite defaults are the measured lean
form; pumice keeps every default it had.

**Store.** The fill-order FIFO is circular (it only pops its head). The
per-bank queues are linked lists through the slots: a 3-bit `next` and a
same-row-as-predecessor bit per slot, head / tail / count per bank. A
pool-deep per-bank queue needs no position storage, because each slot is in
exactly one queue at a time: the 8 x 8 position array and its 64-way write
decode per direction are gone.

**AXI plane.** `HAS_SNARF = 0` (granite's store has no snarf: no probe
stage, no source arbiter); `INTAKE_FIFO_DEPTH = 0` (the W skid feeds the
store's beat buffer, the ring feeds the R skid); `AXI_SKID_DEPTH = 2` (the
shells' default 4 was never needed at one beat per cycle);
`SHARED_ADDR_MAP` (one address mapper for both intakes, alternating grant
under contention) measured and left OFF.

| ASAP7 cells / flops / RAM bits | TASK-053 text | store rewrite | + the three lean AXI knobs |
|---|---|---|---|
| FIFO store | 6 872 / 1 203 / 1 548 | 6 644 / 806 / 1 548 | same |
| AXI plane | 4 958 / 1 298 / 5 722 | same | 3 906 / 933 / 3 314 (with the mapper shared; own mappers add 227 cells) |
| granite_top_geared | 26 345 / 5 054 | 26 147 / 4 657 | 25 057 / 4 292 |

| build (Nexys A7, 75 MHz) | granite_core LUT / FF | WNS |
|---|---|---|
| TASK-053 text (this morning) | 6 090 / 4 417 | +0.367 ns |
| store rewrite (items 3, 4), regenerated harness bridge | 4 525 / 2 999 | +0.272 ns |
| + no snarf (item 2) | 4 531 / 2 998 | +0.131 ns |
| + no intake FIFOs (item 1) | 4 447 / 2 971 | +0.220 ns |
| **+ skids 2 (item 5): the committed defaults** | **4 171 / 2 709** | **+0.206 ns, 0 / 97 817** |
| + shared address mapper (item 6) | 5 968 / 3 675 | +0.213 ns |
| the committed text rebuilt as plain defaults (writes `fpga/reports`) | 4 171 / 2 709 | +0.206 ns, 0 / 97 817 (bit-identical to the level-3 build) |

The store build's drop (6 090 -> 4 525) is the two store items plus the
regenerated bridge: the bridge generator's new sizing rule changed what the
harness drives into the controller, and Vivado pruned about 390 LUT / 240
FF of the AXI plane (the AR skid's unused fields, the ring's issue queue
dissolved into its parent) before any AXI knob was on. Items 2 and 1 are
small on the FPGA because Vivado had already pruned the dead snarf stage,
and the intake FIFOs were LUTRAM; item 5 is the real AXI win on the board.
The shared mapper is a loss twice over: 23 percent on mixed in the proxy,
and 1 800 LUT MORE on the board (the address mux in front of one decoder
defeats the constant propagation the two private decoders enjoyed).

Perf proxy against the TASK-053 text (board geometry, every cell
mismatched 0; "identical" = same cycle counts):

| cell (vs the TASK-053 text, cycle counts) | store rewrite | + no snarf | + no intake FIFOs | + skids 2 (defaults) | + shared mapper |
|---|---|---|---|---|---|
| std 1 thread, 4 families | identical | wr identical, rd -1 | wr identical, rd -2 | same as level 2 | same as level 2 |
| std 8 threads, 4 families | identical | wr identical, rd -0 to -4 | wr identical, rd -1 to -5 | same as level 2 | same as level 2 |
| row_thrash 2-beat, 1 thread | identical | -- | -- | wr identical, rd -5 | same |
| random, 8 threads | identical | -- | -- | wr identical, rd -1 | same |
| mixed, 8 threads | identical | identical | 98.1, rd -1 | 98.1, rd -1 | **75.4 MB/s, +60 330 cycles** |

The committed defaults were rerun as plain defaults (no `TEST_*`): cycle-identical to the level-3 lane at 1 and 8 threads and on mixed.

Nothing was lost because nothing was there: the intake FIFOs fed a CAM that
repacked on pop, and the ring already held returns in AR order. The shared
mapper is the one proposal that cost: its request can carry no ready term
(the decode feeds ready through the bank; a ready-gated request is a
combinational loop, which Verilator flagged on the first cut), so a side
that cannot admit still holds the decoder and the alternating grant halves
both sides under contention. Streams did not notice; the concurrent family
lost 23 percent. Handbook: `design/one-buffer-per-hop.md`.

**Gates.** Contract battery 12 / 3 strict xfailed; granite suite 6 / 1
xfailed on the TASK-053 knobs, on all four lean knobs, and on the final
defaults; pumice `run-all-func-both` 218 / 218 both geometries on the
shared intakes and plane; lint 0 errors on granite_core at every knob
setting and on pumice_core, no new warnings. The harness bridge was
regenerated on the way (`REGEN_BRIDGES=1 make prebuild`): the bridge
generator's sizing rule (bridge TASK-016, 43a845673) had moved two
adapters' W skid from 4 to 2 and dropped the rate-buffer include, and the
prebuild drift check refused to build until the generated files matched.
Vivado's per-block attribution moved between builds on planes whose RTL did
not change (the rebuilt hierarchy dissolved the ring's issue queue and the
AR skid into their parents), so the board is reported at the core level and
the per-plane split is ASAP7's.

### 5.15 Granite scheduler and DFI planes: the page-policy engine measured and kept, DFI FIFO depths 4 / 16 / 4 (2026-10-24, pumice TASK-055)

Two knobs on `granite_core`, both plumbed to the proxy and the board like
the TASK-054 set: `HAS_PAGE_POLICY` (the scheduler plane's existing generate)
and the three DFI FIFO depths.

ASAP7 (planes kept, dead ports pruned, comb cells / flops / RAM bits):

| | TASK-054 defaults | `HAS_PAGE_POLICY = 0` | DFI FIFOs 2 / 8 / 2 |
|---|---|---|---|
| scheduler plane | 10 982 / 1 743 / 544 | 8 130 / 1 047 / 544 (engine 2 522 / 688 gone; pick 5 009 -> 4 695, its idle-timeout path) | same |
| DFI plane / u_cdc | 931 / 246 / 4 752, 304 / 54 | same | 792 / 226 / 786, 165 / 34 |
| granite_top_geared | 24 999 / 4 226 / 9 438 | 21 861 / 3 530 / 9 438 | 24 860 / 4 206 / 5 472 |

Board (Nexys A7, 75 MHz, granite_core LUT / FF, WNS, 0 failing endpoints):

| build | LUT / FF | WNS |
|---|---|---|
| TASK-054 defaults | 4 171 / 2 709 | +0.206 ns |
| `HAS_PAGE_POLICY = 0` | 3 964 / 2 517 | +0.295 ns |
| DFI FIFOs 4 / 16 / 4 (**the committed defaults**) | 4 107 / 2 695 | +0.277 ns |
| DFI FIFOs 2 / 8 / 2 (knob; fails the two-clock component suite) | 4 086 / 2 687 | +0.074 ns (21 LUT under 4 / 16 / 4, a third of the slack) |
| committed text rebuilt as plain defaults (writes `fpga/reports`) | 4 107 / 2 695 | +0.277 ns, 0 / 97 293 |

Perf proxy against the TASK-054 defaults (board geometry, mismatched 0 everywhere):

| cell | no page-policy engine | DFI FIFOs 4 / 16 / 4 | DFI FIFOs 2 / 8 / 2 |
|---|---|---|---|
| 1 thread inc / row_major / col_ilv / col_major | 569.0 / 572.0, identical, **508.3 / 507.0 (+10 percent)**, **291.5 / 331.1 (-6 / -8 percent)** | identical | identical |
| 8 threads inc / row_major / col_ilv / col_major | **511.2 / 513.6, 511.1 / 513.1 (-8 percent), 512.0 / 513.6 (-4 / -6), 511.4 / 513.1 (+11 / +12)** | identical | identical |
| mixed, 8 threads | 97.9 (98.1) | identical | identical |

**The page-policy engine stays.** Without it the pick core's auto-precharge is
the close-on-drain term alone, and at eight threads that precharges rows
the next command would have hit: the streams lose 8 percent and only
col_major (a new row per access, where an early close is free) gains. The
engine's default on granite -- fixed_open with the idle timer off -- holds
rows open across the eight injectors' interleaving, which is what the
measured bandwidth was built on (TASK-048). 207 LUT and 192 FF on the board
are not worth 8 percent; the knob stays, default 1.

**The DFI FIFO depths shrink to 4 / 16 / 4.** Both 4 / 16 / 4 and 2 / 8 / 2
were cycle-identical on every cell, 1 and 8 threads and mixed, with the read
aligner's lost-beat assertion silent in the same-clock form (the ring is
always ready when a ticket is in flight, so the return FIFO never holds more
than one burst). 2 / 8 / 2 fails the component suite, whose dfi_clk runs at
twice aclk and whose async read FIFO therefore has to hold half a burst per
return cycle; the product default is 4 / 16 / 4, which passes both, and
2 / 8 / 2 stays a measured knob for a same-clock integration.

**Gates.** Granite suite 6 / 1 xfailed with `HAS_PAGE_POLICY = 0`, with depths 4 / 16 / 4, and on the final defaults; at 2 / 8 / 2 the two granite_core cells fail on the read aligner's sizing assertion (two test clocks, see above), which is the reason that setting is not the default. Lint 0 errors at every setting. Pumice is not touched (the knobs are granite_core's; the scheduler plane's `HAS_PAGE_POLICY` generate and the DFI plane's depth parameters already existed). Board md5 == working text for the final build.

### 5.16 Granite pick core, bank timers, CSR (2026-10-24, pumice TASK-056)

The Micro Architect, on the 5.15 list: "Do 1/2/3 now."

1. **Pick core payload by array index** (`mc_bank_pick`, shared, no knob):
   the fire payload's row / column lookup was `wr_slot_row_i[slot*ROW_WIDTH
   +: ROW_WIDTH]` on the flat N x ROW_WIDTH bus -- a barrel shifter over the
   whole bus, 1 538 of the block's 5 407 cells by source-line attribution.
   The vectors are unpacked into arrays and indexed; cycle-identical by
   construction and measured. **`HAS_STALL_STATS`** on the pick core and the
   plane: the eight 32-bit stall-cause counters are a generate; granite
   passes 0 (it wires no STALL_* CSRs, the outputs were open), pumice keeps 1.
2. **`BANK_TW`** (mc_bank_timers `TW`, plumbed through the plane and granite's
   chain): the per-bank timer width. The timing CSRs stay 8 bits and a value
   above the timer's range saturates to its maximum (conservative). Granite
   defaults to 5: DDR2 bank timings at <= 100 MHz fit (tRC 60 ns = 6 cycles).
3. **Granite's CSR map narrowed** (`regs/granite_csr.rdl`, regenerated with
   `bin/peakrdl_generate.py -o regs/generated --no-html`): 59 -> 35
   registers. Gone: the telemetry counters (PAGE_STATS_*, SCHED_STATS_*,
   REF_STATS_*, STALL_*, the OBS_ROW_HIT regfile, STATUS_HISTORY) and
   pumice's research / LPDDR2 configuration (SCHED_TUNING, INIT_TUNING,
   REF_CTRL, REF_TIMING_PB, PASR_*, TEMP_DERATE). Every remaining register
   keeps its address, so the map is a strict subset of pumice's. The harness
   host reads the controller by name through pumice's regmap (ddr2_char.py)
   and guards its telemetry reads with try / except, so a missing register
   degrades to "no telemetry"; nothing the granite flow writes was removed.

ASAP7, blocks synthesized alone at granite's parameters (comb cells / flops):

| block | before | after |
|---|---|---|
| mc_bank_pick | 5 407 / 224 | 2 862 / 224 (array index, stall counters off) |
| mc_bank_timers x 8 | 2 181 / 440 | 1 667 / 320 (TW 5) |
| granite_top_geared, final text | 24 999 / 4 226 | 21 155 / 3 842 / 6 258 |

Board (Nexys A7, 75 MHz, granite_core LUT / FF, WNS, 0 failing endpoints):

| build | LUT / FF | WNS |
|---|---|---|
| TASK-055 defaults | 4 107 / 2 695 | +0.277 ns |
| pick payload by array index | 4 173 / 2 696 | +0.287 ns (Vivado already built a mux; the 66 LUT is build-to-build shuffle) |
| + BANK_TW 5 | 4 011 / 2 575 | +0.105 ns |
| + narrowed CSR (BANK_TW still 8 in this build) | 4 144 / 2 696 | +0.624 ns |
| committed text rebuilt as plain defaults (writes `fpga/reports`) | 4 015 / 2 575 | +0.492 ns, 0 / 96 777 |

Perf proxy against the TASK-055 defaults: the pick-payload lane and the
BANK_TW 5 lane are cycle-identical on every cell (1 and 8 threads, all
families, mixed); the narrowed-CSR lane is cycle-identical too (1 and 8 threads, mixed), with no register-lookup error in the host log; the final defaults rerun as plain defaults are cycle-identical at 1 and 8 threads and on mixed..

The pick core's lesson is an ASIC one: Vivado had always built the
part-select as a mux, so the board never showed the shifter; the
asic-trials attribution by source line did (handbook
`design/variable-part-select-is-a-shifter.md`). The CSR narrowing is
small in cells because most of the removed registers were already
read-only stubs; its value is that granite's map is now granite's.

**Gates.** Contract battery 12 / 3 strict xfailed (pick core); granite suite 6 / 1 xfailed on the TASK-055 knobs, with BANK_TW 5, on the narrowed CSR and on the final defaults; pumice `run-all-func-both` 218 / 218 both geometries on the shared pick core and plane (pumice keeps TW 8 and its stall counters); lint 0 errors on granite_core and granite_top_geared at every setting and on pumice_core with both cores. Board md5 == working text for the final build.

### 5.17 The harness host drives granite through granite's map; bank-queue depth 4 and 6 (2026-10-24, pumice TASK-057)

Owner: "Do 1/3 for now. For the bank fifos see the perf impact if they are 6 or 4 deep."

**Host.** `DDR2CharDriver(controller="granite")` selects granite's generated
regmap (`CONTROLLER_REGMAPS`); until now the driver loaded pumice's for any
controller, which worked only while the two maps were identical. `Device.has`
answers membership, and the one shared-flow write to a register granite no
longer has (`REF_CTRL` in the config apply) is guarded: the default is not
written, a config that asks for refresh elasticity on such a controller
raises with the controller named. The granite proxy and UART test select
granite; the granite proxy on granite's map is cycle-identical to the committed grid at 1 and 8 threads and on mixed, the granite UART smoke test passes, and no register-lookup error appears in any log (the telemetry readers fall back to "no telemetry" through their try / except). The pumice proxy on the shared host (default controller) is cycle-identical to pumice's 2026-10-23 grid at one thread, which also confirms that today's shared-RTL knobs left pumice's bandwidth untouched.

**Bank-queue depth** (`BANK_FIFO_DEPTH`, count-capped on the linked-list
store, no area in it since TASK-054), against the committed defaults, board
geometry, mismatched 0 everywhere:

| cell (wr / rd MB/s) | pool-deep (default, 8) | depth 6 | depth 4 |
|---|---|---|---|
| 1 thread incremental | 568.2 / 569.6 | 567.2 / 570.1 | 563.6 / 568.0 |
| 1 thread row_major | 576.5 / 574.4 | identical | identical |
| 1 thread col_ilv | 460.8 / 452.5 | 460.5 / 454.0 | **384.6 / 417.4** |
| 1 thread col_major | 311.1 / 358.5 | identical | identical |
| 8 threads incremental | 556.9 / 557.4 | **534.6 / 556.9** | **429.4 / 475.6** |
| 8 threads row_major | 557.6 / 557.5 | **535.3 / 557.5** | **429.0 / 476.3** |
| 8 threads col_ilv | 533.5 / 543.8 | 508.8 / 534.3 | 414.2 / 458.0 |
| 8 threads col_major | 459.7 / 458.5 | 461.9 / 458.4 | 386.4 / 421.1 |
| mixed, 8 threads (union) | 98.1 | **106.5** | 65.7 |

Depth 4 is the TASK-050 result again, now on the linked-list store with the
lean intakes: 23 percent off the eight-thread writes, 15 off the reads, 17
off one-thread col_ilv, and mixed down a third (it completes now; on the
position-array store it deadlocked). At BL4 x16 one 8-beat burst is eight
same-bank entries, so a cap of four blocks the single in-order address
channel half way through every burst, for every bank behind it. Depth 6 is
the interesting point: one-thread streams within a few cycles of pool-deep,
eight-thread writes 4 percent down (the cap bites once per burst instead of
twice), reads untouched, and **mixed 8 percent UP** -- with two threads per
bank, a cap keeps one bank's writes from taking every pool slot, which is
the fairness the pool-deep rule gives away. Since TASK-054 the cap buys no
area (the queues are lists through the slots, there is no position storage
to size), so it is a pure policy knob: pool-deep stays granite's default on
the streams the eight-injector requirement is written for, and 6 is the
setting to reach for when concurrent read / write per bank is the workload.
The right fix for mixed is not a cap but a per-direction share of the pool;
that is a design item, not a knob.

### 5.18 Granite store fairness lever, pick-core counters, board bring-up (2026-10-24, pumice TASK-058)

Owner: "Do 1/2/3 please" -- the per-direction pool share TASK-057 named as
the real mixed fix, the pick-core arbitration cones, and board bring-up of
the day's text.

**Store cap, conditional.** `BANK_CAP_MIXED` (granite 6) caps a bank's queue
ONLY while the other direction holds any entry; a lone direction keeps
pool-deep queues. Against the committed grid (board geometry, mismatched 0):

| cell (wr / rd MB/s) | pool-deep | flat cap 6 (5.17) | conditional cap 6 |
|---|---|---|---|
| 1 thread, all 4 families | as 5.17 | within a few cycles | **identical** |
| 8 threads incremental | 556.9 / 557.4 | 534.6 / 556.9 | **identical** |
| 8 threads row_major | 557.6 / 557.5 | 535.3 / 557.5 | **identical** |
| 8 threads col_ilv | 533.5 / 543.8 | 508.8 / 534.3 | **identical** |
| 8 threads col_major | 459.7 / 458.5 | 461.9 / 458.4 | **identical** |
| mixed, 8 threads (union) | 98.1 | 106.5 | **106.5** |

The flat cap's gain was entirely the share it denied a bank while the other
direction waited; its cost was entirely the bind on a lone stream.
Conditioned, it keeps the one and loses the other, so 6 is the default. No
area: the ASAP7 store is 6 317 comb at 806 flops (6 342 before; a cap-off
variant of the same text synthesized to 6 599, which brackets this flow's
abc noise at about 2 percent on a block this size).

**Pick core.** The tRFC / tZQCS recovery counters were 16 bits for the CSR
field; DDR2 needs 35 cycles. `RFC_W` 8 with a saturating load: ASAP7
`u_bank_pick` 2 543 comb / 216 flops -> 2 492 / 208, cycle-identical. What
remains is the arbiter function -- per-pair request / class decode and the
class-priority select are about 1 500 of the 2 492 cells, the fire-stage
payload muxes the rest. The next cut would change what it computes (fewer
classes, no age promotion); that is a policy measurement, not an area item.

**Whole core, ASAP7** (`granite_top_geared`, planes kept, dead bits pruned):
21 155 comb / 3 842 flops (5.16) -> 21 055 / 3 834. Scheduler plane 7 546
(page policy 2 516, pick 2 492, bank timers 1 823, global timers 399,
refresh 188), store 6 317, AXI plane 3 848, CSR 2 156, DFI plane 852, init
242.

**Board, Nexys A7-100T.** The day's text does not read on silicon, and had
not since TASK-054: `init` PASS in 0.7 s, every write at rate, no read of any
length ever returning a beat (pumice **BUG-031**). The host, harness and PHY
were cleared with the 2026-10-23 pumice bitstream; the read-FIFO depth, the
same-clock crossing, the AXI depths, snarf and the store backend were cleared
by knob builds; strict rddata_en-anchored PHY timing in sim passed at the
board tuple. A commit bisect in detached worktrees (each built and probed with
its own host) put the boundary inside TASK-054, and splitting that commit put
it in the AXI plane / intakes, not the store. Root cause: `mc_rd_intake` drove
`map_req_o` twice (a common assign and the `HAS_ADDR_MAP` branch's constant
zero). Legal Verilog, lint-clean in Verilator, dead in the board
configuration; Vivado reported `Synth 8-6859`, had merged the net with the AR
skid's valid, and tied it to GND. Fix: one driver per generate branch;
`make bitstream` / `make synth` now fail on that message (it was in every
build log since TASK-054, four times, and in none before). Fixed text on the
board: leveled init PASS, `write_read` PASS mismatched 0, **128 MB memtest
PASS 32 / 32 chunks**; char: PASS, smoke profile at txn_scale 1000, bl8, open_page (the shipping
default): incremental **rd 577.8 / wr 576.0 MB/s**, col_major 333.0 / 291.8
(peak 600 at 75 MHz x 64 bits); the proxy's single-thread incremental cell
on the same text is 569.6 / 568.2. bank_interleave 192.8 / 193.0,
close_page and inorder 74.6 / 59.8 (the reference corners). The board
measures the design the proxy measured, on the first granite silicon run
since 2026-10-12.

**Correction to 5.14 - 5.17 board figures.** With the AR valid grounded,
synthesis folded the read side of the store, the return ring and the intake
away, so every granite_core LUT / FF quoted since TASK-054 measured a design
without its read path. Honest board trend, same flow:

| text | granite_core LUT | FF | WNS |
|---|---|---|---|
| before TASK-050 (5.10 baseline) | 9 956 | 5 160 | +0.106 |
| TASK-053 (last text that read on silicon) | 6 090 | 4 417 | +0.367 |
| TASK-054 .. TASK-057 as reported | 4 171 .. 3 939 | 2 709 .. 2 567 | (dead read path) |
| **today, fixed** | **5 631** | **3 532** | +0.134 |

The day's real saving on the board is 459 LUT / 885 FF, not 2 150 / 1 850.
Every bandwidth and cycle claim stands: the net was dead in simulation, so
the proxy and the suites measured the real design. The ASAP7 numbers move
only in the read intake (1 045 -> 1 210 cells, 231 -> 296 flops): the
planes-kept flow could not fold across the kept hierarchy the way Vivado's
flattening did. The rule, in the handbook: a board utilization is a
measurement only after that bitstream has passed the board smoke.

**Final build** (today's text, cap 6 + `RFC_W` 8, the intake fixed): 5 631
LUT / 3 532 FF, WNS +0.134 ns, 0 failing endpoints, 0 multi-driven reports.

### 5.19 ASAP7 per-plane baseline on the fixed read intake: granite and pumice (2026-10-24, pumice TASK-059 item 1)

Owner: "1/2/3 please" -- 1 re-measure the ASAP7 planes against the fixed
read intake as the baseline. Same flow as 5.12 (yosys-slang, planes kept,
dead output bits pruned, ASAP7 RVT TT), same geometry (64-bit host AXI, 8
banks, row 13, BL4 x16, 8 entries, RD_RET_DEPTH 32, DFI 2:1, no LPDDR2).
Granite at today's defaults (cap 6, RFC_W 8, DFI 4 / 16 / 4, page policy
on), pumice at its FR-FCFS defaults (SCHED_CORE 0, CAM store). Against 5.12,
only the read intake moved on granite (1 045 -> 1 210 cells, 231 -> 296
flops): the double driver had grounded part of it for yosys too, though far
less than for Vivado (5.18).

| plane | granite cells | granite flops | pumice cells | pumice flops |
|---|---|---|---|---|
| **top (geared)** | **21 220** | **3 899** | **46 227** | **5 028** |
| scheduler plane | 7 546 | 1 391 | 30 698 | 2 394 |
| - arbiter / pick | 2 492 (pick) | 208 | 22 633 (FR-FCFS) | 1 007 |
| - page policy | 2 516 | 688 | 2 700 | 744 |
| - bank timers | 1 823 | 320 | 2 273 | 440 |
| - refresh | 188 | 73 | 336 | 102 |
| - global timers | 399 | 68 | 390 | 69 |
| storage | 6 317 (FIFO store) | 806 | 6 162 (two CAMs) | 318 |
| AXI plane | 4 013 | 932 | 4 898 | 1 288 |
| - rd intake | 1 210 | 296 | 1 796 | 508 |
| - wr intake | 1 214 | 316 | 1 571 | 474 |
| - rd ring | 597 | 144 | 588 | 144 |
| CSR | 2 156 | 501 | 2 904 | 573 |
| DFI plane | 852 | 234 | 1 199 | 420 |
| init | 242 | 35 | 257 | 35 |

Granite's scheduler plane is a quarter of pumice's (the pick core against
the FR-FCFS arbiter, 2 492 against 22 633 cells); its storage is the same
size in cells as pumice's two CAMs and 2.5x the flops (the FIFO store holds
records and queues the CAMs hold in RAM bits: 1 548 against 1 760). The
page-policy engine and the bank timers are the same block in both. Board
cross-check of the same text: granite_core 5 631 LUT / 3 532 FF (5.18).

### 5.20 Granite policy compile-outs measured; `make smoke` (2026-10-24, pumice TASK-059 items 2 and 3)

Owner: "1/2/3 please" -- 2 the page-policy engine and the pick arbiter as
policy measurements, 3 the board smoke on every build whose area is quoted.

**What the shipping configuration actually uses.** Two CSR-driven features
were traced to the host before anything was built. `SCHED_POLICY.age_thresh`
is written by no `pumice_char` configuration, so the store's age promotion
(per-slot 16-bit ages, a shared counter, 16 subtract-compares, the pick's
aged-first select) has never fired in a measurement. `PAGE_TIMEOUT_CFG.
tr_init` is written as 1 by the open_page configuration (the 5.15 note's
"tr_init 0" was the reset value), so the engine's idle-timeout close is
live in every granite measurement; its drain mask is read only by pumice's
FR-FCFS arbiter and its auto-precharge outputs are constant in fixed_open.
Both became compile-time knobs and were measured on the proxy, ASAP7 and
the board:

| knob | 1 thread | 8 threads | mixed | ASAP7 (cells / flops, vs 19 507 / 3 403) | verdict |
|---|---|---|---|---|---|
| `HAS_AGE=0` (store) | identical | identical | identical | 18 042 / 3 339 (store -1 443 / -64) | **granite default** |
| `PP_TIMEOUT_CLOSE=0` (engine) | col_ilv wr -8.6 % | col_major wr -8.1 % | -2.6 % | 18 930 / 3 211 (sched -747 / -192) | rejected, knob |
| `PP_TELEMETRY=0` (engine, granite passes 0) | n/a (open outputs) | n/a | n/a | engine 2 516 -> 770 / 688 -> 192 | ASAP7 honesty only |

With the timers compiled out the engine is 4 cells: for granite the engine
IS the idle-timeout close, and there is nothing else in it to remove. The
RDL now marks `age_thresh` inert in granite.

**Board, final text** (`HAS_AGE` 0, everything else as 5.18): granite_core
**5 140 LUT / 3 196 FF** (from 5 631 / 3 532), WNS +0.177, 0 failing
endpoints, 0 multi-driven reports; `make smoke` PASS (leveled init,
write_read mismatched 0, 128 MB memtest 32 / 32); char open_page bl8 rd
577.8 / wr 576.2 MB/s incremental, 333.0 / 291.8 column-major, identical to
5.18's fixed baseline.

**`make smoke`.** `program` + the area's bring-up sequences (`SMOKE_SEQUENCES`,
`RUN_ARGS`; granite: `--controller granite`, init write_read memtest). The
rule, in the handbook: a utilization is quoted only for a bitstream that
passed it. The candidate build above is the first granite build measured
that way.

## 6. Left for later phases

- **Eight injectors per direction** (Micro Architect's load point, pumice TASK-043):
  the harness GO register has four start bits per direction; widen it
  (`chargen_regs.rdl`, regenerate through `bin/peakrdl_generate.py -o`),
  lift the `char_engine_block` check, the host's GO / config loops, then
  `TEST_NUM_GEN=8` on the proxy and the board, with LiteDRAM's number at
  eight in the same harness. The four-generator loss that stood here at the
  phase commit is fixed (section 5, follow-up); with eight the thing to
  watch is the same signature: `PERF_PICK_TRACE` cycles with `fire=1
  topre=1 cls_ok=0`, i.e. a free slot handed to the idle-timeout close.
- **The idle-timeout close under streaming load** was found and fixed the
  same night: pumice BUG-030, section 5.2. The default itself (`tr_init` 2,
  tuned on one thread) is RESOLVED in 5.7 / TASK-048: it resets to 0.
- 100 MHz on the controller alone is 0.5 ns away on aclk with two endpoints
  in the arbiter (route-dominated) and 21 in the storage plane's snarf match
  -> read insert arc; the harness build cannot show it. A floorplanned
  (Pblock) implementation of the core, or registering the snarf hit one
  cycle (it already is "valid one cycle after the probe"; the read intake
  would wait a cycle on a hit), are the two remaining moves.
- The dfi_clk aligner -> CDC cone (-2.07 ns at 200 MHz, 362 endpoints) is
  the parked plan's Task 5 skid; untouched here.
- pumice ISSUE-022 is closed by the grant gate (section 2); the perf proxy's
  `tREFI` count on the final text is in section 5.
- The default `run-all-func-both` of any suite whose geometry is a parameter
  needs a build root per geometry; pumice has it now, the other areas that
  run two parameter sets in one directory should be checked the same way.

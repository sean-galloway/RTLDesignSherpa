# ISSUE-018: DIR_ADAPT: a turn can be undone the next cycle (stale r_starved / r_stalled)

> Filed 2026-12-15 from MC-045 formal (granite on the record store).

**Priority:** P2
**Status:** closed 2026-12-16 (fixed a9345fa62, board 83c187076). Ruled
2026-12-15 (Micro Architect): fix after MC-049; 2026-12-16: the read-priority
flag too, gabbro's netlist may change (option a).
**Owner:** TBD

## What was seen

`mc_cmd_arb_bank` DIR_ADAPT (`g_dir_adapt`): the switch permission
`w_adapt_go` reads `r_stalled` and `r_starved`, which are registered from
`r_cur_idle` / `r_oth_wait`. A turn (`w_dir_nxt != r_dir`) clears the two
counters at its edge, but the two flags are loaded from the counters' OLD
values at that same edge. For one cycle after a turn they still describe the
hold that just ended -- now read against the new direction -- so with the old
side still requesting a column, `w_adapt_go` turns the bus straight back.

Formal (`formal/mc_common/mc_dir_adapt`, granite's configuration, free
inputs): a serve property ("a side that keeps live work and a column request
fires a column within dir_starve + 8") failed at step 13 with the bus turning
0 -> 1 -> 0 every few cycles on a stale `r_starved` and no column firing. With
`dir_starve` 6..8 the trace was confounded by the harness's free row image (a
serve bound needs a DRAM-side model), so the property was not kept; the
turn bound itself, DA_STARVE, holds (BMC 40, mutant killed at step 7).

## Why it matters for granite

MC-045 set `GRANITE_DIR_BATCH_MAX` to 0: under DIR_ADAPT the hold of the
direction that has the bus is now bounded only by the switch terms
(SCHED_DIR_STARVE, the drought). If a starvation turn is undone before the
waiting side's column fires, that side gets about one column per
`dir_starve` + 2 cycles while the other streams. Not seen in the char perf
suite or on the board (every mixed cell within 1% or ahead), but no cell
targets a one-sided stream against a waiting other side. pumice runs the same
switch with read priority (`rd_prio_en` 1): its write-starvation flip (the rp
branch) is followed by the same adapt branch, so the same reasoning applies
to its writes (not measured).

## Candidate fix (as filed)

Clear `r_stalled`, `r_starved` and `r_own_blk` on a turn (or gate
`w_adapt_go` with `!r_dir_flip`). A common-ip change: pumice's 285 perf
cells and regressions need re-proving (cycle changes expected where turns
happen), and a serve property with a DRAM-side model to prove it.

## Resolves into

Fixed here (the issue carries the fix; BUG-013, found on the way, is its own
item). It cost a cell: granite `windows` mixed_bl8.

## Resolution (2026-12-16)

### Mechanism, confirmed by formal

`formal/mc_common/mc_dir_adapt` gained SERVE: a DRAM-side model in the
harness (`ifdef SERVE`) so the free row image no longer confounds a serve
bound. The row image per bank is opened by the core's own ACT and closed by
its PRE / auto-precharge (main and row lane); a record is a hit exactly when
its bank was open the cycle before. tRTW / tWTR are counters from the core's
own column fires, and the dir_t_rtw / dir_t_wtr CSRs equal them. tCCD and the
other timings are small constants, the static CSRs constant. A head record
keeps vld / slot until its own column fires. No refresh, ZQ, gate or timeout.
The claim: a side with a column-ready head fires a column within
2 x dir_starve + 12. Thresholds that cover a turn: dir_starve and dir_idle
6..8 (CSR resets 512 / 32). `serve_rp` is the same with pumice's
read-priority mode on.

On the unfixed RTL, `serve` fails at step 31 (`a_serve_wr`). The trace repeats
every 9 cycles: the writes starve (r_oth_wait 7), the bus turns to W with
`r_dir_flip` 1 and a stale `r_starved` 1, and turns straight back to R. With
tRTW 4 no write can fire in its one cycle; the writes are never served.

With the DIR_ADAPT flags fixed, `serve_rp` still failed at step 31
(`a_serve_rd`): the same class in `g_rd_prio`. A starvation turn hands the
bus to the reads; a leftover write fires the next cycle and clears
`r_wr_wait`, but `r_wr_starved` (its registered compare) reads 1 for one more
cycle, and the read-priority branch turns the bus back to the writes.

### Fix (a9345fa62, `mc_cmd_arb_bank`)

- `g_dir_adapt`: on a turn each of `r_stalled`, `r_own_blk`, `r_starved` loads
  its compare on the CLEARED counter under the new direction's threshold
  (`w_thr_new == 0`, `dir_close_i == 0`, 0). Chosen over gating `w_adapt_go`
  with `!r_dir_flip`, which would also hold off the legitimate `!w_cur_live`
  term and leave `r_own_blk` stale; and over plainly clearing `r_own_blk`,
  which is wrong at `dir_close` 0 (pumice and granite: it reads constantly 1).
- `g_rd_prio`: `r_wr_starved` is the compare on `r_wr_wait`'s next value
  (clear on a write column fire or no write queued). gabbro and scoria build
  HAS_RD_PRIO, so their netlist changes; with SCHED_POLICY.dir_mode 0 (reset,
  and the gabbro host never sets it) the flag is 0 in both forms.

### Formal (after the board)

| Task | RTL | Verdict |
|---|---|---|
| starve (DA_STARVE) | fixed | PASS, BMC 40 |
| cover | fixed | PASS, every cover reached |
| da_mutant (starvation term dropped) | mutant | FAIL step 7 (killed) |
| serve | fixed | no counterexample through step 34 (time box; every mutant dies at 31) |
| serve_rp | fixed | no counterexample through step 35 (time box) |
| serve_cover | fixed | PASS (a side waits out the bound and is served, both ways) |
| serve_mutant (starvation term dropped, DA_STARVE as a cover) | mutant | FAIL step 31 `a_serve_wr` |
| serve | DIR_ADAPT half reverted | FAIL step 31 `a_serve_wr` |
| serve_rp | rd-prio half reverted | FAIL step 31 `a_serve_rd` |
| serve / serve_rp | both halves reverted (the unfixed RTL) | FAIL step 31 / step 31 |

Each run time-boxed at 21 minutes. The SERVE runs also exposed BUG-013 (the
signed bank index read as undef by yosys), fixed in the same commit.

### Sim (clean-all, run-all-full-parallel, -n 16, 0 reruns)

common-ip fub 335; macro 55 + 6 xfail. pumice fub 32 / macro 117 / phy 48
(these three areas are pure-Python checker / model tests, no RTL: their
second-long runtimes are real, re-run from clean-all to the same counts),
top 602 default + 601 (+1 xfail) board geometry. granite top 44 + 1 xfail.
gabbro top 21; gabbro DDR3 char sim 8. ddr2_char harness 230 + 1 skip +
2 xfail (its Makefile hardcodes `-n 48`; run with `PYTEST_XDIST="-n 16"` on
the make command line).

### Perf (char-perf suite vs the MC-049 CSVs)

- pumice: 280 / 285 cycle-identical; five mixed cells move, all within
  -0.22% (multigen col_major_interleaved_bl8 defaults / open_page -0.218%,
  windows mixed_bl8 three configs -0.01..-0.03%): turns re-timed.
- granite: 282 / 285 identical. `windows` mixed_bl8 in defaults / open_page /
  close_page: reads 250.4 -> 543.2 MB/s (rd cycles 19,630 -> 9,049), writes
  250.9 -> 269..285, union +62..+65%. granite runs DIR_ADAPT with no batch cap
  and rd_prio off: in this cell the reads waited out the starvation bound and
  every turn to them was undone the next cycle, so both sides crawled at
  ~251. The turn now stands and the reads get their window.

### Timing (75 MHz, 0.2 ns uncertainty, Nexys A7)

| | AltSpreadLogic_high | ExtraTimingOpt | ExtraNetDelay_high |
|---|---|---|---|
| pumice | +0.235 | +0.190 | +0.114 |
| granite | +0.022 | +0.163 | +0.036 |

(MC-049: pumice +0.047 / +0.365 / +0.330, granite +0.076 / +0.107 / +0.085.)
No Synth 8-324 in any of the six (MC-049's pumice / granite logs had 8 each,
BUG-013). gabbro, Genesys2 100 MHz default directive: WNS +0.609 / WHS +0.054.
Slice LUT (ExtraTimingOpt): pumice 54,094 -> 53,664, granite 58,523 -> 58,141.

### Board

- pumice (Nexys A7 75 MHz, txn-scale 4000, eight profiles,
  `sku75iss018`): 285 cells, 0 mismatched, every cell within -0.98..+1.20%
  of `sku75mc049` (the +1.20% is half_gap open_page half_pair_gap0_fid, an
  ISSUE-009 refresh-phase cell; the sim has it cycle-identical).
- granite (`sku75iss018`): 285 cells, 0 mismatched; 282 within
  -0.91..+1.00%. `windows` mixed_bl8 reads 579 MB/s in all three configs (was
  251), writes 271 / 288 / 288 (was 251). A second programming
  (`sku75iss018r2`, windows) reads the same. open_page had sat at 251 in all
  four earlier runs (mc045, mc049 r1-r3): the move repeats and matches the
  sim's, so it is the fix, not ISSUE-019's swing (data point recorded there).
- gabbro (Genesys2 100 MHz, BUG-017's flow, two programmings,
  `sku100iss018` / `r2`): 189 cells each, 0 mismatched, ALL CELLS CLEAN;
  profile means within +0.09% of `sku100bug017` / `r2`. Single cells move up
  to +-7.5% (every bank_interleave, half_burst8 open_page sweeps) and this
  bitstream's two runs move the same cells by as much: run-to-run, and the
  behaviour cannot have changed (DIR_ADAPT 0, REC_LOCK 0, dir_mode 0).

CSVs (83c187076): `char_results/csv/char_{pumice,granite}_sku75iss018*_2026-12-16.csv`,
`Genesys2/mem-ctrl-ip/gabbro/results/csv/char_gabbro_sku100iss018{,r2}_*_2026-12-16*.csv`.

### Left open

ISSUE-020: the write-drain term of `w_adapt_go` can undo a starvation turn the
same way (fresh, not stale; off at reset, not covered by SERVE). A design
question, filed open.

### Post-close: the rdprio harness (2026-12-17)

`formal/mc_common/mc_cmd_arb_bank` task `rdprio` has failed since a9345fa62
(`a_starve`, step 5; bisected: passes at e7da3fb6e, fails at a9345fa62,
bf0cfbf27 and c0d1128fd). The harness keeps a port-side copy of
`r_wr_starved`, and that copy kept the pre-fix form, loaded from the old count:
it expected the starvation flip this item's fix removes. The reference now
takes the next-value form (`&& !evt_wr && f_wr_queued`); `rdprio` and
`rdprio_cover` pass, and the RTL with the old `r_wr_starved` restored fails
`a_cause3` at step 5 (mutation killed). Not run when this item closed: the
fix's formal was `mc_dir_adapt` SERVE / SERVE_RP. Also fixed:
`mc_dir_adapt/Makefile` target `mutant` stopped after `da_mutant`'s expected
FAIL, so `serve_mutant` and `serve_drain_mutant` never ran; each line now
requires sby rc 2. Both run by hand at c0d1128fd: FAIL at step 31 (`a_serve_rd`),
as recorded above.

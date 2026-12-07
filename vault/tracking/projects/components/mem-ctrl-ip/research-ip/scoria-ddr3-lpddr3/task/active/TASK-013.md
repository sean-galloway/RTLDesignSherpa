# TASK-013: scoria on a head-record CAM store

> Filed 2026-12-06 (Micro Architect): "let's have scoria use a new type of
> cam, where the oldest entry for each bank and the second oldest entry comes
> straight off of a flop. This is a param; could be 4/8/16. with that flop is
> a valid signal, and a count of the number entries for that bank. Now, basic
> scheduling should make timing easily and we still have the cam itself to
> look up other items which might be helpful."

**Priority:** P1
**Status:** active 2026-12-06 -- the Micro Architect said go; RTL, DV, formal
and CSRs in the working tree (see "As built"); board numbers in the log
**Owner:** TBD
**Depends on:** scoria TASK-010, TASK-012.

## Decision needed (2026-12-06)

The request was framed as the way to close 100 MHz. By the time it arrived,
scoria had already closed 100 MHz with a cycle-identical restructure of the
FR-FCFS classify (mc_cmd_arb_frfcfs `FAST_CLASSIFY`, default 0, scoria only;
TASK-010 log): WNS +0.026 ns under the 0.2 ns budget with the default
directive (ExtraTimingOpt -0.043, so thin), proven equal to the old classify
by yosys equiv, run on the board (eight profiles, 193 records clean; 0.88x
gabbro, 1.62x LiteDRAM at equal clocks; multigen 0.28x with the streak cap,
1.08x without). Before building the store: is it still wanted for margin
and for the common-core direction (recommended: yes, as Option A below), and
does FAST_CLASSIFY stay in as the current 100 MHz point until it lands?

## Existing pieces (found 2026-12-06)

- The pooled CAM store ALREADY emits registered per-bank head / head2
  records: `mc_storage_plane` -> `mc_bank_head_records` (u_wr_heads,
  u_rd_heads), `mc_common_pkg::mc_head_rec_t` (vld, row, col, slot,
  behind_empty, behind_same_row, age_exceed, hit). They are a full
  re-reduce of the CAM vectors every cycle, registered: one cycle behind the
  CAM (a pop shows the popped head for one more cycle).
- BANK_PICK (`mc_cmd_arb_bank`) already consumes those records and masks the
  lag (stale mask on the winning pair). gabbro closes 100 MHz on it.
- `scoria_core` already builds SCHED_CORE = BANK_PICK on the pooled store.
- `mc_bank_head_records` HIT_FIRST (MC-034) already ranks a bank's
  candidates row-hit first: FR-FCFS inside a bank, from the CAM, registered.

So the store is an extension of `mc_bank_head_records`, not a new module.

## Design (proposed)

**Name:** the head-record CAM store (the pooled CAM store plus exact,
incrementally maintained per-bank records). Never bare "the store".

**Size parameter:** the BANK count, 4 / 8 / 16 (Micro Architect, same day:
"the 4/8/16 is the number of banks, likely a new parameter, or at least a
new use for it. The depths remain as they are. This is basically a
convenience path to the scheduler, so the most pertinent data is packaged on
a platter."). NUM_BANKS is already plumbed to the CAMs, mc_storage_plane and
mc_bank_head_records, so it is reused, not a new parameter. The pooled CAM
and NUM_ENTRIES are unchanged; the CAM stays authoritative for everything
else, the FR-FCFS row-hit lookups included. Per bank: two records and a
count, clog2(NUM_ENTRIES+1) bits (a bank may hold the whole pool).

**Per bank, in flops:** head (oldest schedulable), head2 (second oldest),
both mc_head_rec_t plus a sidecar (qos, id) in a separate vector so the
packed struct gabbro uses keeps its width; count. Records are EXACT: the
value at cycle t+1 includes every insert / pop of cycle t (no lag), so the
pick core needs no stale mask for them.

**Count:** flopped per bank in each CAM: the popcount of the CAM's valid
entries in that bank (next-state popcount, so it is exact the cycle after
an allocate / free), independent of the record rules below; the `count+1`
/ `count-1` and `count 0 / 1` terms below mean the bank's SCHEDULABLE
population the records track, not this output.

**Debug CSRs** (Micro Architect: "also expose the per-bank counts as CSR
status registers for debug, please"): read-only hw-written fields in
`scoria_csr.rdl`, 8-bit lane per bank, four banks per 32-bit register:
SCHED_BANK_CNT_RD0..n and SCHED_BANK_CNT_WR0..n (n = 16/4 - 1 = 3 at the
16-bank maximum), in a free offset range beside the SCHED_* block; banks at
or above the built NUM_BANKS read 0. Regenerated through
`bin/peakrdl_generate.py -o <regs/generated>` after deleting the generated
output, HTML and regmap included; wired in scoria_core. If the CSR block is
on another clock than the CAMs, cross them as scoria's existing status
counters cross (no unsynchronized multi-bit capture; a slightly stale
snapshot is fine). Status, not config: timed, never in the false-path set.
csr_reset_parity entries if scoria has the check; regmap / TB classes
updated; a test fills known banks and reads the counts back by register
name; the scoria HAS/MAS CSR-map markdown updated (same revision, no PDF).

**Update rules (age order only; HIT_FIRST off):**
1. Insert to bank b (a slot becomes schedulable: read at insert, write when
   its data lands): count+1; count 0 -> head <= new; count 1 -> head2 <= new
   when new is younger than head (always for reads; for writes check the
   CAM's older bit, and if older, head <= new, head2 <= head); otherwise no
   record change (the new entry is behind head2).
2. Pop of b's head (issue / commit fire): count-1; head <= head2;
   head2 <= third(b).
3. Pop of b's head2 (an FR-FCFS row-hit pick): count-1; head2 <= third(b).
4. Pop of any other entry of b: count-1 only.
5. Pop and insert on the same bank in the same cycle: rule 2/3 first, then
   rule 1 against the post-pop count; head2 <= new when the post-pop count is 1.
6. third(b) (the candidate with exactly two older candidates) comes from a
   registered per-bank head3 maintained by the existing re-reduce one cycle
   behind; it is only read on a pop, and the pop's own slot is masked out of
   it, so a stale head3 can never re-show the popped entry. A back-to-back
   pop of the same bank in consecutive cycles reads head3 refreshed by the
   first pop's cycle; the fub test drives exactly this.
7. Anything that changes candidacy without an insert / pop (the MC-037
   streak-cap block / release, a write merge) RESYNCs the affected bank from
   the re-reduce: the record shows vld 0 for that cycle (never stale, at
   worst one idle cycle per resync).

**Scheduling (Option A, recommended):** scoria runs BANK_PICK on the
head-record store for ACT / PRE / oldest column. FR-FCFS's younger row hit
comes from the CAM as a third registered per-bank record, `hit`: the oldest
schedulable entry of b on b's open row (from the registered row image),
formed one cycle ahead and re-qualified at issue (slot still valid, live row
open and equal -- the existing w_col_row_ok check). Row-hit path latency:
one cycle (registered lookup) + the issue re-check; off the critical path.
MC-037 (the plane's valid mask), read priority and the CSR knobs keep their
plane / core paths; the existing scoria tests must pass.

**Option B:** rewrite mc_cmd_arb_frfcfs's classify onto the records. Several
days; the 2,700-line core's speculative paths (TASK-044, MC-032, BUG-007)
would each need a record form.

Everything behind default-off parameters (`HEAD_EXACT`, `HEAD_HIT_REC` on
mc_bank_head_records / mc_storage_plane, set by scoria_core only); pumice,
granite and gabbro stay bit-identical.

## As built (2026-12-06)

Parameters (all default 0 / off; pumice, granite, gabbro, andesite unchanged
in behaviour -- their sources only gained empty connections for the new
output ports, which Verilator's PINMISSING makes fatal):

| block | parameter | what |
|---|---|---|
| `mc_bank_head_records` | `HEAD_EXACT` | exact records from the CAM's next-edge events (pooled store, age order only) |
| | `HEAD_HIT_REC` | `hit_o`: per-bank oldest row hit (needs `HEAD_EXACT`) |
| | `BANK_CNT` | `cnt_o`: per-bank allocated entries |
| `mc_storage_plane` | `HEAD_EXACT` / `HEAD_HIT_REC` / `BANK_CNT` | passed down; `wr/rd_hit_o`, `wr/rd_bank_cnt_o`; streak-block inputs |
| `mc_cmd_arb_bank` | `EXACT_REC` | no pop shadow (the record is already exact) |
| | `HIT_REC` | a pair whose head is no row hit (and not age-exceeded) takes the bank's oldest row hit as its candidate |
| `mc_scheduler_plane` | `HEAD_EXACT` / `HEAD_HIT_REC` | the two above; exports the MC-037 block mask and stops masking the records itself |
| `scoria_core` / `_top` / `_top_geared` | `HEAD_REC_STORE` (default 1) | the store on scoria; `SCHED_CORE` default is now `MC_SCHED_BANK_PICK` (FR-FCFS selectable, FAST_CLASSIFY kept) |

Changes against the design above, each for a reason found while building:

1. **No registered head3, no incremental record state.** The records are
   recomputed every cycle from the CAM flops: the bank's three oldest
   candidates (rank 0 / 1 / 2) are ranked combinationally (the same popcount
   reduce the lagged records registered), the post-pop pair selected with the
   popped rank skipped, then the insert dropped into the first empty record.
   Only the output register holds state, so exactness needs no invariant to be
   maintained and any unmodelled event heals the next cycle. Rule 6's lagged
   head3 and its masking are not needed.
2. **Events come from the CAM** (`mc_common_pkg::mc_store_ev_t`, `ev_o` on
   both CAMs): ins (read: allocating insert; write: last beat of a non-merge
   fill), pop (issue / commit), rsync (write merge first / last beat, and a
   merge build's out-of-age fill), alloc / free (the count). The write CAM's
   fill FIFO head carries the entry's bank / row / col on the last beat.
3. **The MC-037 streak block moved into the store** (`blk_i`, `blk_act_i`,
   `blk_chg_i` from `mc_scheduler_plane`). Masking a head downstream hid every
   entry behind it -- a batch member behind a blocked stream head could never
   be picked and the batch waited for the 1023-cycle escape. In the store a
   blocked entry is simply not a candidate; a trigger / release is the
   one-cycle resync.
4. **behind_same_row is exact**: the live set after the pop plus the
   same-cycle allocation (else it lags while the record does not and a
   same-row write admitted that cycle could be closed on).
5. **Count = allocated** (`r_valid`): writes from AW admission (data pending
   included) to eviction after the drain, reads from insert to issue. Kept
   incrementally from alloc / free; the fub test and the formal proof check
   it against the CAM's own popcount every cycle.
6. **CSRs**: `SCHED_BANK_CNT_RD0..3` (0x1B0..0x1BC), `SCHED_BANK_CNT_WR0..3`
   (0x1C0..0x1CC), 8-bit lane per bank. Same clock (aclk), no crossing; status,
   not in the false-path set.

Row-hit path latency: the oldest-row-hit record is registered (formed from
the CAM flops and the registered row image, one cycle), then the pick core's
existing fire-stage re-check (live `bank_rdwr_ready`, tCCD, turnaround) as for
the head; total one cycle plus the issue check.

## Verification plan

- fub: head / head2 / count against a reference model, random insert / pop /
  merge / block, NUM_BANKS 4 / 8 / 16 at the existing depths, back-to-back
  pops on one bank, pop of head with an insert the same cycle.
- formal (formal/mc_common/mc_bank_head_records): head is the oldest valid
  entry of its bank; count == popcount of the bank; head2 older-than all but
  head. Mutation-check each, time-boxed.
- Regressions from clean: common-ip, scoria func, pumice / gabbro / granite
  gates, scoria Genesys2 sim gate; Vivado 100 MHz under the 0.2 ns budget;
  board smoke, eight profiles at --txn-scale 4000, multigen streak-off A/B;
  compare against gabbro / LiteDRAM at 100 MHz; LUT / FF against the 80 MHz
  build.

## Log

- 2026-12-06: filed; existing pieces surveyed; design above. No RTL yet.
- 2026-12-06: count clarified (Micro Architect): "for each bank output, have
  the total number of entries valid in the cam for that bank." A flopped
  output per bank in BOTH the rd and wr CAMs, width clog2(NUM_ENTRIES+1),
  0..NUM_ENTRIES -- the bank's valid-entry popcount, not capped at 2 and not
  the number of valid head records; every test checks it against a popcount
  reference. Open point for the write CAM: "valid" read as the CAM's entry
  valid (allocated, pending included) unless the Micro Architect means
  schedulable (sch_valid); the record's vld stays schedulable either way.
- 2026-12-06: debug CSRs added to scope (per-bank counts, rd and wr).
- 2026-12-06: corrected -- 4/8/16 is the bank count (NUM_BANKS, already
  plumbed), not the pool size; depths unchanged.
- 2026-12-06: the Micro Architect said go (Option A, FAST_CLASSIFY kept).
  Built as "As built" above. Verification:
  - store macro test `common-ip/dv/tests/macro/test_mc_head_rec_store.py`
    (7 cells: banks 4 / 8 / 16 x entries 8 / 16, merges off / on): head, head2,
    hit record and both counts checked against the CAM's own flops every
    cycle; random insert / pop / merge, back-to-back pops on one bank, pop and
    insert on one bank in one cycle, streak block / release. 12 RTL mutants
    and 2 CAM-event mutants all killed.
  - formal `formal/mc_common/mc_head_rec_store` (read CAM + records, 4 entries,
    2 banks): HEAD, HEAD2, BEMPTY, COUNT, HIT proved unbounded (abc pdr, 3 s),
    covers reached; six mutants each fail the property they target.
  - `formal/mc_common/mc_cmd_arb_bank` `equiv` (new params at 0 vs the gold
    copy): PASS. FAST_CLASSIFY's equiv not re-run (classify untouched).
  - CSRs regenerated from clean (`bin/peakrdl_generate.py -o regs/generated`,
    HTML and regmap); scoria has no csr_reset_parity manifest (the new fields
    are read-only anyway). By-name readback: Genesys2 sim cell `bank_cnt`
    (quiescing restart holds demand; write lanes fill bank 5, read lanes bank
    2, stable, zero before / after) and on the board mid-run.
  - regressions from clean: common-ip fub 137 / macro 55 + 6 xfail (the area
    had no Makefile; four-line Makefiles added); scoria func fub 78 + 1 skip,
    macro 12, top 16; pumice gate 300 passed, 6 skipped; gabbro gate 5;
    granite gate 21, 5 skipped, 1 xfail.
  - Vivado 100 MHz, 0.2 ns budget: AltSpreadLogic_high WNS +0.319 / WHS
    +0.046, ExtraTimingOpt +0.536 / +0.046; u_ctrl 27,854 LUT / 11,175 FF
    (-992 / -888 against FAST_CLASSIFY).
  - board (`scoria_ddr3_100mhz_hrcam_2026-12-06.bit`): 0xD4, levelled cdly 15,
    smoke 18,496 beats clean, eight profiles `sku100hr` 193 records clean.
    Defaults geomean: 0.95 / 0.96 gabbro, 1.76 / 1.74 LiteDRAM, 1.09 / 1.09
    scoria FR-FCFS (multigen 3.43x; every 0.94, windows 0.76, concurrent
    0.82). Outside defaults BANK_PICK's close_page (0.15x) / bank_interleave
    (0.60x) against FR-FCFS, parity with gabbro. Details:
    `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/results/assessment_scoria_sku80_2026-12-06.md`.
  - open: windows / concurrent loss not yet traced; scoria's BANK_PICK
    close-page knob defaults; FR-FCFS on the records (Option B) not built.

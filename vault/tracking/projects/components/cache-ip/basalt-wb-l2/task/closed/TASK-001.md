# TASK-001: basalt v1 -- the memory-side write-back L2 per the D rulings, measured against onyx without it

**Priority:** P2
**Status:** closed (2026-12-18): PRD criteria 1-6 hold; ISSUE-001, the last open item, closed 2026-12-18 (criterion 3's time bounds proven)
**Owner:** TBD

Filed 2026-12-02 when the Micro Architect said "continue" after the PRD's D1-D12
were decided (v0.4, 2026-12-01) and the design was audited against
Chinnakonda. onyx TASK-001 is closed, and basalt is the family plan's next
IP.

## What v1 is

An AXI4 slave below onyx's coherency point and an AXI4 master toward
memory (D1). It holds Valid / Dirty only, with transient state in the
owners (D2). It is non-inclusive (D3), 128 KiB / 8 ways / 64 B by
default (D4), one bank (D5), and non-blocking with `MSHR_COUNT` entries
(D6). It is write-back, allocates on the outer attributes, and completes
Device accesses at the end point (D7). Replacement is `l1_repl` (D8),
observation is exact counters plus MonBus taps (D9), and transparency is
checked against memory itself (D10). Two rigs (D11): the Genesys2
reference rig with a latency stage, and the Nexys A7 with granite.

## Steps

1. **RTL core and the standalone transparency test.** Done 2026-12-02;
   details below.
2. **The D9 observer.** `basalt_monlite` behind `USE_MONITOR`, tallied by
   `monbus_tally_axil`; `test_basalt_counters` checks every counter and
   MonBus class against a model count. Done 2026-12-02 (below).
3. **Golden-model parity** (PRD criterion 2). `test_basalt_parity`: a
   single request stream at `MSHR_COUNT = 1` against cache_sim, under
   LRU, FIFO and RANDOM. Done 2026-12-02 (below).
4. **Formal** (criterion 3). `formal/basalt/basalt_top` at the tiny
   geometry, with the MAS 5.2 properties, each with a mutant. Every run is
   time-boxed, and the full suite runs once at the end. Done 2026-12-02
   (below); the time bounds are open as ISSUE-001.
5. **System transparency** (criterion 4). onyx's pair-rig grid with
   basalt on onyx's memory port, unchanged. Done 2026-12-02 (below).
6. **Rig (a)** (criteria 4 and 5). The Genesys2 reference rig: an AXI
   latency stage (rig collateral), a new `REF_CACHE_SEL` with onyx SEL 4
   plus basalt, and the sweeps against SEL 4 without basalt at the same
   latency, including the latency sweep.
7. **Rig (b)**. The Nexys A7 with granite (DDR2, 75 MHz) behind basalt.
8. **Cost** (criterion 6). LUT / FF / LUTRAM / BRAM and WNS, with and
   without the observers, in each rig and out of context.

Done when PRD criteria 1-6 hold.

## Step 1 (2026-12-02)

RTL is under `projects/components/cache-ip/basalt-wb-l2/rtl/`:

- `basalt_pkg`: classes, verdicts, burst-shape helpers.
- `basalt_tag_array`: one block RAM per way.
- `basalt_rtab`: AR skid, read table, per-read line buffers, hit engine,
  R pick.
- `basalt_ctrl`: pick, lookup and verdict, MSHRs, write slot, read slot,
  memory AR and R, the array write port.
- `basalt_victim`: victim buffer and the master write sequencer.
- `basalt_counters`.
- `basalt_top`, which also instantiates `l1_data_array` (`SYNC_READ`),
  `l1_repl`, and the house `axi4_master_rd` / `axi4_master_wr`.

Filelists are registered as area `basalt` (`BASALT_ROOT`) in
`bin/filelists.toml`, `bin/filelist_registry.py`,
`bin/TBClasses/shared/filelist_utils.py` and `make/formal_flat.mk`. No
common-ip file changed (D12).

**The test:** `dv/tests/test_basalt_top.py` with
`dv/tbclasses/basalt_top_tb.py`.

- RDS-DV AXI4 master BFMs drive the slave port. RDS-DV slave BFMs with a
  MemoryModel answer the master port, out of order and with R
  interleaved.
- A byte shadow is updated at each `BRESP`. Each read beat is checked
  against the set of values it may legally return: the shadow at issue,
  plus every write in flight with it.
- At the end, every touched line is read back exactly, and the counters
  are conserved (every read gets exactly one non-WAIT verdict, and so
  does every write).
- Traffic: whole-line INCR and WRAP8, partial and WRAP2/4 under every
  modifiable AxCACHE, Device bursts crossing lines, narrow, FIXED and
  line-crossing bursts.
- The hot set is 2 x WAYS lines in each of four sets, so every geometry
  evicts. Four readers share three IDs (T3 stall), alongside two writers.

**Found by the first FUNC run:** a hang. The R pick held one read until
its last beat. A fill's beats could sit in memory's R channel behind a
pass-through read longer than 8 beats, whose ring was full and waiting
for that same pick. The fix: the R pick stays with a read only while its
next beat is in, so reads on different IDs interleave (AXI4 allows it).
The five failing cells, rerun with their recorded seeds, pass.

**Results** (`make clean-all && make run-all-*-parallel`):

- GATE 1/1.
- FUNC 6/6, about 45k byte checks per cell, 0 reruns.
- FULL 114/114 (geometry {2 KB/2, 32 KB/4, 128 KB/8} x MSHR {1, 2, 8,
  16} x VICTIM {1, 2, 4} x {LRU, FIFO, RANDOM}, stress), 0 reruns:
  19,836,345 byte checks, 0 mismatches. Every cell's read-back and
  counter conservation passed. Summed over the cells: 16,579 line write
  hits, 63,422 walk evictions, 7,437 MSHR-full waits, 4,904 victim-full
  waits, 696 replacement fallbacks.
- The first FULL run also found a testbench bug: two equal in-flight
  records removed each other (`list.remove` matches by value), which
  failed 2 cells. It is fixed, and the FULL above is a clean rerun.

**The design changed while it was built**, keeping every invariant. The
MAS is reconciled to the RTL at the same revision (0.1, unreleased book);
its revision row lists the changes:

- Bursts are not split. A full-width burst inside one line is looked up
  once. Everything else (Device, narrow, FIXED, line-crossing) takes a
  slot that owns its whole line range, walks the lines evicting held
  copies, and then goes to memory whole.
- One lookup every two cycles, so there is no set-conflict squash.
- The read table is the park list and the ID-order table, and gives each
  read its own line buffers, so every fill is forwarded. The MAS 0.1
  install-then-replay and error hit-job paths are gone.
- Writes take the write slot, not an MSHR.
- An allocation writes its tag at the verdict, owned, so no install write
  is needed.
- The victim way is `l1_repl`'s, with no invalid-way preference (as
  amber, for parity). A way stays reserved while its victim is copied
  out; review found that a walk's eviction could otherwise be overwritten
  by a fill into the freed way.
- Master IDs are entry indices.
- The tag array is a plain block RAM per way: `sdpram_core`, which the
  MAS named, is an AXI slave.

**Recorded v1 limits:**

- A pass-through read longer than 8 beats (Device and odd shapes only)
  can hold memory's R channel while its 8-beat ring waits on upstream R.
- A write to such a read's line waits for it.
- A pass-through write holds the master write side for its upstream W
  beats.

## Step 2 (2026-12-02)

`basalt_monlite` is onyx_monlite's idiom: registered taps, two-deep
holders per class, round-robin drain, a 16-deep output queue, and
drop-and-count with the amber drop report. It has 11 classes, codes
0x30-0x3A, agent 0x00A4, the ocelus enable and mask layers, and an
address window on the event's line. `basalt_top` gains the MonBus and
`mon_cfg_*` ports. With `USE_MONITOR = 0` the observer is tied off and
the counters stay.

**Checks:**

- `test_basalt_top` now drives the MonBus with a random ready (30% at
  stress). Every class must equal its counter, net of the drop reports;
  MAS 4.1 gives the identities. Two FUNC cells starve the MonBus:
  - At 15% ready, the observer drops packets and reports exactly that
    many (162 on the probe seed).
  - At 2% ready, drops pass the 8-bit count's saturating ceiling, so the
    check is that the shortfall is at least the reported total.
- `test_basalt_counters` runs a directed 14-step sequence at the 16-set
  geometry, `USE_MONITOR` 1 and 0, and checks every counter delta and
  MonBus packet per step. It includes an errored fill: SLVERR is
  returned to the read once, the line is not installed, and the next
  read re-fetches the line with the right bytes. That is the first
  simulation of the error path.
- Two mutants are killed: swapping the LINE / PART write-hit taps, and
  dropping the errored fill's invalidation.

**Not simulated:** the drain-error path (`VICT_ERR`). The RDS-DV write
slave cannot answer a write with an error (its `resp_override` is
read-only), so this is left to step 4's formal proof.

**Found by the area FULL: a testbench limit, not a hang in basalt.** The
GAXI channel drivers give up on ready after 1000 cycles. On timeout they
drop the beat or the AW and carry on. Under the stress profile basalt
legitimately held AWREADY low for more than 1000 cycles: one upstream
write is accepted at a time, and the previous write was waiting on an
owner. The BFM then paired a burst's W beats with the wrong AW. A new
W-stream checker caught it: WLAST arrived on beat 7 of an 8-beat burst.
The fix sets the channel timeouts to the transactions' 400k cycles.

**Open question:** a single upstream write can wait more than 1000
cycles under that profile, behind slow upstream R with long Device
reads. Step 4's write-response bound has to state it, and the rig
sweeps measure it on real traffic.

**Results** (area FULL from `make clean-all`):

- 118/118, 0 reruns, 0 channel timeouts.
- `test_basalt_top`: 116 cells, 19,902,889 byte checks, 0 mismatches.
- MonBus checks:
  - 114 cells exact with no drops.
  - The 15% cell: 215 dropped, 215 reported.
  - The 2% cell: 1,957 short, 255 reported (saturated, as designed).
- `test_basalt_counters`: 807 and 808 checks, 0 mismatches.

## Step 3 (2026-12-02)

`test_basalt_parity` replays a committed cache_sim trace (common-ip
`dv/traces/`, word addresses x 4) as one serial stream of whole-line
write-back reads at `MSHR_COUNT = 1`. The pytest wrapper runs the JS
golden through common-ip's `cache_sim_harness`, and the TB requires:

- `cnt_rd_hit` and `cnt_rd_miss` exactly equal to cache_sim's hits and
  misses;
- zero replacement fallbacks and zero pass-throughs;
- every read's bytes still matching the shadow.

RANDOM uses the recorded LFSR extension, as amber and jet do.

No RTL change was needed. The victim way is `l1_repl`'s with no
invalid-way preference (step 1), which is what makes the counts line up.
The three policies give different counts on walk_16k, so the cells
discriminate between them. A mutant that drops the LRU update on hits
(`repl_hit` = 0) is killed: walk_16k LRU gives 14,615 hits against
cache_sim's 14,593.

The parity gap with `MSHR_COUNT > 1` (PRD criterion 2: concurrent misses
diverting from `l1_repl`'s choice) is counted by `cnt_repl_fallback` in
the `test_basalt_top` grid, not measured against a trace.

**Results:** area FULL from `make clean-all`, 165/165, 0 reruns, 0
channel timeouts:

- `test_basalt_parity`: 47 cells (FUNC 8, FULL 39), 920,544 trace
  accesses. Every cell matched cache_sim exactly; the golden totals
  were 587,176 hits and 333,368 misses.
- `test_basalt_top`: 116 cells, 19,875,907 byte checks, 0 mismatches.
- `test_basalt_counters`: both cells clean.

## Step 4 (2026-12-02)

`formal/basalt/basalt_top`: SymbiYosys over the house sv2v flat of
`basalt_top.f` at `CACHE_KB 2` / `WAYS 2` (16 sets), `MSHR_COUNT 2`,
`VICTIM_DEPTH 1`, `RD_INFLIGHT 3`, `SLOT_PICK_T 2`, `AXI_ID_WIDTH 2`,
`USE_MONITOR 0`. No RTL changed. MAS Chapter 5.2 has the environment, the
31 properties, the results and the mutants; this is the record.

**Harness.**
- One symbolic tracked byte `A`, with three shadows of it: memory's byte,
  the byte an upstream read must return, and a ghost of `A`'s line in the
  tag array built from the tag write port.
- Legal AXI4 on both sides, every burst inside A's set and the next one
  (8 lines), `AxLEN <= 7`. Errors are allowed on memory R and B.
- Internals are reached through yosys `expose` after a `flatten`.
- The proof tasks start warm: the tag sweep is done and the tags are
  invalid. An `init` task proves the real sweep leaves exactly that, and
  `prove_cold` / `cover_cold` run the real reset.

**Found while bringing it up**, none a basalt defect. Each was traced
before the property was restated:
- **T5 as "one owner of any kind" is false by design.** A TAKE_EP range is
  a claim taken before the walk, and an MSHR can sit inside it; the walk
  then waits on it. Restated as exclusivity among MSHRs and the victim
  entry, the two slots' ranges never overlapping, and an allocation
  starting only with no owner. `ap_dev_endpoint` holds the memory end.
- **A harness bug.** The line range of a FIXED burst counted every beat,
  not one beat's bytes.
- **`m_axi_rready` is the R skid's, not the controller's.** The skid
  releases a cycle after the write slot does, so `ap_mem_r_why` is stated
  behind the skid, and the port keeps the 8-cycle bound.
- **The first drain answered by memory is at step 44** (cover), so a
  40-deep check of `ap_vict_err` never fired, and its mutant survived. It
  now has its own task at depth 52.

**Depth.** One BMC of everything reached step 19 in 8 minutes, then needed
11 minutes for the next step. A task per property group, each holding its
asserts to an exact count, gets much further; the cover steps above say
how deep each property has to go.

**Results.** One sby invocation of all 15 tasks, 3-hour budget each, and
no assertion failed:

| Task | Result |
|---|---|
| `init` | PASS, depth 22 |
| `p_memr`, `p_park`, `p_t5` | PASS, depth 40 |
| `p_verr` | PASS, depth 52 |
| `p_t2` | clean through step 34 |
| `p_t1_deep` | clean through step 27 |
| `p_fence` | clean through step 27 |
| `p_proto` | clean through step 26 |
| `p_t3` | clean through step 26 |
| `p_dev` | clean through step 24 |
| `p_t1` | clean through step 21 |
| `prove_cold` | clean through step 35, 16 steps past the sweep |
| `cover` | 23/23 covers |
| `cover_cold` | 19/23 (the four deepest are past depth 40 with the sweep) |

The `.sby` header records each task's time and exit code.

**Mutants.** Each mutant edits a scratch copy of the flat, never the RTL
tree, and keeps only its target property. All 31 properties have a killed
mutant (MAS Table 5.4):
- Most die in the full environment, between steps 4 and 46.
- Three long-setup mutants were killed in `p_t1_deep`'s narrower
  environment:
  - the fence ignored (`ap_fence`, step 28);
  - the victim freed at copy (`ap_t2_dirty`, step 35);
  - a walk passing a dirty line (`ap_dev_endpoint`, step 30).
- Not killed in budget, though each property has another mutant that was
  killed:
  - an array merge ignoring strobes (`ap_t1_read`; it needs a fill, a
    partial write hit and a read, and reached step 26 in 90 minutes);
  - the write port's priority counter removed (`ap_mem_r_free`). This one
    is equivalent: one write piece is at most 8 beats, which the bound
    already allows.

**Open: ISSUE-001.** PRD criterion 3 also asks for the MSHR, victim and
write-response time bounds. They need fairness on memory and on upstream W
(a pass write holds the victim sequencer for its W beats), and the path
they bound is longer than BMC reaches here. Step 4 proves the overtake
bound and the memory-R side of T6, and leaves those three open.

Handbook: [[formal]] gained the lessons for a cache-sized DUT.

## Step 4 addendum: the full environment (2026-12-02)

The first run held every burst to two sets and `AxLEN` to 7. The Micro Architect
asked why, since we control the environment. The narrowing was a
solver-time guess that was never measured. The rerun on the full space
(all 4 KB, `AxLEN` up to 15, 16-beat WRAP) reached the same depths within
two steps:

| Task | Clean through |
|---|---|
| `p_t2` | 32 |
| `p_fence` | 28 |
| `p_t1_deep` | 25 |
| `p_t3` | 25 |
| `p_proto` | 24 |
| `p_dev` | 24 |
| `p_t1` | 21 |
| `prove_cold` | 35 |

`init`, `p_park`, `p_t5` and `p_verr` passed again at full depth, and the
cover reached 24/24.

It also found what the window hid. `ap_mem_r_free` failed at step 36: a
fill beat waited behind the tail of a 16-beat pass read held in the R
skid by a stalled upstream. That is the recorded v1 limit; the harness's
window for it ended at memory's last beat, not when the read's last beat
leaves the skid. With the window fixed, `p_memr` passes to depth 40, and
`cp_long_pass_hold` shows the limit. The mutants were not rerun: each was
killed in the window environment, a sound sub-environment of the full one.

## Step 5 (2026-12-02)

`dv/tests/test_basalt_onyx_rig.py` builds onyx's pair rig with basalt on
onyx's memory port and runs OnyxPairRigTB's scenarios and soak through a
small subclass, `dv/tbclasses/basalt_onyx_rig_tb.py`.

**What changed outside basalt:**
- **onyx's rig harness** (`onyx-ace-ccu/dv/tb/onyx_pair_rig_tb.sv`) gained
  `L2_SEL` and the basalt knobs. With `L2_SEL = 0` (every onyx cell) a
  generate block joins onyx's port straight to the sdpram.
- **The jet-prime pair-rig TB's memory backdoor** now goes through
  `_mem_peek_line` / `_mem_poke_line`. Initial content, each drain's
  payload, scenario (a)'s poisoned line and the quiescent audit all read
  the sdpram directly, which assumes the sdpram is memory's point of
  coherence. With basalt below onyx it isn't: a written line can sit
  dirty in basalt's array or victim entry. `BasaltOnyxRigTB` overrides the
  two methods to read through basalt's tags, data array and victim entry.
  Every scoreboard runs unchanged, so "unchanged" in the plan holds for
  the checks, not the backdoor.
- **onyx's TB, `_io_settle`.** It waited a fixed 16 cycles after an IO
  transaction before counting it. Onyx frees an IO read's slot only after
  its dropped memory read finishes, and with basalt below that read can
  be a miss behind evictions. Replaying the failing seed showed the slot
  free 22 cycles after the IO's last beat. `_io_settle` now waits, bounded
  and scored, for the IO transaction to leave onyx's table.

**Found: jet-prime BUG-006, a coherence bug.** Cell
`s016w2_l1m16v4r2_tiny_full`, seed 47307, had 17 mismatches. A stale
claimed tag of a line in a lower way hid the line's live copy from a
snoop, so the cache kept it in S beside a peer's unique copy.
- It needs the line's re-miss to fill before the miss that evicted it.
  basalt completes fills out of order; the sdpram never did.
- The same seed without basalt passes.
- Fixed in `jet_prime_control.sv`: both hit decodes skip claimed ways.
  The fix also goes into the control's formal harness and jet-prime
  delta 06.
- The same latent rule is in jet, filed as jet-mesi-l1 BUG-009.

**Seen: onyx ISSUE-004.** onyx sends its PassDirty absorptions to memory
as Device (AWCACHE 0000). basalt therefore evicts its copy and passes
each one through: correct, but a cost to the measured claim (step 6).

**Results**, area FULL from `make clean-all` after the fix:

| Area | Result |
|---|---|
| basalt | 199/199, 0 reruns. The 34 rig cells: 11,546,194 checks, 0 mismatches; basalt served 30,120 read hits and 135,721 misses across them |
| onyx | 75/75 |
| jet-prime | 155/155 |

## Step 6, first run (2026-12-03)

**Rig (a) collateral** (`projects/fpga-systems/Genesys2/cache-ip/ref`):
- `rtl/ref_mem_lat.sv`, the programmable read latency (D11): an AR delay
  line in front of the block RAM, built in SEL 4 to 6. Each read waits
  `max(MEM_LAT, 1)` cycles, pipelined, so the latency costs no read
  bandwidth. R, AW, W and B are not delayed.
- `REF_CACHE_SEL 6`: SEL 4 with `basalt_top` (128 KiB, 8 ways, MSHR 8,
  VICTIM 2, `USE_MONITOR 0`) between onyx's memory port and the latency
  stage. Flow `ref_onyxl2_bringup`.
- Harness CSRs: `MEM_LAT` (0x068), `MEM_CNT_RD` / `MEM_CNT_WR` (0x06C /
  0x070, AR and AW handshakes at the memory in every selection),
  `L2_CNT_SEL` / `L2_CNT` (0x074 / 0x078, basalt's sixteen counters).
- Host: `jet_perf_sweep.py --mem-lat`; each `ref-onyx` row records the
  latency, the memory counts and basalt's counters. `bin/l2_compare.py`
  prints the criterion 4 and 5 tables.
- `test_ref_harness_axil.py`: `mem_lat_test`, and SEL 6 as cell `onyxl2`.
  It checks the CRC at three latencies, the memory counts against basalt's
  own, and a warm pass hitting in basalt. Rig FULL from `make clean-all`:
  30/30, 0 reruns.

**Build:**

| Selection | LUTs | FFs | BRAM tiles | WNS at 100 MHz |
|---|---|---|---|---|
| SEL 6 | 37,682 | 31,282 | 228 | +0.141 ns |

**Board, build `l2a`** (`results/perf_sweep_{onyx,onyxl2}_l2a_*`): SEL 4
and SEL 6 at `MEM_LAT` 0, 16, 32, 64 and 128. Each build ran the same
sequence: init and smoke, the single-core sweep at every latency, the dual
sweep at every latency, the hot set at every latency, then io. All 36 steps
returned rc 0.
- **Criterion 4.**
  - Every row of both builds has 0 errors and 0 UNEXPECTED.
  - All 275 single-core rows have the same response CRC with and without
    basalt.
  - On the dual `disjoint64k_we64` rows, ci1's CRC is identical across
    every latency and both builds. ci0's CRC differs, but it already
    differs within SEL 4 from one latency or depth to the next: ci0's
    region (0-64 KB) was last written by both cores in the earlier shared
    rows and the smoke, so its content depends on timing.
  - A comparable ci0 needs the row run straight after init. That is
    queued for the next run.
- **Single core.** basalt wins wherever the working set misses the L1.
  - Ratio of cycles per transaction, SEL 6 / SEL 4, at depth 1 on
    r64k_we64: 1.105 at latency 0; 0.675 at 16; 0.482 at 32; 0.307 at
    64; 0.177 at 128.
  - Break-even is 3 to 9 cycles of memory latency.
  - Resident rows are unchanged (1.000).
  - basalt's read hit rate is 92-100%.
  - At depth 1 there are no memory writes and almost no memory reads,
    against 10,000-15,000 reads without basalt.
- **Dual and the hot set.** basalt loses on the write-heavy shared rows:
  r64k_we255 1.8 to 2.2 at latency 0, still 1.5 to 3.3 at 128; hot16_we179
  1.5 to 2.2 at latency 0.
- **The cause is onyx BUG-009, not basalt.** In every SEL 6 row, basalt's
  `pass_wr` and `evict_dev` equal onyx's `absorb` count. Each absorption
  is a Device write: basalt evicts its copy and passes the write through,
  and the next read of the line misses basalt. On r4k_we255 at depth 1,
  read misses (18,684) roughly equal absorptions (18,733).
- onyx ISSUE-004 (filed in step 5) duplicates BUG-009. BUG-009's own fix
  direction says to land it with the first rig that observes it, which
  is this one.

## Step 6, second run: done (2026-12-03)

**onyx BUG-009 fixed.** An absorption now carries `AWCACHE 4'b1111` and
the requester's AWPROT. onyx ISSUE-004 closed as its duplicate.
- **Regressions**, FULL from `make clean-all`: onyx 75/75, basalt 199/199,
  rig 30/30, 0 reruns.
- **Formal.** The six onyx flats differ only in the two output
  assignments, which no property reads, so the earlier results carry over.
  Cover rerun as a check: PASS, 32/32.

**Board, build `l2b`.** Both bitstreams were rebuilt and the same sequence
run, with one addition: right after programming, `init` alone and then the
disjoint row at latency 0 and 128 (sweep kind `dfirst`). All 42 steps
returned rc 0.

| Selection | LUTs | FFs | BRAM tiles | WNS at 100 MHz |
|---|---|---|---|---|
| SEL 4 | 31,330 | 27,379 | 160 | +0.721 ns |
| SEL 6 | 37,630 | 31,285 | 228 | +0.201 ns |

These are rig totals, with basalt's observer off. The cost criterion
(with and without observers, OOC, with the 0.2 ns budget) is step 8.

**Criterion 4 holds.**
- Every row of both builds has 0 errors and 0 UNEXPECTED: 575 rows each,
  plus the 10 dfirst rows.
- All 275 single-core rows have equal response CRCs with and without
  basalt.
- The `disjoint64k_we64` row run straight after init matches on both
  injectors at both latencies.
- In the full dual sweep, ci0's half of the row reads a region the shared
  rows wrote in timing order, which is why l2a differed. SEL 4 alone
  differs there between latencies.

**Criterion 5, measured.** Values are cycles per transaction, SEL 6 / SEL 4,
at `MEM_LAT` 0 / 16 / 32 / 64 / 128 (`ref/bin/l2_compare.py --bin l2b`):

| Row | Depth | 0 | 16 | 32 | 64 | 128 | Break-even |
|---|---|---|---|---|---|---|---|
| single r64k_we64 | 1 | 1.081 | 0.675 | 0.482 | 0.307 | 0.177 | 3 |
| single r128k_we64 | 1 | 1.118 | 0.659 | 0.464 | 0.291 | 0.167 | 4 |
| single r64k_we64 | 16 | 1.062 | 0.933 | 0.820 | 0.632 | 0.389 | 8 |
| single r64k_we255 | 16 | 1.514 | 1.498 | 1.460 | 1.307 | 0.895 | 112 |
| dual r64k_we64 | 1 | 1.054 | 0.737 | 0.551 | 0.366 | 0.218 | 3 |
| dual r64k_we255 | 1 | 1.370 | 1.164 | 0.978 | 0.743 | 0.497 | 30 |
| dual r64k_we255 | 16 | 1.669 | 1.675 | 1.680 | 1.670 | 1.613 | > 128 |
| dual r4k_we255 | 16 | 0.745 | 0.736 | 0.751 | 0.747 | 0.690 | <= 0 |
| hot16_we179 | 1 | 1.167 | 0.976 | 0.802 | 0.575 | 0.360 | 14 |
| hot16_we179 | 16 | 1.576 | 1.571 | 1.526 | 1.290 | 0.829 | 104 |

- **Rows that fit in the L1:** 1.000 at every latency.
- **basalt's read hit rate:** 93-100% on the rows that leave the L1. On
  the hot set it is 100%, and memory sees 0 reads and 0 writes, against
  about 25,000 and 20,000 without basalt.
- **Hit latency added at depth 1:** +2.0 cycles per onyx transaction at
  latency 0, against the block RAM (single sweep; sim also gives 2.0). At
  latency L basalt saves about L - 3 cycles per transaction.
- **Break-even** (the memory latency where SEL 6 matches SEL 4):
  - 2 to 8 cycles for single-core and dual read-dominated rows;
  - 14 to 30 for the hot set and r64k_we255 at depth 1;
  - above 128 for write-heavy rows at depths 4 to 16, which is
    basalt ISSUE-002.
- **The write-hit cost.** With memory close, the write-heavy rows cost up
  to 1.67x although basalt serves them without memory traffic.
  - The likely cause is basalt's write-hit turnaround, behind onyx's
    one-write-at-a-time port. It is not measured yet.
  - Filed as basalt ISSUE-002, with the next measurement named there.

Results: `ref/results/perf_sweep_{onyx,onyxl2}_l2b_*`, and dated
bitstreams `ref_{onyx,onyxl2}_l2b_2026-12-03.bit`.

## Step 7, rig (b): built, blocked on ISSUE-003 (2026-12-03)

**The shape changed from the plan.** The plan was the onyx pair on granite, but
the reference harness and granite together synthesize at 75,724 LUTs. The
XC7A100T has 63,400; even with granite's engines cut to one generator per
direction it was 67,488. The Micro Architect chose granite's own characterization
engines as the traffic instead:

- basalt sits between the engines and granite's controller;
- the bypass is in the same bitstream (client `CTRL.l2_en`), so both sides of
  the comparison run on one placement;
- criterion 5's rig (b) table is therefore over granite's engine rows, not the
  onyx sweep rows;
- no Ocelus: basalt keeps its exact counters, and Ocelus comes only if needed,
  in its own build tested the stream way (Micro Architect).

**Where it lives.** The area is `projects/fpga-systems/NexysA7/cache-ip/basalt`,
in the house layout. In granite's area there are default-off hooks (Micro Architect's
choice):

- `EXT_AXI`, an insertion point in `granite_char_macro` and
  `granite_char_harness`;
- `GRANITE_EXT_CLIENT` in `granite_char_top`, which builds `granite_ext_client`
  and gives it the bridge's spare `obs_apb` window;
- `-quiet` false paths for the client's configuration fields in granite's XDC.

The default granite top lints clean, and granite's framework gate regression
is unchanged: 223 passed, 2 skipped, 2 xfailed, exit 0.

**Host.** The runner `bin/run_basalt_ab.py` runs granite's sequences and this
area's:

- `basalt_regs`: the house register walk over a hand-authored regmap, first;
- `basalt_ab`, which requires `init`. Each row goes through basalt (write,
  read twice, flush with a Device read pass whose CRC checks the drained data),
  then through the bypass.

**Results so far:**

- **Lint.** `make lint` in `build-granite`: 0 warnings, 0 errors (WIDTH and
  MULTIDRIVEN not waived).
- **Sim.** `test_basalt_granite` runs the board's sequences over the sim UART.
  Gate passes from clean, 0 reruns, on the 16 KB rows at depths 1 and 8:
  - writes allocate (256);
  - both read passes hit (512, 0 memory reads);
  - the flush evicts 256 dirty lines and its CRC matches.

  One deviation, with its reason in the test: granite's bring-up there is its
  UART cosim's, not its board `init`. That `init` programs a JEDEC set the DFI
  model does not run (a "stray data beat"); granite has no sequence cosim of
  its own.
- **Build.** The first build fits: 45,240 LUTs, 70 BRAM tiles. It misses timing
  by 2.185 ns under the 0.2 ns budget. 1,949 of 1,955 failing endpoints are
  basalt's single-cycle lookup verdict with its LRU update, and the response
  table's ordering: 14-20 levels, about 75% routing. Filed as ISSUE-003 (P1:
  criterion 6 and rig (b) wait on it). Evidence:
  `NexysA7/cache-ip/basalt/build-granite/results/timing_2026-12-03_first_build/`.
- **Board.** Nothing has run on the board: a bitstream that misses timing does
  not measure anything.

## Step 7, rig (b): ISSUE-003 fixed, measured on the board (2026-12-03)

**The RTL fix (ISSUE-003).** It is three changes, and the result is a
three-cycle lookup plus a two-stage R path:

- **The compare cycle.** The lookup's compare cycle registers only values that
  cannot change before the verdict: hit, hit way and dirty, the per-way
  valid/dirty/tag vectors, the LRU victim, the class, and lo/hi. Owners,
  reservations and free resources stay live in the verdict cycle. A
  registered owner view was tried and rejected: it is stale-conservative and
  made worse decisions (seed 42150: 43 fallbacks against 18, mshr_full 541
  against 452), and it hung past the 1000-cycle bounds.
- **The LRU update.** It is registered and applied a cycle after the verdict.
- **The R path.** The pick and the buffer read are now two stages. The pick
  registers the entry and word; the next cycle reads the buffer into the R
  skid. An entry frees when its last beat leaves that read stage, and the
  pass ring's space check counts a beat that is still in it.

**Two bugs found on the way, neither in basalt:**

- **The RDS-DV GAXIMaster dropped VALID after 1000 cycles without READY**
  (seed 51179). onyx had already granted the slot and waited forever. The
  master now holds VALID and logs once (RDS-DV repo, Micro Architect's choice).
- **The onyx pair rig's quiescence check was too narrow** (seed 52335). It
  now also waits for onyx's debug, IO and response-queue state.

**Rig (b) needed a client change.** With an AXI ID per burst, a flush's Device
reads return before the victim drains they started get their BRESP. The
client's switch to the bypass then cut a drain off. The selection is now a
request, applied when both ports are quiet, and `STATUS.l2_active` shows
it. The host's pass checks are now BRESP for writes and the CRC for reads.
The read engines' per-beat check assumes in-order data, and basalt may
return different IDs out of order, as AXI allows; those beats are recorded,
not judged (29,080 and 50,880 on the two over-capacity depth-16 counter
rows, with every CRC exact).

**Verification:**

| Check | Result |
|---|---|
| basalt FULL, from clean | 199/199, 0 reruns |
| onyx FULL (testbench widened) | 75/75, 0 reruns |
| rig (b) gate sim, both ID modes | 1/1, 0 reruns |
| rig (b) `make lint` (declaration order included) | 0 errors |
| formal, the touched properties (flat md5 c0f33364), 90 min box | p_memr, p_t5 PASS depth 40; p_proto clean through 24, p_t1 through 22, p_t3 through 26 (the recorded 3 h suite: 24, 21, 25) |
| formal, the full suite once (flat c0f33364, 3 h per task) | no property failed; init, p_park, p_memr, p_t5 PASS 40, p_verr PASS 52; p_t2 clean through 34, p_fence 29, p_t1_deep 28, p_t3 27, p_proto 25, p_dev 28, p_t1 23, prove_cold 38 (each 1-4 deeper than 2026-12-02); cover 24/24 (deepest cp_vict_err 45); cover_cold 18/24, cp_vpend now past the cold depth |

: Step 7 verification

**Timing**, three placements of the final RTL under the 0.2 ns uncertainty
(`results/budget_2026-12-03_s2/`):

| Placement | WNS | Failing endpoints | LUTs |
|---|---|---|---|
| AltSpreadLogic_high (the flow default; the board bitstream) | +0.240 ns | 0 | 45,060 |
| ExtraTimingOpt | +0.340 ns | 0 | 45,060 |
| Explore | +0.102 ns | 0 | 45,053 |

: Rig (b) timing band, final RTL

That is a band of +0.10 to +0.34 ns. The worst path is the lookup's pick into
the tag RAM address. Before the R stage, the same three placements gave +0.005
to +0.052 ns, and one rebuild missed by 0.066 ns in the response table's read
cone. That cone is what the R stage removed.

**Board** (`basalt_granite_2026-12-03b.bit`, md5 d12c9cee). The smoke passed:
the walk, `init` at 75.00 MHz (wrlat 1, rddata_en 6, rddata_delay 7, the same
tuple), `write_read`, and a 128 MB memtest. The A/B
(`results/basalt_ab_20261203_144448.json`) passed all 30 rows, each with its
CRC and victim checks. Each row is 64 B lines; the cycles are the second
read pass, basalt against the bypass:

| Region | Depth | Counter IDs | Fixed ID | Hit latency (basalt / bypass) |
|---|---|---|---|---|
| 16 KB - 128 KB (fit) | 1 | 0.57x | 0.57x | 11.0 / 26.6 |
| 16 KB - 128 KB (fit) | 4 | 0.85x | 1.57-1.59x | 22.0 / 27.2 (counter) |
| 16 KB - 128 KB (fit) | 16 | 0.95-0.96x | 1.77-1.80x | |
| 256 KB, 1 MB (over) | 1 | 1.33x | 1.33x | 38.8 / 26.6 |
| 256 KB, 1 MB (over) | 4 | 1.30x | 4.54-4.55x | |
| 256 KB, 1 MB (over) | 16 | 1.06x | 5.14-5.15x | |

: Rig (b) board A/B, cycles basalt / bypass

What it shows:

- **Fitting regions.** basalt halves the read time at depth 1 (a hit is 11.0
  cycles against DRAM's 26.6). With an ID per burst it stays ahead at depth 4
  and level at depth 16, where both sides run at about 8 cycles a line.
- **One fixed ID.** basalt takes 1.6-1.8x as long. Its read table holds one
  read per ID (T3), so one ID allows one read in flight. granite's engines
  are not bound by that.
- **Over capacity.** Every read misses, and a miss costs more than the bypass
  (38.8 cycles against 26.6 at depth 1).
- **The R stage's cost.** It is one cycle on a hit: 11.0 here against 10.0 on
  the first board run (`results/basalt_ab_20261203_113932.json`, fixed ID
  only, the bitstream before the R stage, `basalt_granite_2026-12-03.bit`),
  and the same step in simulation.

**Rig (a) re-swept, build `l2c`.** SEL 6 rebuilt with the final RTL; SEL 4 has
no basalt and is l2b's. Rig FULL from `make clean-all` passed 30/30, 0 reruns.

| Selection | LUTs | FFs | BRAM tiles | WNS at 100 MHz |
|---|---|---|---|---|
| SEL 6, l2c | 37,670 | 31,584 | 228 | +0.542 ns |
| SEL 6, l2b (before) | 37,630 | 31,285 | 228 | +0.201 ns |

: Rig (a) SEL 6 build, l2c against l2b

The l2b sequence ran on SEL 6 (`ref_onyxl2_l2c_2026-12-03.bit`): init, dfirst,
smoke, then single, dual and hot at every latency, then io. All 21 steps
returned rc 0. `ref/bin/l2_compare.py --bin l2c --base-bin l2b --sel6-vs l2b`
writes the tables to `ref/results/l2_compare_l2c_vs_l2b.md`.

- **Criterion 4 holds.**
  - Every row has 0 errors and 0 UNEXPECTED.
  - All 275 single-core CRCs equal SEL 4's.
  - The dfirst rows match.
  - Dual `disjoint64k_we64` ci0 differs across builds, as at l2b: that region
    is written in timing order.
- **The price of the two added cycles** (basalt l2c over basalt l2b, the same
  cell; the same at every latency):

  | Sweep | Depth 1 | 2 | 4 | 8 | 16 |
  |---|---|---|---|---|---|
  | single, cells that reach basalt | 1.074 | 1.070 | 1.039 | 1.023 | 1.019 |
  | dual, median | 1.039 | 1.031 | 1.015 | 1.011 | 1.002 |
  | hot16_we179 | 1.041 | 1.046 | 1.049 | 1.043 | 1.046 |

  : basalt l2c / basalt l2b, cycles per transaction (medians)

  Resident cells are unchanged (1.000).
- **Against no L2.** basalt still wins wherever the working set misses the L1.
  At depth 1 on r64k_we64 the ratio is 1.161 at latency 0, 0.725 at 16, 0.518
  at 32, 0.329 at 64 and 0.191 at 128; l2b had 1.081 / 0.675 / 0.482 /
  0.307 / 0.177. Break-even on the L1-missing depth-1 cells moves from 2-4
  cycles of memory latency to 5-7.

Step 7 is done.


## Step 8, cost (2026-12-03)

PRD criterion 6. Every row is under the house 0.2 ns clock-uncertainty
budget. LUTs are Vivado's Slice LUTs (logic plus LUT as memory).

**Out of context.** `make ooc CACHE=basalt{,_nomon}` and
`CACHE=basalt_a7{,_nomon} PERIOD=13.333 [PLACE=<directive>]` in
`Genesys2/cache-ip/ref/build-bringup`. The flow gained the uncertainty and
the board flow's directives as options; rows that don't set them are
unchanged. Reports are under `ref/results/ooc/basalt*/`.

| Part, clock | Flow | Observer | LUTs | LUTRAM | FFs | RAMB36 + RAMB18 | WNS |
|---|---|---|---|---|---|---|---|
| Kintex-7 -2, 100 MHz | default | with | 7,689 | 626 | 5,947 | 64 + 8 | +1.007 ns |
| Kintex-7 -2, 100 MHz | default | without | 6,808 | 546 | 5,148 | 64 + 8 | +0.714 ns |
| Artix-7 -1, 75 MHz | default | with | 7,789 | 626 | 5,955 | 64 + 8 | -0.172 ns |
| Artix-7 -1, 75 MHz | default | without | 6,873 | 546 | 5,148 | 64 + 8 | -0.136 ns |
| Artix-7 -1, 75 MHz | board, three placements | with | 7,793-7,874 | 626 | 5,947-5,955 | 64 + 8 | +0.051 / +0.124 / +0.147 ns |
| Artix-7 -1, 75 MHz | board, three placements | without | 6,873-6,921 | 546 | 5,148-5,158 | 64 + 8 | +0.204 / +0.054 / +0.121 ns |

: basalt_top out of context, PRD default geometry (128 KB, 8 ways, 8 MSHRs)

The D9 observer costs about 900 LUTs, 80 LUTRAM and 800 FFs, and no block
RAM. The Artix-7 point meets only under the board flow (AltSpreadLogic_high
/ ExtraTimingOpt / Explore, with phys_opt AggressiveExplore and route
Explore), with 0 failing endpoints. Under the default directives it misses
by 0.14-0.17 ns in the response table's R pick. Filed as ISSUE-004.

**In each rig.** basalt's hierarchy in the routed board builds. Both rigs
build basalt with `USE_MONITOR` 0 (the rig source says so; the observer's cost is
the out-of-context row above). `basalt_cells.tcl` and the reports are under
`Genesys2/cache-ip/ref/results/basalt_cost_2026-12-03/` and
`NexysA7/cache-ip/basalt/build-granite/results/basalt_cost_2026-12-03/`.

| Rig | basalt LUTs | LUTRAM | FFs | RAMB36 + RAMB18 | Share of the rig's LUTs | Rig WNS | Worst path through basalt |
|---|---|---|---|---|---|---|---|
| (a) Genesys2 SEL 6, 100 MHz (l2c, the board bitstream) | 6,250 | 542 | 4,182 | 64 + 8 | 16.6% of 37,670 | +0.542 ns | +0.555 ns (victim buffer) |
| (b) Nexys A7, 75 MHz (Explore placement) | 6,915 | 402 | 4,614 | 64 + 8 | 15.3% of 45,053 | +0.102 ns | +0.102 ns (ctrl pick to the tag RAM address) |

: basalt in the rigs

Rig (b)'s checkpoint is the Explore placement, the last of the three
ISSUE-003 placements. The board ran AltSpreadLogic_high with the same
netlist; its rig total is 7 LUTs higher (45,060). In rig (b) basalt holds
the rig's worst path; in rig (a) the worst path is elsewhere. Both rigs
give basalt 68 block RAM tiles: 128 KB of data in 64 RAMB36, and the tags
in 8 RAMB18.

Step 8 is done. Open against "done when PRD criteria 1-6 hold":
ISSUE-001 (the time bounds, criterion 3), ISSUE-002 (the dual write-heavy
rows) and ISSUE-004 (the Artix-7 margin under the default flow).

## ISSUE-002 and ISSUE-004 fixed; both rigs rebuilt and re-run (2026-12-03)

The Micro Architect asked for ISSUE-002 and ISSUE-004 next; ISSUE-001 (formal) last.
The issues hold the detail:

- **ISSUE-002** (closed): writes are looked up from the AW, and a hit
  writes its beats as they arrive. A whole-line write hit goes from 21 to 13
  cycles from AW to B (memory's own: 10).
- **ISSUE-004:** four structural cuts, after which every out-of-context
  Artix-7 run meets 75 MHz with margin, the default flow included:
  - the R pick's readiness flop;
  - the owner compares registered in the compare cycle;
  - the registered tag write;
  - the registered event strobes into the counters and the drop count.

New test: `test_basalt_latency` holds each path's cycle count (MAS Table 3.2).

**Verification**, all from `make clean-all`:

| Check | Result |
|---|---|
| basalt FULL | 200/200, 0 reruns (199 + `test_basalt_latency`) |
| rig (a) FULL (`Genesys2/cache-ip/ref/dv/tests`) | 30/30, 0 reruns |
| rig (b) gate (both ID modes) | 1/1 |
| rig (b) `make lint` | 0 errors, 0 warnings |
| formal init on the new flat (md5 2192771f), the moved `ap_init_invalid` | PASS; its mutant (the sweep ending a set early) fails it at step 7 |
| formal, the full suite once (flat 2192771f, 20:37..23:37) | init, p_park, p_memr, p_t5, p_verr, cover (24/24, deepest 45) PASS; p_fence, p_t1_deep, p_t3, p_proto, p_dev, p_t1, prove_cold clean through 31/27/28/25/28/24/38 at the 3 h box; cover_cold 18/24 (the six deepest, as before). p_t2 failed `ap_t2_rsv` at step 25: the harness checked the reservation in the cycle of the tag write, which is now registered one cycle after the verdict. The harness now checks the previous cycle (`r_rsv_a`); p_t2 rerun clean through 37 in 90 min, and the ALLOC-dirty-reservation mutant fails it at step 25. Results in the `basalt_top.sby` header |

: ISSUE-002 / ISSUE-004 verification

**Step 8's rows, after the change** (out of context, PRD default, 0.2 ns
uncertainty; `ref/results/ooc/basalt*/`):

| Part, clock | Flow | Observer | LUTs | LUTRAM | FFs | RAMB36 + RAMB18 | WNS |
|---|---|---|---|---|---|---|---|
| Kintex-7 -2, 100 MHz | default | with | 8,010 | 626 | 5,989 | 64 + 8 | +1.182 ns |
| Kintex-7 -2, 100 MHz | default | without | 7,152 | 546 | 5,188 | 64 + 8 | +0.954 ns |
| Artix-7 -1, 75 MHz | default | with | 8,051 | 626 | 5,989 | 64 + 8 | +0.373 ns |
| Artix-7 -1, 75 MHz | default | without | 7,177 | 546 | 5,188 | 64 + 8 | +0.314 ns |
| Artix-7 -1, 75 MHz | board, three placements | with | 8,058-8,104 | 626 | 5,989 | 64 + 8 | +0.252 / +0.252 / +0.226 ns |
| Artix-7 -1, 75 MHz | board, three placements | without | 7,179-7,217 | 546 | 5,188 | 64 + 8 | +0.142 / +0.520 / +0.425 ns |

: basalt_top out of context after ISSUE-002 and ISSUE-004

In the rigs (`results/basalt_cost_2026-12-03b/`): basalt is 6,554 LUTs /
4,221 FFs in rig (a) (worst path through it +0.639 ns), and 7,335 / 4,651 in
rig (b) (+0.465 ns, Explore placement). The cuts cost about 300-420 LUTs.

**Rig (a), build `l2d`** (SEL 6 rebuilt, `ref_onyxl2_l2d_2026-12-03.bit`, md5 4e53a879; WNS
+0.100 ns at 100 MHz, worst path in the jet-prime L1). The l2c sequence: all
21 steps rc 0. Criterion 4 holds: every row 0 errors and 0 UNEXPECTED, and all
275 single-core CRCs and the dfirst rows equal SEL 4's. The dual disjoint
row differs as before (written in timing order).
`ref/bin/l2_compare.py --bin l2d --base-bin l2b --sel6-vs l2c` writes
`ref/results/l2_compare_l2d_vs_l2c.md`. ISSUE-002 has the rows that moved.

**Rig (b), build s3** (`basalt_granite_2026-12-03c.bit`, AltSpreadLogic_high,
md5 da0f2218; `results/budget_2026-12-03_s3/`):
- Three placements: +0.357 / +0.170 / +0.465 ns, 0 failing endpoints,
  45,337 LUTs.
- The smoke passed (walk, init, write_read, memtest 128 MB).
- The A/B (`results/basalt_ab_20261203_211845.json`) passed 30/30.
- Every read and write ratio is within 0.02 of the previous run's. Its
  writes all allocate, and its reads were not on the changed paths.
- Its write pass, 2.6-3.6x the bypass at depth 4 and 16, is filed as
  ISSUE-005.

## basalt's observer on in both rigs (2026-12-04)

The Micro Architect: "skip ocelus" left out the ocelus bus monitors only; each block's
own observer belongs in every board build. Both rigs had built basalt with
`USE_MONITOR 0`. Both now build it with `USE_MONITOR 1`, its MonBus stream
tallied and read by the host, after ISSUE-005's two write slots.

**Rig (a), Genesys2** (`ref_harness.sv`):
- basalt is arbiter client 3 (`monbus_arbiter` -> `monbus_axil4_group_1wr`
  -> `monbus_tally_axil`); the tally grows to `N_PROFILE` 48 (UNEXPECTED is
  bin 48) and the host reads the size from the tally's SIZING word.
- New harness CSRs `L2_MON_CTRL` (0x01C, reset 0x00FF_0007: on, the eight
  per-transaction classes masked) and `L2_MON_MASK` (0x07C); both, and the
  onyx window registers, are false paths in the XDC.
- Host profile `ref-l2`: ref-onyx plus basalt's 11 classes in bins 26-36 and
  its drop report in bin 37; `jet_perf_sweep.py --l2-mon-classes`.
- Sim from `make clean-all`: gate 10/10, FULL 30/30, 0 reruns. Mutants
  (observer off; class mask unwired) each fail only the SEL 6 cell.
- Build `l2f` (`ref_onyxl2_l2f_2026-12-04.bit`, ExtraTimingOpt, sha256
  be6b451f3fec4b89): three placements +0.489 / +0.661 / +0.180 ns, 0 failing
  endpoints, 39,604 LUTs (l2e 38,541). Explore's worst path is the rig's
  test memory, not the observer.
- Board, all 21 steps rc 0, UNEXPECTED 0, 0 errors. Every SEL 6 cell's
  cycles per transaction equals l2e's (`results/l2_compare_l2f_vs_l2e.md`):
  the observer does not move the measured path. Totals across the sweeps:
  RD_HIT 2,391,186, RD_MISS 31,283, WR_ALLOC 1,321, WR_MERGE 1,830,189,
  FILL 31,164, VICTIM 14,587, MSHR_FULL 411, VICT_FULL 1,085; PASS, EVICT
  and VICT_ERR 0; 365 drop reports.
- **Those bins undercount (found 2026-12-04, after the commit).** Compared
  cell by cell with basalt's own counters (pairing: rd_hit/RD_HIT,
  rd_miss/RD_MISS, wr_alloc/WR_ALLOC, wr_hit/WR_MERGE -- the observer's
  WR_MERGE fires on any write hit -- mshr_full, vict_full, vict_err), 225
  of 585 cells are exact. The captured rate tops out near 0.05 basalt
  events a cycle; the heaviest cells (0.155 events a cycle, dual r128k
  depth 8-16) keep 33%. Each lossy cell shows one drop report, because
  the observer's lost-event count is 8 bits, saturating, and re-emitted
  only when nothing waits. The ceiling is the rig's drain path (four
  observers -> one arbiter -> `monbus_axil4_group_1wr`, three AXI-lite
  beats a packet -> `monbus_tally_axil`), not basalt. The totals above are
  what reached the tally, not what basalt did.
- **Fixed in build l2g (2026-12-04/05), Genesys2.** Measured in sim on the
  l2f drain: the four observers offer 1.71 packets a cycle; the group and
  its 3-beat AXI-lite record path carry 0.216, a quarter (0.054) per
  client -- the board's ceiling. The arbiter, group and single tally are
  replaced by one tally lane per client (`monbus_tally_lanes_axil`: a skid
  and a `monbus_pkt_tally` with `ONE_PER_CYCLE`, behind the unchanged
  count and config ports; a bin reads as the sum of the lanes).
  `L2_CNT_SEL` 16/17 read basalt's and onyx's cumulative lost-event counts
  (the rises of each observer's `mon_dropped`). No basalt RTL change.
  - Sim from `make clean-all`: gate 10/10, func 20/20, full 30/30, 0
    reruns; new `observer_exact_test` (heaviest shapes, depth 16) holds bins
    equal to counters and 0 lost; three mutants (2-cycle lanes, basalt's
    lane throttled, the tally's forward register removed) each fail it.
  - Timing (`results/budget_l2g_2026-12-04/`, 0.2 ns uncertainty
    included): AltSpreadLogic_high and ExtraTimingOpt +0.398 (the same
    placement), Explore +0.050, Default +0.082 ns; 0 failing endpoints;
    42,443 LUTs. The worst path in every placement is the rig's test
    memory (`u_mem` address fan-out), thinner than l2f's +0.180; the
    drain's worst is +0.797 or more.
  - Board (`ref_onyxl2_l2g_2026-12-04.bit`, ExtraTimingOpt, md5 79c59cfa),
    all 21 steps rc 0: **585 of 585 cells exact** for all 11 basalt
    classes, 0 drop reports, 0 lost, 0 UNEXPECTED, 0 errors; every cell's
    run cycles on both injectors equal l2f's
    (`results/l2_compare_l2g_vs_l2f.md`). The heaviest cell (dual r128k
    depth 16) ran 0.160 basalt events a cycle and binned all of them.
  - Still lossy, at their own intakes and not the drain: onyx (243 of 585
    cells, 96,194 events, now counted exactly by `L2_CNT_SEL` 17) and the
    jet-prime L1 observers (drop reports in 391 cells). Fixing those needs
    onyx / jet-prime RTL changes; not started.

**Rig (b), Nexys A7** (`granite_ext_client.sv`):
- basalt -> `monbus_axil4_group_1wr` -> a 16-bin `monbus_tally_axil` (one
  source, no arbiter), read through the existing `obs_apb` window: CSRs
  0x20-0x3C (`MON_CTRL`, masks, window, `MON_STATUS`, `TALLY_CTRL`), the
  bins at 0x400 and the tally's config at 0x800. No bridge change. The
  config registers are false paths; `TALLY_CTRL` and the tally ports stay
  timed.
- Host: `host/basalt_mon.py`, `basalt_tally_cnt_regmap.py`;
  `run_basalt_ab.py --mon-classes`; every A/B row records the bins in the
  rd2 and flush windows and fails on UNEXPECTED.
- The test wrapper had read only `TEST_LEVEL`, so func and full had only
  ever run the gate cell; `REG_LEVEL` now selects the cells. From
  `make clean-all`: gate 1/1, func 2/2, full 3/3, exit 0 each; 0 UNEXPECTED and 0
  observer drops in every row, and in the fit rows the bins equal basalt's
  own counters.
- Build (`basalt_granite_2026-12-04b.bit`, Explore, md5 81f64595;
  `results/budget_obs_2026-12-04/`): three placements +0.063 / +0.178 /
  +0.254 ns with the 0.2 ns uncertainty, 0 failing endpoints, about 50,600
  LUTs at synthesis (+4,000 over the ISSUE-005 build). Worst paths: the
  data RAM address, the read table, the observer's holder enable.
- Board: smoke passed; the A/B with every class open
  (`results/basalt_ab_20261204_131140.json`) passed 30/30, 0 UNEXPECTED.
  basalt's cycles in every phase are within 0.2% of the run without the
  observer. The bins equal basalt's counters in 146 of 150 compares; the
  four that differ (RD_MISS, MSHR_FULL) are in the two depth-16
  counter-ID rows at 256 KB and 1 MB, the only rows with drop reports (2
  and 6): the observer dropped events under that load and reported them,
  as it is built to.

## Formal: every property group unbounded; T1 off formal (2026-12-05)

The suite's chronic 3 h BMC timeouts were the proof kind (handbook
[[formal]], "A chronic BMC timeout"). Every property group now has an
unbounded proof on the two-slot RTL (flat 3f40dca2), k-induction with
mutation-checked `ap_inv_*` helpers or abc pdr, warm and from the
unmodified reset; cold `ap_no_exokay` closed with the helper `ap_inv_resp`.
T1 data integrity is out of formal by the Micro Architect's decision: validated by
focused FPGA tests if needed (six k-induction attempts with data invariants
on a tracked byte did not converge; last bounded result clean through 24 /
27). `cover_cold` runs to depth 64 and reaches all 24 covers.

| Check | Result |
|---|---|
| `make clean; make all` (20:10-20:58, harness md5 1ab792de) | every target rc 0: init PASS 22; ten warm groups PROVED (46-126 s); prove_cold, prove_cold_exokay PROVED (88 s, 81 s); cover 24/24 (deepest 45); cover_cold 24/24 in depth 64 (deepest 61) |

Per-task detail: `basalt_top.sby` header and MAS 5.2. ISSUE-005 closed.

## Closed (2026-12-18)

ISSUE-001 closed: the bounds harness (`formal/basalt/basalt_top_bounds`)
proves PRD criterion 3's time bounds. Those are T6 (BRESP within 5,467,636
cycles of WLAST) and the MSHR and victim bounds (626 and 206 cycles). They
hold at `WR_SLOTS` 3 under a fair environment. With them every criterion
1-6 holds. T1 data integrity stays off formal, by the Micro Architect's
2026-12-05 decision. Rig work continues under TASK-002.

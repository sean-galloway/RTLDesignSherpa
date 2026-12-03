# TASK-001: basalt v1 -- the memory-side write-back L2 per the D rulings, measured against onyx without it

**Priority:** P2
**Status:** active (filed and started 2026-12-02); steps 1-6 done
**Owner:** TBD

Filed 2026-12-02 when the owner said "continue" after the PRD's D1-D12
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

The first run held every burst to two sets and `AxLEN` to 7. The owner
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

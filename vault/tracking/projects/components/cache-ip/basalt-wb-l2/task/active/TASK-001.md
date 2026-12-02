# TASK-001: basalt v1 -- the memory-side write-back L2 per the D rulings, measured against onyx without it

**Priority:** P2
**Status:** active (filed and started 2026-12-02); steps 1-3 done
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
   time-boxed, and the full suite runs once at the end.
5. **System transparency** (criterion 4). onyx's pair-rig grid with
   basalt on onyx's memory port, unchanged.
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

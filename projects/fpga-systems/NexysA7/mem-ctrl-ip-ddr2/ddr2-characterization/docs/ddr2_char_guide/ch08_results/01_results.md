# Measured Results

Every number in this chapter is from the Nexys A7, not simulation. The first
section is the current comparison of the three controllers the harness drives
(first published 2026-11-29; granite and pumice last re-measured 2026-12-18 on
the record store). Sections 8.1-8.6 are the September 2026 characterization of
pumice alone and stay as the record of what the instrument showed and how.

## Current comparison: LiteDRAM, granite and pumice (2026-12-18)

All three controllers on the board through the same harness (4 writers + 4
readers) and the same host program, DDR2-300 x16, BL4, DFI 1:2, every
profile at `--txn-scale 4000`. There were 0 mismatched beats on all three.
Granite's and pumice's cells and every `multigen` cell were checked on every
reader. LiteDRAM's other multi-reader profiles were checked on reader 0 only
(memory-controllers ISSUE-013).

Granite and pumice run their shipped `defaults`: the FPGA SKUs, both built
from b1a0f1b84 on 2026-12-18, both on the record store with the BANK_PICK
scheduler and the memory-controllers BUG-020 write-starvation fix, both
meeting timing under the 0.2 ns budget (+0.141 / +0.068 ns).
LiteDRAM has one configuration.

The full record, with every profile's per-scenario table and the per-plane
area breakdown, is `char_results/compare_three_way_2026-12-18.md`, and as a
PDF `NexysA7/mem-ctrl-ip-ddr2/docs/LiteDRAM_granite_pumice_Comparison_2026-12-18.pdf`.

| | LiteDRAM | granite | pumice |
|---|---|---|---|
| LUT (of which LUTRAM) | about 2,260 (235) | 26,126 (316) | 26,836 (360) |
| FF | about 1,580 | 9,079 | 10,155 |
| RAMB36 / RAMB18 | 3 at most / 1 | 2 / 0 | 2 / 0 |
| LUT vs LiteDRAM | 1.0x | 11.6x | 11.9x |

: Controller-only area at 75 MHz (routed checkpoints; LiteDRAM is an upper bound, its SoC glue included)

| workload (write / read MB/s, peak 600) | LiteDRAM | granite | pumice |
|---|---|---|---|
| incremental, 8-beat | 554 / 564 | 579 / 579 | 579 / 578 |
| col-major interleaved, 8-beat | 277 / 280 | 574 / 574 | 574 / 574 |
| random window, 8-beat | 286 / 298 | 540 / 573 | 540 / 573 |
| mixed window, 8-beat | 119 / 119 | 265 / 427 | 276 / 424 |
| half_pair, 4 threads | 70 / 71 | 288 / 288 | 288 / 288 |
| concurrent, incremental | 124 / 124 | 269 / 269 | 269 / 269 |

: Headline cells at 75 MHz, shipped defaults: each cell is write MB/s / read MB/s

Each profile below is a batch of scenarios (address patterns, burst lengths or
thread counts) run on all three controllers. For every scenario, granite's or
pumice's MB/s is divided by LiteDRAM's in the same direction. The cell is the
geometric mean of those multiples over the profile: 1.24x means about 24 %
more than LiteDRAM, and 1.00x means the same. The comparison PDF defines each
profile and charts these multiples.

| profile | granite write | granite read | pumice write | pumice read |
|--------------------|--------------|--------------|--------------|--------------|
| every | 1.24x | 1.20x | 1.24x | 1.20x |
| windows | 2.07x | 2.43x | 2.10x | 2.42x |
| half_threads | 3.53x | 3.41x | 3.53x | 3.40x |
| half_burst8 | 3.60x | 3.86x | 3.60x | 3.87x |
| concurrent | 1.90x | 1.90x | 1.90x | 1.90x |
| multigen | 1.74x | 1.74x | 1.74x | 1.74x |
| half_burst | 1.09x | 1.01x | 1.09x | 1.01x |
| half_gap | 1.02x | 1.00x | 1.02x | 1.00x |

: Shipped defaults as a multiple of LiteDRAM, per profile and direction, 75 MHz
  (geometric mean of the per-scenario multiples)

- **Streaming is a tie at the bus**: all three move 92-97 % of peak.
- **Interleaved, random and multi-thread traffic is where the DDR2
  controllers earn their area**: LiteDRAM's per-bank machines serve the
  interleaved walk at under half of peak and four threads at 71 MB/s.
- **Per LUT, LiteDRAM wins every workload**, four threads included (read
  per 1,000 controller LUT at four threads: 31 against 11 for each DDR2
  controller). The record store tripled the DDR2 controllers' area; their
  bandwidth held or rose.
- **Writes are bounded under mixed load** (memory-controllers ISSUE-025,
  BUG-020). Granite's 579 MB/s mixed-window read of 12-17 was its reads
  running as one block while the writes starved; with the fix both
  controllers interleave in bounded turns (worst write wait in simulation
  about 630 cycles at every read / write mix, from up to 25,620). The cost
  is 4-6 % on `concurrent` and `multigen`.
- **Granite against pumice.** On the record store the two are within 1 % on
  284 of 285 cells; granite's `defaults` mixed window writes 265 MB/s
  against pumice's 276. Granite is 710 LUT smaller.
- **Read latency under load is about 3x the FIFO store's** at the same
  bandwidth (granite sequential reads: mean 182 cycles from AR to first data,
  against 57.5); the unloaded floor moved 4 cycles (memory-controllers
  ISSUE-024).
- **At 100 MHz** the comparison was not re-measured: its record is still the
  12-05 edition's FIFO-store granite (7,399 LUT), which reads 1.20x LiteDRAM
  on `every`, 2.41x on `windows`, 3.39x on `half_threads` and 1.78x on
  `concurrent`.

An earlier edition found memory-controllers BUG-006: since MC-028, pumice's
row lane could hold a command through a pending refresh and stop the scheduler
at four threads. It was fixed before any of these numbers were taken.

## The September 2026 pumice record

The sections below: 75 MHz controller clock, DDR2-300, BL4 on the x16
MT47H64M16, `open_page` policy, the 4+4 generator bitstream. **Peak is
600 MB/s** — 8 bytes per controller cycle. Measured 2026-09-14; sections 8.2 and 8.5 re-measured 2026-09-26 on the
post-RBL-removal bitstream; the page-friendly and page-thrash rows re-verified
2026-10-03 on the post-sdpram-fix image (`char_postfix_2026-10-03.csv` — the
fix is on the harness UART/debug SRAM, off this datapath: row_major bl16 read
572.3 MB/s, close_page `col_major` bl8 read 195.2 MB/s to the digit of the
2026-09-26 campaign). The AxLEN/outstanding sweeps of 8.1/8.2 were not
re-run post-fix; treat them as pre-fix dated.

The figures and the raw records are in the repository, so nothing here has to
be taken on trust: `build-perf/reports/bank_gap_sweep.json` (192 records),
`axlen_sweep.json`, `outstanding_sweep.json`, and the plots under
`build-perf/reports/plots/`.

---

## 8.1 Streaming bandwidth, and why short bursts fall short

Reads and writes both reach about 95% of peak once bursts are long enough. They
do not at short burst lengths, and the reason is **latency, not overhead**.

| AxLEN | read MB/s | % peak | read latency (cycles) | Little's-law prediction |
|---|---|---|---|---|
| 1 | 98.7 | 16.4% | 50.6 | 93.1 |
| 2 | 196.6 | 32.8% | 48.0 | 192.0 |
| 4 | 367.9 | 61.3% | 50.0 | 355.5 |
| 8 | 575.0 | 95.8% | 49.8 | 570.0 |
| 16 | 575.8 | 96.0% | 96.0 | 570.0 |

: Read bandwidth against AXI burst length, at 8 bursts outstanding

The model is `min(outstanding x AxLEN / (latency + AxLEN), 0.95) x peak`. With
8 bursts in flight against a ~49-cycle read, a one-beat burst simply cannot
fill the pipe — the requester runs out of things to have asked for.

That is an inference from one curve, so it was tested directly from the other
axis: hold AxLEN and sweep the number of bursts in flight instead.

| AxLEN | at 8 outstanding | best reached | at |
|---|---|---|---|
| 1 | 98.7 MB/s (16.4%) | 390.6 MB/s (65.1%) | 32, still climbing |
| 2 | 196.6 MB/s (32.8%) | **573.1 MB/s (95.5%)** | 24 |
| 4 | 367.9 MB/s (61.3%) | **574.6 MB/s (95.8%)** | 16 |
| 8 | 575.0 MB/s (95.8%) | 575.6 MB/s (95.9%) | 12 |

: The short-burst shortfall recovers completely when more reads are in flight

**This is the decisive result.** AxLEN 2 and 4 reach the *same* ceiling as
AxLEN 8 once enough reads are in flight. A per-transaction penalty could not
behave that way — it would scale with the number of transactions and never go
away. So nothing in the controller's datapath limits short bursts; the read
latency and the requester's budget are the whole story. AxLEN 1 needs roughly
49 bursts in flight and the harness ceiling is 32, which is why it alone is
still climbing rather than a different mechanism.

The knee confirms the shape too. It is the smallest number of bursts in flight
at which bandwidth reaches 95% of the plateau, and the model puts it at
`0.95 x (latency + AxLEN) / AxLEN`:

| AxLEN | model knee | measured knee | ratio |
|---|---|---|---|
| 1 | 47.7 | none inside 32 (still climbing) | — |
| 2 | 24.1 | 24 | 0.99x |
| 4 | 12.7 | 12 | 0.95x |
| 8 | 6.9 | 8 | 1.17x |

: Where bandwidth reaches its plateau, measured against the model

Scaling and constant both hold. The 1.17x at AxLEN 8 is the sweep grid rather
than a discrepancy — the model wants 6.9 and the available steps are 4 and 8.
The per-point agreement is as good: at AxLEN 4 the model tracks all eight
points from -0.1% to +4.4%, with measured bandwidth sitting slightly *above*
the prediction throughout, which says the effective latency is marginally
better than the sampled average rather than worse.

> **A note on how this knee is scored, because the obvious way is wrong.**
> Reading the knee as "the first point that stopped improving" names the point
> *after* saturation — one sweep step late, every time. Scored that way these
> same measurements read 32 / 24 / 12 and appear to sit 1.3-2x above the model,
> which is exactly what an earlier draft of this chapter reported as an open
> anomaly. There was no anomaly. The knee is where bandwidth *arrives* at the
> plateau, not where it first fails to climb.

---

## 8.2 How much idle the controller absorbs

The gap sweep runs N writers and N readers **concurrently**, one bank apiece,
inserting 0 to 15 idle clocks between bursts, across three address orders and
at 4+4 / 3+3 / 2+2 / 1+1 engines. It answers a different question from the
bandwidth sweeps: not "how fast can it go" but "how much slack does it have".

The knee is the largest gap whose read bandwidth is still within 3% of the
gap-0 value.

| address order | 4+4 | 3+3 | 2+2 | 1+1 |
|---|---|---|---|---|
| cacheline | 15 | 15 | 10 | 1 |
| row-major | 15 | 15 | 10 | 0 |
| col-major | 15 | 15 | 10 | 1 |

: Gap knee by address order and generator count (re-measured 2026-09-26)

Bus bandwidth from gap 0 to gap 15, all three address orders agreeing within
2 MB/s: 1+1 570.5 -> 237.2 (42% retained), 2+2 564.8 -> 442.7 (78%), 3+3
560.7 -> 560.8 (100%), 4+4 549.9 -> 549.8 (100%).

> **Two corrections to the 2026-09-14 version of this table.**
>
> **col-major is no longer flat.** It previously read 15 at every generator
> count — insensitive to injected idle — and now tracks the other two orders
> exactly. Nothing about the gap changed; col-major got FASTER. It used to be
> DRAM-bound, slow enough that idle cycles inserted between bursts were
> absorbed by work the controller was already behind on. The read-ceiling fix
> and the bank-timer lookahead removed that slack, so col-major now runs close
> enough to the bus limit to feel a gap like anything else. A knee that
> *appears* when a controller improves is the normal direction of travel, not a
> regression.
>
> **The figures quoted below the table were labelled "read bandwidth" and are
> BUS bandwidth** — both directions' bytes over the measurement window. The
> distinction matters because `rd` and `wr` in the JSON are each measured over
> their OWN active cycles, so `bus` is NOT `rd + wr`: at 1+1 gap 15 the read
> engine finishes in 46,034 cycles while the write engine needs 80,989, and
> subtracting the two per-direction figures to "recover" the other invents an
> asymmetry that is not there.

### Figure 8.1: Read Bandwidth vs Gap, Row-Major

![Read bandwidth against inter-burst gap, row-major, one line per generator count](../assets/images/lines_row_major_rd.png)

### Figure 8.2: Read Bandwidth vs Gap, Cacheline

![Read bandwidth against inter-burst gap, cacheline order](../assets/images/lines_incremental_rd.png)

### Figure 8.3: Read Bandwidth vs Gap, Col-Major

![Read bandwidth against inter-burst gap, col-major order](../assets/images/lines_col_major_rd.png)

**Reading these curves.** Two things look wrong at first glance and are not:

*The high generator counts are flat.* A gap only bends the curve once aggregate
demand falls **below** what the controller can deliver. At 4+4, gap 15 still
leaves each generator at roughly a 52% duty cycle, and four of those together
still out-demand the controller — so nothing moves. A flat curve there is a
result, not a broken axis. It also means the 4-bit gap field cannot inject
enough idle to starve four generators: at high counts the lever is the
outstanding dial, not the gap.

*Col-major is flat at every generator count.* It is page-miss bound at about
150 MB/s, 25% of peak. The DRAM is the limit, so generator pacing never becomes
the binding constraint. Compare it against row-major's 575 MB/s on the same
silicon and the same settings: **a 3.8x spread from the address pattern alone**,
which remains the single most useful fact in this guide. Tune the address map
before tuning anything else.

### Figure 8.4: Bus Bandwidth Across Gap and Generator Count

![Heatmap of total bus bandwidth against gap and generator count, row-major](../assets/images/heat_row_major_bus.png)

---

## 8.3 Where the cycles went

Bandwidth says a point was slow. The cycle classification says *who stopped*,
which is the difference between a finding and a number.

| gap | read MB/s | productive | consumer not ready | other |
|---|---|---|---|---|
| 0 | 574 | 95.6% | 0.0% | 4.4% |
| 4 | 399 | 66.5% | 33.2% | 0.2% |
| 8 | 237 | 39.5% | 28.0% | 32.5% |
| 15 | 206 | 34.3% | 63.1% | 2.6% |

: Read cycle breakdown, row-major, 1+1 generators

### Figure 8.5: Cycle Breakdown at 1+1 — the Bend and its Cause

![Read cycle breakdown against gap at one generator per direction](../assets/images/buckets_row_major_rd_g1.png)

### Figure 8.6: Cycle Breakdown at 4+4 — Saturated at Every Gap

![Read cycle breakdown against gap at four generators per direction](../assets/images/buckets_row_major_rd_g4.png)

At 1+1 the productive fraction falls from 95.6% to 34.3% while "consumer not
ready" climbs from nothing to 63.1%. That is the engine's own inter-burst gap
deasserting `rready`, so **the bandwidth went to generator-induced idle, not to
anything the controller did**. At 4+4 the productive fraction sits at 93.1%
regardless of gap — the controller is saturated everywhere on that axis, which
is the same fact Figure 8.1 shows as a flat line, seen from the cause side.

> **Two traps in this instrument, both of which produced published nonsense
> before they were caught.**
>
> The bus meter **free-runs** from `clear_stats()` until it is read, so its own
> total spans the host's UART chatter as well as the transfer — 7.2M cycles
> against a 16.7k-cycle window on a 1+1 point, a factor of 430. Fractions taken
> against that total made a point moving 95% of peak report "0.2% productive,
> 99.8% starvation". The *counts* are sound — productive lands on exactly the
> beats moved — so the fix is the denominator: normalise against the timer's
> first-to-last stamp for that direction. The meter's own starvation bucket is
> where the host idle lands and is not reported as a fraction at all.
>
> On a **read**, the engine is the *consumer*, so its own pacing gap shows up
> as `rvalid && !rready` — the bucket a write would call backpressure. It is
> generator-induced idle, the opposite of the controller refusing. The label in
> Figure 8.5 says "consumer not ready" for exactly this reason; do not read the
> read and write breakdowns with the same vocabulary.

---

## 8.4 Integrity, and one configuration that must not be quoted

All 192 gap-sweep points completed. **22 of them returned mismatching data**,
and they are not scattered: they are a specific configuration, tracked as
pumice BUG-014 (was PUMICE-037).

Concurrent read+write with the **reader's** gap at 8 or above returns wrong
data, and when the two address ranges overlap it leaves genuinely corrupted
cells behind. The boundary was narrowed by elimination on the board, each line
its own run from a verified-clean 128 MiB prefill:

| configuration | result |
|---|---|
| prefill, then read every bank read-only, all three orders | clean |
| reader alone, gap 0-15 | clean at every gap |
| writer alone, gap 0-15 | cells clean |
| writer gap 0-15, reader gap 0 | clean at every writer gap |
| reader gap **0-7** with a concurrent writer | clean |
| reader gap **>= 8** with a concurrent writer | 1.5k-7k of 32000 beats wrong |
| 4+4 concurrent at gap 0 and gap 4 | clean, cells clean |

: pumice BUG-014 (was PUMICE-037) — narrowing the failing configuration

Neither engine alone does it at any gap, and the writer's own gap never does
it. In the 2026-09-14 records, every figure this chapter quotes is at gap 0-7
and was unaffected; no gap >= 8 concurrent point from those pre-fix records may
be quoted. The plots ring those points, and `plot_bank_gap.py` refuses any
record file whose bandwidth exceeds its own stored ceiling.

**Resolved 2026-09-15 (fix 237d82292): it was the controller.** An ILA
capture showed `dfi_wrdata_en` asserting while read data was still returning:
the write driver turning on collapsed the read data on the shared DQ pins, and
the controller returned the floating bus as valid read data — 51% of the
corrupted beats read back all ones, the undriven-bus signature, with correct
framing and `stray=0`, which is why the stray-beat counter never moved. Every
overlap sat 13 cycles after a READ and none broke the tRTW of 8 then
programmed: the timing was obeyed, but the window it described was too short.
tRTW is now derived from the measured read DQ occupancy (`phy_rd_dq_busy`, 14
cycles on the board) rather than from JEDEC, and the full 192-point matrix
went from 22 failing points to 0. The finding stands as a DV lesson: both gap-bearing
simulation suites drained the writer before starting the reader, so
concurrency with a gap had never been simulated, and the board found it first.
The table above is the pre-fix narrowing and is kept as the record.

---

## 8.5 What the three runtime modes are worth (2026-09-26)

Chapters 8.1-8.4 measure the controller at its default settings. This section
measures the **runtime surface itself** — the three orthogonal axes that exist
so a scheduling policy can be switched on and compared on real hardware. 169
points, txn_scale=1000, all integrity-clean.

The headline is a negative result, and it is worth more than a positive one
would be: **reordering is the only thing in this controller that pays.
Everything layered on top of it is inert or harmful.**

### Axis 1 — scheduling order

Measured at **equal page policy**, which had never been done. The stock
`inorder` preset also pins CLOSE page, so the axis used to read as a ~16x
deficit that was mostly the page policy rather than the ordering.

| config | cacheline | col-major |
|---|---|---|
| `open_page` (FR-FCFS) | **561.3** | **195.2** |
| `inorder_open` | 143.0 | 102.4 |

: Read MB/s against 600 MB/s peak, order_mode at equal page policy

**FR-FCFS is worth 3.9x on streaming and 1.9x page-hostile.** That is the
reorder CAM earning its area, and it is the largest single effect in the
design.

The axis-1 *sub*-policies are a different matter. Measured single-direction so
that read/write turnaround is not the limiter, **eight of ten land within
±0.3% of the default**. `row_most_pending` is the only lever with a real
effect and it is a net loss: +1.1% on sequential traffic, **−19.4%** on
page-hostile, +7,300 activates, and 2.4x read latency in the concurrent run.
It selects the bank with the most queued work rather than the one whose row is
already open, so it works against the page policy. The default oldest-first
wins on both families.

> **Why the first attempt at this measured nothing.** Run concurrently at
> 4w+4r, all ten sub-policies returned identical bandwidth. The stall counters
> showed why: `limiter = turnaround` at 84% blocked. An arbiter sub-policy
> chooses WHICH COMMAND, not which direction, so no tie-break can move a
> workload bound by a global DQ constraint. The sweep was flat for a reason
> that had nothing to do with the knobs. **A policy sweep on a workload that
> cannot express the policy measures nothing, and looks exactly like a policy
> that does nothing.**

### Axis 2 — page policy

Every predictor lands within ±0.1% of plain open page, on all four address
families, sequential and concurrent.

Modes 6/7 (`rbl_static` / `rbl_dyn`) were **retired 2026-09-26** after being
measured on a workload built specifically to suit them: three generators
confined inside a row against one striding across rows, all on the same bank,
which is the per-row locality variation a per-row predictor needs and which no
uniform pattern provides. The mechanism **worked** — thrash fell 100% ->
57.8%, conflict-activates becoming empty-activates — and it still lost, because
mode 6 paid +22,827 activates to save precharges that never materialised
(−26% bandwidth) and mode 7's hill-climb drove its threshold to "never close
early", landing bit-identical to plain open page.

Modes 4/5 (`adapt_time`, `adapt_access`) are **kept but unproven**. They show
no benefit, but that is not the same finding: their triggers may never have
fired. `adapt_time` closes on an idle timeout and every workload here saturates
the generators; `adapt_access` needs its 2-bit counters to learn. Retiring them
on absence-of-benefit would repeat the error that made RBL unmeasurable for
months.

### Axis 3 — refresh

Measured on **open** page. The stock `refresh` profile pins close page (~46
MB/s), which measures refresh in the regime where it matters least.

| config | row-major | vs default |
|---|---|---|
| default tREFI | 572.0 | — |
| `refresh_credit_open` | 575.3 | +0.6% |
| `fast_refresh_open` | 536.6 | **−6.2%** |
| `slow_refresh_open` | **599.0** | **+4.7%** |

: Read MB/s against 600 MB/s peak

**Refresh costs 4.7% of streaming bandwidth.** Relaxing tREFI recovers it and
reaches **599.0 MB/s — 99.8% of the 600 MB/s ceiling**, the highest number this
controller has produced on hardware. Refresh credit is inert.

This is the one tunable on any axis that pays, and it is a JEDEC timing
parameter rather than a scheduling policy.

### Multi-ID traffic

`col_major_bl8_multiid` (LFSR-driven IDs) is **bit-identical to single-ID** on
every controller config. FR-FCFS already reorders across the whole CAM
regardless of ID, so ID diversity exposes no additional opportunity.

---

## 8.6 Reproducing these numbers

```bash
cd build-perf
make bitstream && make program
python3 bin/axlen_sweep.py                 # 8.1, first table
python3 bin/outstanding_sweep.py           # 8.1, second table
python3 bin/bank_gap_sweep.py              # 8.2-8.4, ~12 minutes
python3 bin/plot_bank_gap.py reports/bank_gap_sweep.json

# 8.5, the runtime axes -- pass the clock EXPLICITLY, see the warning below
cd host
for p in order sched_sub paging pairs_refresh_open matrix; do
  python3 pumice_master.py --char --char-scale 1000 --char-profile $p \
      --no-level --clk-mhz 75 --csv ../reports/axis_$p.csv
done
```

> **`--clk-mhz` defaults to 66.667 and this build runs at 75.** Bandwidth is
> computed as `(bytes / cycles) * clk_mhz`, so the default silently scales
> every number by 0.889 and mis-states the ceiling as 533 MB/s. Pass it, or let
> `pumice_char.resolve_clk_mhz()` read `clk_hz` out of the bitstream. The same
> class of error in the other direction once reported open-page reads at 123%
> of what the port can physically carry.
>
> Read section 8.5 with the `limiter` column, not only the bandwidth column. A
> policy sweep on a workload that cannot express the policy returns a flat
> table that is indistinguishable from a policy with no effect.

Leave `PREFILL` at its default (`point`). It re-fills the whole device before
every measurement so that points are independent; without it, a point that
corrupts cells is inherited by every later point that reads the region and
reported as *that* point's result. Chapter 3 lists the rest of the pitfalls,
and `docs/DDR2_BANDWIDTH_MEASUREMENT.md` carries the full treatment.

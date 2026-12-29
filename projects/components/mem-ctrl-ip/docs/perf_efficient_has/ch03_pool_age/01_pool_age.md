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

# The Pool Age

## The problem

Per-bank queues keep order inside a bank. They say nothing about order
between banks. A scheduler that always serves the bank with an open row can
leave a request in another bank waiting for a long time. The class needs to
know which waiting request is the oldest in the whole pool, and it needs to
know that without a search.

## The idea

Every queue entry carries an age, and the FIFO that holds the entry also
holds and steps the age. The rule (ST:1268-1294):

- **At the push** an entry gets the age of the youngest entry in the pool
  plus one. Into an empty pool it gets 0. The store keeps one register for
  this, `r_young` (ST:1296), and nothing else.
- **At every retirement** (a write commit or a read issue, anywhere in the
  pool) every age in every queue steps down by one and stops at 0.
- **The oldest entry in the pool is therefore the one at age 0.** No compare
  between entries is needed: each queue reads out an age-0 flag for the
  positions it exposes.

There is no stamp table, no per-slot counter and no retirement count beside
the queues. The age is a column of the FIFO. This is a ruling for the class:
the age comes out of `gaxi_age_fifo_sync`, which holds it and outputs it (the
Micro Architect, 2026-12-25; recorded at ST:1269-1270 and in
memory-controllers MC-058).

## Block diagram

### Figure 5.1: The pool age: given at the push from one youngest register, held in every bank FIFO entry, stepped toward 0 by every retirement, read out as age-0 flags

![The pool age](../assets/graphviz/03_pool_age.png)

**Source:** [03_pool_age.dot](../assets/graphviz/03_pool_age.dot)

The left column is the life of an entry. A push picks its age in the box
"Pushed age", the entry and its age go into a bank queue, the queue reads out
age-0 flags, and the aged-head counters turn a flag into the "aged" bit of a
head record. The right column is the retirement. The scheduler's fire is
combinational, so the store registers it first (`r_age_dec`, ST:1298-1305):
the fire of one cycle steps the ages in the next. The dashed arrows carry
that one strobe to the youngest register and to every queue.

The youngest register and the pushed-age box feed each other. The pushed age
is computed from the youngest age (ST:1306-1311), and a push loads its age
back into the youngest register (ST:1312-1316). When a retirement and a push
fall in the same cycle the new entry takes the youngest age without the plus
one, because every other age is stepping down in that cycle. The pushed age
is clamped at the top of the age field.

## From age 0 to "aged"

Being the oldest is not enough to change the pick; the oldest request is
often about to be served anyway. A head is marked aged only after it has sat
at age 0 for a number of cycles set by a register field,
`SCHED_POLICY.age_thresh`: the threshold minus one, so 1 marks a head the
moment it is the oldest (the wait counters are at ST:1515-1538, the enable
at ST:1519, the compare at ST:1536-1537). The field resets to 4 in both
members, and 0 turns the feature off. head2 is marked aged when the queue's
wait counter has reached the threshold and head2 itself is at age 0
(ST:1686, ST:1720). The store
builds the whole age column only when `HAS_AGE` is 1 (ST:139); both members
build it (GC:93, BC:112).

## What the scheduler does with it

Inside one class of command, the pick keeps only the aged requests if there
are any (`age_refine`, AB:767-770) and round-robins among what is left
(`rr_onehot`, AB:778-787). So the age changes the choice between banks that
want the same class of command. It does not let a request jump its own queue,
and it does not override JEDEC timing or the command-class alternation
(Chapter 6).

Two places where the age could also apply are built off in both members: the
row lane (`LANE_AGED`, AB:353-360) and the precharge courtesy
(`PRE_COURTESY_AGED`, AB:361-369). The two are lines of the scheduler
settings files, `CFG_LANE_AGED` 0 and `CFG_PRE_COURTESY_AGED` 0. Before
memory-controllers MC-063 each core carried them as core parameters
defaulted to the setting; MC-063 removed the core parameters and binds the
settings directly at the plane instance (GC:801-802, BC:1012-1013).

## What it cost and what it bought

Measured on the granite board build, before and after the pool age, same
board, same suite (285 cells at each clock, 0 mismatched), 2026-12-26;
tracker item memory-controllers MC-058 (`TRK/memory-controllers/task/active/MC-058.md`),
results in
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv/char_granite_board_mc058_old_vs_new_2026-12-26.csv`:

| Measure | Before (build of 2026-12-21) | With the pool age (2026-12-26) |
|---|---|---|
| Total throughput, 75 MHz | 602.1 MB/s | 619.2 MB/s |
| Mean read latency, 75 MHz | 63.6 cycles | 61.4 cycles |
| Maximum read latency, mean over cells, 75 MHz | 95.9 cycles | 91.4 cycles |
| Total throughput, 100 MHz | 807.0 MB/s | 830.1 MB/s |
| Mean read latency, 100 MHz | 63.9 cycles | 61.3 cycles |
| Maximum read latency, mean over cells, 100 MHz | 99.2 cycles | 95.1 cycles |
| ASAP7 controller area | 27,195.1 um2 | 29,823.2 um2 |
| ASAP7 flops | 26,318 | 28,244 |

: Table 5.1: granite before and after the pool age, board and ASAP7, 2026-12-26

Throughput is the mean over the 285 cells of write plus read. The latency
rows are means over the 282 cells that read in both passes; the last row of
each clock is the mean of each cell's maximum read latency. The area rows
compare commit acdf31cdd with commit 018d6c6ce, counters off, and are from
`asap7_area_granite_mc058_old_vs_new_2026-12-26.csv` in the same results
directory. The gabbro figures are in Chapter 10.

Nine counters (`mc_age_perf_counters`, registers `PERF_AGE_*`) record how
often the age changed a pick, and four read-back registers
(`PERF_QDEPTH_*`, against a threshold register) record how deep the queues
ran. They exist only in a build with the performance counters.
The granite board build leaves the counters out, so granite's figures are
from the simulated characterization suite (285 cells, counters built,
`research-ip/pumice-ddr2-lpddr2/dv/tests/perf/csv/granite_char_perf_mc058_qdepth.csv`):
the deepest write queue went past 8 entries in 103 cells and reached 15 or
16 in 78; the deepest read queue went past 8 in 99 cells and reached 15 or
16 in 68. The gabbro board build has the counters, and on its board pass
(189 cells) the write queue went past 8 entries in 92 cells and the read
queue in 99 (MC-058, 2026-12-26). That is the evidence that a bank queue
deeper than 8 is used. Both sets of figures were taken with the pool and the
queues at 16. Since 2026-12-29 (memory-controllers MC-065) granite runs a
pool of 8 with 8-deep queues and gabbro a pool of 16 with 8-deep queues;
what each size measured is in Chapter 12.

No formal property covers the pool age yet (Chapter 13).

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

# Arbitration and Scheduling

## One scheduler, FR-FCFS

Every controller in the family schedules first-ready, first-come-first-served:
of the requests whose next command is legal now, serve the one that has
waited longest, and prefer a command that uses an open row. The classes do
not differ in policy. They differ in how the pick is implemented
([common HAS, the plane stack](../../family_has/ch02_architecture/01_plane_stack.md),
line 124: "Every controller in the family schedules FR-FCFS. Two pick cores
implement it").

The two pick cores are named in the common package (PK:136-137). The research
class builds the per-entry core over its CAM store. The perf-efficient class
builds **BANK_PICK** (`mc_cmd_arb_bank`): a pick over per-bank head records.
With the per-bank FIFO store both members refuse any other core
(GC:615-617, BC:706-709).

## Block diagram

### Figure 6.1: The scheduler plane of the class: per-bank head records in, one FR-FCFS pick (BANK_PICK), the JEDEC gate at the fire, one command per cycle out

![The scheduler plane of the class](../assets/graphviz/04_scheduling.png)

**Source:** [04_scheduling.dot](../assets/graphviz/04_scheduling.dot)

The centre column is the command. The store's head records enter at the top.
The decode stage turns each record into a request for one command class and
registers it. The pick chooses one request. The fire checks the winner
against the live JEDEC timers and, if it passes, emits the command and tells
the store which slot to pop. The command goes into the release line, an
in-order FIFO that the DFI plane drains.

The two interfaces on the left are the other users of the command bus. The
init sequencer owns the bus until the DRAM is initialised. After that the
maintenance clients (refresh, ZQ, calibration reads) raise requests that the
pick serves ahead of host traffic, in a fixed order. The dashed arrows at
the bottom are the two helpers the fire talks to: the timers, which record
every command and answer "is this legal now", and the page policy, which
decides when a row closes. The note at the top right lists what software can
change at run time.

## Three stages

BANK_PICK is three stages (AB:7-60), cut so that each starts from flops:

| Stage | What it does | Starts from |
|---|---|---|
| Decode | For each (bank, direction) pair, turn the head record and the bank's open-row image into one request: COL if the row is open and matches, PRE if another row is open, ACT if the bank is closed. A request is raised a little before the bank's timer opens, so the pick is ready when the command becomes legal | head-record registers in the store |
| Pick | Choose the command class, keep the aged requests of that class if any, round-robin among the rest, and register the winner | request registers |
| Fire | Re-check the winner against the live timers; apply maintenance override; decide auto-precharge; emit the command and the pop | winner register |

: Table 6.1: The three stages of BANK_PICK

Checking legality again at the fire is what lets the first two stages work
from slightly stale information. A winner that is not legal at the fire is
not emitted; nothing illegal reaches the DRAM because of the pipeline.

Because the store's records are one cycle behind the fire, the pick keeps a
short shadow of what it has just popped (`r_shadow`, AB:2766) so that it does
not pick the same head twice.

## Order between banks

Inside the chosen class the order is: aged requests first (Chapter 5), then
round-robin (AB:767-770, AB:778-787). Round-robin alone has no memory of how
long a bank has waited; the pool age supplies it.

## Command classes and direction

Two choices are made before the round-robin.

**Column or row.** A column command moves data; a row command (ACT, PRE)
prepares a bank. The pick alternates between the two classes when both are
wanted (class select, AB:1424-1438), so preparing the next bank does not
starve the data and the data does not starve the preparation.

**Read or write.** Changing direction on the DRAM data bus costs
turnaround time, so the pick holds a direction (`r_dir`, AB:2753) and stays
with it while it has work, up to a cap. The rules for when it flips, how long
it holds an idle direction and whether reads take priority are set by build
parameters and register fields, with the recommended values as the defaults;
each member's scheduler chapter lists which is which.

Since 2026-12-28 the build values of these settings are in one file per
member: `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_sched_cfg.svh`
and `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_sched_cfg.svh`.
granite's file is the class reference, and gabbro's differs from it in
one value, the restart quiesce (Chapter 3, "One settings file per
member"). The values per controller are in the shared scheduler chapter,
`docs/shared_mas/ch_scheduler_plane/01_scheduler_plane.md`, section
"Which controller sets what" (Tables 8.2a, 8.2b and 8.2 of the common-ip MAS).

## The row lane

One command per cycle is the DRAM command bus's limit only at 1:1. With a
geared PHY the controller has several command phases per cycle, and a
column on one phase leaves room for a row command to a different bank on
another. The class uses that: beside the main pick, a small second pick
(`mc_row_lane`) chooses one extra ACT or PRE for a bank the main command does
not touch. Both members build it (`DUAL_ISSUE`, GC:76, BC:88). A register
field, `SCHED_POLICY.dual_issue`, enables it at run time (GC:425-428,
BC:518-521). The field resets to 1 on both members since
memory-controllers MC-063; before, it reset to 1 on granite and to 0 on
gabbro, where the host program set it. The reset alone does not start the
lane: it also needs a row phase different from the read and write phases,
and the phase registers reset to 0, so the lane runs once the host has
programmed the phases (GC:427, BC:520). On granite the lane runs only when
the memory type is DDR2 (GC:426). The row lane never issues a column.

## Page policy

When a column is the last one waiting for its row, the scheduler must decide
whether to close the row with it (auto-precharge) or leave it open for a
request that may come. `mc_page_policy` makes that decision from the head
record's "same row behind" and "nothing behind" bits, a short history of
whether closing early was right, and idle timers. A register field selects
one of five settings (the build default, static open, static close, fixed
open, hybrid); it resets to hybrid in both members. The modes and their
fields are in each member's MAS.

One rule of the close-page setting is a build option of the pick: the
close-page sibling hold (`BANK_AP_SIBLING_HOLD`). When the entry behind
the head in the same queue is to the same row, the pick holds the
auto-precharge so that the sibling issues on the open row. Both members
build it (GC:799, BC:1010): granite as before, gabbro since 2026-12-28,
when its settings were aligned to granite's. On the gabbro board that one
change took the mean total over 189 cells from 2,611.0 to 3,501.4 MB/s
(Chapter 10).

## Refresh and maintenance

Maintenance follows one rule across the family: a client requests the bus
and waits; it never preempts a command in flight (family doctrine 2,
`common-ip/docs/02_family_doctrine.md`). The fire serves requests in a fixed
order: init, then refresh, then ZQ, then other maintenance, then host
traffic (AB:1764-1816).

Where the refresh controller sits differs by technology. granite builds the
scheduler plane's own DDR2 refresh controller; gabbro builds a DDR3 refresh
controller outside the plane and passes its request in (Chapters 9 and 10).
The plane has one interface for both.

## The timers

`mc_bank_timers` keeps, per bank, the open row and the earliest cycle each
command class is legal. `mc_global_timers` keeps the spacings that cross
banks (column to column, ACT to ACT, the limit on activates in a window, read
and write turnaround). Every timing value is a register field, so one bitstream covers
every speed grade and clock the PHY supports. The plane already carries the
bank-group timers that DDR4 needs (`NUM_BG`, SP:47, SP:1023); the
BANK_PICK pick has no bank-group view and does not use the shorter
different-group spacings (SP:1025-1028; Chapter 11). Since
memory-controllers MC-063 the plane holds a stand-in for a BANK_PICK build
with more than one bank group: it spaces every pair at the larger,
same-group value (SP:1029-1032) and drives `cmd_bg_o` from the upper bits
of the command's bank, because BANK_PICK leaves the bank group in the
command word at 0 (SP:2006-2011). granite and gabbro have one bank group
and do not build it; diorite, with 4 bank groups, does (DC:132, Chapter 11).

## diorite

diorite binds the same plane with the same pick core (BANK_PICK,
`diorite_sched_cfg.svh:19`) and granite's settings but two (Table 3.5).
The one that changes this chapter is the row lane: diorite does not build
it (`CFG_DUAL_ISSUE` 0, `diorite_sched_cfg.svh:25`), because the DFI 4.0
plane takes one command per DFI cycle and has no row-lane port
(memory-controllers MC-066). Every statement above that begins "both
members" is about granite and gabbro. diorite's `SCHED_POLICY.dual_issue`
field is stored and read back and has no effect (`diorite_csr.rdl:511`).
Its init sequencer, refresh controller and ZQ client sit outside the plane,
as gabbro's init and refresh do (DC:139-141, DC:804, DC:906, DC:952). None
of it is measured.

## What this chapter does not cover

The pick's parameters, the direction rules in full, the auto-precharge rules
and the waveforms are in each member's scheduler chapter
([granite](../../granite_mas/ch05_scheduler/01_scheduler_plane.md),
[gabbro](../../gabbro_mas/ch05_scheduler/01_scheduler_plane.md)). diorite's
book, `docs/diorite_mas/`, was being written on 2026-12-29.

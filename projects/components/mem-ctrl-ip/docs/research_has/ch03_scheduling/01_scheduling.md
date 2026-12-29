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

This chapter describes the second defining idea of the research class: how
one command is chosen each cycle. It is read from
`common-ip/rtl/macro/mc_scheduler_plane.sv`,
`common-ip/rtl/fub/mc_bank_head_records.sv`,
`common-ip/rtl/fub/mc_cmd_arb_bank.sv` and `common-ip/rtl/fub/mc_row_lane.sv`
at commit ae51a748f with the fixes of 2026-12-27 applied. Paths are
relative to `projects/components/mem-ctrl-ip/`.

## The idea in one paragraph

The scheduler does not look into the store. For each bank and direction it
is shown at most two records, the oldest and the next, already registered.
One pick core chooses among those and the maintenance requests, and issues
one command word per cycle. A record that wins keeps winning until it has
issued its last burst, so a transfer streams. While it streams, a second
lane opens the next record's row on another bank in the same command word.

## Per-bank head records

`mc_bank_head_records` turns a CAM's per-entry vectors into the contract
the scheduler reads. For each bank it finds the oldest schedulable record
(**head**) and the one behind it (**head2**) from the age matrix, and
registers both. The scheduler plane sees only those flops: no array view,
no pointer-indexed read, and no state of another plane crosses the boundary
combinationally (`mc_bank_head_records.sv:8-14`).

The reason is recorded with the block. An earlier core read its head views
combinationally out of the store arrays and reached -35 ns worst negative
slack at 75 MHz, on a 56-level cone that spanned two planes
(`mc_bank_head_records.sv:16-20`).

Each head record carries what the pick needs and nothing else:

| Carried | Meaning |
|---|---|
| vld, slot | A schedulable record exists, and its handle: the pick commits or issues by slot. The record carries no row or column; the pick core reads the command payload from the store by slot, and the bank is the record's index |
| behind_empty | No younger schedulable record of this bank waits behind this one |
| hit | The record's row is the bank's open row, as of the cycle the record was formed |
| behind_same_row | More is coming on this row: the record's own `left` is above 1, or a younger record of the same bank and row is queued or pending |
| age_exceed | The record has waited past the age threshold. Once set, the flag holds until the record leaves the store |
| gated, more, more2, gate-soon | The record lock's facts: the read same-id gate, `left` above 1 and above 2, and the early-request hint |

: Table 5.1: What a head record carries (`mc_bank_head_records.sv:22-41`, `:84-104`; `common-ip/rtl/includes/mc_common_pkg.sv:139-184`, `:236-257`; the age flag: `common-ip/rtl/fub/mc_rec_wr_cam.sv:731-734`, `common-ip/rtl/fub/mc_rec_rd_cam.sv:592-595`)

Beside head and head2 there is one more registered record per bank, the
**row-hit lane**: the oldest column candidate of the bank whose row is the
open row (`mc_common_pkg.sv:221-226`; `mc_bank_head_records.sv:73-82`).
It is what lets a bank serve a ready record that is not its oldest.

### Exact records

On the record store the head records carry no lag. Each CAM reports what
its next clock edge will do (one insert, one step or pop), and the records
register the state after that edge (`mc_bank_head_records.sv:48-70`). The
RTL calls this `HEAD_EXACT`; the record store always builds it
(`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:1095`,
`CFG_HEAD_EXACT`).

The other form registers the records from the CAM flops alone, one cycle
behind, and the pick core covers the lag with a pop shadow
(`mc_cmd_arb_bank.sv:56-64`). pumice, scoria and andesite all build the
exact form (Chapters 8 to 10).

## Every scheduler is FR-FCFS

The scheduling policy of the class, and of the family, is first-ready,
first-come-first-served: among requests that can issue now, prefer the one
that needs no row command, and among equals the oldest. The family has
built it two ways:

- `mc_cmd_arb_frfcfs`, the per-entry core. It classifies and ranks every
  store entry each cycle. It was pumice's core until the record store and
  is retired for pumice
  (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:97-101`, `:530-532`).
  No member of the class builds it since 2026-12-27; scoria's core
  refuses it, and andesite's wrapper lost the branch that selected it
  when memory-controllers MC-063 removed its `REC_STORE` parameter
  (Chapters 9 and 10).
- `mc_cmd_arb_bank`, the BANK_PICK core. It reads the per-bank head
  records. pumice, scoria and andesite build it.

The family's common MAS states the rule: both cores "are FR-FCFS
schedulers; they differ only in the hardware that implements it"
(`docs/shared_mas/ch_scheduler_plane/01_scheduler_plane.md`).
A new scheduler in this class is therefore a new implementation of the
same policy, and it is compared against the others on that footing.

In BANK_PICK the policy lands like this. Inside a bank, the head is the
oldest record, and the row-hit lane offers the oldest record that is ready
on the open row ahead of an older one that needs a row change. Across
banks, a rotor walks the requests, with the age flag as a priority overlay
(`mc_cmd_arb_bank.sv:27-37`).

## The scheduler plane

### Figure 5.1: The scheduler plane

![The scheduler plane](../assets/graphviz/04_scheduler_plane.png)

**Source:** [04_scheduler_plane.dot](../assets/graphviz/04_scheduler_plane.dot)

Read the figure top to bottom. Everything that wants the command bus
arrives on the wide edge of the pick: maintenance on the left (init
commands, ZQ and mode-register reads, and the refresh controller's
request), the head records in the centre. The solid arrows are requesters.
The dashed arrows on the right are not requesters: the streak cap, the
page policy and the timers shape or gate the pick. One command word per
cycle leaves the narrow edge, passes the release line, and crosses to the
DFI plane.

The plane is `mc_scheduler_plane`, shared by the family. pumice sets it to
BANK_PICK on exact records with the record lock, the streak cap and the
row lane
(`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:1077-1151`).
scoria sets it the same way
(`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:1113-1189`).
andesite sets it through its wrapper, without the row lane, and with one
tCCD and one tRRD for every command pair because BANK_PICK has no view
of DDR4 bank groups
(`research-ip/andesite-ddr4-lpddr4/rtl/macro/andesite_scheduler_plane.sv:598-656`,
`:673`; the bank-group stand-in is in the common plane since
memory-controllers MC-063, `common-ip/rtl/macro/mc_scheduler_plane.sv:1029-1032`,
`:2006-2014`; memory-controllers ISSUE-030, Chapter 10).
Each member takes these settings from its own scheduler settings file,
with pumice's as the class reference (Chapter 3, "One settings file per
member").

### Maintenance never preempts

Refresh and calibration are guests on the command bus. They raise a
request, the pick grants them a window, and they wait their turn; they
never cut into a transfer in flight. This is family doctrine 2
(`common-ip/docs/02_family_doctrine.md`, section 2). Init is different by
construction: until `init_done` the init sequencer owns the bus and
nothing else is running.

The refresh controller is a generation block (Chapters 8 to 10). It counts
the refresh interval, keeps a backlog of refreshes owed, and may postpone
or pull in refreshes within the JEDEC window so that a refresh lands when
the bus is quiet (`common-ip/rtl/fub/mc_xddr2_refresh_ctrl.sv:8-40`).

### Timers are the JEDEC authority

`mc_bank_timers` and `mc_global_timers` hold every enforced spacing as a
counter loaded from a CSR. The pick reads them twice: an advisory
lookahead in the decode, so a request arrives at the fire stage as its
gate opens, and the live bits at the fire, which decide
(`mc_cmd_arb_bank.sv:21-25`, `:39-54`). Every timing is a count of
controller clock cycles, programmed by software; a change of clock
frequency invalidates the whole set at once (family doctrine 6,
`docs/family_has/ch04_doctrine/01_new_doctrines.md`).

### The command release line

`mc_cmd_release` is an in-order command FIFO between the pick and the DFI
plane. It holds each command for a fixed delay so that a write's data
reaches the DFI ahead of its command. While no write is in the line,
commands skip the delay (the fast release). The delay is a build
parameter (`CMD_DELAY`); the fast release and its re-arm rule are runtime
fields, both reset on
(`common-ip/rtl/fub/mc_cmd_release.sv:8-15`;
`common-ip/regs/mc_sched_csr.rdl:112-117`;
`research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl:678-684`).

## The pick core: BANK_PICK

### Figure 5.2: BANK_PICK and the row lane

![BANK_PICK and the row lane](../assets/graphviz/05_bank_pick.png)

**Source:** [05_bank_pick.dot](../assets/graphviz/05_bank_pick.dot)

Read the centre column top to bottom: head records, decode, arbiter,
winner register, fire, command word. Those are the three stages of the
core, and every stage is fed by flops only. The right-hand column is the
row lane: a second, smaller pick with its own register, fed by the same
decode. The two meet at the fire stage, which is the only place a command
is allowed onto the bus.

A **pair** is one bank in one direction; with 8 banks there are 16 pairs.

**Decode** classifies each pair's candidate against its bank: the row is
open and matches, a column; the bank is open on another row, a precharge;
the bank is closed, an activate. Each class is gated by the timer
lookahead (`mc_cmd_arb_bank.sv:21-25`).

**Arbiter** picks one pair. A rotor walks the requests; the age flag
overrides it; after a row command it prefers a column and after a column a
row command, so one bank's activates interleave with another's columns;
and a direction register keeps columns in one direction until that
direction runs dry or a limit is hit. The winner is a pair number and an
operation class. No payload is in this loop
(`mc_cmd_arb_bank.sv:27-37`).

**Fire** is the JEDEC authority. It re-reads the live timer bits for the
winner's bank, the live row image, the column spacing, the direction
turnarounds and the refresh blocks. A winner waiting on a timer holds its
place; a winner whose class no longer applies is released and picked again
(`mc_cmd_arb_bank.sv:39-54`).

### The record lock

On a per-burst store the search after a column starts at the next pair,
so pairs alternate. With records the core builds the record lock
(`REC_LOCK`, `mc_cmd_arb_bank.sv:132-153`, `:332-341`):

- after a column of a record with more bursts, the next search starts at
  the same pair;
- the column-to-column speculation fires for that record whatever else
  requests, so one record issues one column per cycle where the column
  spacing allows;
- a column needs the record's same-id gate open (Chapter 6); a gated
  record is still a row candidate;
- no column of a record with a burst behind it carries auto-precharge.

The lock ends at the record's last burst, at the direction batch cap when
the other direction has a column, when an aged request elsewhere wins,
at refresh or maintenance, and at the streak cap.

### The row lane (dual issue)

A DFI command word has more than one phase when the controller clock is
slower than the DRAM clock. The row lane uses a spare phase: a demand
activate or precharge to another bank rides the same command word as a
column (`mc_cmd_arb_bank.sv:83-115`; `common-ip/rtl/fub/mc_row_lane.sv:8-41`).

Its rules keep it cheap and safe:

- it carries row commands only, one per word, so the activate-to-activate
  spacings still see one activate per cycle;
- it fires only beside a main-lane column, never beside a main-lane row
  command, refresh, init or maintenance, and never into an idle slot;
- it never goes to the main winner's bank;
- its candidates are row requests whose bank has no column pending;
  activate before precharge, then age, then the rotor;
- the main pick treats "a row can ride" as "a row was just issued" and
  keeps taking columns, so a rideable row no longer costs a column slot.

The lane is a build option (`DUAL_ISSUE`) with a runtime enable
(`SCHED_POLICY.dual_issue`). With the option not built the core is the
single-issue core, and that equivalence is a formal proof
(`mc_cmd_arb_bank.sv:113-115`). Whether the lane can run depends on the
technology and the gear ratio: it needs a phase in the word that is free
of the column phases, and each member enables it for its DDR memory type
only. Chapters 8 to 10 say where it is built.

### Direction

Reads and writes share the data bus, and turning it round costs the
read-to-write or write-to-read spacing. The direction register decides
when to turn. pumice runs it in two layers, both built into the core and
both set from registers:

- **Read priority** (`HAS_RD_PRIO`, `mc_cmd_arb_bank.sv:247-260`): a read
  hold has no batch cap; a write hold is capped at a number of columns;
  the bus leaves the reads when a write head has waited a set number of
  cycles with no write column.
- **The adaptive switch** (`DIR_ADAPT`, `mc_cmd_arb_bank.sv:294-331`): the
  bus leaves the current direction only when the other side has work and
  one of these holds: the current direction is dry; it is stalled (no
  column of its own for longer than the turnaround the switch would cost);
  the other side starves; or the write queue depth passes a watermark.

Every threshold is a runtime field (`SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`;
`common-ip/regs/mc_sched_csr.rdl:386-428`;
`research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl:934-945`). The
rule it replaced, "turn the moment the current direction has no column
pending", turned the bus 97 times in one concurrent cell where the
per-entry core turned 10 (`mc_cmd_arb_bank.sv:294-297`).

### Page policy and close on drain

When a row's last column issues, the controller can close the row with
that column (auto-precharge), close it later with a precharge, or leave it
open. `mc_page_policy` decides per bank, in one of a few runtime modes:
always open, always close, open with an idle timeout (the reset mode), or
the idle timeout plus an auto-precharge when the row's queue drains
(`PAGE_POLICY_CFG.policy_mode`,
`common-ip/regs/mc_sched_csr.rdl:185-195`;
`research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl:693-695`;
`common-ip/rtl/fub/mc_page_policy.sv`).

The record makes "last column of the row" exact. A column carries
auto-precharge only when it is the record's last burst and no other record
of that bank and row is queued or pending behind it
(`mc_bank_head_records.sv:88-93`; `mc_cmd_arb_bank.sv:80-81`).

### The streak cap: fairness by AXI id

A record streams to the end of its page chunk, and a row-hit stream can
be followed by another on the same row. Something has to bound how long
other requests wait. The streak cap does
(`common-ip/rtl/macro/mc_scheduler_plane.sv:166-180`, `:181-187`):

- the plane counts the stream on one (bank, row): consecutive column
  commands, or serviced records under the record lock;
- when the count reaches the cap and records of other AXI ids wait, it
  takes the waiting records as a batch and hides everything else from the
  pick until the batch has issued (or 1,023 cycles pass);
- then the stream resumes.

Under the record lock a second trigger, a column backstop
(`STREAK_COL_N`), bounds the wait whatever the record length. On the
record store the cap is always built, on by default at 32
(`SCHED_FAIR_CFG`, `pumice_csr.rdl:988-992`; `pumice_core.sv:1121`). The
batch also ends the record lock.

scoria builds the same cap and resets it on at 32 since 2026-12-28; it
was 16 before
(`research-ip/scoria-ddr3-lpddr3/rtl/macro/scoria_csr.rdl:1029`). In
simulation on the record-store tree of 2026-12-27, with the scoria
board's multi-generator traffic and the cap on at 16, the core issued
about 955 columns per 1,000 cycles and no fairness batch ends on the
1,023-cycle escape; two scoria top-suite cells hold that (Chapter 9;
scoria MAS, chapter "Area, Timing and Board Results").

## What bounds a request's wait

Three mechanisms bound waiting, at three scales:

| Scale | Mechanism | Setting (pumice) |
|---|---|---|
| Inside one bank and row | The streak cap and its column backstop | `SCHED_FAIR_CFG.streak_cap` (reset 32); `STREAK_COL_N` (build, 2048) |
| Between banks of one direction | The rotor and the age overlay | `SCHED_POLICY.age_thresh` |
| Between directions | The direction register: starvation bound, write cap | `SCHED_DIR_STARVE.starve` (reset 128 cycles) |

: Table 5.2: What bounds a request's wait (`pumice_csr.rdl:678-684`, `:943-945`, `:988-992`; `mc_scheduler_plane.sv:181-187`)

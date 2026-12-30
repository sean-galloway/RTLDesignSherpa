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

# Sizing Ranges and Configuration

## Two kinds of setting

A class member is set at two times.

- **At build**, by parameters: anything that changes a width, a depth or
  whether a block exists.
- **At run time**, by register fields: everything else. The rule of the
  class is that a setting is a runtime register field wherever that is safe,
  and that every mode resets to its recommended value, so a controller that
  software never touches runs the recommended configuration (family
  doctrine 1, `common-ip/docs/02_family_doctrine.md`; ruling of the Micro
  Architect, date not recorded).

Sizing is given below as the range the shared RTL supports and the value
each member's board build uses. A range, not a single number, is the class's
statement; the value belongs to the build (ruling of the Micro Architect,
date not recorded).

## Build-time sizing

| Knob | What it sizes | Range the RTL supports | granite, Nexys A7 | gabbro, Genesys2 |
|---|---|---|---|---|
| `NUM_ENTRIES` | Slots per direction (the pool, and the write-data buffer) | above the queue's read-ahead of 2 (AF:330) and at most 256, the width of the slot field in a head record (PK:140) | 8 (GC:43; 16 until 2026-12-29 (memory-controllers MC-065)) | 16 (BC:74, `gabbro_sched_cfg.svh:16`, `gabbro_pkg.sv:61`; the second ruling of 2026-12-29 kept it) |
| `NUM_BANKS` | Bank queues per direction | set by the DRAM | 8 | 8 |
| `BANK_FIFO_DEPTH` | Depth of one bank queue | 0 (= pool depth) or a smaller depth (ST:128) | 0, so 8 (GC:77) | 8 (BC:97; 0 until 2026-12-29) |
| `BANK_CAP_MIXED` | Bank queue cap while both directions hold entries | 0 (off) up to the pool depth (ST:134) | 6 (GC:92) | 6 (BC:108) |
| `HEAD2_EN` | Second issue candidate per queue | 0 or 1 (ST:151) | 1 (GC:78) | 1 (BC:98) |
| `HAS_AGE` | The pool age column | 0 or 1 (ST:139) | 1 (GC:93) | 1 (BC:112) |
| `RD_RET_DEPTH` | Read return ring slots (reads in flight) | a power of two (RR:48) | 64 (GCT:612-616; core default 32, GC:44) | 32 (BC:75) |
| `DUAL_ISSUE` | The row lane | 0 or 1 | 1 (GC:76) | 1 (BC:88) |
| `DFI_RATE` | Command phases per cycle | must equal the PHY's | 2, or 4 as a rig option (GCT:224-228) | 4 (`gabbro_pkg.sv:35`) |
| `DRAM_BL` | DRAM burst length, fixed per build | 4 or 8 | 4, or 8 with the 1:4 option (GCT:231-235) | 8 (`gabbro_pkg.sv:41`) |
| `DFI_CDC_EN` | Clock crossing between controller and PHY clock | 0 or 1 | 0 on the board (core default 1, GC:84) | 0 on the board (BC:100) |
| Row width | Row address bits | set by the DRAM | 13 (GCT:29) | 15 (`gabbro_pkg.sv:33`) |
| `NARROW_EN` | Narrow-transfer packing in the axi4-plane | 0 or 1; 1 needs the read return ring (`common-ip/rtl/macro/mc_axi4_plane.sv:197-199`) | 0 | 1 (`gabbro_char_top.sv:71`) |
| `RD_RETURN_RING` | The axi4-plane's read return: the ring, or an issue-order FIFO | fixed at 1 for this class | 1 (GC:504) | 1 (BC:598) |
| Performance counters | `mc_perf_counters`, `mc_age_perf_counters` | built or not (`GRANITE_PERF_CNT`, `GABBRO_PERF_CNT`) | not built (rig default 0, `granite_char_harness.sv:71`) | built (`build-gabbro/Makefile:48`) |
| Monitor plane | `mc_ocelus_plane` | built or not (`HAS_MON`) | not built (rig default 0, `granite_char_harness.sv:75`) | not built (rig default 0) |

: Table 12.1: Build-time sizing: the supported range and each member's board value

diorite has no board build, so it has no column in Table 12.1. Its core
defaults, a simulation design point that is not measured (Chapter 11), are:

| Knob | diorite, core default |
|---|---|
| `NUM_ENTRIES` | 16 (`diorite_sched_cfg.svh:18`, DC:96) |
| `NUM_BANKS` | 16, the flat index of 4 bank groups of 4 banks (`diorite_pkg.sv:40-41`) |
| `BANK_FIFO_DEPTH` | 8 (DC:110) |
| `BANK_CAP_MIXED` | 6 (DC:119) |
| `HEAD2_EN` | 1 (DC:111) |
| `HAS_AGE` | 1 (DC:122) |
| `RD_RET_DEPTH` | 32 (DC:97) |
| `DUAL_ISSUE` | 0: the DFI 4.0 plane has no row lane (`diorite_sched_cfg.svh:25`) |
| `DFI_RATE` | 4 (`diorite_pkg.sv:45`) |
| `DRAM_BL` | 8 (`diorite_pkg.sv:50`) |
| `DFI_CDC_EN` | 1 (DC:113) |
| Row width | 15 (`diorite_pkg.sv:42`) |
| `NARROW_EN` | 0 (DC:116) |
| `RD_RETURN_RING` | 1 (DC:567) |
| Performance counters | not built by default (`DIORITE_PERF_CNT` 0, DC:129) |
| Monitor plane | not built by default (`HAS_MON` 0, DC:131) |

: Table 12.1a: diorite's core defaults, working tree of 2026-12-29 (simulation design point, not measured)

`NUM_ENTRIES` and `DUAL_ISSUE` take their defaults from each member's
scheduler settings file, as does every build option of the pick
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_sched_cfg.svh`,
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_sched_cfg.svh`;
GC:32, BC:60). granite's file is the class reference; gabbro's differs in
`CFG_RESTART_QUIESCE` only (Chapter 3, "One settings file per member").
The values per controller are in the shared scheduler chapter,
`docs/shared_mas/ch_scheduler_plane/01_scheduler_plane.md`, section
"Which controller sets what" (Tables 8.2a, 8.2b and 8.2 of the common-ip MAS); this chapter does not repeat them.

Three notes on the table.

The lower bound on `NUM_ENTRIES` is the one elaboration check the queue
carries; the upper bound is the 8-bit slot field. The class has been built
and measured at pools of 8 and 16 on both members, and on gabbro's board
also at a pool of 12 and at a pool of 16 with 8-deep queues. The evidence that bank
queues deeper than 8 are used when they exist is in Chapter 5.

The values were set by two rulings of the Micro Architect on 2026-12-29
(memory-controllers MC-065); both members ran a pool of 16 with 16-deep
queues before. The first: "let's keep the fifo system at 8 entries for
granite/gabbro and others that use this store." The scheduler settings
file of granite carries 8 (diorite's carries gabbro's 16 with a `DRIFT`
comment, a starting value for DDR4 that is not measured), and with `BANK_FIFO_DEPTH` 0 a
granite bank queue is 8 deep as well; the research class, which builds the
CAM store, stays at 16. The second, for gabbro alone, after its board
trials: "Pool 16, queues 8 deep". gabbro's settings file carries 16 with a
`DRIFT` comment against granite's 8, and its core and top set
`BANK_FIFO_DEPTH` 8.

Measured at pool 8 with 8-deep queues against pool 16 with 16-deep queues;
every bandwidth change in this chapter is the mean of the per-cell percent
change. granite, ASAP7, controller only: 32,859.2 to 29,700.6 um2, the
store 7,522.8 to 4,620.6 um2. granite on the Nexys A7, 285 cells per clock,
0 mismatches: total 619.2 to 593.6 MB/s at 75 MHz and 830.1 to 795.3 MB/s at
100 MHz, a change of -3.0 percent at each clock (write -5.0, read -1.0),
mean read latency 67.2 to 58.6 and 67.2 to 58.1 cycles. gabbro on the
Genesys2 at 100 MHz, 189 cells, 0 mismatches: total 3,501.1 to 3,217.4
MB/s, a change of -6.1 percent (write -9.5, read -2.8), mean read latency
71.7 to 66.3 cycles. The loss is on the write side and is largest where the
traffic is spread across many banks at once, and gabbro's write loss is
about twice granite's.

The gabbro trials then separated the pool from the queue depth. Against
pool 16 / depth 16, on the same 189 cells with no mismatch: pool 12 / depth
12 changes the total by -0.2 percent (write -0.3, read 0.0; worst cell
-6.9 percent), and pool 16 / depth 8 by -0.2 percent (write -0.4, read 0.0;
worst cell -5.4 percent). The whole board design is 54,098 LUT / 50,645 FF
at 16 / 16 with a worst setup slack of +0.533 ns, 51,352 / 48,954 and
+0.646 ns at 8 / 8, 53,215 / 49,905 and +0.712 ns at 12 / 12, and 52,644 /
49,692 and +0.771 ns at 16 / 8. On the one cell whose counters were read,
the loss at a pool of 8 is the pool and not the queue depth: with 8 slots
over 8 banks each bank queue holds one record, the head has no follower and
the page policy closes the row on every command, while the queues never
exceed 3 at a pool of 12 or 16. No ASAP7 or controller-only figure exists
yet for pool 16 / depth 8. The full tables, the counters and the timing
comparison with granite are in the store chapter shared by the granite and
gabbro MAS (`docs/shared_mas/ch_store_bank_fifo/01_store.md`, section
"Pool size and queue depth (MC-065, 2026-12-29)").

For the other knobs no upper bound is enforced in the RTL. Area and the
pick's timing set the practical limit, and neither has been measured above
16 for this class.

The granite board top does not pass the counter parameter, so the harness
default of 0 holds in every board build. It builds the monitor plane only
when the build defines `GRANITE_HAS_MON` (GCT:597-599); the kept record of
the 2026-12-26 builds shows no such define.

## Runtime configuration

The register fields fall into the same groups for every member:

| Group | Examples | Reset value |
|---|---|---|
| Mode registers | the values the init sequence loads | the member's recommended set |
| JEDEC timings | every spacing the scheduler enforces, in controller cycles | the register description's reset values; the host program writes the values for the clock and speed grade |
| Init control | the waits between init steps; force a re-init | - |
| Refresh | interval; on gabbro, postpone and pull-in | strict refresh |
| Scheduler policy | age threshold; direction rules and caps; row lane enable; page-policy mode | age threshold 4; hybrid page policy; row lane enable 1 on both members since memory-controllers MC-063 (gabbro's was 0), running once the host has programmed the DFI phases; fast read release and span re-arm on (register fields on both members since MC-063). The scheduler registers are one shared block at the same offsets in both maps (`docs/shared_mas/ch_sched_registers/01_sched_registers.md`) |
| Address map | which address bits select bank, row, column | the default map |
| PHY timing | write latency, read-enable delay, phase selects | per build |
| Maintenance | ZQ interval and placement | gabbro: ZQCS off |
| Status and counters | init done, error flags, the counter read-backs | - |

: Table 12.2: Runtime configuration groups

The exact fields, offsets and reset values are each member's register
chapter. Software should address registers by name through the generated
register map, not by offset.

Because a configuration field is written before traffic and then held, the
board constraints treat the paths from those fields as false paths
(Chapter 8). A field that is safe to change under traffic is still timed.

## What is deliberately not configurable

- **The store type.** Per-bank FIFO queues are the class.
- **The read return.** The ring, always (Chapter 7).
- **Combining, snarf and the shared address mapper.** The single axi4-plane
  does not carry them. The core parameters `STORE_MERGE_EN`, `HAS_SNARF`
  and `SHARED_ADDR_MAP` still exist and must be 0: either core stops
  elaboration when one is set (GC:487-489, BC:581-583).
- **The pick core.** BANK_PICK; with the class's store any other value
  stops elaboration.
- **The gear ratio and burst length at run time.** They change bus widths
  and must match the PHY.

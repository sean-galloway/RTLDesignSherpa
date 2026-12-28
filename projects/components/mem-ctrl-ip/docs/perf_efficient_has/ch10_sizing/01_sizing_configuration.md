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
| `NUM_ENTRIES` | Slots per direction (the pool, and the write-data buffer) | above the queue's read-ahead of 2 (AF:330) and at most 256, the width of the slot field in a head record (PK:140) | 16 (GC:41) | 16 (BC:72, `gabbro_pkg.sv:59`) |
| `NUM_BANKS` | Bank queues per direction | set by the DRAM | 8 | 8 |
| `BANK_FIFO_DEPTH` | Depth of one bank queue | 0 (= pool depth) or a smaller depth (ST:128) | 0, so 16 (GC:75) | 0, so 16 (BC:95) |
| `BANK_CAP_MIXED` | Bank queue cap while both directions hold entries | 0 (off) up to the pool depth (ST:134) | 6 (GC:90) | 6 (BC:106) |
| `HEAD2_EN` | Second issue candidate per queue | 0 or 1 (ST:151) | 1 (GC:76) | 1 (BC:96) |
| `HAS_AGE` | The pool age column | 0 or 1 (ST:139) | 1 (GC:91) | 1 (BC:110) |
| `RD_RET_DEPTH` | Read return ring slots (reads in flight) | a power of two (RR:48) | 64 (GCT:612-616; core default 32, GC:42) | 32 (BC:73) |
| `DUAL_ISSUE` | The row lane | 0 or 1 | 1 (GC:74) | 1 (BC:86) |
| `DFI_RATE` | Command phases per cycle | must equal the PHY's | 2, or 4 as a rig option (GCT:224-228) | 4 (`gabbro_pkg.sv:35`) |
| `DRAM_BL` | DRAM burst length, fixed per build | 4 or 8 | 4, or 8 with the 1:4 option (GCT:231-235) | 8 (`gabbro_pkg.sv:41`) |
| `DFI_CDC_EN` | Clock crossing between controller and PHY clock | 0 or 1 | 0 on the board (core default 1, GC:82) | 0 on the board (BC:98) |
| Row width | Row address bits | set by the DRAM | 13 (GCT:29) | 15 (`gabbro_pkg.sv:33`) |
| `NARROW_EN` | Narrow-transfer packing in the axi4-plane | 0 or 1; 1 needs the read return ring (`common-ip/rtl/macro/mc_axi4_plane.sv:197-199`) | 0 | 1 (`gabbro_char_top.sv:71`) |
| `RD_RETURN_RING` | The axi4-plane's read return: the ring, or an issue-order FIFO | fixed at 1 for this class | 1 (GC:501) | 1 (BC:595) |
| Performance counters | `mc_perf_counters`, `mc_age_perf_counters` | built or not (`GRANITE_PERF_CNT`, `GABBRO_PERF_CNT`) | not built (rig default 0, `granite_char_harness.sv:71`) | built (`build-gabbro/Makefile:48`) |
| Monitor plane | `mc_ocelus_plane` | built or not (`HAS_MON`) | not built (rig default 0, `granite_char_harness.sv:75`) | not built (rig default 0) |

: Table 12.1: Build-time sizing: the supported range and each member's board value

Three notes on the table.

The lower bound on `NUM_ENTRIES` is the one elaboration check the queue
carries; the upper bound is the 8-bit slot field. The class has only been
built and measured at 16. The evidence that bank queues deeper than 8 are
used is in Chapter 5.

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
| Scheduler policy | age threshold; direction rules and caps; row lane enable; page-policy mode | age threshold 4; hybrid page policy; row lane on (granite), off until the host program sets it (gabbro) |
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
  elaboration when one is set (GC:484-486, BC:578-580).
- **The pick core.** BANK_PICK; with the class's store any other value
  stops elaboration.
- **The gear ratio and burst length at run time.** They change bus widths
  and must match the PHY.

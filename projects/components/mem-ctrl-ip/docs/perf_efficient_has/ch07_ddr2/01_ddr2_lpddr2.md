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

# DDR2 and LPDDR2: granite

## How the class lands on DDR2

granite is the first member and the one the class was worked out on. The
class core (axi4-plane, per-bank FIFO storage-plane, BANK_PICK) is built with its
defaults: the axi4-plane with the read return ring (GC:504) and
`mc_store_bank_fifo` behind it (GC:618-638). DDR2 adds an init plane, a refresh controller inside the scheduler
plane, a training plane that only LPDDR2 uses, and the DFI 2.1 plane.

### Figure 9.1: granite (DDR2 / LPDDR2): the technology blocks placed around the class core

![granite: the technology blocks around the class core](../assets/graphviz/07_ddr2_member.png)

**Source:** [07_ddr2_member.dot](../assets/graphviz/07_ddr2_member.dot)

The centre column is the class: head records from the class core into
the scheduler plane, one command per cycle (plus the row lane) into the DFI
2.1 plane, DFI to the PHY. The init plane on the left and the training plane
on the right are what DDR2 and LPDDR2 add. The memory-type port at the top
left selects between the two at the init plane; the scheduler, training and
DFI planes read the same port (GC:731, GC:858, GC:1040, GC:1149). The init
plane's commands enter the scheduler plane on its external-init port; the
training plane's requests enter as maintenance. The note lists what software
sets for the technology.

## One controller, two memory types

granite takes the memory type on a port (`memtype_i`, GC:178; the encoding
is PK:41-47) and builds the LPDDR2 parts when `HAS_LPDDR2` is 1 (GC:83, the
core default). The init sequencer branches on the type; the command
formatter in the DFI plane drives the DDR2 command pins or the LPDDR2
command / address bus.

LPDDR2 is simulated only, on granite as on the research-class DDR2
controller. Ruling of the Micro Architect, 2026-12-27: LPDDR work is taken
up only once there is a board for it. Until then the LPDDR2 paths stay as
built and keep passing their simulation tests, and the board build leaves
them out (Table 9.2).

## Init sequence

`mc_init_plane` (GC:728) holds the init sequencer and a record of the mode
registers. The scheduler plane is built without its own sequencer (GC:774),
so the init plane is the only source of init commands.

| Step | DDR2 | LPDDR2 |
|---|---|---|
| 1 | PHY init handshake, wait | PHY init handshake, wait |
| 2 | PREA | MRW MR63 (reset) |
| 3 | MRS MR2, MRS MR3 | MRW MR10 (ZQ init calibration) |
| 4 | MRS MR1 (DLL enable) | MRW MR1 |
| 5 | MRS MR0 with DLL reset | MRW MR2 |
| 6 | PREA, two REF | MRW MR3 |
| 7 | MRS MR0 (DLL reset cleared) | done |
| 8 | MRS MR1 OCD default, MRS MR1 OCD exit | |
| 9 | done | |

: Table 9.1: The init sequences granite runs, in outline

The mode-register values and the five waits between steps are register
fields. The LPDDR2 chain reuses the DDR2 wait fields. Software can re-run
the sequence. The state-by-state table with citations is in the granite MAS
([init plane](../../granite_mas/ch06_init_training_dfi/01_init_plane.md)).

## Timings

Every JEDEC timing the scheduler enforces is a register field in controller
cycles. The host program derives them from the build clock and the speed
grade, so the 75 MHz and 100 MHz builds are the same RTL with different
register values.

## Refresh

granite builds the scheduler plane's own DDR2 refresh controller
(`mc_xddr2_refresh_ctrl`). It issues REF to all banks at the programmed
interval and does not postpone or pull in; the options for that are built
off (GC:778-781).

## ODT, ZQ and leveling

- **ODT.** granite drives the DFI ODT pin constant 0: the command formatter
  assigns the per-phase ODT value only zero
  (`common-ip/rtl/fub/mc_xddr2_cmd_formatter.sv:140`). Whether the board PHY
  supplies DDR2 termination itself has not been checked; it is open question
  4 of Chapter 14.
- **ZQ.** DDR2 has no ZQ calibration; the scheduler plane is built without
  the ZQ client (GC:773). LPDDR2 has it: the init chain issues the ZQ init
  calibration, and the training plane (`mc_training_plane`, GC:1036) holds
  the LPDDR2 periodic ZQ controller.
- **Write leveling.** DDR2 and LPDDR2 have none.
- **Read calibration.** The training plane holds an LPDDR2 DQ calibration
  client that reads the calibration pattern with MRR. While it runs, the
  plane's `dq_cal_busy_o` drives the core's `cal_busy_o`, which software
  reads as `CAL_STATUS.cal_busy` (GC:438, GC:1064). The plane's other busy
  output, `cal_busy_o`, covers ZQ and the DQ calibration's quiet window and
  goes only to the scheduler plane's maintenance-busy input (GC:1005,
  GC:1063).

## Gear ratio, PHY and burst length

The DFI 2.1 plane supports 1:2 and 1:4 (`DFI_RATE`, GC:39) and DRAM burst 4
or 8 (`DRAM_BL`, GC:42). One burst length is fixed per build; the AXI side
is cut to fit it. The Nexys A7 rig builds 1:2 with burst 4 by default and has
a 1:4, burst 8 option (GCT:74-116, GCT:224-235). The clock crossing between
controller and PHY clock is a build option (`DFI_CDC_EN`, GC:84, core
default 1); the board build sets it 0 and runs both on one clock
(`granite_char_harness.sv:61` in the rig's `rtl` directory).

## Status

| Technology | Status | Evidence |
|---|---|---|
| DDR2 | Board-proven. Nexys A7, 75 MHz and 100 MHz, pool age included, 2026-12-26 | 285 cells at each clock, 0 mismatched; `char_granite_sku75mc058_*_2026-12-26.csv`, `char_granite_sku100mc058_*_2026-12-26.csv` |
| LPDDR2 | Simulated only. Board work waits for an LPDDR board (ruling of 2026-12-27) | Tests `test_granite_lpddr2_dq_cal.py`, `test_mc_lpddr2_zq_ctrl.py`, `test_mc_training_plane.py`. The board rig builds `HAS_LPDDR2` 0 (GCT:536) with a 13-bit row (GCT:29); the board carries DDR2 |

: Table 9.2: granite status by technology at commit ae51a748f with the fixes of 2026-12-27 applied

The board runs, the timing figures and the area figures below were all
taken before the single axi4-plane of 2026-12-27. The builds and board
passes of granite with it (2026-12-27) and with the scheduler convergence
(memory-controllers MC-063, 2026-12-28, uncommitted tree: 285 cells, 0
mismatched and bandwidth unchanged at 75 and at 100 MHz) are in the granite
MAS, chapter "Area and Timing", and in the convergence chapter of the
common-ip MAS, "What was built and measured".

The 100 MHz build closes with +0.006 ns of setup slack, which is inside the
0.2 ns spread seen between placements of one design. The supported point is
75 MHz, which closes at +0.420 ns (MC-058, 2026-12-26).

## Measured results

Board, Nexys A7, the full characterization suite. "Before" is the build of
2026-12-21 (`sku75b21`, `sku100b21`); "after" adds the pool age
(`sku75mc058`, `sku100mc058`, commit 018d6c6ce). Source: MC-058 and
`char_granite_board_mc058_old_vs_new_2026-12-26.csv`.

| Clock | Measure | 2026-12-21 | 2026-12-26 |
|---|---|---|---|
| 75 MHz | Total throughput | 602.1 MB/s | 619.2 MB/s |
| 75 MHz | Read latency, mean / maximum | 63.6 / 95.9 cycles | 61.4 / 91.4 cycles |
| 100 MHz | Total throughput | 807.0 MB/s | 830.1 MB/s |
| 100 MHz | Read latency, mean / maximum | 63.9 / 99.2 cycles | 61.3 / 95.1 cycles |

: Table 9.3: granite on the board before and after the pool age

Both passes ran the store at 16 slots per direction; at 8 slots, the value
since 2026-12-29 (memory-controllers MC-065), the totals are 593.6 MB/s at
75 MHz and 795.3 MB/s at 100 MHz (Chapter 12). Each figure is a mean over cells: throughput over the 285 cells, latency
over the 282 cells that read in both passes. "Maximum" is the mean of each
cell's maximum read latency.

Synthesized area at 75 MHz, performance counters not built (granite MAS,
[area chapter](../../granite_mas/ch10_area_timing/01_area_timing.md); the
controller and store rows are also in MC-058, 2026-12-26):

| Block | LUT | FF |
|---|---|---|
| Controller, before the pool age (commit acdf31cdd) | 8,040 | 5,918 |
| Controller, with the pool age | 11,218 | 7,588 |
| of which: store | 5,854 | 3,849 |
| of which: scheduler plane | 2,954 | 1,355 |
| of which: axi4-plane | 1,105 | 1,128 |
| of which: DFI plane | 418 | 203 |

: Table 9.4: granite synthesized area at 75 MHz, 2026-12-26

Tests on 2026-12-26: the granite top suite 49 passed, 5 skipped, 1 expected
failure; the shared macro suite 70 passed, 6 expected failures (MC-058).
With the single axi4-plane, on 2026-12-27 from a clean build: the granite
top suite 47 passed, 5 skipped, 1 expected failure; the shared macro suite
81 passed, 1 skipped, 6 expected failures; the shared block-level suite
280 passed.

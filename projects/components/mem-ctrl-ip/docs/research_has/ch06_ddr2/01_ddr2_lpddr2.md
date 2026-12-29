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

# DDR2 and LPDDR2: pumice

pumice is the member that builds every class idea, and the one the ideas
were proven on. This chapter says what DDR2 and LPDDR2 ask of the
controller, how pumice answers, and what has been measured. Paths are
relative to `projects/components/mem-ctrl-ip/`; NA7 stands for
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2`.

## Status

| Technology | Status | Evidence |
|---|---|---|
| DDR2 | **Board-proven.** Nexys A7, DDR2 x16, 75 MHz controller clock, DFI 1:2 | 285 cells, 0 mismatched beats, 0 cells not ok; run `sku75b20` of 2026-12-18 (`NA7/ddr2-characterization/char_results/compare_three_way_2026-12-22.md:142`, `:702`) |
| DDR2 at 100 MHz | Timing build only; not run on the board | Same file, line 383 |
| LPDDR2 | **Simulated only.** No board run | Top-level tests `smoke_lpddr2`, `open_page_lpddr2`, `workload_mix_lpddr2` and the DQ calibration test in `research-ip/pumice-ddr2-lpddr2/dv/tests/top/`; pumice regression 308 passed on 2026-12-21 (memory-controllers ISSUE-023), and 310 passed on the documented tree on 2026-12-27 (Table 12.2) |
| LPDDR2 on a board | **Not started; waits for a board.** | Micro Architect, 2026-12-27: "LPDDR2 is simulated only on both DDR2 controllers: we will work on lpddrX only once we have a board for them." The deferral was first recorded on 2026-11-02 (`vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/INDEX.md:37-45`); pumice TASK-042, deferred |

: Table 8.1: pumice status per technology

## pumice as built

### Figure 8.1: pumice as built

![pumice as built](../assets/graphviz/09_ddr2_pumice.png)

**Source:** [09_ddr2_pumice.dot](../assets/graphviz/09_ddr2_pumice.dot)

Read the centre column top to bottom: host AXI4, the record intakes, the
record store, the scheduler plane, the DFI 2.1 plane, the PHY. This is
Figure 3.1 with the generation blocks named. The left column holds the
register block and the init plane. Beside the init plane, dashed because
it is built only with LPDDR2 support, is the training plane. Both drop
their commands and requests onto the wide edge of the scheduler plane,
which picks among them and the store. Read data returns up the right, in
green, through the read return FIFO.

pumice has no RTL blocks of its own below the top: it is a composition of
common-ip planes, plus its register description
(`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:773`, `:860`,
`:1006`, `:1077`, `:1360`, `:1409`: the axi4-plane `mc_axi4_plane` with
`RD_RETURN_RING` 0 at `:847`, the record store `mc_store_cam`, the init
plane, the scheduler plane, the training plane and the DFI plane). The core refuses to elaborate in any other
storage or scheduling configuration (`pumice_core.sv:529-548`).

## What DDR2 asks of the controller

| Topic | DDR2 | How pumice answers |
|---|---|---|
| Init sequence | Precharge all; EMRS(2), EMRS(3), EMRS(1); MR0 with DLL reset and a lock wait; precharge all; two refreshes; MR0 without DLL reset; OCD default then exit | `mc_xddr2_init_sequencer`, in `mc_init_plane` (`common-ip/rtl/fub/mc_xddr2_init_sequencer.sv:8-21`). Mode register values are CSRs |
| Training | None in the controller. The PHY runs its own DLL lock and I/O training before the sequence starts | The sequencer waits for the PHY's init-complete (`mc_xddr2_init_sequencer.sv:9-10`) |
| ZQ calibration | None in DDR2 | No ZQ client is built for DDR2 |
| Write leveling | None in DDR2 | Not built |
| ODT | The command formatter drives ODT 0 | `common-ip/rtl/fub/mc_xddr2_cmd_formatter.sv:140`. Whether the board terminates by another path was not established (Chapter 13) |
| Timings | The DDR2 set: activate to column, precharge, refresh, the read / write turnarounds | Every one is a CSR in controller clock cycles (`TIMINGS_*`, `research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl:163-234`) |
| Refresh | Auto-refresh at the refresh interval, all banks idle | `mc_xddr2_refresh_ctrl` in the scheduler plane: an 8-deep backlog, postpone and pull-in within the JEDEC window (`common-ip/rtl/fub/mc_xddr2_refresh_ctrl.sv:8-40`) |
| Burst length | 4 or 8, set in MR0 | `DRAM_BL`, a build parameter, default 8 (`pumice_core.sv:61`); the board builds 4 |
| Gear ratio and PHY | DFI 2.1 | `DFI_RATE` default 2 (`pumice_core.sv:54`); `mc_dfi_2p1_plane` |

: Table 8.2: What DDR2 asks and how pumice answers

Two DDR2 facts shape the research directly.

**Banks.** DDR2 devices of this size have 8 banks, so the pick works over
16 pairs (8 banks by 2 directions), and the head records hold at most 32
records (head and head2 per pair).

**The row lane.** At a 1:2 gear a command word has two phases. The row
lane is enabled for DDR2 only
(`pumice_core.sv:622-624`). It is built by default since 2026-11-27
(pumice TASK-047) and its runtime enable resets on
(`pumice_csr.rdl:679`). The lane also needs a row phase different from
the read and write phases, and the DFI phase registers reset to 0, so it
runs once the host has programmed the phases (`pumice_core.sv:622-624`).

## What LPDDR2 adds

LPDDR2 is selected at run time by the memory-type input; the same
bitstream serves both when LPDDR2 support is built (`HAS_LPDDR2`, default
1, `pumice_core.sv:106`).

| Topic | LPDDR2 | How pumice answers |
|---|---|---|
| Command bus | A 10-bit double-data-rate CA bus in place of the DDR2 command pins | The DFI 2.1 command formatter encodes the CA word |
| Init sequence | Mode register writes: reset (MR63), ZQ init (MR10), then MR1, MR2, MR3 | The same sequencer, LPDDR2 branch (`mc_xddr2_init_sequencer.sv:35-45`); values in `LP_MR*_OP` |
| ZQ calibration | Mode register write to MR10 | `mc_lpddr2_zq_ctrl`, a client of `mc_training_plane` (`pumice_core.sv:1360-1367`) |
| DQ calibration | Mode register reads of MR32 and MR40 | `mc_lpddr2_dq_cal`, the plane's second client |
| Refresh | Per-bank refresh | `mc_xddr2_refresh_ctrl`, per-bank mode (`REF_CTRL`, `REF_TIMING_PB`) |
| Row lane | Not enabled | The enable is DDR2 only (`pumice_core.sv:622-624`) |

: Table 8.3: What LPDDR2 adds

The training plane follows the maintenance rule of Chapter 5: its clients
raise requests and the pick grants them.

## The board build

The scheduler settings among the core defaults come from one file,
`research-ip/pumice-ddr2-lpddr2/rtl/includes/pumice_sched_cfg.svh`,
included by `pumice_core` (`pumice_core.sv:38`) and both tops. It is the
reference of the research class (Chapter 3, "One settings file per
member"); no pumice value changed when the file was introduced on
2026-12-28. The values are in the shared scheduler chapter,
`docs/shared_mas/ch_scheduler_plane/01_scheduler_plane.md`, section
"Which controller sets what".

The scheduler convergence of the same day (memory-controllers MC-063)
changed no pumice setting value either. It changed how pumice carries
them:

| What | Before MC-063 | With MC-063 |
|---|---|---|
| Lines in the settings file | 29 | 57, one per policy parameter of the plane plus 6 run-time values |
| Policy knob latch | not built; the pick knobs were build parameters | built (`CFG_RUNTIME_POLICY_KNOBS` 1, `pumice_core.sv:1134`); the knobs are registers, taken at a quiet point |
| `SCHED_DIR_RP` 0x194, `SCHED_KNOBS` 0x1A0, `SCHED_FR_DIR` 0x1A4 | not in pumice's map | registers, resetting to the settings |
| Read priority enable | a build parameter | `SCHED_POLICY.dir_mode`, reset 1 |
| `SCHED_POLICY` reset | 0x00007000 | 0x01007000 |
| Ports on `pumice_core` | | 23 added, for the knobs and the read-priority values |

: Table 8.7: What MC-063 changed on pumice

The registers are the shared scheduler block, at the same offsets as
scoria's (`docs/shared_mas/ch_sched_registers/01_sched_registers.md`).
No pumice board run has been made with MC-063.

The measured build is the Nexys A7 characterization design. Its settings,
where they differ from the core defaults:

| Knob | Core default | Board build | Source |
|---|---|---|---|
| Controller clock | not a parameter | 75 MHz (DDR2-300) | `NA7/build-perf/rtl/ddr2_char_top.sv:141-146` |
| `DFI_RATE` | 2 | 2 | `ddr2_char_top.sv:245` |
| `DRAM_BL` | 8 | 4 | `ddr2_char_top.sv:257-261` |
| `NUM_ENTRIES` | 16 | 16 | `NA7/build-perf/rtl/ddr2_char_harness.sv:42-43` |
| `RD_RET_DEPTH` | 32 | 64 | `ddr2_char_top.sv:320-324` |
| `AGG_DEPTH` | 0 | 0 (not passed) | `ddr2_char_top.sv:326-328` |
| `HAS_LPDDR2` | 1 | 0 | `ddr2_char_top.sv:348-352` |
| `DFI_CDC_EN` | 1 | 0 | `NA7/ddr2_char_framework/rtl/ddr2_char_macro.sv:67` |
| `DUAL_ISSUE` | 1 | 1 | `ddr2_char_macro.sv:76` |
| `PUMICE_PERF_CNT`, `HAS_MON` | 0, 0 | 0, 0 | `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top_geared.sv:90`, `:93` |

: Table 8.4: The pumice board build against the core defaults

## Measured results

All figures in this section are from the board, at 75 MHz, on the shipped
default settings, with every controller at the same run size
(`--txn-scale 4000`, 32,000 transactions per cell). The bus peak at this
clock is 600 MB/s in each direction. pumice figures are the `sku75b20` run
of 2026-12-18; granite the `sku75celltune` run of 2026-12-20; LiteDRAM the
sweep of 2026-10-29. Source:
`NA7/ddr2-characterization/char_results/compare_three_way_2026-12-22.md`
(sections 3 and Appendix B; run list at lines 695-741).

| Cell | LiteDRAM wr / rd | granite wr / rd | pumice wr / rd |
|---|---|---|---|
| Sequential (`incremental_bl8`) | 554 / 564 | 580 / 580 | 579 / 578 |
| One row at a time (`row_major_bl8`) | 569 / 580 | 580 / 583 | 578 / 580 |
| New row each burst, one bank (`col_major_bl8`) | 304 / 386 | 334 / 390 | 333 / 386 |
| Banks in turn (`col_major_interleaved_bl8`) | 277 / 280 | 574 / 574 | 574 / 574 |
| 4 threads, random (`windows` `random_bl8`) | 286 / 298 | 545 / 563 | 540 / 573 |
| 4 threads, reads and writes mixed (`windows` `mixed_bl8`) | 119 / 119 | 232 / 416 | 276 / 424 |
| 1 writer + 1 reader, banks in turn (`concurrent`) | 123 / 123 | 262 / 262 | 284 / 284 |
| 1 writer + 2 readers, banks in turn (`multigen`) | 82 / 164 | 149 / 299 | 189 / 378 |

: Table 8.5: Board throughput in MB/s at 75 MHz, default settings (`compare_three_way_2026-12-22.md`, runs of 2026-10-29, 2026-12-18 and 2026-12-20)

Read the table by rows. On single-stream cells the product and the
research controller are level, both near the bus peak. The research class
earns its area on the last three rows, where reads and writes compete:
that is where a store that sees whole transfers and a pick that streams
them have something to work with.

| | pumice | granite | Source |
|---|---|---|---|
| Controller LUT (routed) | 26,836 | 7,982 | `compare_three_way_2026-12-22.md:457` |
| Controller FF | 10,155 | 5,715 | `:459` |
| Timing at 75 MHz (WNS) | +0.068 ns | +0.536 ns | `:702` and the run list |
| Cells passed | 285 of 285 | 285 of 285 | `:142`, `:333-339` |

: Table 8.6: Area, timing and integrity on the Nexys A7 at 75 MHz (builds of 2026-12-18 and 2026-12-20)

Of pumice's controller area the record store is 19,085 LUT (the two CAMs
about 8,400 each) and the scheduler plane 5,566 LUT, of which the pick
core is 1,578 (same file, section 5.1). The storage idea is where the
area goes; the pick is small.

A later board pass, `sku75b21` of 2026-12-21, repeated the suite clean on
RTL at commit 1dd9527ec (memory-controllers ISSUE-023). No pumice board
pass of the documented tree was found: none of commit ae51a748f and none
with the fixes of 2026-12-27. Between 1dd9527ec and ae51a748f the
record store files did not change, but three shared files pumice builds
did (`mc_cmd_arb_bank.sv`, `mc_scheduler_plane.sv`, `mc_common_pkg.sv`),
for work on the other classes of the family; the
pumice RTL directory itself did not change. Whether pumice's logic is
unchanged by those edits was not established (Chapter 13). The fixes of
2026-12-27 change pumice's core and top, both record CAMs, the scheduler
plane, the training plane and the board build files (Chapter 2); no build
or board run has been made with them, so every figure in this section is
from a tree before the fixes. Every figure is also from before the single
axi4-plane of 2026-12-27: in those builds the record intakes, the read
return and the store were one module, `mc_axi4_rec_plane`, and the area
figure given above for the record store is the area of that module. The
pumice top suite passed with the single axi4-plane on 2026-12-27, 310
passed and 4 skipped; no build or board run has been made with it.

## What is not built or not measured for this technology

- LPDDR2 on a board. LPDDR2 is simulated only, and board work on any
  LPDDR starts once there is a board for it (ruling of 2026-12-27, above).
- The aggregation CAM on a board. With BL8 and depth 4 the build missed
  75 MHz timing, and depth 8 did not place (memory-controllers MC-044,
  deferred 2026-12-15).
- Address hashing as a default. It was measured on the board on
  2026-12-21 and ruled to stay off at reset, enabled by the host for
  bank-boundary strides
  (`vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/task/active/MC-054.md:289-298`).
- A 100 MHz board point.

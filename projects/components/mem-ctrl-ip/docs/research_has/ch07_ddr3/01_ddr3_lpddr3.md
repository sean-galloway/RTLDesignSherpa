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

# DDR3 and LPDDR3: scoria

scoria is the DDR3 member. Since 2026-12-27 it is built as pumice is
built: the single axi4-plane `mc_axi4_plane` with the read return FIFO,
the record store `mc_store_cam`, and the BANK_PICK core on exact head
records with the record lock (memory-controllers MC-060). This chapter
says what DDR3 and LPDDR3 ask of the controller, how scoria answers, what
the move cost, and what has been measured. Paths are relative to
`projects/components/mem-ctrl-ip/`; G2 stands for
`projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria`; SC stands for
`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv`.

## Status

| Technology | Status | Evidence |
|---|---|---|
| DDR3 on the record store | **Board-proven.** Genesys 2, 32-bit DDR3, 100 MHz controller clock, DFI 1:4, build `sku100axi1` of 2026-12-27 (working tree, not yet committed) | 189 cells over 8 profiles, 0 mismatched; routed worst setup slack +0.685 ns (scoria MAS, chapter "Area, Timing and Board Results": `docs/scoria_mas/ch10_area_timing/01_area_timing.md`, Tables 19.1 and 19.3) |
| DDR3, 33 of the 189 cells | **Slower than the old build** by 2 percent or more in total bandwidth; not root-caused | Same chapter, Table 19.4; "The cells that fell" below |
| DDR3 in simulation | **Simulated**, 2026-12-27, from clean | top 13 passed, 11 skipped (the FR-FCFS cells: that pick core cannot be built on the record store; the 13 include two cells added that day for the board's `multigen` traffic); macro 12 passed; rig simulation gate 7 passed; fub 75 passed, 3 failed (memory-controllers MC-060; scoria MAS). The 3 failures are random-soak cells of `mc_axi_burst_chopper` and `mc_wr_splitter`, two blocks scoria no longer builds; not root-caused |
| DDR3 before the move | Board-proven on its 2026-12-06 RTL, build `sku100hr` | 193 records over 8 profiles, 0 beats mismatched (scoria TASK-013; `G2/results/compare_scoria_sku100hr_vs_gabbro_sku100lane_vs_litedram_sku100_2026-12-06.md:18`). This is the "old" column of this chapter |
| LPDDR3 | **RTL only at the top level.** | The init, mode-register and command paths have LPDDR3 branches with unit tests in common-ip; no scoria top test drives LPDDR3; no board run |
| LPDDR3 on a board | **Not started; waits for a board.** | Micro Architect, 2026-12-27: LPDDR work starts only once there is a board for it. First recorded 2026-11-02 (`vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/INDEX.md:37-45`) |

: Table 9.1: scoria status per technology

No Ramulator2 run was made for scoria on records. The move is onto
pumice's structure, not a new storage or pick choice; MC-060 records it
as a departure from "model first" (Chapter 12).

## scoria as built

### Figure 9.1: scoria as built

![scoria as built](../assets/graphviz/10_ddr3_scoria.png)

**Source:** [10_ddr3_scoria.dot](../assets/graphviz/10_ddr3_scoria.dot)

Read the centre column top to bottom, and compare it with Figure 8.1. It
is the same column: host AXI4 at the top, the axi4-plane, the record
store, the scheduler plane, a DFI plane, the PHY. The axi4-plane cuts a
host burst into records and pads partial write bursts. The store holds
one record per page chunk. Read data returns up the right, in green,
through the read return FIFO; the dashed arrow is the FIFO entry the
store asks for when a read burst issues. What differs from pumice is on
the left and at the bottom: the DDR3 init sequencer, the DDR3 training
plane, the refresh controller beside the scheduler plane, and the DFI 3.1
plane.

The scoria core describes itself as "pumice_core's record-store plane
stack" with the DDR3 blocks of the DDR3 product (`SC:8-11`). It
instantiates:

| Instance | Module | Line |
|---|---|---|
| `u_axi_plane` | `mc_axi4_plane`, `RD_RETURN_RING` 0, `NARROW_EN` 0, no aggregation CAM | `SC:704`, `:718-719`, `:753-754` |
| `u_store` | `mc_store_cam` | `SC:791` |
| `u_init` | `mc_xddr3_init_sequencer` | `SC:983` |
| `u_mode_reg` | `mc_xddr3_mode_register` | `SC:1022` |
| `u_refresh` | `mc_xddr3_refresh_ctrl` | `SC:1061` |
| `u_sched_plane` | `mc_scheduler_plane`, BANK_PICK, `HEAD_EXACT` 1, `REC_LOCK` 1 | `SC:1105`, `:1154-1158` |
| `u_train_plane` | `mc_xddr3_training_plane` | `SC:1373` |
| `u_dfi_plane` | `mc_dfi_3p1_plane` | `SC:1441` |
| `u_ocelus_plane` | `mc_ocelus_plane` | `SC:1577` |

: Table 9.2: The instances of `scoria_core`

The two host-side planes are compiled from their current filelists
(`research-ip/scoria-ddr3-lpddr3/rtl/filelists/top/scoria_core.f:18-19`).
Like pumice, scoria has no RTL of its own below the top.

The core stops elaboration for any configuration of the former structure
(`SC:485-504`): `SCHED_CORE` other than BANK_PICK, `HEAD_REC_STORE` 0, a
non-zero `BANK_CAM_DEPTH` or `BANK_CAM_WR_POOL`, `HEAD_HIT_FIRST` 1,
`WR_MERGE_EN`, `RD_MERGE_EN`, `HAS_SNARF`, `NARROW_EN`, and
`HAS_STREAK_CAP` 0. The parameters stay on the port list so existing
instantiations elaborate (`SC:128-132`).

## How the class ideas land on scoria

| Class idea | On scoria in the documented tree | Source |
|---|---|---|
| Records | Built. One record per page chunk of an AR or AW | `SC:466-469`, `:791` |
| One CAM per direction | Built: `mc_store_cam`, 8 records per direction by default, 16 on the board | `SC:121`, `:802`; `research-ip/scoria-ddr3-lpddr3/rtl/includes/scoria_pkg.sv:50` |
| Per-bank head records, exact | Built | `SC:515`, `:1156` |
| BANK_PICK | Built, the only core. The per-entry FR-FCFS core cannot be built | `SC:139`, `:486-487`, `:512` |
| Record lock | Built | `SC:1157` |
| Row lane | Built; enabled for DDR3 only | `SC:140`, `:563-565` |
| Streak cap | Built, required by the record lock; resets on, cap 16; acts only on a record that has waited `REC_FAIR_AGE` (2048) cycles | `SC:123`, `:150`, `:501-502`, `:804`; `research-ip/scoria-ddr3-lpddr3/rtl/macro/scoria_csr.rdl:1159-1161` |
| Adaptive read / write switch | Built, on constants in the core; scoria has no CSR for it | `SC:518-522`, `:1292-1296` |
| The single axi4-plane | Built | `SC:704` |
| Read return FIFO | Built: R interleaves across ids and keeps AR order within an id | `SC:698`, `:718` |
| Aggregation | Not built: the plane's `AGG_DEPTH` stays 0 and its enable is tied off | `SC:753-754` |
| Settings as registers | Yes, `scoria_csr` | `research-ip/scoria-ddr3-lpddr3/rtl/macro/scoria_csr.rdl` |

: Table 9.3: The class ideas on scoria

## What the move removed

scoria built more options than pumice before the move. These are no
longer built (memory-controllers MC-060):

- **Narrow transfers.** The narrow pack replays R in AR order, which the
  return FIFO does not keep, so the axi4-plane refuses it without the
  ring (`common-ip/rtl/macro/mc_axi4_plane.sv:197-198`; `SC:498-499`).
  The board harness default of `NARROW_EN` went from 1 to 0
  (`G2/rtl/scoria_char_macro.sv:81`). The board suite's `half_burst`
  profile still runs and is in Table 9.7; the rig's `half_burst`
  char-path cell cannot run on this build (MC-060).
- **Write and read combining.** The merge counters read 0 (`SC:602-605`).
- **Snarf.**
- **The per-entry FR-FCFS core and every `fr_*` setting.** The `FR_*`
  knob ports and the `SCHED_FR_DIR` register are still latched and feed
  nothing (`SC:60-61`, `:1101-1103`).
- **R in global AR order.** R now interleaves across ids (`SC:698`).
- **The per-burst plane and the pooled per-burst CAM store.** Archived;
  no controller builds them.

## What DDR3 asks of the controller

| Topic | DDR3 | How scoria answers |
|---|---|---|
| Init sequence | RESET#, CKE, the exit wait, MR2, MR3, MR1, MR0, then a long ZQ calibration | `mc_xddr3_init_sequencer` with `mc_xddr3_mode_register` (`SC:20-21`, `:983`, `:1022`) |
| ZQ calibration | A long calibration at init and short ones periodically | `mc_xddr3_zq_ctrl` in the training plane; periodic ZQCS runs on DDR3 only. One placement mode cannot fire because the plane ties the ZQ demand to 0 (memory-controllers BUG-008, open) |
| Write leveling | Required by fly-by routing | `mc_xddr3_wrlvl_ifc` in the training plane; the DFI 3.1 plane carries the per-chip-select leveling handshake |
| ODT | Needed for writes | Static only: an ODT enable from a CSR, gated by init done, ORed onto the pin. Dynamic ODT is not built (`SC:1525-1546`) |
| Timings | The DDR3 set adds the reset exit, ZQ and DLL lock waits | All CSRs in controller clock cycles |
| Refresh | Auto-refresh; DDR3 allows refreshes to be postponed and pulled in | `mc_xddr3_refresh_ctrl`, outside the scheduler plane, a guest on the bus (`SC:1061`) |
| Burst length | 8 (BC4 on the fly exists in the standard) | `DRAM_BL` 8 (`SC:120`). BC4 on the fly is not implemented; its register bit only turns the streak cap off (`SC:270-272`, `:1167-1168`) |
| Gear ratio and PHY | DFI 3.1; the board PHY is 1:4 | `DFI_RATE` default 2, board 4 (`SC:115`; `scoria_pkg.sv:44`); `mc_dfi_3p1_plane` with a write-data offset stage (`SC:1548`) |

: Table 9.4: What DDR3 asks and how scoria answers

The 1:4 gear is the DDR3 fact that matters most to the research. One
controller cycle carries four DRAM clock phases and one whole BL8 burst,
so a column can issue every cycle, and three phases of each word are free
for a row command. That is why the row lane is worth more here than at
1:2.

## What LPDDR3 adds

LPDDR3 is selected by a one-bit register field (`PHY_TIMING.memtype`,
`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top.sv:418-419`). What the
RTL does for it:

| Topic | In the RTL | Limit |
|---|---|---|
| Init | The mode-register-write chain: reset (MR63), ZQ init (MR10), MR1, MR2, MR3 (`common-ip/rtl/fub/mc_xddr3_init_sequencer.sv:200-207`) | The CKE power-up is not modelled (`:118-119`) |
| Command bus | The formatter's LPDDR3 branch emits the CA word (`common-ip/rtl/fub/mc_xddr3_dfi_cmd_formatter.sv:390-396`) | It is the LPDDR2 CA encoding carried over (`:37-41`) |
| Refresh | Per-bank refresh, LPDDR3 only (`SC:662-663`) | |
| ZQ | No periodic ZQ on LPDDR3 | The ZQ controller runs on DDR3 only |
| Row lane | Off | The enable is DDR3 only (`SC:563-565`) |

: Table 9.5: LPDDR3 in the scoria RTL

This is enough to call LPDDR3 present in the RTL and not enough to call
it verified: no top-level test drives it.

## The board build

| Knob | Core default | Board build | Source |
|---|---|---|---|
| Controller clock | not a parameter | 100 MHz | `scoria_pkg.sv:48` |
| `DFI_RATE` | 2 | 4 | `scoria_pkg.sv:44` |
| `DRAM_BL` | 8 | 8 | `scoria_pkg.sv:47` |
| Rows, columns | 14, 10 | 15, 10 | `scoria_pkg.sv:42-43` |
| `NUM_ENTRIES` (records per direction) | 8 | 16 | `scoria_pkg.sv:50`; `G2/rtl/scoria_char_macro.sv:372` |
| `REC_MAX_BURSTS`, `REC_FAIR_AGE` | 255, 2048 | 255, 2048 (the top does not expose them) | `SC:122-123` |
| `RD_RET_DEPTH` (return FIFO) | 32 | 32 (not passed) | `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top_geared.sv:95` |
| `NARROW_EN` | 0 (must be 0) | 0 | `SC:158`; `scoria_char_macro.sv:81` |
| `DFI_CDC_EN` | 1 | 0 | `scoria_char_macro.sv:370` |
| `DUAL_ISSUE` | 1 | 1 | `scoria_char_macro.sv:84` |
| `HAS_MON` | 0 | 0 | `scoria_char_macro.sv:80` |

: Table 9.6: The scoria board build against the core defaults

## Measured results

All figures are from the Genesys 2 board at 100 MHz with a 256-bit AXI
port. The bus peak is 3,200 MB/s in each direction. Two scoria builds
appear:

- **old**: `sku100hr`, 2026-12-06. The per-burst plane, the pooled CAM
  store with one entry per DRAM burst and exact head records, and the
  BANK_PICK core, 16 entries (the description in
  `G2/results/compare_scoria_sku100hr_vs_gabbro_sku100lane_vs_litedram_sku100_2026-12-06.md:3`).
- **new**: `sku100axi1`, 2026-12-27. The single axi4-plane and the record
  store, 16 records, working tree not yet committed.

The source for every new number, and for the old numbers beside them, is
the scoria MAS chapter "Area, Timing and Board Results"
(`docs/scoria_mas/ch10_area_timing/01_area_timing.md`); its per-cell file
is `G2/results/csv/char_scoria_board_axi1_old_vs_new_2026-12-27.csv`.

The new pass ran 189 cells at transaction scale 4000. All 189 are clean:
0 mismatched. Leveling and the data smoke passed. A first pass on
2026-12-27 programmed the 2026-12-06 bitstream by mistake; its numbers
were discarded and none is in this book.

| Profile | Cells | Write MB/s, old | Write MB/s, new | Read MB/s, old | Read MB/s, new | Read latency mean, old | new | Read latency worst, old | new |
|---|---|---|---|---|---|---|---|---|---|
| `every` | 68 | 1,776.8 | 2,181.6 | 1,897.9 | 2,300.7 | 131.7 | 231.5 | 170.5 | 260.6 |
| `windows` | 9 | 1,528.3 | 2,047.2 | 1,608.1 | 2,299.8 | 65.1 | 213.7 | 115.7 | 309.9 |
| `concurrent` | 8 | 1,101.8 | 1,236.8 | 1,101.8 | 1,236.8 | 134.1 | 435.2 | 231.9 | 503.4 |
| `multigen` | 8 | 711.9 | 822.8 | 1,423.9 | 1,645.5 | 110.5 | 357.8 | 295.9 | 558.9 |
| `half_burst` | 12 | 629.7 | 644.3 | 664.8 | 679.1 | 119.7 | 122.3 | 160.3 | 150.8 |
| `half_burst8` | 12 | 1,045.7 | 1,042.9 | 1,161.1 | 1,161.0 | 54.9 | 49.2 | 111.8 | 94.7 |
| `half_gap` | 24 | 340.8 | 340.3 | 403.5 | 404.2 | 145.3 | 151.0 | 166.5 | 169.3 |
| `half_threads` | 48 | 1,132.2 | 1,138.6 | 1,171.5 | 1,174.3 | 60.8 | 55.8 | 113.8 | 97.9 |
| All | 189 | 1,226.0 | 1,409.1 | 1,331.0 | 1,525.7 | 105.8 | 171.3 | 156.5 | 215.4 |

: Table 9.7: scoria board pass per profile, old (`sku100hr`, 2026-12-06) and new (`sku100axi1`, 2026-12-27), 100 MHz, means over the cells of each profile; latency in controller cycles (scoria MAS Table 19.3)

Over all cells the mean total bandwidth went from 2,557.0 to 2,934.8
MB/s. In total bandwidth, 62 cells rose by 2 percent or more, 33 fell
and 94 moved less. The rises are led by the `close_page` multi-burst
cells: `windows/close_page/row_thrash_bl8` went from 2,145.2 to 6,055.1
MB/s, `every/close_page/col_major_interleaved_bl16` from 1,493.3 to
6,038.8 and `every/close_page/incremental_bl8_multiid` from 669.7 to
4,329.7 (scoria MAS chapter).

Six cells at default settings, with the DDR3 product and LiteDRAM beside
them. gabbro is its `sku100lane` run of 2026-12-04 and LiteDRAM its run
of 2026-12-06, both from the 2026-12-06 comparison file; neither was
re-run on 2026-12-27, and gabbro's RTL has changed since.

| Cell | LiteDRAM wr / rd | gabbro wr / rd | scoria old wr / rd | scoria new wr / rd |
|---|---|---|---|---|
| Sequential (`incremental_bl8`) | 2723.4 / 2769.4 | 3043.4 / 3045.6 | 3012.0 / 3011.8 | 3024.2 / 3020.6 |
| One row at a time (`row_major_bl8`) | 2893.2 / 2942.1 | 3043.9 / 3056.4 | 3044.1 / 3056.3 | 3035.9 / 3047.9 |
| New row each burst, one bank (`col_major_bl8`) | 1223.2 / 1680.4 | 1534.3 / 1887.1 | 1444.1 / 1750.4 | 1353.9 / 1641.0 |
| Banks in turn (`col_major_interleaved_bl8`) | 1260.4 / 1276.7 | 3019.4 / 3027.9 | 2691.2 / 2730.6 | 2999.7 / 3019.4 |
| 4 threads, random (`windows` `random_bl8`) | 1295.5 / 1360.6 | 2223.6 / 2417.6 | 1355.9 / 1433.2 | 1258.6 / 1378.4 |
| 4 threads, reads and writes mixed (`windows` `mixed_bl8`) | 549.2 / 549.2 | 811.2 / 733.4 | 947.4 / 1104.0 | 675.9 / 741.4 |

: Table 9.8: Board throughput in MB/s at 100 MHz, default settings (LiteDRAM, gabbro and scoria old: `compare_scoria_sku100hr_...2026-12-06.md`, "Per cell"; scoria new: `char_scoria_board_axi1_old_vs_new_2026-12-27.csv`)

Read the table against Table 8.5. At default settings the banks-in-turn
cell rose with records, 2691.2 to 2999.7 MB/s written, and is now within
20 MB/s of the product's 3019.4. The single-bank column-major cell and
the two four-thread cells fell: 1444.1 to 1353.9, 1355.9 to 1258.6 and
947.4 to 675.9 MB/s written. So at default settings the record store on
DDR3 is not yet the gain it is on DDR2; the gain on this board is in the
`close_page` cells above.

### The cells that fell

33 cells fell by 2 percent or more in total bandwidth. They are in three
groups, and none is root-caused (scoria MAS Table 19.4):

| Group | Cells | Example, total MB/s old to new | Read latency mean, old to new |
|---|---|---|---|
| Column-major traffic under the `defaults` and `open_page` presets | 15 (`every` 9, `concurrent` 2, `multigen` 2, plus `every/bank_interleave` 2) | `concurrent/open_page/col_major_bl8` 1,662.9 to 1,050.3; `multigen/open_page/col_major_bl8` 1,731.4 to 1,210.0; `every/bank_interleave/col_major_bl8` 4,629.4 to 4,069.7 | 169.8 to 1,036.4; 126.7 to 679.0; 66.4 to 91.9 |
| Single-burst `half_*` cells under `close_page` | 16 (`half_gap` 8, `half_burst` 4, `half_threads` 4) | `half_burst/close_page/half_pair` 315.4 to 288.7 | 205.7 to 219.8 |
| `windows`, `defaults` preset | 2 | `mixed_bl8` 2,051.4 to 1,417.3; `random_bl8` 2,789.1 to 2,637.0 | not recorded to 263.4; 111.7 to 138.3 |

: Table 9.9: The 33 cells that fell by 2 percent or more; latency in controller cycles (scoria MAS Table 19.4)

Read latency is counted from the AR handshake, and the record intake
accepts an AR earlier than the per-burst plane did. That accounts for a
latency rise where the bandwidth is unchanged. It does not account for
the column-major cells, where the bandwidth fell as well. scoria's
scheduler settings at reset differ from pumice's (the knob resets and
the adaptive direction switch on constants, "Open items" below); no A/B
of those was run on the board.

The row-hit streak cap (`SCHED_FAIR_CFG`, reset on, cap 16) showed no
problem. It was checked in simulation on this tree with the
board's `multigen` traffic shape: about 955 columns per 1,000 cycles, no
fairness batch ended on the 1,023-cycle escape, and no record passed the
2,048-cycle age gate. Two top-suite cells, `multigen_row_major` and
`multigen_incremental`, hold that (scoria MAS chapter).

### Area and timing

| | scoria old (`sku100hr`) | scoria new (`sku100axi1`) | gabbro (`sku100lane`) |
|---|---|---|---|
| Controller LUT (routed) | 27,854 | 28,491 | 9,768 |
| Controller FF | 11,175 | 12,518 | 8,007 |
| Block RAM (RAMB36) | 8 | 8 | 8 |
| Timing at 100 MHz (worst setup slack) | +0.319 ns | +0.685 ns | +0.494 ns |

: Table 9.10: Area and timing on the Genesys 2 at 100 MHz (old and gabbro: `compare_scoria_sku100hr_...2026-12-06.md`, "Routed area and timing", builds of 2026-12-06 and 2026-12-04; new: scoria MAS Tables 19.1 and 19.2, 2026-12-27)

On the new build the record store `u_store` is 18,924 LUT and 5,270 FF,
the axi4-plane 1,910 LUT and the scheduler plane 5,570 LUT (scoria MAS
Table 19.2).

The road to 100 MHz is itself a result. The per-entry FR-FCFS build
missed 100 MHz by 2.348 ns and ran at 80 MHz; a faster classify stage
closed 100 MHz at +0.026 ns; the head-record build closed it at +0.319 ns
with less logic (`G2/results/assessment_scoria_sku80_2026-12-06.md`; the
two `compare_scoria_sku100*` files of 2026-12-06); the record-store build
closes it at +0.685 ns. Registered per-bank head records are what made
the BANK_PICK core fit the clock, on DDR3 as on DDR2.

## Open items for scoria

- **The 33 cells that fell** (above) are not root-caused. Column-major
  traffic under the `defaults` and `open_page` presets loses bandwidth,
  for example `concurrent/open_page/col_major_bl8`, 1,662.9 to 1,050.3
  MB/s. No A/B of scoria's knob resets or of the adaptive direction
  constants was run on the board.
- **Restart quiesce (memory-controllers BUG-022, open).** scoria's
  `restart_quiesce` cell on the BANK_PICK core lost a write and saw a
  command on DFI while RESET# was low: RESET# could fall while a quiesce
  PRE was still in the command release line. Fixed in scoria by counting
  commands between the pick and the DFI plane (`SC:947-973`). gabbro has
  the same counters without the fix and is suspected, not confirmed.
- **Knob reset values.** pumice builds `bank_ap_drain_armed`,
  `bank_ap_sibling_hold`, `bank_row_fire_stale` and `bank_rd_prio` at 1.
  scoria's registers reset the first three to 1 since 2026-12-28
  (`SC:1120-1128`; they were 0). A register A/B on the board at 100 MHz
  took the mean total over 189 cells from 2,934.7 to 3,571.8 MB/s and the
  mean read latency from 171.3 to 134.9 cycles, with 79 cells up and none
  down (memory-controllers ISSUE-031). `bank_rd_prio` stays at 0, to
  rule: with it on, four multi-generator column-major cells rise (1,391.9
  to 1,741.2 MB/s on `multigen/open_page/col_major_bl8`) and three mixed
  cells fall (4,305.3 to 3,622.6 MB/s on `windows/open_page/mixed_bl8`).
- **`REC_FAIR_AGE` 2048, to rule.** The streak cap acts only on a record
  that has waited 2048 cycles; scoria's top does not expose the
  parameter (`SC:123`; MC-060).
- **The adaptive direction switch runs on constants.** scoria has no
  register for it (`SC:518-522`).
- **Narrow transfers** are lost with the ring (above). No item restores
  them.
- **Three failing fub soak cells** of the chopper and the splitter, not
  root-caused, and scoria BUG-004 (random soak cells, 2026-12-22), still
  open.

## What is not built or not measured for this technology

- Narrow transfers, combining, snarf and the per-entry core (above).
- Aggregation.
- Dynamic ODT and BC4 on the fly.
- LPDDR3 at the top level, in simulation or on a board. Board work waits
  for an LPDDR3 board (ruling of 2026-12-27).
- An 80 MHz build of the record-store tree, and any formal run on it.
- A Ramulator2 model of scoria or of any DDR3 controller: the model
  covers DDR2 only (memory-controllers MC-053, step 5: DDR3 "not planned
  in detail").

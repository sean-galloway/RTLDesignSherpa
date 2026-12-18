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


# Performance Counters (`mc_perf_counters`)

**Module:** `mc_perf_counters.sv`
**Location:** `common-ip/rtl/fub/`
**Category:** FUB (observability)
**Instance:** `u_core.g_perf.u_perf` (`rtl/top/pumice_core.sv:1439-1489`), built only when `PUMICE_PERF_CNT = 1`
**Status:** implemented and tested (common-ip FUB test, pumice top test); default not built

> The counters were added for the whole family on 2026-12-09 (memory-controllers
> MC-042): gabbro, granite and pumice instance the same common FUB behind their
> own `<PRODUCT>_PERF_CNT` parameter. With `PUMICE_PERF_CNT = 0`, the default,
> `pumice_core` builds none of it, drives `perf_stat_o` to 0, and every `PERF_*`
> register reads 0 (`PERF_INFO.built` reads 0).

---

## Purpose

A set of read-only counters that software brackets with two snaps to measure
one window of traffic: DRAM commands by type, the row outcome of every read
column, AXI read-address stall cycles, read-queue occupancy, and the mean
AR-to-first-R latency by Little's law. One write to `PERF_CTRL.snap` copies
every live counter into its shadow (the `PERF_*` registers) and restarts it in
the same cycle, so no event is lost or counted twice across a window edge.

There is no FSM. Every counter is a saturating accumulator with one load term
(`common-ip/rtl/fub/mc_perf_counters.sv:118`).

---

## Parameters

| Parameter      | Default | Pumice binding | Meaning |
|----------------|---------|----------------|---------|
| `NUM_BANKS`    | 8       | `NUM_BANKS`    | Banks of rank 0, 2..16 |
| `ROW_WIDTH`    | 14      | `ROW_WIDTH`    | Row width, up to `MC_HEAD_ROW_W` |
| `NUM_ENTRIES`  | 8       | `NUM_ENTRIES` (16) | Read store slots, indexed by the head record's slot and `rd_issue_slot_i`, 1..256 |
| `AXI_ID_WIDTH` | 8       | `IW`           | Width of the per-id first-beat tracking |
| `R_PER_ID`     | 0       | `RD_PER_ID` (1) | 1 = R bursts of different ids may interleave: track a mid-burst bit per AXI id |
| `ROW_CLASS_EN` | 1       | 1 (BANK_PICK)  | 1 = build the row-outcome counters; 0 = they read 0 |
| `HEAD_LAG`     | 1       | 0              | 0 = exact head records (the record store's); 1 = records one cycle behind the store |
| `CNT_W`        | 32      | default        | Plain counter width, 16..32 |
| `WIDE_W`       | 48      | default        | Width of `cycles`, `rdq_occ_sum`, `rd_lat_sum`, 33..63 |
| `OCC_W`        | 16      | default        | Width of the occupancy states and `rdq_occ_max`, 4..16 |

: Table 2.28.1: `mc_perf_counters` parameters and the `pumice_core` binding

Out-of-range values are elaboration `$error`s (`mc_perf_counters.sv:195-214`).
The shadows reach `pumice_top` as one `mc_perf_stat_t` struct at the default
widths (`common-ip/rtl/includes/mc_common_pkg.sv:379-395`).

---

## Taps in `pumice_core`

All taps are `aclk` nets that already exist in the core; the counters add no
logic on any of the paths they watch.

| Port | Driven from | What it marks |
|------|-------------|---------------|
| `snap_i` | `perf_snap_i` = `PERF_CTRL.snap` (single-cycle pulse) | Window edge |
| `cmd_fire_i`, `cmd_op_i`, `cmd_ap_i` | `w_cmd_v && w_cmd_rdy`, `w_cmd_op`, `w_cmd_ap` | A command leaving the scheduler's release FIFO for the DFI plane |
| `cmd2_act_i`, `cmd2_pre_i` | `DUAL_ISSUE && w_cmd2_act`, `DUAL_ISSUE && w_cmd2_pre` | The row-lane ACT or PRE riding the same word |
| `pick_i` | `w_pick_evt` = `mc_scheduler_plane.pick_evt_o` | The command as the pick core fires it into the release FIFO, and the row lane beside it |
| `rd_head_i`, `rd_head2_i` | `w_rd_head`, `w_rd_head2` | The record store's per-bank read head records |
| `rd_slot_row_i` | `w_rd_sch_row` | The row of every read record slot |
| `rd_issue_i`, `rd_issue_slot_i` | `w_rd_issue_v && w_rd_issue_rdy`, `w_rd_issue_slot` | A read column issued from a record |
| `bank_open_i` | `w_bank_row_active[0]` | The scheduler's open-bank image |
| `arvalid_i` .. `rid_i` | `s_axi_ar*`, `s_axi_r*` at the core port | Host read traffic |

: Table 2.28.2: `mc_perf_counters` taps (`pumice_core.sv:1448-1469`)

---

## Counters

| Shadow (`perf_stat_o.*`) | CSR | Width | Counts |
|--------------------------|-----|-------|--------|
| `cycles` | `PERF_CYCLES_LO` / `_HI` @ 0x308 / 0x30C | 48 | Cycles between the last two snaps |
| `cmd_rd` | `PERF_CMD_RD` @ 0x310 | 32 | RD and RDA |
| `cmd_rda` | `PERF_CMD_RDA` @ 0x314 | 32 | RDA (also in `cmd_rd`) |
| `cmd_wr` | `PERF_CMD_WR` @ 0x318 | 32 | WR and WRA |
| `cmd_wra` | `PERF_CMD_WRA` @ 0x31C | 32 | WRA (also in `cmd_wr`) |
| `cmd_act` | `PERF_CMD_ACT` @ 0x320 | 32 | ACT, main lane and row lane |
| `cmd_pre` | `PERF_CMD_PRE` @ 0x324 | 32 | PRE, PREA, every auto-precharge (RDA / WRA), and the row-lane PRE |
| `row_hit` | `PERF_ROW_HIT` @ 0x328 | 32 | Read columns that found their row open |
| `row_empty` | `PERF_ROW_EMPTY` @ 0x32C | 32 | Read columns whose bank needed an ACT of their row |
| `row_conflict` | `PERF_ROW_CONFLICT` @ 0x330 | 32 | Read columns whose bank first needed a PRE of another row |
| `ar_stall` | `PERF_AR_STALL` @ 0x334 | 32 | Cycles with `arvalid && !arready` |
| `rdq_occ_sum` | `PERF_RDQ_OCC_SUM_LO` / `_HI` @ 0x338 / 0x33C | 48 | Sum over cycles of the AXI read bursts with an AR handshake and no RLAST yet |
| `rdq_occ_max` | `PERF_RDQ_OCC_MAX` @ 0x340 | 16 | Maximum of the same occupancy |
| `rd_lat_sum` | `PERF_RD_LAT_SUM_LO` / `_HI` @ 0x344 / 0x348 | 48 | Sum over cycles of the AXI read bursts with an AR handshake and no R beat yet |
| `rd_lat_cnt` | `PERF_RD_LAT_CNT` @ 0x34C | 32 | AR handshakes |

: Table 2.28.3: Counters, their CSRs (`rtl/macro/pumice_csr.rdl`, `PERF_*` at 0x300-0x34C) and what they count

`PERF_CTRL` @ 0x300 holds the write-only `snap` pulse; `PERF_INFO` @ 0x304
reads `built` = `PUMICE_PERF_CNT` (`rtl/top/pumice_top.sv:245`). Every counter
saturates at all ones. With every read of a window complete,
`rd_lat_sum / rd_lat_cnt` is the mean number of cycles from an AR handshake to
its first R handshake.

### Command counts

Commands are counted where the scheduler's command stream leaves the release
FIFO for the DFI plane, main lane and row lane together
(`mc_perf_counters.sv:241-257`). A command accepted there reaches the DFI pins
one to one. At `N_SUBCMD > 1` the DFI plane packs several sub-columns per
scheduler column; the column counts are scheduler columns.

### Row outcome

Each read column is classified at the pick (`pick_i`), against the record the
pick core decodes in that same cycle, by the first command that fires on its
bank on its behalf while it is that bank's read head:

- its own column (`rd_issue_i`): **hit**;
- an ACT of its row: **empty**;
- a PRE of another open row (main or lane PRE, PREA on an open bank, or a WRA's
  auto-precharge) while the record's hit flag is 0: **conflict**.

The classified state is one bit per store slot (`r_done`): a row command sets
the head slot's bit, the slot's column clears it and counts a hit only if it
was clear. It is per slot, not per bank, because the row-hit lookup lane
(`CAM_LOOKUP`) can issue a read past the head. A record issues one column per
DRAM burst; each column is classified on its own, so a column that follows the
record's previous one with no row command in between counts a hit. A PRE of the read's own open row (refresh, a page timeout, the write
side) and an ACT of another row do not classify it.
`row_hit + row_empty + row_conflict = cmd_rd` exactly whenever, at both snaps,
no read is part-way (classified, not yet issued) and the release FIFO is empty.

With exact records (`HEAD_LAG = 0`, pumice) the record is always the bank's
read head; with lagged records the block reads `rd_head2_i` in the cycle after a
read column on that bank, as the pick core's pop shadow does.

### Read latency and occupancy

`r_rd_out` counts AXI read bursts from AR handshake to RLAST; `r_nofirst`
counts them from AR handshake to their first R beat
(`mc_perf_counters.sv:238-239`). Neither is a counter, and a snap does not
touch them. Pumice's R interleaves bursts of different ids (the record store
returns in issue order), so `R_PER_ID = 1` keeps one mid-burst bit per AXI id
to recognise each burst's first beat (`g_mid_per_id`,
`mc_perf_counters.sv:431-446`).

---

## Pipeline and Snap Timing

The command, AXI and occupancy counters update in the cycle of their event.
The row outcome runs three stages (`mc_perf_counters.sv:80-90`):

| Stage | Registers | Work |
|-------|-----------|------|
| 0 | `r0_*` | The pick, each bank's record, the bank image and the read issue, as they stand; nothing extends the pick core's fire cone |
| 1 | `r_s1_*` | Per bank: a PRE or an ACT fired for the head, with the head's slot (bank select, slot-row mux, row compare) |
| 2 | `r_hit`, `r_empty`, `r_conflict`, `r_done` | Read `r_done`, count, update it |

: Table 2.28.4: Row-outcome pipeline

So that every counter shares the same window edges, the row counters take a
snap delayed by two cycles (`r_snap_q2`): an event of cycle t lands in the
window that holds cycle t. Their shadows therefore load two cycles after the
others. A `PERF_*` read must come at least 4 `aclk` cycles after the
`PERF_CTRL.snap` write; the PeakRDL passthrough cpuif can answer a read in its
request cycle, so a back-to-back read could return the previous window's row
counters (`mc_perf_counters.sv:34-42`).

In the snap cycle every shadow takes its live value (the cycles before the snap
cycle) and every live counter restarts from that cycle's increment, so `cycles`
reads exactly the snap-to-snap distance. Software snaps once to open a window
(and discards what that snap returns) and again to close it.

---

## Verification

- `common-ip/dv/tests/fub/test_mc_perf_counters.py` against the reference
  model `common-ip/dv/tbclasses/mc_perf_model.py`.
- `dv/tests/top/test_pumice_top_perf.py`: `pumice_top` with
  `PUMICE_PERF_CNT = 1`, every counter against a probe that decodes commands
  from the DFI pins and AR / R at the core port. Cells: `built`
  (`PERF_INFO.built` reads 1), `serial` (one read at a time over three rows of
  four banks; hit / empty / conflict against the probe's row model), `storm`
  (96 reads on 16 ids at once; hit + empty + conflict = RD), `mixed` (64 writes
  beside 64 reads, so the release delay is live; row outcome replayed from the
  pick stream), and `idle` (a second snap reads 0 everywhere but `cycles`).

---

## Notes

- **Default off.** A pumice build without `PUMICE_PERF_CNT = 1` carries no
  counter logic; the register block still decodes the `PERF_*` addresses and
  returns 0.
- **Commands are counted before the formatter**, so a DDR2 / LPDDR2 encoding
  difference does not change a count.
- **The row outcome is the pick's view**, not the DFI stream's: a PRE of the
  read's own row followed by an ACT of it reads as an empty here, where a
  decode of the pins would call it a conflict.

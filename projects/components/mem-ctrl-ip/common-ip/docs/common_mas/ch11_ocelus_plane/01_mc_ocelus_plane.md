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


# `mc_ocelus_plane` — Ocelus observability plane

**Module:** `macro/mc_ocelus_plane.sv`
**Children:** `rtl/amba/ocelus/axi_monitor_lite.sv` (x2), `fub/mc_monlite.sv`,
`rtl/amba/ocelus/monbus_arbiter.sv`, `rtl/amba/ocelus/monbus_axil4_group_1wr.sv`

> Filed as chapter 11 (appended) so chapters 2–10 keep their paths. Added
> 2026-11-01. Granite, pumice, gabbro and scoria instantiate it from their
> cores behind a core parameter `HAS_MON` (default 0 in every core; the
> plane's own `HAS_MON` parameter defaults to 1); andesite does not
> instantiate it. The family performance counters, `mc_perf_counters`, are
> the other observability block and are documented at the end of this
> chapter.

## Responsibility

Report what the controller is doing, and what went wrong inside it, as
128-bit Ocelus packets written to memory, without being able to stall the
controller:

1. **Port monitors** — two passive `axi_monitor_lite` taps on the core's AXI4
   slave port, one read (AR/R), one write (AW/W/B)
   (`macro/mc_ocelus_plane.sv:254`, `:314`). Error packets (response errors,
   orphan beats, burst length), completion packets with latency, timeout
   packets naming the stuck phase, and threshold packets. The lite never
   touches the traffic it watches: an event it cannot deliver is dropped and
   counted.
2. **Internal events** — `mc_monlite` (`fub/mc_monlite.sv`) turns error and
   debug state the controller already has into `PROTOCOL_CORE` packets
   (`macro/mc_ocelus_plane.sv:374`).
3. **One output** — a 3-client `monbus_arbiter` (`:417`) feeds
   `monbus_axil4_group_1wr` (`:442`), which writes every packet over one
   64-bit AXI-Lite master (`m_axil_*`): packet types picked by
   `cfg_err_select` to the error window as raw 3-beat records (`irq_o` pulses
   per record landed), the rest to the trace window.

At `HAS_MON = 0` the generate's else branch (`:526`) ties every output: the
AXI-Lite master idles with `bready` high and every count reads 0.

## Internal events (`mc_monlite`)

The event code is `mc_common_pkg::mc_event_e`, which is also the event's bit
in `cfg_core_ev_en`. Codes `0x00`–`0x07` are `PktTypeError`, `0x08`–`0x0F`
`PktTypeDebug`.

| code | event | fires on | payload (`event_data`) | tap source |
|---|---|---|---|---|
| 0x00 | `CAL_ERR` | rising | 0 | training plane `cal_err_o`; tied 0 on gabbro (no DQ calibration on DDR3) |
| 0x01 | `ZQ_OVERDUE` | rising | 0 | training plane `zq_overdue_o` (`mc_xddr3_training_plane` on gabbro) |
| 0x02 | `REF_BACKLOG` | backlog reaching `REF_BACKLOG_MAX` | `[3:0]` backlog | scheduler plane `dbg_ref_pending_o` (refresh ctrl `pending_refreshes_o`); on gabbro the external `mc_xddr3_refresh_ctrl`'s backlog |
| 0x03 | `AW_RAGGED` | pulse | 0 | Record store (pumice): `mc_axi4_rec_plane` `dbg_aw_slverr_o`, an AW answered SLVERR (FIXED or WRAP burst), from `mc_rec_wr_intake`. `mc_axi4_plane` (granite, gabbro, scoria): `dbg_aw_ragged_o`, an AW that is not a whole DRAM burst, at the push handshake |
| 0x04 | `RD_BEAT_LOST` | pulse | 0 | DFI plane `rd_beat_lost_o` (aligner `err_beat_lost_o`, synchronized to `ctl_clk` by `sync_pulse` when `DFI_CDC_EN`) |
| 0x05 | `RET_ORPHAN` | pulse | 0 | AXI plane `dbg_ret_orphan_o`: `mc_rec_rd_return` `err_orphan_o` on the record store, the return ring's `err_orphan_o` on `mc_axi4_plane` |
| 0x06 | `DROPPED` | events were lost | `[15:0]` count | `mc_monlite` itself |
| 0x08 | `INIT_DONE` | rising | `[4:0]` init state | init plane `init_done_o` (gabbro: the DDR3 sequencer's `init_done_o`) |
| 0x09 | `INIT_STATE` | any change | `[4:0]` new state | init plane `init_state_o`; tied 0 on gabbro, whose DDR3 sequencer exports no state |
| 0x0A | `DIR_FLIP` | pulse | `[7:0]` batch that ended, `[8]` new dir (1 = write), `[10:9]` cause (0 old-direction fire, 1 drained, 2 batch cap) | `mc_cmd_arb_bank` `dbg_dir_*` (0 on FR-FCFS) |
| 0x0B | `REFRESH` | REF / REFpb accepted | `[4:0]` op | scheduler plane `cmd_accept_o` / `cmd_accept_op_o` |
| 0x0C | `ZQ` | ZQCS / ZQCL accepted | `[4:0]` op | same |
| 0x0D | `PAGE_TO_PRE` | page-timeout PRE accepted | 0 | scheduler plane `dbg_accept_to_pre_o` |
| 0x0E | `STORE_FULL` | the store began refusing a push (rising) | `[0]` write side, `[1]` read side | Record store: `mc_axi4_rec_plane` `ev_aw_stall_o` / `ev_ar_stall_o`, a write record waiting for a CAM slot or B entry / a read record waiting for a CAM slot. Granite and gabbro: `aw_push_valid && !aw_push_ready`, same for AR |
| 0x0F | `RING_FULL` | rising | 0 | Record store: `mc_axi4_rec_plane` `ev_ring_full_o`, the read return has no free entry for an issue. Granite and gabbro: `!rt_alloc_ready` |

The two contract checks `RD_BEAT_LOST` and `RET_ORPHAN` were simulation-only
assertions before; the fubs now also drive them as synthesizable pulses
(`fub/mc_dfi_rd_aligner.sv`, `fub/mc_rd_return_ring.sv`), the assertions
unchanged beside them. The record store's `mc_rec_rd_return` drives a
registered `err_orphan_o` (a DFI return beat with no burst issued) and has
no assertion beside it (`fub/mc_rec_rd_return.sv:54`, `260`).

The taps are wired per core: granite `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:1370-1387`,
pumice `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:1530-1547`,
gabbro `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:1653-1670`.

**Queueing.** Every event has a pending bit; an event sets its bit and
latches its payload, and each cycle the lowest-numbered pending event —
errors first — enters the `gaxi_fifo_sync` output queue if it has room
(`fub/mc_monlite.sv`, the take loop and `w_cap`). The timestamp is
`i_mon_time` at enqueue, a few cycles after the event at most while the
queue drains. A repeat of an event whose bit is still held is lost and
counted; the count leaves as one `DROPPED` packet once nothing else waits,
and clears. Nothing back-pressures the taps.

The plane registers every `ev_*` input once before `mc_monlite`, so all
internal events reach it one cycle late, together, in their original order.
Fed straight from the scheduler's pick, the event detect and drop count made
the worst 100 MHz path on the Artix-7 (granite TASK-008, 17 levels).

`DROPPED` is an Error-class packet (code 0x06 < 0x08), so it counts in
`MON_CORE_STATS.ERRORS`. Under traffic the debug events (direction flips,
page-timeout precharges, refreshes) repeat faster than the plane drains them:
on the board a 64-burst write-then-read pass loses about 340 and sends about
20 `DROPPED` packets. A check that reads `ERRORS` as "real errors" must
disable the `DROPPED` event (`MON_CORE_EV.EV_EN` bit 6). The lost count then
accumulates in `MON_ERR_STATUS.DROPPED` instead of clearing on each report.

**Gating.** `cfg_enable = 0` clears every pending bit and stops new ones;
`cfg_core_ev_en` masks events one by one. The edge detectors keep running
regardless, so enabling the monitor while a level is already high reports
nothing for it.

No head-age starvation event: the record store that pumice builds has no
age promotion, and granite and gabbro build their per-bank FIFO store with
`HAS_AGE = 0` (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:82`,
`:611`), so no build has an age to report. A starved
transaction is caught at the port instead, by the lite monitors' no-progress
timeout (`cfg_timeout_us`).

## Identity and routing

| client | protocol | agent (default) |
|---|---|---|
| read monitor | `PROTOCOL_AXI` | `AGENT_RD` = `0x0010` |
| write monitor | `PROTOCOL_AXI` | `AGENT_WR` = `0x0011` |
| `mc_monlite` | `PROTOCOL_CORE` | `AGENT_CORE` = `0x0012` |

`UNIT_ID` defaults to `0x20` for all three; every id is a core parameter
(`MON_UNIT_ID`, `MON_AGENT_*`). The group's AXI slot filters nothing further
(the port monitors filter inside themselves by `cfg_axi_pkt_mask`); its CORE
slot likewise (`mc_monlite` filters per event); its AXIS slot is unused.
`cfg_err_select` drives both slots' error-select, so one bit per packet type
routes that type to the error window from either protocol.

## Configuration and status

The cores carry configuration and status as `mc_common_pkg::mc_mon_cfg_t` /
`mc_mon_stat_t`; the tops fill them from the `MON_*` CSR block, the same
layout at `0x200`–`0x230` on granite, pumice and gabbro (`MON_CTRL`,
`MON_LATENCY_THRESH`, `MON_ROUTE`, `MON_CORE_EV`, the four window registers,
`MON_WATERMARK`, and the read-only `MON_ERR_STATUS`, `MON_RD_STATS`,
`MON_WR_STATS`, `MON_CORE_STATS`). Every source resets **off**: the windows
reset to 0, so both must be programmed before a source is enabled. The
generated register documentation is canonical for fields and resets.

## Verification

- `common-ip/dv/tests/fub/test_mc_monlite.py` — every event, edge vs pulse
  behaviour, payloads, `cfg_enable` / `cfg_ev_en` gating (the OFF state),
  priority order, coalesced-repeat drops and the `DROPPED` report.
- `granite-ddr2-lpddr2/dv/tests/top/test_granite_ocelus.py` and
  `pumice-ddr2-lpddr2/dv/tests/top/test_pumice_ocelus.py`, both on the shared
  bench `pumice-ddr2-lpddr2/dv/tbclasses/mc_ocelus_tb.py`: CSRs by name, AXI
  traffic, the writes captured by `MonbusGroupHarness` and decoded with the
  shared parser. `on`: one read and one write completion per burst in the
  trace window, no error or timeout packet on clean traffic, `PROTOCOL_CORE`
  debug records (a direction flip among them) in the error window, irq ==
  records == `MON_ERR_STATUS.REC_COUNT`, the stats CSRs agree. `off`: the
  plane built, every source at reset — nothing written, every count 0.
  Mutation check: tying the read monitor's last-beat tap low fails the
  completion count (`rd=0 wr=2`).
- `HAS_MON = 0` is every other granite and pumice test.

## `mc_perf_counters` — the family performance counters

**Module:** `fub/mc_perf_counters.sv` (memory-controllers MC-042, 2026-12-09).
**Built by:** `granite_core` (`u_perf` under `GRANITE_PERF_CNT`,
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:1280-1329`),
`pumice_core` (`PUMICE_PERF_CNT`, `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv:1440`)
and `gabbro_core` (`GABBRO_PERF_CNT`, `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:1564`).
Each core instantiates it directly, outside `mc_ocelus_plane`; the build
parameter defaults to 0 in every core and every top, and at 0 the core
builds none of it and every `PERF_*` register reads 0. Scoria and andesite do
not build it.

Unlike the Ocelus plane, which reports events as packets, this block keeps
live counters that one snap pulse copies into read-only shadows and clears,
in the same cycle. The shadows therefore hold one coherent window until the
next snap, and a `_LO` / `_HI` pair cannot tear. There is no FSM: every
counter is a saturating accumulator with one load term
(`fub/mc_perf_counters.sv:7-115`).

| Counter | Width | Counts | CSR |
|---|---|---|---|
| `cycles` | `WIDE_W` (48) | cycles between the last two snaps | `PERF_CYCLES_LO` / `_HI` (0x308 / 0x30C) |
| `cmd_rd` | `CNT_W` (32) | RD + RDA | `PERF_CMD_RD` (0x310) |
| `cmd_rda` | 32 | RDA only | `PERF_CMD_RDA` (0x314) |
| `cmd_wr` | 32 | WR + WRA | `PERF_CMD_WR` (0x318) |
| `cmd_wra` | 32 | WRA only | `PERF_CMD_WRA` (0x31C) |
| `cmd_act` | 32 | ACT on both lanes | `PERF_CMD_ACT` (0x320) |
| `cmd_pre` | 32 | PRE, PREA and every auto-precharge (RDA / WRA), both lanes | `PERF_CMD_PRE` (0x324) |
| `row_hit` / `row_empty` / `row_conflict` | 32 | one per read column, classified at the pick (below) | `PERF_ROW_HIT` / `_EMPTY` / `_CONFLICT` (0x328-0x330) |
| `ar_stall` | 32 | cycles with `arvalid && !arready` at the core | `PERF_AR_STALL` (0x334) |
| `rdq_occ_sum` | 48 | sum over cycles of the read bursts outstanding | `PERF_RDQ_OCC_SUM_LO` / `_HI` (0x338 / 0x33C) |
| `rdq_occ_max` | `OCC_W` (16) | maximum of the same | `PERF_RDQ_OCC_MAX` (0x340) |
| `rd_lat_sum` | 48 | sum over cycles of the read bursts with no R beat yet | `PERF_RD_LAT_SUM_LO` / `_HI` (0x344 / 0x348) |
| `rd_lat_cnt` | 32 | AR handshakes | `PERF_RD_LAT_CNT` (0x34C) |

: Table 11.1: mc_perf_counters counters and their CSRs

`PERF_CTRL.snap` (0x300, bit 0, a single-cycle pulse) takes the snapshot;
`PERF_INFO.built` (0x304, bit 0) reads 1 when the counters are built. The
`PERF_*` block sits at the same offsets on granite, pumice and gabbro
(`granite_csr.rdl`, `pumice_csr.rdl`, `gabbro_csr.rdl`, and their generated
register blocks). Snap once to open a window and discard what it returns;
snap again to close it.

**Snap timing.** In the snap cycle each shadow takes its live value (the
cycles before the snap) and each live counter takes that cycle's increment,
so no event is lost or counted twice across a snap and `cycles` reads exactly
the snap-to-snap distance. The occupancy states (reads outstanding, reads
with no first R) are state, not counters, and a snap does not touch them.
The three row-outcome counters run two register stages behind the rest and
take a two-cycle-delayed snap, so an event still lands in the window that
holds its cycle, but their shadows load two cycles after the others: a
`PERF_*` read must come at least 4 `aclk` cycles after the `PERF_CTRL.snap`
write, because the PeakRDL passthrough CPU interface acks a read in its
request cycle (`fub/mc_perf_counters.sv:28-42`).

**Command counts** are taken where the scheduler's command stream leaves the
release FIFO for the DFI plane (`cmd_fire_i` = the DFI plane's `cmd_valid &&
cmd_ready`), the main lane plus the `DUAL_ISSUE` row lane of the same word.
That is upstream of the DDR2 / LPDDR2 / DDR3 formatter and in `aclk`
whatever `DFI_CDC_EN` is. At `N_SUBCMD > 1` the column counts are scheduler
columns, not DFI sub-commands (`fub/mc_perf_counters.sv:44-50`, `113-114`).

**Row outcome** is classified at the pick (`pick_i`, the scheduler plane's
`pick_evt_o`, type `mc_pick_evt_t`), against the bank's read-head record the
pick core decodes in that cycle. Each read is classified once, by the first
command that fires on its bank on its behalf while it is that bank's read
head: its own column is a hit, an ACT of its row is an empty, and a PRE of
another open row while the record's hit bit is 0 (main or lane PRE, PREA on
an open bank, a WRA's auto-precharge) is a conflict. One classified bit per
store slot, not per bank, keeps the classification with the head when a
row-hit lookup lane issues a read past it. With `HEAD_LAG = 1` (a lagged
store) the block reads the second record (`rd_head2_i`) for a bank in the
cycle after a read column on it, as the pick core does. `hit + empty +
conflict = cmd_rd` exactly when, at both snaps, no read is part-way and the
release FIFO is empty. The classification is pipelined (stage 0 registers
the pick, the records and the read issue; stage 1 the per-bank row-command
decision; stage 2 the count), so nothing extends the pick core's fire cone
(`fub/mc_perf_counters.sv:52-89`).

**Read latency** follows Little's law: `rd_lat_sum / rd_lat_cnt` is the mean
cycles from AR handshake to first R handshake once every read of the window
has completed. The sum needs only that a burst's first R beat is
recognisable: `R_PER_ID = 0` assumes bursts never interleave on R (the
AR-order return ring); `R_PER_ID = 1` keeps a mid-burst bit per AXI id
(`fub/mc_perf_counters.sv:91-100`).

| Parameter | Default | Granite | Pumice | Gabbro |
|---|---|---|---|---|
| `NUM_BANKS` | 8 (2..16) | `NUM_BANKS` | `NUM_BANKS` | `NUM_BANKS` |
| `ROW_WIDTH` | 14 (1..18) | `ROW_WIDTH` | `ROW_WIDTH` | `ROW_WIDTH` |
| `NUM_ENTRIES` | 8 (1..256) | `NUM_ENTRIES` | `NUM_ENTRIES` | `NUM_ENTRIES` |
| `AXI_ID_WIDTH` | 8 | `IW` | `IW` | `IW` |
| `R_PER_ID` | 0 | 0 (AR-order `mc_rd_return_ring`) | `RD_PER_ID`, which the record store requires to be 1 | 0 (AR-order `mc_rd_return_ring`) |
| `ROW_CLASS_EN` | 1 | 1 | 1 (pumice's pick core is `BANK_PICK`) | 1 |
| `HEAD_LAG` | 1 | 1 (lagged FIFO-store head records) | 0 (exact head records) | 1 |
| `CNT_W` / `WIDE_W` / `OCC_W` | 32 / 48 / 16 | defaults | defaults | defaults |

: Table 11.2: mc_perf_counters parameters and the products' settings (`fub/mc_perf_counters.sv:122-135`)

The module header's notes name "pumice and granite" as the exact-record
(`HEAD_LAG 0`) builds and the record store's `R_PER_ID = 1` users (`fub/mc_perf_counters.sv:63-65`, `:100-101`); that dates from
granite's record-store build (MC-045, 2026-12-15 to 2026-12-18). Since the
revert granite sets `HEAD_LAG 1` and `R_PER_ID 0`, as gabbro does
(`granite_core.sv:1281-1288`), and pumice is the only exact-record,
`R_PER_ID = 1` build.

**Verification.** `common-ip/dv/tests/fub/test_mc_perf_counters.py` drives
the command stream, the pick, the read issue, AR and R through GAXI masters
and slaves with randomized timing (R interleaved across ids when `R_PER_ID =
1`), walks the head records, slot rows and bank image at random, snaps at
random intervals, and compares all fifteen shadows after every snap against
a cycle model of the contract above.

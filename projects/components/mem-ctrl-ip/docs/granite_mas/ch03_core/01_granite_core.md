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

# The Core, `granite_core`

`granite_core` is the controller proper: the axi4-plane, the
storage-plane, the scheduler-plane, the init and training planes, the DFI
2.1 plane and the observability blocks, joined by a small amount of glue.

## Block diagram

### Figure 5.1: granite_core on the Nexys A7 board SKU, the planes and what crosses between them

![granite_core on the Nexys A7 board SKU, the planes and what crosses between them](../assets/graphviz/31_granite_core.png)

**Source:** [31_granite_core.dot](../assets/graphviz/31_granite_core.dot)

The centre column is the request path, top to bottom: the core-side AXI4
slave, the axi4-plane (`mc_axi4_plane`), the storage-plane
(`mc_store_bank_fifo`, the per-bank FIFO store), the scheduler-plane, the
combinational command-word pack, the DFI 2.1 plane and the DFI pin bus. Each
edge is labeled with the nets that cross it. Between the axi4-plane and the
storage-plane the edge is the record interface: write records and read
records down with the whole-burst W beats, and the ring allocation, the
write done and the read-issued ticket back. The store shows the scheduler
its head records (flopped in the store) and takes back the commit and issue
fires; the scheduler emits one command per cycle plus the row lane, packed
into the 52-bit `w_cmd_data` (54 bits at the core default `ROW_WIDTH` 14).

Write data leaves the store on its own lane (`w_cm_*`, at the commit) and is
flopped at the DFI write-data FIFO. Read data returns in green up the right
edge (`w_ret_*`: data, resp, last) from the DFI plane into the axi4-plane's
read return ring. The init plane and the training plane enter the scheduler
on its wide edge; the dashed lane from the init plane through the small
dashed box to the DFI plane is the DFI init handshake. The training plane is dashed because its two
clients are not built at `HAS_LPDDR2` 0. The performance counters and the
Ocelus plane are not drawn here; they are in Figure 5.2.

Registered boundaries: the axi4-plane's skids, the storage-plane's two
record expanders (one held record each), the store's head records, the
scheduler's command release line, and the three FIFOs of the DFI plane. The
command-word pack and the two data-lane packs are wires.

## Purpose

`granite_core` is the granite controller with no CSR block and no width
gearing: a fixed-width AXI4 slave on one side, the DFI 2.1 pin bus on the
other, and every configuration value as a plain input port
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:172-310`).
It is a composition of common-ip planes. granite owns no RTL block below
this file other than the package `granite_pkg` and the scheduler settings
file `granite_sched_cfg.svh`
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/top/granite.f:1-31`).
The CSR block that drives the configuration ports is in the top
([Chapter 4](../ch02_top/01_granite_top_geared.md)).

In this chapter a bare line number such as `:491` is a line of
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv` at commit
ae51a748f with the fixes of 2026-12-27, the scheduler settings file of 2026-12-28 and the scheduler convergence of 2026-12-28 (memory-controllers MC-063) applied (see [Document information](../ch00_front_matter/00_document_info.md)).
"Board" values are the Nexys A7 1:2 build at 75 MHz, traced in
[Chapter 16](../ch09_configuration/01_builds.md).

## Composition

### Instance list

Table 5.1 lists every instance in `granite_core`, in source order. Module
files are under `projects/components/mem-ctrl-ip/common-ip/rtl/`. Exactly
one store row (instance 2 or instance 4) is elaborated in any
configuration, and instance 4 is an elaboration error.

| # | Instance | Module | File | Built when | Role | Covered in |
|---|---|---|---|---|---|---|
| 1 | `u_axi_plane` | `mc_axi4_plane` | `macro/mc_axi4_plane.sv` | always (`:491-605`) | The axi4-plane: host AXI4 slave, the write and read record intakes with the address mapping and the page split, the write padder, write-done to B, the read return ring (`RD_RETURN_RING` 1) | [Chapter 6](../ch04_host_and_store/01_axi4_plane.md), [Chapter 7](../../shared_mas/ch_axi4_plane/01_axi4_plane.md) |
| 2 | `g_fifo_store.u_fifo_store` | `mc_store_bank_fifo` | `macro/mc_store_bank_fifo.sv` | `STORE_BACKEND` not 0 (`:614-713`; instance `:618-696`) | The storage-plane: a write and a read record expander in front of the per-bank FIFO store `mc_bank_fifo_store` (instance `u_store` inside it, `common-ip/rtl/macro/mc_store_bank_fifo.sv:244-343`): per-(direction, bank) queues with one entry per DRAM burst, head and head2 records, write-beat RAM | [Chapter 8](../../shared_mas/ch_store_bank_fifo/01_store.md) |
| 4 | `g_no_store` | none | n/a | `STORE_BACKEND == 0` (`:714-719`) | Elaboration error: backend 0, `mc_xddr2_entry_store` with two `mc_bank_head_records`, is archived 2026-12-27 by the Micro Architect's ruling (`common-ip/rtl/fub/archive/mc_xddr2_entry_store.sv`) | [Chapter 8](../../shared_mas/ch_store_bank_fifo/01_store.md), "Per controller" |
| 6 | `u_init_plane` | `mc_init_plane` | `macro/mc_init_plane.sv` | always (`:724-757`) | JEDEC init sequence, mode-register shadow and CL/CWL/BL decode, DFI init handshake | [Chapter 10](../ch06_init_training_dfi/01_init_plane.md) |
| 7 | `u_sched_plane` | `mc_scheduler_plane` | `macro/mc_scheduler_plane.sv` | always (`:762-1023`) | BANK_PICK pick core, bank and global timers, refresh, page policy, maintenance slot, command release | [Chapter 9](../ch05_scheduler/01_scheduler_plane.md) |
| 8 | `u_train_plane` | `mc_training_plane` | `macro/mc_training_plane.sv` | always (`:1028-1072`); its LPDDR2 clients only at `HAS_LPDDR2` 1 | LPDDR2 ZQ calibration and DQ calibration clients on the maintenance slot | [Chapter 11](../../shared_mas/ch_training_plane_ddr2/01_training_plane.md) |
| 9 | `u_dfi_plane` | `mc_dfi_2p1_plane` | `macro/mc_dfi_2p1_plane.sv` | always (`:1106-1177`) | Command formatter, write serializer, read aligner, the optional `aclk`/`dfi_clk` crossing | [Chapter 12](../ch06_init_training_dfi/03_dfi_2p1_plane.md) |
| 10 | `g_perf.u_perf` | `mc_perf_counters` | `fub/mc_perf_counters.sv` | `GRANITE_PERF_CNT == 1` (`:1195-1239`) | Command, row-outcome, read-queue and read-latency counters with a snapshot | [Chapter 13](../../shared_mas/ch_perf_counters/01_perf_counters.md) |
| 10a | `g_perf.u_age_perf` | `mc_age_perf_counters` | `fub/mc_age_perf_counters.sv` | `GRANITE_PERF_CNT == 1` (`:1242-1250`) | Pool-age and queue-depth counters on the same snap: retirements out of age order, queue heads at age 0, deepest bank queue (memory-controllers MC-058) | [Chapter 13](../../shared_mas/ch_perf_counters/01_perf_counters.md) |
| 11 | `u_ocelus_plane` | `mc_ocelus_plane` | `macro/mc_ocelus_plane.sv` | always (`:1262-1354`); its contents only at `HAS_MON` 1 | AXI port monitors, internal-event monitor, AXI4-Lite packet writer | [Chapter 14](../../shared_mas/ch_ocelus_plane/01_ocelus_plane.md) |

: Table 5.1: `granite_core` instances

`mc_ocelus_plane` is instantiated unconditionally and gates its own contents
with an internal `generate if (HAS_MON)`; at `HAS_MON` 0 its outputs are tied
to 0 and the AXI4-Lite master idles
(`common-ip/rtl/macro/mc_ocelus_plane.sv:36,165`). No `mc_storage_plane` and
no `mc_ras_plane` is instantiated; the RAS plane is absent by omission, not
by a parameter (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv:135-139`).

The board build (`STORE_BACKEND` 1, `GRANITE_PERF_CNT` 0, `HAS_MON` 0,
`HAS_LPDDR2` 0) therefore elaborates instances 1, 2, 6, 7, 8 (shell only), 9
and 11 (empty shell).

### How the planes connect

The nets between the planes, by interface
(`:363-485`). The interface between `u_axi_plane` and the
storage-plane is the record interface, the same for every storage-plane
(`common-ip/rtl/macro/mc_axi4_plane.sv:131-165`):

| Interface | From | To | Nets |
|---|---|---|---|
| Write record | `u_axi_plane` | store | `w_aw_rec_v`, `w_aw_rec_rdy`, `w_aw_rec` (`mc_rec_pkg::mc_rec_wr_t`: bank, row, col, id, qos, left, skip, keep, first, last): one record per page chunk of an AW (`:472-473`, `:561-563`, `:639-641`) |
| W beats | `u_axi_plane` | store | `wd_valid`, `wd_ready`, `wd_data`, `wd_strb`, `wd_last`: whole DRAM bursts, padded in the plane, `wd_last` on the last beat of each DRAM burst (`:475-477`, `:564-568`, `:642-646`) |
| Write done | store | `u_axi_plane` | `wr_done_valid`, `wr_done_ready`, `wr_done_id`: one per AW, which the plane answers with B (`:478-479`, `:569-571`, `:647-649`) |
| Read record | `u_axi_plane` | store | `w_ar_rec_v`, `w_ar_rec_rdy`, `w_ar_rec` (`mc_rec_pkg::mc_rec_rd_t`: bank, row, col, id, qos, left, skip, keep, rlast): one record per page chunk of an AR (`:472`, `:474`, `:572-574`, `:650-652`). The plane's `ar_rec_mlast_o` is open (`:575`) |
| Ring allocation | store | `u_axi_plane` | `w_rda_v`, `w_rda_rdy`, `w_rda_id`, `w_rda_skip`, `w_rda_keep`, `w_rda_last`: one per DRAM burst, at the burst's admission, with its beat window; the plane returns the ticket on `rt_alloc_ticket` (`:480-483`, `:576-583`, `:653-659`). `rd_alloc_mlast_i` is tied 0 (`:582`) |
| Read issued | store | `u_axi_plane` | `rd_iss_valid`, `rd_iss_ready`, `rd_iss_ticket`: the burst's read command issued, by ticket (`:483-484`, `:584-586`, `:660-662`) |
| Aggregation backlog | none | `u_axi_plane` | `agg_wr_live_i`, `agg_rd_live_i` tied 0; `AGG_DEPTH` is 0, so no aggregation CAM is built (`:507`, `:587-588`) |
| Head records | store | `u_sched_plane` | `w_wr_head`, `w_wr_head2`, `w_rd_head`, `w_rd_head2` (`:375`) |
| Per-entry vectors (FR-FCFS form) | store | `u_sched_plane` | `w_{wr,rd}_sch_*` (`:364-374`); driven 0 by the FIFO and direction stores, except `_row` and `_col` |
| Commit / issue | `u_sched_plane` | store | `w_wr_commit_*`, `w_rd_issue_*`, `w_wr_cmt_cand`, `w_rd_iss_cand`, `w_cand_bank`, `w_cand_second` (`:378-385`) |
| Bank image | `u_sched_plane` | store, perf | `w_bank_row_active`, `w_bank_open_row` (`:376-377`); rank 0 is used |
| Commit write data | store | `u_dfi_plane` | `w_cm_*` (`:388-390`) |
| Read return | `u_dfi_plane` | `u_axi_plane` | `w_ret_*`, `w_rd_ret_busy` (`:393-396`) |
| Command stream | `u_sched_plane` | `u_dfi_plane` | `w_cmd_*`, `w_cmd2_*`, packed into `w_cmd_data` (`:399-421`) |
| Init commands | `u_init_plane` | `u_sched_plane` | `w_init_cmd_*` (`:458-461`) |
| Init handshake | `u_init_plane` | `u_dfi_plane` | `w_init_start`, `w_init_complete` (`:446`) |
| Maintenance slot | `u_train_plane` | `u_sched_plane` | `w_trn_*`, `w_cal_busy` (`:431-436`) |
| DQ-calibration busy | `u_train_plane` | core output `cal_busy_o` | `w_dq_cal_busy` (`:437-438`, `:1064`); the top reads it as `CAL_STATUS.cal_busy` |
| Calibration sideband | `u_dfi_plane` | `u_train_plane` | `w_cal_expect`, `w_cal_data`, `w_cal_valid` (`:441-443`) |
| Pick event | `u_sched_plane` | `u_perf` | `w_pick_evt` (`:414`) |
| Age event | store | `u_age_perf` | `w_age_evt` (`:613`, driven at `:695`) |
| Internal events | several | `u_ocelus_plane` | `w_ev_*` (`:448-455`) |

: Table 5.2: Inter-plane interfaces

## Parameters

Every parameter of `granite_core`, grouped. "Default" is the core's own
default; "Board" is the value the 1:2 board build elaborates.

### Geometry and AXI widths

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `AXI_ID_WIDTH` | 8 | 8 | AXI ID width (`:33`) |
| `AXI_ADDR_WIDTH` | 32 | 32 | AXI address width (`:34`) |
| `NUM_RANKS` | 1 | 1 | Ranks; the store and the performance counters read rank 0 of the bank image only (`:35`, `:679-680`, `:1217`) |
| `NUM_BANKS` | 8 | 8 | Banks per rank (`:36`) |
| `ROW_WIDTH` | 14 | 13 | Row address bits (`:37`) |
| `COL_WIDTH` | 10 | 10 | Column address bits (`:38`) |
| `DFI_RATE` | 2 | 2 | DFI phases per controller clock (`:39`) |
| `DRAM_BEAT_WIDTH` | 64 | 32 | Data bits per DFI phase (`:40`) |
| `DRAM_DEVICE_WIDTH` | `DRAM_BEAT_WIDTH` | 16 | DRAM DQ width; the beat-to-device ratio sets `BL_SHIFT` (`:41`) |
| `DRAM_BL` | 8 | 4 | JEDEC burst length (`:42`) |

: Table 5.3: Geometry parameters

### Store

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `NUM_ENTRIES` | `CFG_NUM_ENTRIES` (8) | 8 | Slots per direction in the store, 8 since 2026-12-29 (memory-controllers MC-065) and 16 before; also the axi4-plane's `NUM_ENTRIES`, which sizes the write padder's window queue (`:43`, `:502`, `:620`) |
| `STORE_BACKEND` | 1 | 1 | Store selection, see "`STORE_BACKEND`" below (`:54-65`) |
| `STORE_QUEUES` | 0 | 0 | `mc_bank_fifo_store` `NUM_QUEUES`: 0 = one queue per bank per direction; N above 0 = N tag-bound queues per direction, the budget form (`:66-69`, `:619`) |
| `BANK_FIFO_DEPTH` | 0 | 0 | FIFO store queue depth per (direction, bank); 0 = `NUM_ENTRIES` (`:77`) |
| `HEAD2_EN` | 1 | 1 | FIFO and direction stores: expose a second record per bank (`:78`) |
| `BANK_CAP_MIXED` | 6 | 6 | FIFO store: per-bank cap while the other direction holds entries; 0 = off (`:92`) |
| `HAS_AGE` | 1 | 1 | FIFO store pool age: oldest first across the 16 bank queues, the pick's tie-break (CSR `SCHED_POLICY.age_thresh`, reset 4); 0 compiles the ages out (`:93`; memory-controllers MC-058, the Micro Architect 2026-12-25) |
| `STORE_MERGE_EN` | 0 | 0 | Must be 0. It was the FIFO store's write combining and read shadowing; the single axi4-plane builds no combining, so 1 stops elaboration (`:106`, `:487-489`). `mc_store_bank_fifo` builds the store core with `MERGE_EN` 0 (`common-ip/rtl/macro/mc_store_bank_fifo.sv:250`) |

: Table 5.4: Store parameters

`LANE_AGED` and `PRE_COURTESY_AGED` were `granite_core` parameters until
MC-063. They are settings now, `CFG_LANE_AGED` and `CFG_PRE_COURTESY_AGED`
(both 0), bound straight to the scheduler plane (`:94-102`, `:801-802`); no
build overrides them.

### Scheduler

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `FAST_REARM_SPAN` | `CFG_FAST_REARM_SPAN` (1) | 1 | Fast read release span re-arm: 1 = build the span rule beside the idle-run rule, 0 = the idle-run rule alone (memory-controllers BUG-009). With it built, `SCHED_POLICY.fast_rearm_span` selects the rule at run time (`:53`, `:794`) |
| `DUAL_ISSUE` | `CFG_DUAL_ISSUE` (1) | 1 | Row lane: a demand ACT / PRE in the same DFI word as a column (memory-controllers MC-014); widens the command word (`:70-76`, `:315`, `:792`) |
| `HAS_PAGE_POLICY` | `CFG_HAS_PAGE_POLICY` (1) | 1 | Runtime page-policy engine (`:91`, `:816`) |
| `PP_TIMEOUT_CLOSE` | `CFG_PP_TIMEOUT_CLOSE` (1) | 1 | Page-policy idle-timeout close timers (`:103`, `:817`) |
| `BANK_TW` | `CFG_BANK_TW` (5) | 5 | Per-bank timer width (`:104`, `:822`) |
| `BANK_EVT_REG` | `CFG_BANK_EVT_REG` (1) | 1 | Bank timer counters load one register after the fire strobe (`:105`, `:823`) |
| `CMD_DELAY` | 0 | 0 | Command release lead over write data; 0 selects `CMD_DELAY_EFF = 5 + 2 * BURST_WORDS` (`:45`, `:320`) |
| `AGE_WIDTH` | 16 | 16 | Age counter width in the scheduler plane (`:46`, `:771`) |

: Table 5.5: Scheduler parameters

The pick core is not a parameter. Until MC-063 `granite_core` had a
`SCHED_CORE` parameter; the plane's `SCHED_CORE` is now bound to the setting
`CFG_SCHED_CORE` = 1, `MC_SCHED_BANK_PICK` (`:52`, `:786`).

The `CFG_*` defaults in Tables 5.3 to 5.5, and the scheduler-plane values in Table 5.11, come from granite's scheduler settings file, `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_sched_cfg.svh`, which is included at the head of the parameter lists of `granite_core` (`granite_core.sv:31-32`) and `granite_top_geared` (`granite_top_geared.sv:30-31`). It declares 57 `CFG_*` constants (29 before MC-063), the same names in the same order as every other controller's file: one for each of the 51 policy parameters of `mc_scheduler_plane` and six run-time ties. The plane instance binds every policy parameter `X` as `.X(CFG_X)`, or, for the seven that are `granite_core` parameters with the default `CFG_X` (`NUM_ENTRIES`, `DUAL_ISSUE`, `FAST_REARM_SPAN`, `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE`, `BANK_TW`, `BANK_EVT_REG`), as `.X(X)` (`:785-843`). The file is the perf-efficient class reference, so granite has no drift: gabbro's and diorite's files are compared against it, and `common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds that a differing value carries a `DRIFT` comment, that every instance has this binding form and that the scheduler register resets equal the file's values. Who sets what across the controllers is in the shared scheduler chapter, section ["Which controller sets what"](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md) (Tables 8.2a to 8.2e of the common-ip MAS).

### axi4-plane

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `RD_RET_DEPTH` | 32 | 64 | Read bursts in flight: return-ring tickets; also the store's `RD_RET_DEPTH` and the DFI plane's `RD_MAX_OUTSTANDING` (`:44`, `:503`, `:633`, `:1120`) |
| `HAS_SNARF` | 0 | 0 | Must be 0: the single axi4-plane builds no snarf, and 1 stops elaboration (`:86`, `:487-489`) |
| `NARROW_EN` | 0 | 0 | Narrow-transfer pack (`mc_axi4_narrow_pack`) behind the host edge, inside the axi4-plane (`:107`, `:508`) |
| `INTAKE_FIFO_DEPTH` | 0 | 0 | Not connected: the parameter is declared (`:87`) and nothing in the core reads it. The single axi4-plane has no such FIFO parameter |
| `AXI_SKID_DEPTH` | 2 | 2 | R and W skid depth in the AXI slave shells, 2..8 (`:88`, `:509-510`) |
| `SHARED_ADDR_MAP` | 0 | 0 | Must be 0: each intake has its own address mapper in the single axi4-plane, and 1 stops elaboration (`:89`, `:487-489`) |

: Table 5.6: axi4-plane parameters

### DFI and training

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `HAS_LPDDR2` | 1 | 0 | Builds the LPDDR2 ZQ and DQ calibration clients and the DFI calibration capture (`:79-83`, `:1034-1035`, `:1119`) |
| `DFI_CDC_EN` | 1 | 0 | 1 = asynchronous `aclk` / `dfi_clk` crossing in the DFI plane; 0 = one clock, synchronous FIFOs (`:84`) |
| `DFI_CMD_FIFO_DEPTH` | 4 | 4 | DFI command FIFO; raised to 32 on a crossing build (`:121`, `:1103-1104`) |
| `DFI_WD_FIFO_DEPTH` | 16 | 16 | DFI write-data FIFO; raised on a crossing build (`:122`, `:1092-1094`) |
| `DFI_RD_FIFO_DEPTH` | 4 | 4 | DFI read-return FIFO, same-clock builds only (`:123-126`, `:1082-1083`) |

: Table 5.7: DFI and training parameters

### Timings

`FIXED_TIMINGS` (default 0, board 1) selects compile-time JEDEC timings: at
1 the scheduler sees the `T_*` constants and the TIMINGS CSR inputs are
ignored. The defaults are what the board host derives for the Nexys A7 DDR2
part at 75 MHz; a board build passes the set for its own clock, from the same
function (`build-perf/host/granite_fixed_timings.py`). The set is counted from
row commands on DFI phase 1, and `DFI_PHASE.row_phase` resets to 0, where
tWR 3 is one CK short: software must program `row_phase` 1 before traffic. The
host does so with the geometry, after every reset
(`DDR2CharDriver.program_geometry`).
tREFI is a register in every build: the interval halves above 85 C, so it is not a constant of the part.

| Parameter | Default (mc_clk cycles) | Replaces input |
|---|---|---|
| `T_RCD` | 2 | `t_rcd_i` |
| `T_RP` | 2 | `t_rp_i` |
| `T_RP_AP_RD` | 1 | `t_rp_ap_rd_i` |
| `T_RP_AP_WR` | 2 | `t_rp_ap_wr_i` |
| `T_RAS` | 4 | `t_ras_i` |
| `T_RC` | 5 | `t_rc_i` |
| `T_WR` | 3 | `t_wr_i` |
| `T_RTP` | 1 | `t_rtp_i` |
| `T_FAW` | 4 | `t_faw_i` |
| `T_RRD` | 1 | `t_rrd_i` |
| `T_WTR` | 3 | `t_wtr_i` |
| `T_RTW` | 21 | `t_rtw_i` |
| `T_CCD` | 1 | `t_ccd_i` (then floored to `BURST_WORDS`) |
| `T_RFC` | 10 | `t_rfc_i` |

: Table 5.8: Compile-time timing constants (`:137-141`)

### Observability

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `GRANITE_PERF_CNT` | 0 | 0 | Builds `mc_perf_counters` and `mc_age_perf_counters`; 0 = `perf_stat_o` and `perf_age_stat_o` are 0 (`:108-111`) |
| `HAS_MON` | 0 | 0 | Builds the contents of `mc_ocelus_plane` (`:112-115`) |
| `MON_ACLK_MHZ` | 100 | 75 | Monitors' microsecond tick (`:116`) |
| `MON_UNIT_ID` | `8'h20` | `8'h20` | Ocelus unit ID (`:117`) |
| `MON_AGENT_RD` | `16'h0010` | `16'h0010` | Agent ID, read monitor (`:118`) |
| `MON_AGENT_WR` | `16'h0011` | `16'h0011` | Agent ID, write monitor (`:119`) |
| `MON_AGENT_CORE` | `16'h0012` | `16'h0012` | Agent ID, internal-event monitor (`:120`) |

: Table 5.9: Observability parameters

### Derived parameters and localparams

These are declared as parameters (overridable, but never overridden by the
top) or localparams. Board values for the 1:2 build and the 1:4 build
(`DFI_RATE` 4, `DRAM_BL` 8) are both given.

| Name | Expression | Board 1:2 | Board 1:4 | Line |
|---|---|---|---|---|
| `BYTE_OFFSET_WIDTH` | `$clog2(DRAM_DEVICE_WIDTH / 8)` | 1 | 1 | `:144` |
| `BL_SHIFT` | `$clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH)` if beat > device, else 0 | 1 | 1 | `:145-146` |
| `BL_PUMICE` | `DRAM_BL >> BL_SHIFT`: DFI phases per burst | 2 | 4 | `:147` |
| `BURST_WORDS` | `BL_PUMICE / DFI_RATE`, at least 1: controller words per burst | 1 | 1 | `:149` |
| `N_SUBCMD` | `DFI_RATE / BL_PUMICE` when larger, else 1 | 1 | 1 | `:150` |
| `SUB_COL_STRIDE` | `DRAM_BL` | 4 | 8 | `:151` |
| `SUB_PHASE_STRIDE` | `DFI_RATE / N_SUBCMD` when `N_SUBCMD` > 1, else 1 | 1 | 1 | `:152` |
| `DFI_DATA_WIDTH`, `DW` | `DRAM_BEAT_WIDTH * DFI_RATE` | 64 | 128 | `:154-155` |
| `SW`, `DFI_STRB_WIDTH` | `DW / 8` | 8 | 16 | `:156`, `:164` |
| `IW`, `AW` | `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | 8, 32 | 8, 32 | `:157-158` |
| `UW` | 1 (the top passes `AXI_USER_WIDTH`) | 8 | 8 | `:159` |
| `RKW` | `$clog2(NUM_RANKS)`, 1 at one rank | 1 | 1 | `:160` |
| `BKW` | `$clog2(NUM_BANKS)` | 3 | 3 | `:161` |
| `PHW` | `$clog2(DFI_RATE)`, 1 at `DFI_RATE` 1 | 1 | 2 | `:162` |
| `N_LU` | `NUM_BANKS` | 8 | 8 | `:163` |
| `DFI_EN_WIDTH`, `DFI_VALID_WIDTH` | `DFI_RATE` | 2 | 4 | `:165-166` |
| `DFI_ADDR_BUS_W` | `ROW_WIDTH * DFI_RATE` | 26 | 52 | `:167` |
| `DFI_BANK_BUS_W` | `BKW * DFI_RATE` | 6 | 12 | `:168` |
| `DFI_CTRL_BUS_W` | `DFI_RATE` | 2 | 4 | `:169` |
| `DFI_CS_BUS_W` | `NUM_RANKS * DFI_RATE` | 2 | 4 | `:170` |
| `PTRW` | `$clog2(NUM_ENTRIES)`: slot index width | 3 | 3 | `:313` |
| `CMD_DW` | `$bits(dram_op_e)` (5) + `RKW + BKW + ROW_WIDTH + COL_WIDTH + 2`, plus `2 + BKW + ROW_WIDTH` at `DUAL_ISSUE` | 52 | 52 | `:314-315` |
| `WD_DW` | `1 + DFI_STRB_WIDTH + DFI_DATA_WIDTH` | 73 | 145 | `:316` (declared, not used) |
| `RD_DW` | `1 + 2 + DFI_DATA_WIDTH` | 67 | 131 | `:317` (declared, not used) |
| `SUBW_MAX` | `$clog2(N_SUBCMD + 1)` | 1 | 1 | `:319` |
| `CMD_DELAY_EFF` | `5 + 2 * BURST_WORDS` at `CMD_DELAY` 0, else `CMD_DELAY` | 7 | 7 | `:320` |
| `DFI_RD_FIFO_EFF` | `DFI_RD_FIFO_DEPTH` if > 0 and no crossing, else `RD_RET_DEPTH * BURST_WORDS` | 4 | 4 | `:1082-1083` |
| `DFI_WD_FIFO_NEED` | `CMD_DELAY_EFF + 1 + BURST_WORDS` | 9 | 9 | `:1092` |
| `DFI_WD_FIFO_EFF` | `DFI_WD_FIFO_DEPTH` if no crossing or already >= need, else next power of two of need | 16 | 16 | `:1093-1094` |
| `DFI_CMD_FIFO_EFF` | `DFI_CMD_FIFO_DEPTH` if no crossing or >= 32, else 32 | 4 | 4 | `:1103-1104` |

: Table 5.10: Derived parameters and localparams

The width of `dram_op_e` is 5 bits
(`common-ip/rtl/includes/mc_common_pkg.sv:59-78`). `BL_PUMICE` keeps its
historical name; it counts DFI phases per DRAM burst, since one DFI phase
carries `DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH` device beats.

### Fixed settings granite gives each plane

Besides its own parameters, `granite_core` hard-codes a setting, or takes
it from `granite_pkg` or from `granite_sched_cfg.svh`, on every plane. Table 5.11 lists all of them; the chapter of each
plane explains what each setting does.

| Instance | Parameter = value | Line |
|---|---|---|
| `u_axi_plane` | `AXI_DATA_WIDTH` = `DW`; `AXI_USER_WIDTH` = `UW`; `BYTE_OFFSET_WIDTH`; `AXI_BEATS_PER_BURST` = `BURST_WORDS`; `NUM_ENTRIES`; `RD_RET_DEPTH`; `RD_RETURN_RING` = 1 (the read return ring); `RD_RET_BYPASS` = `GRANITE_RD_RET_BYPASS` (1); `RD_RET_FALLTHRU` = `GRANITE_RD_RET_FALLTHRU` (1); `AGG_DEPTH` = 0 (no aggregation CAM); `NARROW_EN`; `SKID_DEPTH_R` = `SKID_DEPTH_W` = `AXI_SKID_DEPTH`. Not passed, so at the plane's default: `REC_MAX_BURSTS` (255), `BG_WIDTH` (1), `HAS_BG` (0) (`common-ip/rtl/macro/mc_axi4_plane.sv:70-71`, `:74`) | `:491-510` |
| `u_fifo_store` | `NUM_QUEUES` = `STORE_QUEUES`; `NUM_ENTRIES`; `BANK_FIFO_DEPTH`; `HEAD2_EN`; `BANK_CAP_MIXED`; `HAS_AGE`; `COL_STRIDE` = `REC_COL_STRIDE` (the column step per DRAM burst, `:470`); `AXI_BEATS_PER_BURST` = `BURST_WORDS`; `RD_RET_DEPTH`; `WR_DATA_BUF_WORDS` = `GRANITE_WR_DATA_BUF_WORDS` (16, unused by the store); `HEAD_BYPASS` = 1; `AR_DIRECT` = 1; `POP_REG` = 0 (package). Inside `mc_store_bank_fifo` the store core gets `MERGE_EN` = 0 | `:618-637` |
| `u_init_plane` | `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH` | `:724-727` |
| `u_sched_plane` | Geometry and wiring, bound by the core (`:766-781`): `NUM_RANKS`, `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH`; `AXI_ID_WIDTH` = `IW`; `AGE_WIDTH`; `CMD_DELAY` = `CMD_DELAY_EFF`; `HAS_ZQ` = 0; `HAS_INIT_SEQUENCER` = 0; `HAS_MODE_REGISTER` = 0; `MAINT_EXTRA_WIDTH` = 1; `HAS_CMD_HISTORY` = 0; `REF_HAS_POSTPONE` = `REF_HAS_PULLIN` = `REF_HAS_REFPB` = `REF_HAS_DRAIN_BURST` = 0. Policy (`:785-843`): each of the plane's 51 policy parameters from its `CFG_*` setting, among them `SCHED_CORE` = `CFG_SCHED_CORE` (1, BANK_PICK), `HEAD_EXACT` (0), `CAM_LOOKUP` (0), `REC_LOCK` (0), `GATED_ROW` (0), `FAST_RD_RELEASE` (1), `CLOSE_ON_DRAIN` (1), `BANK_AP_SIBLING_HOLD` (1), `LANE_AGED` (0), `PRE_COURTESY_AGED` (0), `RESTART_QUIESCE` (0), `HAS_RD_PRIO` (1), `DIR_OWNS_ROWS` (1), `DIR_HOLD_IDLE` (8), `DIR_ADAPT` (0), `HAS_STREAK_CAP` (0), `PP_TELEMETRY` (0), `HAS_STALL_STATS` (0), `RUNTIME_POLICY_KNOBS` (0, no knob latch); the full list with every value is Table 9.2 of the scheduler chapter | `:762-844` |
| `u_train_plane` | `NUM_SLOTS` = 2; `EXTRA_WIDTH` = 1; `CAL_DATA_WIDTH` = `DW`; `HAS_LP_ZQ` = `HAS_LP_DQ_CAL` = `HAS_LPDDR2` | `:1028-1035` |
| `u_dfi_plane` | `DFI_BEATS_PER_BURST` = `BL_PUMICE`; `N_SUBCMD`, `SUB_COL_STRIDE`, `SUB_PHASE_STRIDE`, `SUBW_MAX`, `BURST_WORDS`; `HAS_CAL_CAPTURE` = `HAS_LPDDR2`; `RD_MAX_OUTSTANDING` = `RD_RET_DEPTH`; FIFO depths = the `*_EFF` values; `DFI_CDC_EN`; `CMD_FALLTHRU` = `GRANITE_DFI_CMD_FALLTHRU` (1); `CMD_HISTORY_EN` = 0; `HIST_T_RFC` = `HIST_T_RTW` = `HIST_T_WTR` = 0; `DUAL_ISSUE` | `:1106-1130` |
| `u_perf` | `NUM_BANKS`, `ROW_WIDTH`, `NUM_ENTRIES`, `AXI_ID_WIDTH`; `HEAD_LAG` = 1; `R_PER_ID` = 0 (R in AR order) | `:1195-1201` |
| `u_ocelus_plane` | `HAS_MON`; `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH`; `MON_ADDR_WIDTH` = 32; `ACLK_MHZ` = `MON_ACLK_MHZ`; `UNIT_ID`, `AGENT_RD/WR/CORE` | `:1262-1271` |

: Table 5.11: Settings `granite_core` gives each plane

The `GRANITE_*` package constants are listed with their meaning in
[Chapter 16](../ch09_configuration/01_builds.md). The internals behind each
setting are in the common MAS:
[`mc_axi4_plane`](../../shared_mas/ch_axi4_plane/01_axi4_plane.md),
[storage plane and stores](../../shared_mas/ch_store_bank_fifo/01_store.md)
(section "`mc_bank_fifo_store`"),
[`mc_scheduler_plane`](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md)
(section "BANK_PICK on the CAM stores"),
[`mc_training_plane`](../../shared_mas/ch_training_plane_shell/01_training_plane_shell.md),
[`mc_dfi_2p1_plane`](../../shared_mas/ch_dfi_2p1_plane/01_dfi_2p1_plane.md),
[`mc_init_plane`](../../shared_mas/ch_init_plane/01_init_plane.md),
[`mc_ocelus_plane` and `mc_perf_counters`](../../shared_mas/ch_ocelus_plane/01_ocelus_plane.md).

## Build-time options and elaboration checks

### `STORE_BACKEND`

| Value | Generate block | Store | Scheduler requirement | Notes |
|---|---|---|---|---|
| 1 (default, the product) | `g_fifo_store` | `mc_store_bank_fifo` (the store core `mc_bank_fifo_store` inside it) | `CFG_SCHED_CORE` must be BANK_PICK, else `$error` (`:615-617`) | Drives the FR-FCFS vectors to 0 (`:701-713`) |
| 0 (archived) | `g_no_store` | none | n/a | `$error` at elaboration (`:714-719`). Was `mc_xddr2_entry_store` + two `mc_bank_head_records`; archived 2026-12-27 by the Micro Architect's ruling (`common-ip/rtl/fub/archive/mc_xddr2_entry_store.sv`) |
| 2, 3 (archived) | `g_fifo_store` | `mc_store_bank_fifo` | as backend 1 | `mc_dir_fifo_store`, `mc_tagq_fifo_store` and `mc_rd_return_fifo` were archived on 2026-12-27 by the Micro Architect's ruling (`common-ip/rtl/fub/archive/`); both values now build backend 1 |

: Table 5.12: Storage backends

Any non-zero `STORE_BACKEND` builds the FIFO store, because the selection is
`!= 0`, then else (`:614`, `:714`); 0 is the else branch and stops elaboration.

`granite_core` has one more elaboration check, `g_bad_axi_opt`: it stops
elaboration when `STORE_MERGE_EN`, `HAS_SNARF` or `SHARED_ADDR_MAP` is set,
with the message that the single `mc_axi4_plane` builds no combining, no
snarf and no shared address mapper (`:487-489`). A build that sets any of
the three therefore no longer elaborates; this includes the research
configuration, which set `STORE_MERGE_EN` 1
([Chapter 16](../ch09_configuration/01_builds.md)). The plane adds its own
checks, none of which granite's values trip: `NARROW_EN` needs the ring,
`REC_MAX_BURSTS` must be 1 to 256, and `AGG_DEPTH` above 0 needs
`RD_RETURN_RING` 0 (`common-ip/rtl/macro/mc_axi4_plane.sv:197-205`).

These `$error` branches are the only elaboration checks in
`granite_core`. The top adds one more, the host-to-`DW` width ratio
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:204-208`).

### Other generate-time options

| Option | Effect at elaboration | Lines |
|---|---|---|
| `CFG_SCHED_CORE` (a setting, not a parameter) | Selects the pick core inside `mc_scheduler_plane`; BANK_PICK (1, the file's value) reads head records. The per-entry core reads per-entry vectors, which only the archived backend 0 produced, so no buildable store pairs with it and any other value stops elaboration | `:52`, `:615-617`, `:786` |
| `DUAL_ISSUE` | `g_cmd2_word` vs `g_cmd1_word` (command word layout, "Command word packing"); row lane in the scheduler and DFI planes; `cmd2_*` counted by the perf block; widens `CMD_DW` | `:314-315`, `:415-421`, `:792`, `:1130`, `:1209-1210` |
| `HAS_LPDDR2` | Training plane builds `mc_lpddr2_zq_ctrl` and `mc_lpddr2_dq_cal`; DFI plane builds the calibration capture | `:1034-1035`, `:1119` |
| `DFI_CDC_EN` | DFI plane crossing on or off; at 1 the DFI FIFO depths are raised ("Derived parameters and localparams") | `:1082-1104`, `:1124` |
| `FIXED_TIMINGS` | Constant timing comparators; the CSR ports remain but are ignored | `:328-342` |
| `GRANITE_PERF_CNT` | `g_perf` (both counter blocks) vs `g_no_perf` (`perf_stat_o` and `perf_age_stat_o` = 0) | `:1194-1256` |
| `HAS_MON` | Contents of `mc_ocelus_plane` | `:1263` |
| `STORE_QUEUES`, `HAS_AGE`, `HEAD2_EN`, `BANK_FIFO_DEPTH`, `BANK_CAP_MIXED` | Inside the storage-plane (passed through `mc_store_bank_fifo` to the store core) | `:619-624` |
| `STORE_MERGE_EN`, `HAS_SNARF`, `SHARED_ADDR_MAP` | Must be 0; any of them at 1 is an elaboration error (`g_bad_axi_opt`) | `:487-489` |
| `NARROW_EN`, `AXI_SKID_DEPTH` | Inside the axi4-plane | `:508-510` |
| `INTAKE_FIFO_DEPTH` | None: declared, not connected | `:87` |
| `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE`, `BANK_TW`, `BANK_EVT_REG` | Inside the scheduler plane | `:816-817`, `:822-823` |

: Table 5.13: Generate-time options

## Glue logic in `granite_core`

### Figure 5.2: granite_core glue on the Nexys A7 board SKU

![granite_core glue on the Nexys A7 board SKU](../assets/graphviz/32_granite_core_glue.png)

**Source:** [32_granite_core_glue.dot](../assets/graphviz/32_granite_core_glue.dot)

The left column is the configuration fan-in: the core's config ports pass
through the timing select and floors, then the burst geometry and the
row-lane gate, into the scheduler plane; the scheduler's command fields are
packed into `w_cmd_data` for the DFI plane. The middle column is the two
data lanes: write beats from the store packed for the DFI write-data FIFO,
and the DFI read FIFO word unpacked for the axi4-plane. The right columns
are the event taps into the performance counters and the Ocelus plane, both
dashed because the board builds neither.

Every white box is combinational. The glue holds no flop: the first
register after it is a FIFO of the DFI plane or a counter.

The sections below cover everything in `granite_core` that is not an
instance.

### Timing selection

Each JEDEC timing the scheduler sees is `FIXED_TIMINGS ? T_x : t_x_i`
except tREFI, always the register. The auto-precharge tRP inputs have their
own constants, `T_RP_AP_RD` and `T_RP_AP_WR`. The CSR ports stay connected either way, so the top's
wiring does not change (`:322-324`).

### tCCD floor

`w_t_ccd_eff = max(w_t_ccd_raw, BURST_WORDS)` (`:344-345`). A column cannot
issue sooner than one burst's worth of controller words.

### Runtime burst geometry

A combinational block derives the DFI plane's sub-command controls from the
CSR burst length `bl_i` and the gear `gear_i` (`:347-361`):

- `w_bl_pumice = bl_i >> BL_SHIFT`;
- `w_active_rate = 1 << gear_i`;
- `w_n_subcmd = w_active_rate / w_bl_pumice` when `w_bl_pumice` is non-zero
  and smaller than the rate, else 1;
- `w_sub_col_stride = bl_i`; `w_sub_phase_stride = w_bl_pumice`.

On the 1:2 board build, with `DFI_PHASE.bl` = 4 and `gear_i` = 1,
`w_n_subcmd` is 1. These drive `n_subcmd_i`, `sub_col_stride_i` and
`sub_phase_stride_i` on the DFI plane (`:1156-1158`).

### Command word packing

The scheduler's command fields are packed into one vector `w_cmd_data` of
`CMD_DW` bits for the DFI plane's command FIFO (`:415-421`). `CMD_DW` is
52 on the board (`ROW_WIDTH` 13) and 54 at the core default `ROW_WIDTH` 14
(`:314-315`); `op` is the 5-bit `dram_op_e`. Fields from
most to least significant:

| Build | Layout (MSB to LSB) |
|---|---|
| `DUAL_ISSUE` = 1 (`g_cmd2_word`) | `cmd2_act`, `cmd2_pre`, `cmd2_bank` (BKW), `cmd2_row` (ROW_WIDTH), `mrr`, `ap`, `col` (COL_WIDTH), `row` (ROW_WIDTH), `bank` (BKW), `rank` (RKW), `op` (5) |
| `DUAL_ISSUE` = 0 (`g_cmd1_word`) | `mrr`, `ap`, `col`, `row`, `bank`, `rank`, `op` |

: Table 5.14: Command word layout

`mrr` is the scheduler's `cmd_extra_o` (`:993`). In the single-issue form
the row-lane nets, `row_phase_i` and `dual_issue_en_i` are collected into an
unused-signal wire (`:420`).

### Row-lane enable

`w_dual_en = DUAL_ISSUE && dual_issue_en_i && memtype_i == DDR2 &&
row_phase_i != rd_phase_i && row_phase_i != wr_phase_i && w_n_subcmd == 1`
(`:425-428`). It drives the scheduler's `dual_issue_en_i` (`:849`). The row
lane therefore never runs on LPDDR2, never shares a phase with a column, and
never runs when one column needs more than one sub-command.

### Store-side tie-offs

- FIFO store: all thirteen FR-FCFS vectors (`w_{wr,rd}_sch_v`,
  `_bank`, `_older`, `_agex`, `_qos`, `_hrel`, and `w_wr_sch_pend`) are
  driven 0 (`:701-713`). The store drives `w_{wr,rd}_sch_row`
  and `_col` (`:685-688`).
- The `busy_o` outputs of the axi4-plane, the storage-plane and the
  scheduler plane are left open (`:604`, `:694`, `:1009`), as is the init
  plane's `init_busy_o` (`:751`).
- The two merge statistics outputs are constant: `stat_wr_merge_o` and
  `stat_rd_merge_o` are assigned 0, because no combining is built
  (`:697-698`).
- On the axi4-plane, `dbg_ar_slverr_o` and the two aggregation merge
  pulses are open, and the four aggregation CSR inputs are tied 0
  (`:596`, `:598-603`).

### Scheduler tie-offs

The scheduler plane's unused inputs are tied at the instance
(`:845-1022`). Two inputs that were tied here until MC-063 are core ports
now: `fast_rd_en_i` and `fast_rearm_span_i` (`:217-218`) carry
`SCHED_POLICY.fast_rd_release` and `SCHED_POLICY.fast_rearm_span` from the
top to the plane (`:856-857`). Each port has a default, `CFG_FAST_RD_RELEASE`
and `CFG_FAST_REARM_SPAN` (both 1), which a bench that leaves the port open
gets; the register fields reset to the same values.

| Input(s) | Tie | Reason |
|---|---|---|
| `dir_adapt_en_i`, `dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_starve_i` | `CFG_DIR_ADAPT` (0), `CFG_DIR_WR_HI`, `CFG_DIR_WR_LO`, `CFG_DIR_IDLE`, `CFG_DIR_STARVE` (all 0) | The adaptive switch is not built (`DIR_ADAPT` 0), so the plane does not read them (`:850-855`) |
| `t_ccd_l_i`, `t_ccd_s_i`, `t_rrd_l_i`, `t_rrd_s_i` | 0 | No bank groups on DDR2 (`:890-893`) |
| `ref_postpone_i`, `ref_pullin_i`, `ref_mode_i` | 0 | Reduced refresh option set (`:898-900`) |
| `dfi_init_complete_i` | 0 | External-init mode: init is `u_init_plane`'s (`:914`) |
| `refresh_req_i`, `refresh_drain_i`, `refresh_kind_i`, `refresh_bank_i` | 0 | No external refresh source (`:925-928`) |
| `ap_mode_en_i`, `ap_close_i`, `timeout_pre_req_i`, `timeout_pre_bank_i` | 0 | No external auto-precharge or timeout-precharge source (`:929-932`) |
| `rd_sch_pend_i` | 0 | A read has no pending-data state (`:939`) |
| `maint_col_i` | 0 | Training commands carry no column (`:1003`) |
| `zq_req_i`, `t_zqcs_i` | 0 | `HAS_ZQ` = 0: ZQ runs through the training plane's maintenance slot (`:1020-1022`) |

: Table 5.15: Scheduler input tie-offs

`maint_busy_i` is the training plane's `w_cal_busy` and `maint_hold_i` is
`zq_busy_o` (`:1005-1006`). `w_cal_busy` goes nowhere else: the core output
`cal_busy_o` (`:238`) is driven from the training plane's second busy
output, `dq_cal_busy_o`, the DQ calibration's own busy (`:437-438`,
`:1064`). The scheduler's statistics, stall, streak-block,
init, mode-register, `refresh_grant_o`, `cmd_bg_o`, `zq_grant_o` and
`rd_opening_o` outputs are open (`:845`, `:861-876`, `:913`,
`:915-919`, `:959-964`, `:1019`, `:1021`).

### Training-plane demand

The training plane's `demand_i` is `(|w_wr_sch_v) || (|w_rd_sch_v)`
(`:1041`). On the FIFO store both vectors are 0 (`:701`, `:708`), so
`demand_i` is constant 0; see "Open items found in this
file".

### DFI data packing

The DFI plane's write-data input is `{w_cm_last, w_cm_strb, w_cm_data}` and
its read output is unpacked as `{w_ret_last, w_ret_resp, w_ret_data}`
(`:1139`, `:1142`).

### Observability taps

- Performance counters count commands at the DFI plane's accept
  (`w_cmd_v && w_cmd_rdy`) and the row lane's `cmd2_act` / `cmd2_pre`
  gated by `DUAL_ISSUE`; row outcome is taken at the pick from `w_pick_evt`
  (`:1182-1193`, `:1206-1211`). The pool-age block takes the store's
  `w_age_evt` and the two queue-depth thresholds (`:1242-1250`). Without the
  counters, `perf_snap_i`, `w_pick_evt`, `w_age_evt` and the two thresholds
  are collected into an unused-signal wire (`:1254-1255`).
- The Ocelus store-pressure events are no longer formed in the core; they
  are outputs of the two planes, wired to the Ocelus plane
  (`:485`, `:1312-1314`):
  - `ev_store_wr_full` is the storage-plane's `ev_aw_stall_o` (`:663`):
    the write expander holds a DRAM burst the store core does not accept,
    `r_w_vld && !w_aw_ready`
    (`common-ip/rtl/macro/mc_store_bank_fifo.sv:345`);
  - `ev_store_rd_full` is the storage-plane's `ev_ar_stall_o` (`:664`):
    the read expander holds a DRAM burst the store core does not accept,
    `r_r_vld && !w_ar_ready`
    (`common-ip/rtl/macro/mc_store_bank_fifo.sv:346`);
  - `ev_ring_full` is the axi4-plane's `ev_ring_full_o` (`:594`):
    `!rd_alloc_ready_o`, the ring or its window queue has no free entry
    (`common-ip/rtl/macro/mc_axi4_plane.sv:614`, `:711`).
- The `AW_RAGGED` event input `ev_aw_ragged_i` is driven by the
  axi4-plane's `dbg_aw_slverr_o` (`:595`, `:1300`): it now means "an AW
  was answered SLVERR", which the plane does for a FIXED or WRAP burst
  (`common-ip/rtl/macro/mc_axi4_plane.sv:38`, `:180`). `ev_ret_orphan_i`
  is the plane's `dbg_ret_orphan_o` (`:597`, `:1302`). The port monitors tap the
  core's own `s_axi_*` pins (`:1275-1296`).

## Open items found in this file

- `demand_i` on the training plane is constant 0 on the FIFO store
  (`:1041`, "Training-plane demand"). With `HAS_LPDDR2` = 1 and
  `CAL_CTRL.zq_defer_en` = 1, `mc_lpddr2_zq_ctrl` is meant to defer ZQ while
  the scheduler has work and to count an overdue calibration
  (`common-ip/rtl/fub/mc_lpddr2_zq_ctrl.sv:113,134,151`); with `demand_i` at
  0 it never defers and never raises overdue, so a ZQ calibration can
  interrupt traffic on an LPDDR2 build. LPDDR2 is simulated only; the board
  build has `HAS_LPDDR2` = 0.
- `WD_DW` and `RD_DW` are declared and not used (`:316-317`).
- `INTAKE_FIFO_DEPTH` is declared and passed down by the top but is not
  connected to anything in the core (`:87`).
- Two package constants that configured the former plane are no longer
  read by `granite_core`: `GRANITE_RD_AR_STAGE_REG` and
  `GRANITE_RD_MERGE_MARK_REG`
  (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv:101`,
  `:107`). The single axi4-plane builds the ring with
  `MERGE_MARK_REG` 0 (`common-ip/rtl/macro/mc_axi4_plane.sv:620`).
- `N_LU` is declared and not used (`:163`).
- Stale comments around the storage-plane: the net-group comment "AXI4
  plane <-> entry store inter-plane nets" (`:463`) sits above the current
  one (`:464-469`); the comment above the store says "every backend
  presents the plane contract" and "'0 on every other backend"
  (`:608-612`), though one backend is left.
  The port comment on the merge statistics still reads "STORE_MERGE_EN;
  constant 0 otherwise" (`:250`); they are constant 0 always.
- The Ocelus event name `AW_RAGGED` no longer describes its source
  (`:595`): see "Observability taps".
- The header comment (`:8-20`) omits the performance counters and the
  Ocelus plane, and it says the CSR
  block "is a later task", where `granite_csr` is built in the top.
- The comment above `g_perf` is garbled (`:1182-1193`): the "row class"
  entry reads "the bank image, and (w_rd_head, either storage backend) and
  the store's per-slot rows", an edit left half done. The taps themselves
  (`:1206-1217`) are consistent with the counters chapter.
- The range comment on the age event's `heads0` field disagrees with its
  use. The package says "0 .. 32" on a 6-bit field
  (`common-ip/rtl/includes/mc_common_pkg.sv:413`); the counter block says
  "0 .. 2 * NUM_BANKS" (`common-ip/rtl/fub/mc_age_perf_counters.sv:26`),
  which is 16 on granite's 8 banks.

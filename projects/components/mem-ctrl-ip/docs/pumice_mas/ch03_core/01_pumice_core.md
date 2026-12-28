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

# The Core: `pumice_core`

`pumice_core` is the controller without its registers: seven planes (the
axi4-plane, the storage-plane, init, scheduler, training, DFI and Ocelus),
the optional counters, and the glue between them. It has no CSR; every setting
arrives on a config port from `pumice_top` (chapter 4).

## Block diagram

### Figure 5.1: pumice_core on the Nexys A7 board SKU, the planes and what crosses between them

![pumice_core on the Nexys A7 board SKU, the planes and what crosses between them](../assets/graphviz/31_pumice_core.png)

**Source:** [31_pumice_core.dot](../assets/graphviz/31_pumice_core.dot)

Read the centre column top to bottom: the core-side AXI4 enters the
axi4-plane (`mc_axi4_plane`), the axi4-plane hands records and whole-burst
write beats to the storage-plane (`mc_store_cam`), the store's head records
feed the scheduler, the scheduler's one command per cycle is packed into a
word and handed to the DFI plane, and the DFI plane drives the pins. The label on each arrow names what
crosses and, where the receiver registers it, says so.

Write data takes the lane on the right (the store's write data pool to the
DFI write-data FIFO, at the commit). Read data returns on the green lane on
the far right, into the axi4-plane's return FIFO. The
init plane owns the command bus until init is done; the training plane is
instantiated but has no client on the board, so its requests are idle.

## Purpose

`pumice_core` (`pumice_core.sv`, 1,685 lines) does four things:

- instantiates the planes and wires them;
- derives the burst geometry from the device parameters and from two
  runtime fields (`bl_i`, `gear_i`);
- fixes the scheduler configuration that the record store needs (localparams,
  not parameters);
- rejects, at elaboration, any parameter value that asks for a retired
  structure.

## Composition

| Instance | Module | Lines | Built on the board |
|---|---|---|---|
| `u_axi_plane` | `mc_axi4_plane` | `:854-939` | yes |
| `u_store` | `mc_store_cam` | `:941-1045` | yes |
| `g_rq` / `g_no_rq` | in-flight counters for the quiescing restart | `:1061-1085` | `g_no_rq` (`RESTART_QUIESCE` 0) |
| `u_init_plane` | `mc_init_plane` | `:1087-1123` | yes |
| `u_sched_plane` | `mc_scheduler_plane` | `:1129-1385` | yes |
| `u_train_plane` | `mc_training_plane` | `:1390-1434` | shell only (`HAS_LPDDR2` 0) |
| `u_dfi_plane` | `mc_dfi_2p1_plane` | `:1439-1516` | yes |
| `g_perf.u_perf` / `g_no_perf` | `mc_perf_counters` | `:1535-1585` | `g_no_perf` (`PUMICE_PERF_CNT` 0) |
| `u_ocelus_plane` | `mc_ocelus_plane` | `:1591-1683` | instantiated; contents pruned (`HAS_MON` 0) |
| `g_agg_cnt` / `g_no_agg_cnt` | aggregation merge counters | `:818-834` | `g_no_agg_cnt` (`AGG_DEPTH` 0) |

: Table 5.1: What pumice_core instantiates

The host side is two planes, as in every controller of the family. The
axi4-plane `mc_axi4_plane` is the same module granite and gabbro build;
pumice builds it with `RD_RETURN_RING` 0 (the read return is a FIFO in issue
order, `pumice_core.sv:868`). It holds the intakes, the write padder and the
read return. The storage-plane is `mc_store_cam`: the record registers, the
two record CAMs and the head records. granite and gabbro build
`mc_store_bank_fifo` in that place. The plane is described in
[the pumice axi4-plane chapter](../ch04_host_and_store/01_axi4_plane.md) and
[the shared axi4-plane chapter](../../shared_mas/ch_axi4_plane/01_axi4_plane.md);
the store in [`mc_store_cam` as pumice builds it](../ch04_host_and_store/02_record_stores.md)
and [the shared `mc_store_cam` chapter](../../shared_mas/ch_store_cam/01_store_cam.md).

The record interface between `u_axi_plane` and `u_store` is the same for
every storage-plane. One record is one page chunk of an AW or AR
(`mc_rec_pkg::mc_rec_wr_t`, `mc_rec_rd_t`).

| Crossing | From -> to | Signals | Lines |
|---|---|---|---|
| Write record | axi4-plane -> store | `w_aw_rec_v` / `w_aw_rec_rdy`, `w_aw_rec` (`mc_rec_wr_t`) | `:840-841`, `:910-912`, `:965-967` |
| Write data | axi4-plane -> store | `w_swd_v` / `w_swd_rdy`, `w_swd_data`, `w_swd_strb`, `w_swd_last`: whole DRAM bursts, padded in the axi4-plane | `:844-846`, `:913-917`, `:968-972` |
| Write done | store -> axi4-plane | `w_wdone_v` / `w_wdone_rdy`, `w_wdone_id`: one per AW; the plane answers B from it | `:847-848`, `:918-920`, `:973-975` |
| Read record | axi4-plane -> store | `w_ar_rec_v` / `w_ar_rec_rdy`, `w_ar_rec` (`mc_rec_rd_t`), `w_ar_rec_mlast` (the aggregation member mask) | `:840-843`, `:921-924`, `:976-979` |
| Return entry | store -> axi4-plane | `w_rda_v` / `w_rda_rdy`, `w_rda_id`, `w_rda_skip`, `w_rda_keep`, `w_rda_last`, `w_rda_mlast`: one per DRAM burst, taken when the read issues | `:849-851`, `:925-931`, `:980-986` |
| Live records | store -> axi4-plane | `w_wr_live`, `w_rd_live`: records in the store per direction, for the aggregation backlog compare | `:852`, `:936-937`, `:987-988` |

: Table 5.2: The record interface between u_axi_plane and u_store

The plane's ring ports are not used with `RD_RETURN_RING` 0:
`rd_alloc_ticket_o` and `rd_iss_ready_o` are left open, `rd_iss_valid_i` and
`rd_iss_ticket_i` are tied to 0 (`pumice_core.sv:932-935`).

| Crossing | From -> to | Signals | Lines |
|---|---|---|---|
| Head records | store -> scheduler | `w_wr_head`, `w_wr_head2`, `w_rd_head`, `w_rd_head2` (`mc_head_rec_t` per bank), lookup lanes `w_wr_lu`, `w_rd_lu` | `:804-805` |
| Per-slot facts | store -> scheduler | `w_wr_slot_x`, `w_rd_slot_x` (`MC_HX_W` = 5 bits per slot), `w_wr_push_id`, `w_rd_push_id` | `:798-799` |
| Per-entry vectors | store -> scheduler | `w_wr_sch_v`, `w_rd_sch_v`, `_bank`, `_row`, `_col`, `_older`, `w_wr_sch_pend`, `_agex` | `:708-716` |
| Fire | scheduler -> store | write commit and read issue with the slot; `w_cand_bank` (the pick's winner bank) | `:717-722`, `:629` |
| Streak block | scheduler -> store | `w_wr_sch_blk`, `w_rd_sch_blk`, `w_sch_blk_act`, `w_sch_blk_chg`, per-bank change masks, `w_ins_hold` | `:626-628` |
| Bank image | scheduler -> store | `w_bank_row_active`, `w_bank_open_row` | `:812-813` |
| Command | scheduler -> DFI plane | `w_cmd_v` / `w_cmd_rdy`, `w_cmd_data` (52 bits on the board) | `:734-756` |
| Write data | store -> DFI plane | `w_cm_v` / `w_cm_rdy`, `{w_cm_last, w_cm_strb, w_cm_data}` | `:1478` |
| Read return | DFI plane -> axi4-plane | `w_ret_v` / `w_ret_rdy`, `{w_ret_last, w_ret_resp, w_ret_data}` | `:1481` |
| Init commands | init plane -> scheduler | `w_init_cmd_*` | `:786-789` |
| Init handshake | init plane <-> DFI plane | `w_init_start`, `w_init_complete` | `:774` |
| Training | training plane <-> scheduler | `w_trn_*` (maintenance request and grant), `w_cal_*` | `:759-771` |
| Events | planes -> Ocelus (`w_ev_*`); scheduler -> counters (`w_pick_evt`, `mc_pick_evt_t`) | `w_ev_*`, `w_pick_evt` | `:749`, `:776-783`, `:800` |

: Table 5.3: Signal groups between the store, the scheduler and the other planes

The head records are a registered contract: the store flops them and
the scheduler reads flops (`pumice_core.sv:801-803`).

## Parameters

Board values are resolved through the chain of chapter 4. "Default" is the
`pumice_core` default.

The scheduler settings are not written in `pumice_core.sv`. They are the 29
`CFG_*` localparams of
`research-ip/pumice-ddr2-lpddr2/rtl/includes/pumice_sched_cfg.svh`, which
`pumice_core`, `pumice_top` and `pumice_top_geared` each include at the head
of their parameter list (`pumice_core.sv:38`, `pumice_top.sv:23`,
`pumice_top_geared.sv:65`). A default shown below with a `CFG_*` name is
read from that file, and the value is the file's. pumice is the reference
controller of the research class: its file is the one the scoria and
andesite files are compared against, and
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds the
same-names rule and the declared drift. Every controller's file and the
drift are in the shared scheduler chapter,
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what)
(Tables SP.2a, SP.2b and SP.2). No pumice value changed when the file was
introduced (2026-12-28).

### Geometry

| Parameter | Default | Board | Line |
|---|---|---|---|
| `AXI_ID_WIDTH` | 8 | 8 | `:39` |
| `AXI_ADDR_WIDTH` | 32 | 32 | `:49` |
| `NUM_RANKS` | 1 | 1 | `:50` |
| `NUM_BANKS` | 8 | 8 | `:51` |
| `ROW_WIDTH` | 14 | 13 | `:52` |
| `COL_WIDTH` | 10 | 10 | `:53` |
| `DFI_RATE` | 2 | 2 | `:54` |
| `DRAM_BEAT_WIDTH` | 64 | 32 | `:55` |
| `DRAM_DEVICE_WIDTH` | = beat (64) | 16 | `:60` |
| `DRAM_BL` | 8 | 4 | `:61` |

: Table 5.4: Geometry parameters

### The axi4-plane and the store

| Parameter | Default | Board | Meaning | Line |
|---|---|---|---|---|
| `NUM_ENTRIES` | 16 (`CFG_NUM_ENTRIES`) | 16 | Records per direction (`CAM_N`), to the plane and the store | `:62`, `:865`, `:952` |
| `REC_MAX_BURSTS` | 255 | 255 | Most DRAM bursts one record spans, to the plane and the store | `:67`, `:866`, `:953` |
| `REC_FAIR_AGE` | 2048 (`CFG_REC_FAIR_AGE`) | 2048 (no top parameter) | The store's `FAIR_OLD_AGE` | `:71`, `:954` |
| `AGG_DEPTH` | 0 | 0 | Aggregation entries in the axi4-plane; 0 = not built | `:76`, `:869`, `:960` |
| `RD_ISS_PIPE` | 0 | 0 | Registered read head-record lookup (store) | `:81`, `:961` |
| `N_SRAM_SLOTS` | = `NUM_ENTRIES` | 16 | Write data pool slots (`CAM_SRAM_N`, store) | `:82`, `:955` |
| `RD_RET_DEPTH` | 32 | 64 | Read return FIFO depth, in bursts (axi4-plane) | `:83`, `:867` |
| `AGE_WIDTH` | 16 | 16 (no top parameter) | Age counter width, store and scheduler | `:320`, `:956`, `:1136` |
| `CAM_LOOKUP` | row-hit lane | row-hit lane | Lookup lanes mask (`HR_LOOKUP`), store and scheduler | `:182`, `:636`, `:957` |

: Table 5.5: axi4-plane and store parameters

### Scheduler, DFI and observability

| Parameter | Default | Board | Meaning | Line |
|---|---|---|---|---|
| `DUAL_ISSUE` | 1 (`CFG_DUAL_ISSUE`) | 1 | Build the row lane (second command per DFI word) | `:305` |
| `CLOSE_ON_DRAIN` | 1 (`CFG_CLOSE_ON_DRAIN`) | 1 | Last same-row column carries auto-precharge | `:213` |
| `FAST_RD_RELEASE` | 1 (`CFG_FAST_RD_RELEASE`) | 1 | Build the fast read release | `:211` |
| `FAST_REARM_SPAN` | 1 (`CFG_FAST_REARM_SPAN`) | 1 | Build the span re-arm | `:212` |
| `BANK_DIR_OWNS_ROWS` | 0 (`CFG_DIR_OWNS_ROWS`) | 0 (no top parameter) | Scheduler `DIR_OWNS_ROWS` | `:128` |
| `BANK_DIR_HOLD_IDLE` | 0 (`CFG_DIR_HOLD_IDLE`) | 0 (no top parameter) | Scheduler `DIR_HOLD_IDLE` | `:129` |
| `BANK_WR_STARVE` | 512 (`CFG_WR_STARVE`) | 512 (no top parameter) | `sched_wr_starve_i` constant | `:143`, `:1339` |
| `BANK_WR_BURST` | 128 (`CFG_WR_BURST`) | 128 (no top parameter) | `sched_wr_burst_i` constant | `:144`, `:1340` |
| `RESTART_QUIESCE` | 0 (`CFG_RESTART_QUIESCE`) | 0 | Build the quiescing restart | `:314` |
| `CMD_DELAY` | 0 | 0 | Command release delay; 0 = automatic | `:319` |
| `HAS_LPDDR2` | 1 | 0 | Build the LPDDR2 ZQ and DQ-cal clients, and the DFI cal capture | `:106` |
| `DFI_CDC_EN` | 1 | 0 | Build the DFI clock crossing | `:200` |
| `DFI_CMD_FIFO_DEPTH` | 32 | 32 (no top parameter) | DFI command FIFO depth | `:210` |
| `PUMICE_PERF_CNT` | 0 | 0 | Build `mc_perf_counters` | `:197` |
| `HAS_MON`, `MON_ACLK_MHZ`, `MON_UNIT_ID`, `MON_AGENT_*` | 0, 100, 8'h20, 16'h0010 / 11 / 12 | defaults | Ocelus plane | `:43-48` |
| `CMD_HISTORY_EN`, `HIST_T_RFC_CORE`, `HIST_T_RTW_CORE`, `HIST_T_WTR_CORE` | 0 | 0 | Verification: nonzero builds both command-history checkers (Table 5.9); the three `HIST_T_*_CORE` are the DFI-wire checker's windows | `:323-329` |

: Table 5.6: Scheduler, DFI and observability parameters

### Retired selectors and unread parameters

These remain in the list so existing instantiations elaborate.

| Parameter | Default | State | Line |
|---|---|---|---|
| `SCHED_CORE` | 1 | must be 1 (`g_bad_core`) | `:101`, `:606-608` |
| `HEAD_REC_STORE` | 1 | must be 1 (`g_bad_store`) | `:161`, `:609-611` |
| `BANK_CAM_DEPTH`, `BANK_CAM_WR_POOL`, `HEAD_HIT_FIRST` | 0 | must be 0 (`g_bad_store`) | `:119`, `:120`, `:112` |
| `WR_MERGE_EN`, `RD_MERGE_EN` | 0 | must be 0 (`g_bad_merge`) | `:183`, `:199`, `:612-614` |
| `HAS_SNARF` | 0 | must be 0 (`g_bad_snarf`) | `:191`, `:615-617` |
| `NARROW_EN` | 0 | must be 0 (`g_bad_narrow`) | `:193`, `:618-620` |
| `RD_PER_ID` | 1 | must be 1 (`g_bad_ret`); also passed to the counters as `R_PER_ID` | `:192`, `:621-623` |
| `RD_RET_BYPASS`, `RD_RET_FALLTHRU` | 0 | must be 0 (`g_bad_ret`) | `:84-85` |
| `HEAD_REC_EXACT` | 0 | unread: records are always exact (`HR_EXACT` 1) | `:170`, `:635` |
| `HAS_STREAK_CAP` | 0 | unread: the cap is always built (`:600-601`, `:1178`) | `:177` |
| `WR_B_AW_ORDER` | 1 | unread (declared only) | `:109` |
| `BANK_AP_DRAIN_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE`, `BANK_RD_PRIO` | 0 | unread: the `BP_*` localparams are passed instead; they read `CFG_BANK_AP_DRAIN_ARMED`, `CFG_BANK_AP_SIBLING_HOLD`, `CFG_BANK_ROW_FIRE_STALE` and `CFG_HAS_RD_PRIO` (all 1) | `:123`, `:132`, `:135`, `:142`, `:637-643` |
| `RUNTIME_PICK_MODES` | 0 | passed to the scheduler plane; feeds only the retired per-entry core | `:198` |
| `PREPICK_AP_LAST`, `AP_NEXT_ROW_EARLY`, `AP_GUARD_SAME_ROW`, `PRE_EARLY`, `AP_ON_CONFLICT`, `FR_AP_DRAIN_OPEN`, `FR_RD_PRIO`, `FR_REF_EARLY`, `FR_ANRE_LANE`, `FR_PRE_HOLD_HIT`, `PP_OPEN_DRAIN_ARM`, `FR_WR_STARVE`, `FR_WR_BURST`, `FR_DIR_IDLE`, `ROW_HIT_HELD` | 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 512, 128, 32, 1 | knobs of the per-entry core; passed to the scheduler plane, where BANK_PICK does not use that core | `:222-297` |

: Table 5.7: Retired selectors and unread parameters

Whether `PP_OPEN_DRAIN_ARM` and `ROW_HIT_HELD` still have an effect inside
the scheduler plane under BANK_PICK is for chapter 10; this chapter records
only that `pumice_core` passes them. The `PP_OPEN_DRAIN_ARM` default is
`CFG_PP_OPEN_DRAIN_ARM` (1, `pumice_core.sv:287`); the other knobs of the
per-entry core keep their literal defaults.

## Derived values

The width and geometry values are declared as parameters after the user
parameters (`pumice_core.sv:331-381`) and as localparams in the body
(`:603-672`, `:1059`).

| Name | Formula | Board | Default | Line |
|---|---|---|---|---|
| `BYTE_OFFSET_WIDTH` | `clog2(DRAM_DEVICE_WIDTH / 8)` | 1 | 3 | `:335` |
| `BL_SHIFT` | `clog2(beat / device)` when beat > device, else 0 | 1 | 0 | `:336-337` |
| `BL_PUMICE` | `DRAM_BL >> BL_SHIFT` (DFI phases per DRAM burst) | 2 | 8 | `:338` |
| `BURST_WORDS` | `BL_PUMICE / DFI_RATE`, at least 1 (DFI words per DRAM burst) | 1 | 4 | `:353` |
| `N_SUBCMD` | `DFI_RATE / BL_PUMICE` when rate > `BL_PUMICE`, else 1 | 1 | 1 | `:354` |
| `SUB_COL_STRIDE` | `DRAM_BL` | 4 | 8 | `:357` |
| `SUB_PHASE_STRIDE` | `DFI_RATE / N_SUBCMD` when `N_SUBCMD` > 1, else 1 | 1 | 1 | `:361` |
| `DFI_DATA_WIDTH`, `DW` | `DRAM_BEAT_WIDTH x DFI_RATE` | 64 | 128 | `:364-365` |
| `SW` | `DW / 8` | 8 | 16 | `:366` |
| `UW` | 1 | 1 | 1 | `:369` |
| `RKW`, `BKW`, `PHW` | rank, bank, phase index widths | 1, 3, 1 | 1, 3, 1 | `:370-372` |
| `DFI_ADDR_BUS_W`, `DFI_BANK_BUS_W`, `DFI_CTRL_BUS_W`, `DFI_CS_BUS_W` | per-phase width x `DFI_RATE` | 26, 6, 2, 2 | 28, 6, 2, 2 | `:378-381` |
| `CAM_N`, `CAM_SRAM_N` | `NUM_ENTRIES`, `N_SRAM_SLOTS` | 16, 16 | 16, 16 | `:603-604` |
| `PTRW` | `clog2(CAM_N)` | 4 | 4 | `:630` |
| `CNTW` | `clog2(CAM_N + 1)` | 5 | 5 | `:648` |
| `REC_COL_STRIDE` | `(BURST_WORDS x DW / 8) >> BYTE_OFFSET_WIDTH` (a record's column step per DRAM burst) | 4 | 8 | `:652` |
| `CMD_DW` | op (5) + `RKW` + `BKW` + `ROW_WIDTH` + `COL_WIDTH` + 1 + 1, plus 2 + `BKW` + `ROW_WIDTH` with `DUAL_ISSUE` | 52 | 54 | `:653-654` |
| `SUBW_MAX` | `clog2(N_SUBCMD + 1)` | 1 | 1 | `:667` |
| `CMD_DELAY_EFF` | `CMD_DELAY`, or `5 + 2 x BURST_WORDS` when 0 | 7 | 13 | `:672` |
| `INFLW` | `clog2(max(RD_RET_DEPTH, CAM_N) + 1) + 1` | 8 | 7 | `:1059` |

: Table 5.8: Derived values, on the board and at the core defaults

`dram_op_e` is 5 bits (`mc_common_pkg.sv:59-78`). `WD_DW` and `RD_DW`
(`pumice_core.sv:655-656`) are declared and not used.

## Build-time options and elaboration checks

| Option | When set | When clear | Board |
|---|---|---|---|
| `AGG_DEPTH > 0` | `u_axi_plane.g_agg` builds `mc_agg_wr` and `mc_agg_rd`; `g_agg_cnt` counts merges into `stat_merge_o`, `stat_rd_merge_o` | no aggregation; both statistics read 0 | clear |
| `RD_ISS_PIPE` | a register stage in the read head-record lookup | lookup unregistered | clear |
| `DUAL_ISSUE` | scheduler row lane; the command word grows by 2 + `BKW` + `ROW_WIDTH` bits (`g_cmd2_word`) | one command per word (`g_cmd1_word`) | set |
| `RESTART_QUIESCE` | `g_rq`: counters `r_rd_infl`, `r_wr_infl` (`INFLW` bits), `w_quiesce_done` holds the restart until in-flight work drains | `g_no_rq`: `w_quiesce_done` = 1, `r_rq_en` = 0 | clear |
| `HAS_LPDDR2` | training plane builds the ZQ controller and the DQ calibration; DFI plane builds the cal capture (`HAS_CAL_CAPTURE`) | training plane is its shell; requests idle | clear |
| `DFI_CDC_EN` | DFI plane builds the two-clock crossing (`mc_dfi_cdc.sv:128`, `g_async`) | synchronous FIFOs (`mc_dfi_cdc.sv:312`, `g_sync`) | clear |
| `PUMICE_PERF_CNT` | `g_perf.u_perf` (`mc_perf_counters`, `HEAD_LAG` 0, `R_PER_ID` = `RD_PER_ID`) | `g_no_perf`: `perf_stat_o` tied 0 | clear |
| `HAS_MON` | Ocelus plane builds two AXI monitors, the core monitor, the arbiter and the packet writer | `g_no_mon`: outputs idle (`mc_ocelus_plane.sv:526`) | clear |
| `CMD_HISTORY_EN != 0` | Two command-history checkers (`mc_cmd_history_checker`): the scheduler-side scoreboard `g_cmd_history.u_cmd_history` in the scheduler plane (`mc_scheduler_plane.sv:1972-1998`; `pumice_core` passes `HAS_CMD_HISTORY` = `CMD_HISTORY_EN != 0`, `pumice_core.sv:1138`) and the DFI-wire checker in `mc_dfi_cmd_path` (`mc_dfi_cmd_path.sv:445`) | neither | clear |

: Table 5.9: Build-time options and what each compiles in or out

**Elaboration checks** (`pumice_core.sv:605-624`). Each is a generate block
holding a `$error`:

| Block | Condition that stops elaboration |
|---|---|
| `g_bad_core` | `SCHED_CORE` is not `MC_SCHED_BANK_PICK` (1) |
| `g_bad_store` | `HEAD_REC_STORE` 0, or `BANK_CAM_DEPTH` != 0, or `BANK_CAM_WR_POOL` != 0, or `HEAD_HIT_FIRST` 1 |
| `g_bad_merge` | `WR_MERGE_EN` or `RD_MERGE_EN` |
| `g_bad_snarf` | `HAS_SNARF` |
| `g_bad_narrow` | `NARROW_EN` |
| `g_bad_ret` | `RD_PER_ID` 0, or `RD_RET_BYPASS`, or `RD_RET_FALLTHRU` |

: Table 5.10: Elaboration checks in pumice_core

## Settings pumice_core gives each plane

These are fixed in `pumice_core` and are not parameters of the tops.

**axi4-plane** (`pumice_core.sv:854-870`): `AXI_DATA_WIDTH` DW,
`AXI_USER_WIDTH` 1, `AXI_BEATS_PER_BURST` = `BURST_WORDS`, `NUM_ENTRIES` =
`CAM_N`, `REC_MAX_BURSTS`, `RD_RET_DEPTH`, `RD_RETURN_RING` 0, `AGG_DEPTH`,
`NARROW_EN` 0. Left at the plane default: `BG_WIDTH` 1, `HAS_BG` 0,
`RD_RET_BYPASS` 0, `RD_RET_FALLTHRU` 0 (ring settings, not used with the
FIFO), `SKID_DEPTH_R` 4, `SKID_DEPTH_W` 4 (`mc_axi4_plane.sv:69-83`).
Outputs left open: `dbg_ar_slverr_o` (`pumice_core.sv:902`), the two ring
outputs (`:932`, `:934`) and `busy_o` (`:938`).

**Storage-plane** (`pumice_core.sv:941-961`): `AXI_DATA_WIDTH` DW,
`AXI_BEATS_PER_BURST` = `BURST_WORDS`, `COL_STRIDE` = `REC_COL_STRIDE`,
`NUM_ENTRIES` = `CAM_N`, `REC_MAX_BURSTS`, `FAIR_OLD_AGE` = `REC_FAIR_AGE`,
`N_SRAM_SLOTS` = `CAM_SRAM_N`, `AGE_WIDTH`, `CAM_LOOKUP` = `HR_LOOKUP`,
`BANK_CNT` 1, `ISS_FROM_BANK` 1, `AGG_DEPTH`, `RD_ISS_PIPE`. Left at the
store default: `HR_ISS_OH` 1, `HR_GS_REG` 1, `HR_INS_TOT` 1
(`mc_store_cam.sv:91-96`). Output left open: `busy_o`
(`pumice_core.sv:1044`).

**Scheduler plane** (`pumice_core.sv:1130-1182`):

| Plane parameter | Value | Source |
|---|---|---|
| `SCHED_CORE` | BANK_PICK | `SCHED_CORE_EFF` (`:634`) |
| `HEAD_EXACT` | 1 | `HR_EXACT` (`:635`) |
| `REC_LOCK` | 1 | constant |
| `HAS_STREAK_CAP` | 1 | constant (`:1178`) |
| `BANK_AP_DRAIN_ARMED`, `BANK_DRAIN_CLOSE_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE` | 1, 1, 1, 1 | `BP_*` (`:637-642`), each set from `CFG_BANK_AP_DRAIN_ARMED`, `CFG_BANK_DRAIN_CLOSE_ARMED`, `CFG_BANK_AP_SIBLING_HOLD`, `CFG_BANK_ROW_FIRE_STALE` |
| `HAS_RD_PRIO` | 1 | `BP_RD_PRIO` (`:643`) = `CFG_HAS_RD_PRIO` |
| `DIR_ADAPT` | 1 | `BP_DIR_ADAPT` (`:647`) = `CFG_DIR_ADAPT` |
| `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` | 0, 0 | `BANK_DIR_*`, defaults `CFG_DIR_OWNS_ROWS`, `CFG_DIR_HOLD_IDLE` |
| `DEMAND_PIPE` | 1 | `CFG_DEMAND_PIPE` (`:1153`) |
| `LANE_AGED`, `PRE_COURTESY_AGED` | 1, 1 | `CFG_LANE_AGED`, `CFG_PRE_COURTESY_AGED` (`:1154-1155`); equal to the plane defaults |
| `BANK_TW`, `BANK_EVT_REG` | 8, 1 | `CFG_BANK_TW`, `CFG_BANK_EVT_REG` (`:1156-1157`); equal to the plane defaults |
| `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER` | 0, 0 | init lives in `u_init_plane` |
| `ROW_HIT_HELD` | `ROW_HIT_HELD && !WR_MERGE_EN` = 1 | |
| `CMD_DELAY` | `CMD_DELAY_EFF` (7 on the board) | `:672` |
| `CLOSE_ON_DRAIN`, `FAST_RD_RELEASE`, `FAST_REARM_SPAN`, `DUAL_ISSUE`, `RESTART_QUIESCE`, `CAM_LOOKUP`, `RUNTIME_PICK_MODES`, `CMD_HISTORY_EN` | as the core parameters (the first five default to their `CFG_*` value, Table 5.6) | |
| `HAS_CMD_HISTORY` | `CMD_HISTORY_EN != 0` (0 on the board) | `:1138` |

: Table 5.11: Scheduler plane parameters fixed by pumice_core

Scheduler plane parameters `pumice_core` does not pass, so the plane default
applies (`mc_scheduler_plane.sv`): `NUM_BG` 1 (`:39`), `CMD_FIFO_DEPTH` 16
(`:45`), `HAS_ZQ` 0 (`:57`), `HAS_REFRESH_CTRL` 1, `HAS_PAGE_POLICY` 1,
`PP_TIMEOUT_CLOSE` 1, `PP_TELEMETRY` 1 (`:120-123`), `HAS_STALL_STATS` 1
(`:132`), `STREAK_COL_N` 2048 (`:172`), `GATED_ROW` 0 (`:199`), the eight
`HIST_T_*` windows of the scheduler-side scoreboard (`HIST_T_RFC` 8, the
other seven 0; `:30-37`), the four `REF_HAS_*` 1 (`:216-219`). `BANK_TW`,
`BANK_EVT_REG`, `LANE_AGED` and `PRE_COURTESY_AGED` were in this list until
2026-12-28; `pumice_core` now passes them from the settings file
(Table 5.11) with the values the plane defaults gave (8, 1, 1, 1; the plane
defaults are at `mc_scheduler_plane.sv:124`, `:131`, `:202`, `:204`), so the
build is unchanged. granite passes `LANE_AGED` 0 and `PRE_COURTESY_AGED` 0;
pumice has both at 1.

**Training plane** (`pumice_core.sv:1390-1434`): `NUM_SLOTS` 2,
`EXTRA_WIDTH` 1, `CAL_DATA_WIDTH` = `DFI_DATA_WIDTH`, `HAS_LP_ZQ` =
`HAS_LP_DQ_CAL` = `HAS_LPDDR2`.

**DFI plane** (`pumice_core.sv:1439-1516`): `DFI_BEATS_PER_BURST` =
`BL_PUMICE`, `N_SUBCMD`, `SUB_COL_STRIDE`, `SUB_PHASE_STRIDE`, `SUBW_MAX`,
`BURST_WORDS`, `HAS_CAL_CAPTURE` = `HAS_LPDDR2`, `RD_MAX_OUTSTANDING` =
`RD_RET_DEPTH` (64), `RD_FIFO_DEPTH` = `RD_RET_DEPTH x BURST_WORDS` (64 on
the board, 128 at the defaults; `:1458`), `WD_FIFO_DEPTH` 32 (`:1462`),
`CMD_FIFO_DEPTH` = `DFI_CMD_FIFO_DEPTH` (32; `:1463`), `DFI_CDC_EN`,
`CMD_HISTORY_EN`, `HIST_T_RFC / RTW / WTR` = `HIST_T_*_CORE`, `DUAL_ISSUE`.
Left at the plane default: `N_FLOP_CROSS` 2, `USE_JOHNSON` 0, `CMD_FALLTHRU`
0 (`mc_dfi_2p1_plane.sv:64-70`). granite passes `CMD_FALLTHRU` 1.

**Ocelus plane** (`pumice_core.sv:1591-1683`): `MON_ADDR_WIDTH` 32; the
plane defaults `MAX_TRANSACTIONS` 8 and `REF_BACKLOG_MAX` 8 are not
overridden (`mc_ocelus_plane.sv:65-66`).

## Ports

| Group | Ports | Lines |
|---|---|---|
| Clocks, resets | `aclk`, `aresetn`, `dfi_clk`, `dfi_rstn` | `:384-388` |
| Memory type, page policy | `memtype_i`, `page_policy_i`, page mode and timeout | `:391-396` |
| Scheduler policy | order mode, selectors, QoS enable, age threshold, write watermarks, `dual_issue_en_i`, fast-release enables | `:397-406`, `:481-483` |
| Statistics out | 14 scalar 32-bit counters (seven stall counters, page hit / miss / empty, ACT, PRE, refresh, refresh-busy), the per-bank `stat_row_hit_o`, `perf_stat_o`, merge counts, per-bank counts `stat_bank_cnt_wr_o` / `_rd_o` | `:408-427`, `:436-437` |
| Aggregation | `agg_enable_i` (default 0), age, bypass threshold, idle | `:429-432` |
| Direction switch | `dir_adapt_en_i` (default `CFG_DIR_ADAPT`, 1), `dir_wr_hi_i` (`CFG_DIR_WR_HI`, 0), `dir_wr_lo_i` (`CFG_DIR_WR_LO`, 4), `dir_idle_i` (`CFG_DIR_IDLE`, 32), `dir_starve_i` (`CFG_DIR_STARVE`, 128), `dir_close_i` (0), `dir_close_excl_i` (0) | `:445-451` |
| Address map | `bank_lsb`, `hash_en_i`, hash seed | `:453-455` |
| JEDEC timings | `t_*_i`, `refi_reload_i` | `:456-470` |
| Init | waits, MR values, `init_force_restart`, `restart_quiesce_en_i` (default 0), `init_done_o` | `:471-478`, `:502` |
| Streak cap | `fair_en_i` (default 1), `fair_cap_i` (default `CFG_FAIR_CAP`, 32) | `:486-487` |
| DFI framing | phases, PHY latencies, `gear_i`, `bl_i` | `:479-480`, `:488-501` |
| Calibration | ZQ and cal controls in; `mrr32_data_o`, `mrr40_data_o`, `cal_busy_o`, `cal_done_o`, `cal_err_o`, `zq_busy_o`, `zq_overdue_o`, `zqcs_total_o` out | `:505-522` |
| Ocelus | `mon_cfg_i`, `mon_stat_o`, `mon_irq_o`, `m_axil_mon_*` | `:525-538` |
| Host AXI4 | `s_axi_*` at DW, user 1 bit | `:540-563` |
| DFI 2.1 | `dfi_*` | `:566-580` |

: Table 5.12: Port groups of pumice_core

Several config ports carry a default value in the port list, so a user who
instantiates `pumice_core` without a CSR block gets a working setting. On
the board every one of them is driven from `pumice_csr`.

## Glue logic in pumice_core

### Figure 5.2: pumice_core glue on the Nexys A7 board SKU

![pumice_core glue on the Nexys A7 board SKU](../assets/graphviz/32_pumice_core_glue.png)

**Source:** [32_pumice_core_glue.dot](../assets/graphviz/32_pumice_core_glue.dot)

The left column is the command path's glue: config ports feed the geometry
block, the geometry block gives the scheduler its tCCD floor and its
dual-issue enable, and the scheduler's command fields are packed into one
word for the DFI plane. The second column is the data lanes: write beats
packed into one FIFO word, read words unpacked on the way back.

The right half is status. The dashed boxes are the counters the board does
not build; each still drives its output (0 or idle) to the bar at the
bottom, which stands for the core's status and monitor outputs.

### The tCCD floor

`w_t_ccd_eff = max(t_ccd_i, BURST_WORDS)` (`pumice_core.sv:678-679`). A
column occupies the data bus for `BURST_WORDS` DFI words, and the DFI
command path does not pace columns, so this clamp is the only guard against
a tCCD register programmed below the burst's own length. On the board
`BURST_WORDS` is 1, so the clamp never binds; at the core defaults it is 4.

### Runtime burst geometry

The build sizes storage for `DRAM_BL` and `DFI_RATE`; two fields select the
framing at run time (`pumice_core.sv:685-696`):

- `w_bl_pumice = bl_i >> BL_SHIFT` (active DFI phases per burst);
- `w_active_rate = 1 << gear_i`;
- `w_n_subcmd = w_active_rate / w_bl_pumice` when the rate exceeds the
  burst, else 1;
- `w_sub_col_stride = bl_i`; `w_sub_phase_stride = w_bl_pumice`.

With `bl_i` = `DRAM_BL` and `gear_i` = `clog2(DFI_RATE)` the sub-command
count and the column stride equal the compile-time `N_SUBCMD` and
`SUB_COL_STRIDE`. The phase stride equals `SUB_PHASE_STRIDE` only when there
is more than one sub-command per word. On the board there is one: the
compile-time `SUB_PHASE_STRIDE` is 1 (`:361`) while `w_sub_phase_stride` is
`PHW'(w_bl_pumice)` = 2 truncated to one bit = 0 (`:695`); the DFI command
path multiplies the stride by the sub-command index, which is only 0 here, so
the value is not used. On the board `gear_i` is the constant 1 (chapter 4)
and `bl_i` is `DFI_PHASE.bl`.

### The dual-issue enable

`w_dual_en` (`pumice_core.sv:703-705`) is true when all of these hold:
`DUAL_ISSUE` is built, `dual_issue_en_i` is set, the memory type is DDR2,
`row_phase_i` differs from both `rd_phase_i` and `wr_phase_i`, and there is
one column command per DFI word (`w_n_subcmd == 1`).

### The command word

The scheduler's command fields are concatenated into `w_cmd_data` for the
DFI plane's command FIFO (`pumice_core.sv:750-756`). With `DUAL_ISSUE`
(`g_cmd2_word`) the word carries the row lane's `{act, pre, bank, row}`
above the column lane's `{mrr, ap, col, row, bank, rank, op}`: 52 bits on
the board. Without it (`g_cmd1_word`) the word is 34 bits on the board
geometry.

### Data lanes

- Write: `wd_data_i = {w_cm_last, w_cm_strb, w_cm_data}` (`:1478`), 1 + 8 +
  64 = 73 bits on the board, into the DFI write-data FIFO (depth 32).
- Read: `rd_data_o = {w_ret_last, w_ret_resp, w_ret_data}` (`:1481`), 1 + 2
  + 64 = 67 bits, out of the DFI read FIFO (depth 64) into the
  axi4-plane's return FIFO.

### Status glue

- Per-bank record counts are widened from `CNTW` (5) to 8 bits for the
  `SCHED_BANK_CNT_*` registers (`:806-811`).
- The training plane's `demand_i` is `(|w_wr_sch_v) || (|w_rd_sch_v)`
  (`:1403`): any record offered to the scheduler, either direction.
- `stat_merge_o` and `stat_rd_merge_o` count aggregation merges only when
  `AGG_DEPTH > 0` (`:818-834`).
- `cal_busy_o` (the source of `CAL_STATUS.cal_busy`) is the training
  plane's `dq_cal_busy_o`: 1 while the DQ calibration runs (`:765-766`,
  `:1426`). The plane's `cal_busy_o` (ZQ busy, or the DQ calibration's quiet
  window) is a different signal: it goes only to the scheduler's
  `maint_busy_i` (`w_cal_busy`, `:764`, `:1365`, `:1425`). On the board
  (`HAS_LPDDR2` 0) both are 0.

### Tie-offs into the scheduler plane

| Port | Tied to | Line |
|---|---|---|
| `t_ccd_l_i`, `t_ccd_s_i`, `t_rrd_l_i`, `t_rrd_s_i` | 0 | `:1226-1229` |
| `dfi_init_complete_i` | 0 (init is in `u_init_plane`) | `:1250` |
| `refresh_req_i`, drain, kind, bank | 0 (the plane's own refresh timer is used) | `:1261-1264` |
| `ap_mode_en_i`, `ap_close_i`, `timeout_pre_*` | 0 | `:1265-1268` |
| `rd_sch_pend_i` | 0 | `:1276` |
| `wr_sch_head_rel_i`, `rd_sch_head_rel_i` | 16'd0 | `:1280`, `:1294` |
| `rd_push_bank / row`, `wr_push_bank / row` | 0 | `:1295-1298` |
| `sched_rd_prio_en_i` | `BP_RD_PRIO && CFG_RD_PRIO_EN` (1) | `:1338` |
| `sched_wr_starve_i`, `sched_wr_burst_i` | `BANK_WR_STARVE`, `BANK_WR_BURST` (512, 128) | `:1339-1340` |
| `maint_col_i` | 0 | `:1363` |
| `maint_busy_i`, `maint_hold_i` | `w_cal_busy`, `zq_busy_o` | `:1365-1366` |
| `zq_req_i`, `t_zqcs_i` | 0 | `:1370-1372` |

: Table 5.13: Scheduler plane inputs tied off in pumice_core

Outputs left open: `dfi_init_start_o`, `init_done_o`, `cl_o` / `cwl_o` /
`bl_o`, `refresh_grant_o` (`:1249-1255`); `wr_commit_cand_o`,
`rd_issue_cand_o`, `cand_second_o` (`:1325-1328`); `busy_o` (`:1367`);
`stall_zq_o`, `zq_grant_o`, `cmd_bg_o` (`:1369-1373`). The init plane's
`init_busy_o` is open (`:1117`).

### Observability taps

The Ocelus plane takes `ev_store_wr_full_i` = `w_ev_aw_stall`,
`ev_store_rd_full_i` = `w_ev_ar_stall`, `ev_ring_full_i` = `w_ev_ring_full`
(`pumice_core.sv:1641-1643`) and `ev_aw_ragged_i` = the axi4-plane's
`dbg_aw_slverr_o` (`:901`, `:1629`), with the other `w_ev_*` events and the
`s_axi_*` pins (`:1604-1643`). `w_ev_aw_stall` and `w_ev_ar_stall` come from
`u_store` (`:1042-1043`): a record waits in the store's record register
because the CAM does not take it (`mc_store_cam.sv:638-639`).
`w_ev_ring_full` comes from `u_axi_plane` (`:898`): the read return FIFO
has no free entry (`mc_axi4_plane.sv:711`). The performance counters, when built, do not
take the `w_ev_*` events: they take the command stream at its accept into the
DFI plane (`w_cmd_v && w_cmd_rdy`, the op, the auto-precharge bit and the row
lane), the scheduler's `w_pick_evt`, the read head records, `w_rd_sch_row`,
the read issue, the bank image and the AR / R pins (`:1538-1575`). pumice
builds no age counter block.

## Open questions and stale comments

**Suspected defects and loose ends**

- **`LANE_AGED`, `PRE_COURTESY_AGED` at 1 and `CMD_FALLTHRU` at 0**, where
  granite sets 0, 0 and 1. `LANE_AGED` and `PRE_COURTESY_AGED` are now
  passed from the settings file (`CFG_LANE_AGED`, `CFG_PRE_COURTESY_AGED`,
  `pumice_core.sv:1154-1155`), whose comments name MC-058; `CMD_FALLTHRU`
  is still a plane default pumice does not override, and no comment in
  `pumice_core.sv` records that choice. What each does is in chapters 10
  and 13.
- **Init waits and MR values are wired into the scheduler plane** although
  it is built with `HAS_INIT_SEQUENCER` 0 and `HAS_MODE_REGISTER` 0; the
  connections are inert.
- **`w_sub_phase_stride` is truncated.** `PHW'(w_bl_pumice)` drops the value
  to 0 when `w_bl_pumice` equals `DFI_RATE` (`pumice_core.sv:695`; board: 2
  into one bit). It is harmless while one sub-command per word is built; a
  build with more than one sub-command per word does not truncate.
- **Scheduler plane parameters left unset without a note:**
  `MAINT_EXTRA_WIDTH` 1 (`mc_scheduler_plane.sv:58`), `FR_FAST_CLASSIFY` 0
  (`:95`), `RUNTIME_POLICY_KNOBS` 0 (`:150`) and the `HIST_T_*` checker
  timings (`:30-37`). With `CMD_HISTORY_EN` nonzero the scheduler-side
  scoreboard is built with these defaults (`HIST_T_RFC` 8, the others 0),
  not with the `HIST_T_*_CORE` values, which reach only the DFI-wire
  checker (`pumice_core.sv:1466-1468`).
- **Unread parameters** `WR_B_AW_ORDER`, `HEAD_REC_EXACT`, `HAS_STREAK_CAP`,
  `BANK_AP_DRAIN_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE`,
  `BANK_RD_PRIO`, `N_LU`, and unused localparams `WD_DW`, `RD_DW`
  (Table 5.7). A value set on any of them changes nothing and is not
  reported.

**Stale comments**

- `pumice_core.sv:390` ("config (ports; CSR rebuild is a follow-up)"): the
  CSR block drives these ports (the header at `:25-26` says so).
- `:794` says "per-id read return with tickets at issue", and
  `:1452-1455` speaks of "the ring": the read return is one FIFO
  in issue order (`mc_rec_rd_return`), with no per-id ring.
- `:184-190` says the snarf forward and the narrow pack default on and the
  board turns them off; both default 0 and 1 is an elaboration error.
- `:298-304` says the `dual_issue` CSR resets off; the field resets to 1
  (`pumice_csr.rdl:725`), as `pumice_top.sv:60` says.
- `:315-318`: a comment block left behind after `RESTART_QUIESCE`.
- `:1521` and `:1526-1531`: the performance counter comments refer to
  other controllers' cores and to nets (`w_rd_head` "and the store's
  per-slot rows") in a sentence that no longer parses.

**Computed, not read from a constant**

- The bit widths of the two data-lane words (73 and 67) are computed from
  the concatenations and the board widths; no declared constant in use
  holds them.
- The 34-bit single-command word is computed; no build in the repository
  uses `DUAL_ISSUE` 0 with the board geometry.
- Per-plane area at the documented commit has not been measured
  (chapter 18).

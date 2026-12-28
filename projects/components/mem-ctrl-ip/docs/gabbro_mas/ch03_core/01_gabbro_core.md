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

# The Core, `gabbro_core`

## Block diagram

### Figure 5.1: gabbro_core on the Genesys2 board build: the planes and what crosses between them

![gabbro_core on the Genesys2 board build: the planes and what crosses between them](../assets/graphviz/31_gabbro_core.png)

**Source:** [31_gabbro_core.dot](../assets/graphviz/31_gabbro_core.dot)

The figure draws the board build: one clock (`aclk` = `dfi_clk`, `DFI_CDC_EN` 0), the DFI FIFOs at 4 / 16 / 4. The core default differs in `DFI_CDC_EN` (1: the DFI plane's FIFOs become asynchronous and deeper, section "Derived parameters and localparams").

Read the centre column top to bottom for the command flow: host AXI4, the axi4-plane `u_axi_plane`, the per-bank FIFO storage-plane `mc_store_bank_fifo` (instance `g_fifo_store.u_fifo_store`), the scheduler plane `u_sched_plane` (the pick), the combinational pack of the 57-bit command word, the DFI plane `u_dfi_plane`, and the DFI pin bus at the bar. Between the axi4-plane and the store the figure shows the record interface: one record per page chunk of an AW or AR going down, whole DRAM bursts of W beats (padded in the plane) beside it, and one return-ring allocation per DRAM burst coming back. The registered boundaries on that column are the axi4-plane's skids, the store's record expanders and head-record registers, the scheduler's command release line and the DFI command FIFO.

Write data leaves the store on its own lane to the right of the scheduler and is registered at the DFI write-data FIFO. Read data comes back up the far right, in green, from the DFI plane into the axi4-plane's read return ring. The three DDR3 blocks stand on the left: the training plane, the init sequencer with the mode-register shadow, and the refresh controller, which is outside the scheduler plane in gabbro. Each reaches the DRAM only through the scheduler (init commands, the REF request and the ZQCS request), apart from the levels the init sequencer drives directly (`dfi_reset_n`, `dfi_cke`), the init handshake and the write-leveling pins, which go to the DFI plane. The four contenders (ZQCS, init commands, REF and the store's head records) all land on the scheduler's wide edge. The two dashed boxes to the left of the scheduler carry the write-leveling signals and the init handshake past it to the DFI plane; the init-handshake line crosses the ZQCS line once and does not join it.

## Purpose

`gabbro_core` is the gabbro controller with no CSR block, no reset
synchronizer and no width gearing: a fixed-width AXI4 slave on one side,
the DDR3 DFI 3.1 pin bus on the other, and every configuration value as a
plain input port
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:200-393`).
It is granite's composition moved onto the DDR3 blocks: the axi4-plane
(`mc_axi4_plane`, the one plane every controller builds), the per-bank FIFO
storage-plane (`mc_store_bank_fifo`), the BANK_PICK scheduler and the Ocelus
plane are the ones granite builds, and the init sequencer, mode-register shadow, refresh
controller, training plane and DFI plane are the DDR3 ones
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:8-31`).
gabbro owns no RTL block below this file other than the package
`gabbro_pkg`
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/top/gabbro.f:19-36`).
The CSR block that drives the configuration ports is in the top
([Chapter 4](../ch02_top/01_gabbro_top_geared.md)).

In this chapter a bare line number such as `:584` is a line of
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv` in the
documented tree, commit ae51a748f with the fixes and the axi4-plane
refactor of 2026-12-27 applied and the scheduler settings file of 2026-12-28 added.
"Genesys2" values are the core's
defaults, which are the Genesys2 board geometry
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:26-53`);
"Board" values are what the Genesys2 build elaborates, which differs from
the defaults in `DFI_CDC_EN`, `NARROW_EN`, `GABBRO_PERF_CNT` and the AXI
user width (Chapter 4, Table 4.2; the build is traced in Chapter 17).

The core is DDR3 only. It has no memory-type port; a localparam fixes the
memory type every block sees at `MEMTYPE_DDR3` (`:395-396`).

## Composition

### Instance list

Table 5.1 lists every instance in `gabbro_core`, in source order. Module
files are under `projects/components/mem-ctrl-ip/common-ip/rtl/` unless a
path is given. Exactly one store row (instance 2 or row 3) applies in any
configuration.

| # | Instance | Module | File | Built when | Role | Chapter |
|---|---|---|---|---|---|---|
| 1 | `u_axi_plane` | `mc_axi4_plane` | `macro/mc_axi4_plane.sv` | always (`:584-698`) | The axi4-plane. Host AXI4 slave: record intakes (page split, address mapping), the write padder, write-done to B, the read return ring (`RD_RETURN_RING` 1) | 6 |
| 2 | `g_fifo_store.u_fifo_store` | `mc_store_bank_fifo` | `macro/mc_store_bank_fifo.sv` | `STORE_BACKEND != 0` (`:704-787`) | The per-bank FIFO storage-plane: two record expanders (one queue entry per DRAM burst) in front of the core `mc_bank_fifo_store` (instance `u_store` inside it, `common-ip/rtl/macro/mc_store_bank_fifo.sv:244-343`): per-(direction, bank) queues, head and head2 records, the pool age, the write-beat RAM | 7 |
| 3 | `g_no_store` | none | n/a | `STORE_BACKEND == 0` (`:805-810`) | Elaboration error: backend 0, `mc_xddr2_entry_store` with two `mc_bank_head_records`, is archived 2026-12-27 by the Micro Architect's ruling (`common-ip/rtl/fub/archive/mc_xddr2_entry_store.sv`) | 7 |
| 5 | `u_init` | `mc_xddr3_init_sequencer` | `fub/mc_xddr3_init_sequencer.sv` | always (`:856-892`) | JESD79-3 power-up: RESET#, CKE, tXPR, MR2 / MR3 / MR1 / MR0, ZQCL, tDLLK / tZQinit; the runtime restart with quiesce | 9 |
| 6 | `u_mode_reg` | `mc_xddr3_mode_register` | `fub/mc_xddr3_mode_register.sv` | always (`:894-917`) | Mode-register shadow and the CL / CWL / BL / WR / write-leveling-enable decode | 9 |
| 7 | `u_refresh` | `mc_xddr3_refresh_ctrl` | `fub/mc_xddr3_refresh_ctrl.sv` | always (`:935-972`) | Elastic DDR3 refresh: tREFI countdown, postpone and pull-in credits, drain bursts | 10 |
| 8 | `u_sched_plane` | `mc_scheduler_plane` | `macro/mc_scheduler_plane.sv` | always (`:977-1201`) | BANK_PICK pick core, bank and global timers, page policy, the row lane, the ZQ port, command release; init and refresh are external | 8 |
| 9 | `u_train_plane` | `mc_xddr3_training_plane` | `macro/mc_xddr3_training_plane.sv` | always (`:1206-1245`) | ZQCS scheduling and DDR3 write leveling | 11 |
| 10 | `u_dfi_plane` | `mc_dfi_3p1_plane` | `macro/mc_dfi_3p1_plane.sv` | always (`:1270-1349`) | Command formatter (two with the row lane), write serializer, read aligner, the optional `aclk` / `dfi_clk` crossing, the write-leveling crossing | 12 |
| 11 | `g_odt_sync.u_odt_sync` | `cdc_synchronizer` | `rtl/cdc/` (repo-relative) | `DFI_CDC_EN == 1` (`:1363-1369`) | Carries the static-ODT level to `dfi_clk`; a single register replaces it at `DFI_CDC_EN` 0 (`:1370-1377`) | 5 (this chapter) |
| 12 | `g_perf.u_perf` | `mc_perf_counters` | `fub/mc_perf_counters.sv` | `GABBRO_PERF_CNT == 1` (`:1429-1473`) | Command, row-outcome, read-queue and read-latency counters with a snapshot | 13 |
| 13 | `g_perf.u_age_perf` | `mc_age_perf_counters` | `fub/mc_age_perf_counters.sv` | `GABBRO_PERF_CNT == 1` (`:1476-1484`) | Pool-age and bank-queue-depth counters on the same snapshot (ported from granite 2026-12-26) | 13 |
| 14 | `u_ocelus_plane` | `mc_ocelus_plane` | `macro/mc_ocelus_plane.sv` | always (`:1496-1588`); its contents only at `HAS_MON` 1 | AXI port monitors, internal-event monitor, AXI4-Lite packet writer | 14 |

: Table 5.1: `gabbro_core` instances

`mc_ocelus_plane` is instantiated unconditionally and gates its own
contents with an internal `generate if (HAS_MON)`; at `HAS_MON` 0 its
outputs are tied to 0 and the AXI4-Lite master idles
(`common-ip/rtl/macro/mc_ocelus_plane.sv:36,165`). No `mc_storage_plane`
and no `mc_ras_plane` is instantiated; both are absent by omission, not by
a parameter (`:27`;
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:108`).

Compared with granite's core, gabbro has no init plane and no LPDDR2
training plane: the init sequencer and the mode-register shadow are
instantiated directly in the core, the refresh controller sits outside the
scheduler plane, and the training plane is the DDR3 one. The scheduler
plane is told so by parameter (`HAS_INIT_SEQUENCER` 0, `HAS_MODE_REGISTER`
0, `HAS_REFRESH_CTRL` 0, `HAS_ZQ` 1; `:998-1001`).

The board build (`STORE_BACKEND` 1, `GABBRO_PERF_CNT` 1, `HAS_MON` 0,
`DFI_CDC_EN` 0) elaborates instances 1, 2, 5 to 10, 12, 13 and 14 (an
empty shell), with the single ODT register in place of instance 11.

### How the planes connect

The nets between the blocks, by interface (`:408-578`):

| Interface | From | To | Nets |
|---|---|---|---|
| Write record | `u_axi_plane` | store | `w_aw_rec_v` / `w_aw_rec_rdy`, `w_aw_rec` (`mc_rec_pkg::mc_rec_wr_t`): one record per page chunk of an AW (`:565-566`, `:654-656`, `:730-732`) |
| W data | `u_axi_plane` | store | `wd_valid` / `wd_ready`, `wd_data`, `wd_strb`, `wd_last`: whole DRAM bursts, padded in the plane; `wd_last` marks the last beat of each DRAM burst (`:568-570`, `:657-661`, `:733-737`) |
| Write done | store | `u_axi_plane` | `wr_done_valid` / `wr_done_ready`, `wr_done_id`: one per AW, the source of B (`:571-572`, `:662-664`, `:738-740`) |
| Read record | `u_axi_plane` | store | `w_ar_rec_v` / `w_ar_rec_rdy`, `w_ar_rec` (`mc_rec_pkg::mc_rec_rd_t`): one record per page chunk of an AR (`:565`, `:567`, `:665-667`, `:741-743`). The plane's `ar_rec_mlast_o` is open (`:668`) |
| Return-ring allocation | store | `u_axi_plane` | `w_rda_v` / `w_rda_rdy`, `w_rda_id`, `w_rda_skip`, `w_rda_keep`, `w_rda_last`: one per DRAM burst, at the burst's admission, with the burst's beat window (`:573-575`, `:669-674`, `:744-749`); the plane's `rd_alloc_mlast_i` is tied 0 (`:675`) |
| Return-ring ticket | `u_axi_plane` | store | `rt_alloc_ticket` (`:576`, `:676`, `:750`) |
| Read issue | store | `u_axi_plane` | `rd_iss_valid` / `rd_iss_ready`, `rd_iss_ticket`: the burst's read command issued (`:576-577`, `:677-679`, `:751-753`) |
| Aggregation backlog | tied | `u_axi_plane` | `agg_wr_live_i`, `agg_rd_live_i` = 0 and the `agg_*` controls 0: gabbro builds no aggregation CAM (`AGG_DEPTH` 0; `:600`, `:680-681`, `:691-696`) |
| Head records | store | `u_sched_plane`, `u_perf`, the demand term | `w_wr_head`, `w_wr_head2`, `w_rd_head`, `w_rd_head2` (`:461`) |
| Per-entry vectors (FR-FCFS form) | store | `u_sched_plane` | `w_{wr,rd}_sch_*` (`:452-460`); driven 0 by the FIFO store except row and column |
| Commit / issue | `u_sched_plane` | store | `w_wr_commit_*`, `w_rd_issue_*`, `w_wr_cmt_cand`, `w_rd_iss_cand`, `w_cand_bank`, `w_cand_second` (`:464-471`) |
| Bank image | `u_sched_plane` | store, perf, the quiesce term | `w_bank_row_active`, `w_bank_open_row` (`:462-463`); rank 0 is used |
| Commit write data | store | `u_dfi_plane` | `w_cm_*` (`:474-476`) |
| Read return | `u_dfi_plane` | `u_axi_plane` | `w_ret_*` (`:479-481`) |
| Read aligner busy | `u_dfi_plane` | `u_sched_plane` | `w_rd_ret_busy` (`:482`, `:1148`, `:1310`) |
| Command stream | `u_sched_plane` | `u_dfi_plane` | `w_cmd_*`, `w_cmd2_*`, packed into `w_cmd_data` (`:485-511`) |
| Init commands | `u_init` | `u_sched_plane` | `w_init_cmd_*` (`:524-527`) |
| Mode-register writes | `u_init` | `u_mode_reg` | `w_mr_seq_we`, `w_mr_seq_index`, `w_mr_seq_data` (`:528-530`) |
| Init handshake | `u_init` | `u_dfi_plane` | `w_init_start`, `w_init_complete` (`:523`) |
| CKE, RESET# | `u_init` | DFI pins | `w_cke` replicated onto `dfi_cke_o`; `dfi_reset_n_o` driven by the sequencer (`:531`, `:534`, `:864-865`) |
| Refresh request / grant | `u_refresh` | `u_sched_plane` | `w_ref_req`, `w_ref_drain`, `w_ref_kind`, `w_ref_bank`, `w_ref_grant` (`:537-538`) |
| Demand | core glue | `u_refresh` | `w_demand` (`:540`, `:928-933`) |
| ZQ request / grant | `u_train_plane` | `u_sched_plane` | `w_zq_req`, `w_zq_grant` (`:544`) |
| Write leveling | `u_train_plane` | `u_dfi_plane` | `w_wl_req_cs_n`, `w_wl_ack_cs_n`, `w_wl_mode_cs_n`, `w_wl_strobe`, `w_wl_prime_dq` (`:545-546`) |
| Write-leveling enable | `u_mode_reg` | `u_train_plane`, port `wrlvl_en_o` | `w_wrlvl_en` (`:532-533`) |
| Quiesce | core glue | `u_init` | `w_quiesce_done` (`:833`, `:848-849`) |
| Pick event | `u_sched_plane` | `u_perf` | `w_pick_evt` (`:500`) |
| Pool-age and queue-depth events | store | `u_age_perf` | `w_age_evt` (`:503`) |
| Internal events | several | `u_ocelus_plane` | `w_ev_*` (`:549-554`) |

: Table 5.2: Inter-block interfaces

## Parameters

Every parameter of `gabbro_core`, grouped. "Default" is the core's own
default; "Board" is the value the Genesys2 build elaborates.

### Geometry and AXI widths

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `AXI_ID_WIDTH` | 8 | 8 | AXI ID width (`:61`) |
| `AXI_ADDR_WIDTH` | 32 | 32 | AXI address width (`:62`) |
| `NUM_RANKS` | `GABBRO_NUM_RANKS` (1) | 1 | Ranks; the store, the bank image and the quiesce term use rank 0 only (`:63`, `:770-771`, `:848`) |
| `NUM_CS` | `NUM_RANKS` | 1 | Chip selects of the DFI 3.1 leveling handshake; its own parameter because the handshake is per chip select (`:64-66`) |
| `NUM_BANKS` | `GABBRO_NUM_BANKS` (8) | 8 | Banks per rank (`:67`) |
| `ROW_WIDTH` | `GABBRO_ROW_WIDTH` (15) | 15 | Row address bits (`:68`) |
| `COL_WIDTH` | `GABBRO_COL_WIDTH` (10) | 10 | Column address bits (`:69`) |
| `DFI_RATE` | `GABBRO_DFI_RATE` (4) | 4 | DFI phases per controller clock; must equal the PHY's phase count (`:70`, `:36`) |
| `DRAM_BEAT_WIDTH` | `GABBRO_DRAM_BEAT_WIDTH` (64) | 64 | Data bits per DFI phase; twice the DQ width on this board (`:71`) |
| `DRAM_DEVICE_WIDTH` | `GABBRO_DRAM_DEVICE_WIDTH` (32) | 32 | The DQ bus width; the beat-to-device ratio sets `BL_SHIFT` (`:72`) |
| `DRAM_BL` | `GABBRO_DRAM_BL` (8) | 8 | JEDEC burst length (`:73`) |

: Table 5.3: Geometry parameters

### Store

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `NUM_ENTRIES` | `CFG_NUM_ENTRIES` (16) | 16 | Slots per direction in the store; also the axi4-plane's `NUM_ENTRIES`, which sizes the write padder's window queue (`:74`, `:595`, `:710`) |
| `STORE_BACKEND` | 1 | 1 | Store selection, see "Build-time options" (`:89-92`) |
| `STORE_QUEUES` | 0 | 0 | The store's `NUM_QUEUES`: 0 = one queue per bank and direction; N > 0 = N tag-bound queues per direction. The top has no such parameter, so every build through it takes 0 (`:93-95`, `:712`) |
| `BANK_FIFO_DEPTH` | 0 | 0 | FIFO store queue depth per (direction, bank); 0 = `NUM_ENTRIES` (`:96-97`) |
| `HEAD2_EN` | 1 | 1 | FIFO store: expose a second record per bank (`:98`) |
| `BANK_CAP_MIXED` | 6 | 6 | FIFO store: per-bank cap while the other direction holds entries (`:108`, `:714`) |
| `HAS_AGE` | 1 | 1 | FIFO store pool age: oldest first across the bank queues, the pick's tie-break (CSR `SCHED_POLICY.age_thresh`, reset 4); 0 compiles the ages out (`:109-112`, `:715`). Ported from granite on 2026-12-26 (memory-controllers MC-058) |
| `LANE_AGED` | `CFG_LANE_AGED` (0) | 0 | 1 = the row lane's select reads the store's aged set; 0 = it ignores the age (`:113-117`, `:1014`) |
| `PRE_COURTESY_AGED` | `CFG_PRE_COURTESY_AGED` (0) | 0 | 1 = an aged candidate lifts the precharge courtesy; 0 = the courtesy ignores the age (`:113-118`, `:1015`) |
| `STORE_MERGE_EN` | 0 | 0 | Must be 0. Was FIFO-store write combining and read shadowing; the single axi4-plane builds no combining, so 1 stops elaboration with `$error` (`:124`, `:580-582`). `mc_store_bank_fifo` fixes the core's `MERGE_EN` at 0 (`common-ip/rtl/macro/mc_store_bank_fifo.sv:250`) |

: Table 5.4: Store parameters

### Scheduler

The scheduler settings named `CFG_*` are in gabbro's one settings file, `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_sched_cfg.svh`, included at the head of the parameter lists of `gabbro_core` and `gabbro_top_geared` (`:59-60`). It holds 29 values under the same names as every other controller's file; one differs from granite's, `CFG_RESTART_QUIESCE` (1, granite 0), and `CFG_BANK_AP_SIBLING_HOLD` went from 0 to 1 on 2026-12-28. Chapter 17 lists the file; the comparison across controllers is in the common MAS, [Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what).

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `SCHED_CORE` | `MC_SCHED_BANK_PICK` | BANK_PICK | Pick core of `mc_scheduler_plane` (`:78-79`, `:1012`) |
| `FAST_REARM_SPAN` | `CFG_FAST_REARM_SPAN` (1) | 1 | Fast read release re-arm rule: 1 = span rule, 0 = idle-run rule (memory-controllers BUG-009) (`:80`, `:993`) |
| `DUAL_ISSUE` | `CFG_DUAL_ISSUE` (1) | 1 | Row lane: a demand ACT / PRE to another bank in the same DFI word as a column (gabbro TASK-001); widens the command word (`:81-88`, `:402-403`) |
| `HAS_PAGE_POLICY` | 1 | 1 | Runtime page-policy engine (`:107`) |
| `PP_TIMEOUT_CLOSE` | 1 | 1 | Page-policy idle-timeout close timers (`:119`) |
| `BANK_TW` | `CFG_BANK_TW` (5) | 5 | Per-bank timer width; a CSR value above 31 arms the bank timers' out-of-range guard (`:120-122`) |
| `BANK_EVT_REG` | `CFG_BANK_EVT_REG` (1) | 1 | Bank timer counters load one register after the fire strobe (`:123`) |
| `CMD_DELAY` | 0 | 0 | Command release lead over write data; 0 selects `CMD_DELAY_EFF = 5 + 2 * BURST_WORDS` (`:76`, `:406`) |
| `AGE_WIDTH` | 16 | 16 | Age counter width passed to the scheduler plane (`:77`, `:990`); the axi4-plane no longer takes it |

: Table 5.5: Scheduler parameters

### axi4-plane

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `RD_RET_DEPTH` | 32 | 32 | Reads in flight: return-ring tickets; also the store's `RD_RET_DEPTH`, the DFI plane's `RD_MAX_OUTSTANDING` and the width of the quiesce counters (`:75`, `:596`, `:724`, `:831`, `:1285`) |
| `HAS_SNARF` | 0 | 0 | Must be 0. The single axi4-plane builds no snarf; 1 stops elaboration with `$error` (`:102`, `:580-582`) |
| `NARROW_EN` | 0 | 1 | Narrow-transfer pack behind the host edge (`:125`, `:601`) |
| `INTAKE_FIFO_DEPTH` | 0 | 0 | No effect. The parameter is still declared (`:103`) but nothing in `gabbro_core` reads it: the single axi4-plane has no intake-FIFO parameter |
| `AXI_SKID_DEPTH` | 2 | 2 | R and W skid depth in the AXI slave shells (`:104`, `:602-603`) |
| `SHARED_ADDR_MAP` | 0 | 0 | Must be 0. The single axi4-plane has one address mapper in each record intake and no shared form; 1 stops elaboration with `$error` (`:105`, `:580-582`) |
| `UW` | 1 | 8 | AXI user width; the top passes its `AXI_USER_WIDTH` (`:187`) |

: Table 5.6: axi4-plane parameters

### DFI

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `DFI_CDC_EN` | 1 | 0 | 1 = asynchronous `aclk` / `dfi_clk` crossing in the DFI plane and a synchronizer on the static-ODT level; 0 = one clock, synchronous FIFOs (`:99-100`, `:1289`, `:1363`) |
| `DFI_CMD_FIFO_DEPTH` | 4 | 4 | DFI command FIFO; raised to 32 on a crossing build (`:137`, `:1257-1258`) |
| `DFI_WD_FIFO_DEPTH` | 16 | 16 | DFI write-data FIFO; raised on a crossing build if below the need (`:138-139`, `:1254-1256`) |
| `DFI_RD_FIFO_DEPTH` | 4 | 4 | DFI read-return FIFO, same-clock builds only (`:140-141`, `:1252-1253`) |
| `RD_EN_CYC_CORE` | `(BL_PUMICE + DFI_RATE - 1) / DFI_RATE` | 1 | Read-enable window in DFI cycles, passed as the DFI plane's `RD_EN_CYC` (`:171-180`, `:1284`) |

: Table 5.7: DFI parameters

### Timings

`FIXED_TIMINGS` (default 0, board 0) selects compile-time JEDEC timings: at
1 the scheduler and the refresh controller see the `T_*` constants and the
timing CSR inputs are ignored (`:142-155`, `:408-428`). The defaults are
derived for the Genesys2 part at the 100 MHz board clock, each also safe at
the 80 MHz build, and the source states they are not board-validated:
`FIXED_TIMINGS` stays 0 until the board point derives and measures them
(`:145-154`).

| Parameter | Default (mc_clk cycles) | Replaces input |
|---|---|---|
| `T_RCD` | 3 | `t_rcd_i` |
| `T_RP` | 3 | `t_rp_i`, `t_rp_ap_rd_i`, `t_rp_ap_wr_i` |
| `T_RAS` | 5 | `t_ras_i` |
| `T_RC` | 6 | `t_rc_i` |
| `T_WR` | 5 | `t_wr_i` |
| `T_RTP` | 2 | `t_rtp_i` |
| `T_FAW` | 6 | `t_faw_i` |
| `T_RRD` | 2 | `t_rrd_i` |
| `T_WTR` | 4 | `t_wtr_i` |
| `T_RTW` | 8 | `t_rtw_i` |
| `T_CCD` | 1 | `t_ccd_i` (then floored to `BURST_WORDS`) |
| `T_REFI` | 624 | `t_refi_i` |
| `T_RFC` | 27 | `t_rfc_i` |

: Table 5.8: Compile-time timing constants (`:156-160`)

### Observability

| Parameter | Default | Board | Controls |
|---|---|---|---|
| `GABBRO_PERF_CNT` | 0 | 1 | Builds `mc_perf_counters` and `mc_age_perf_counters`; 0 = `perf_stat_o` and `perf_age_stat_o` are 0 (`:126-129`, `:1428-1490`) |
| `HAS_MON` | 0 | 0 | Builds the contents of `mc_ocelus_plane` (`:130-131`) |
| `MON_ACLK_MHZ` | `GABBRO_ACLK_MHZ` (100) | 100 | Monitors' microsecond tick (`:132`) |
| `MON_UNIT_ID` | `8'h20` | `8'h20` | Ocelus unit ID (`:133`) |
| `MON_AGENT_RD` | `16'h0010` | `16'h0010` | Agent ID, read monitor (`:134`) |
| `MON_AGENT_WR` | `16'h0011` | `16'h0011` | Agent ID, write monitor (`:135`) |
| `MON_AGENT_CORE` | `16'h0012` | `16'h0012` | Agent ID, internal-event monitor (`:136`) |

: Table 5.9: Observability parameters

### Derived parameters and localparams

These are declared as parameters (overridable, but not overridden by the
top, except `UW`) or localparams. The arithmetic is shown for the Genesys2
geometry: `DFI_RATE` 4, `DRAM_BEAT_WIDTH` 64, `DRAM_DEVICE_WIDTH` 32,
`DRAM_BL` 8, `NUM_BANKS` 8, `ROW_WIDTH` 15, `COL_WIDTH` 10, `NUM_RANKS` 1,
`NUM_ENTRIES` 16, `RD_RET_DEPTH` 32, `DUAL_ISSUE` 1.

| Name | Expression | Genesys2 arithmetic | Value | Line |
|---|---|---|---|---|
| `BYTE_OFFSET_WIDTH` | `$clog2(DRAM_DEVICE_WIDTH / 8)` | `$clog2(4)` | 2 | `:162` |
| `BL_SHIFT` | `$clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH)` if beat > device, else 0 | `$clog2(64 / 32)` | 1 | `:163-164` |
| `BL_PUMICE` | `DRAM_BL >> BL_SHIFT`: DFI phases per burst | 8 >> 1 | 4 | `:165` |
| `BURST_WORDS` | `BL_PUMICE / DFI_RATE` when `BL_PUMICE >= DFI_RATE`, else 1: controller words per burst | 4 / 4 | 1 | `:167` |
| `N_SUBCMD` | `DFI_RATE / BL_PUMICE` when `DFI_RATE > BL_PUMICE`, else 1 | 4 is not above 4 | 1 | `:168` |
| `SUB_COL_STRIDE` | `DRAM_BL` | | 8 | `:169` |
| `SUB_PHASE_STRIDE` | `DFI_RATE / N_SUBCMD` when `N_SUBCMD` > 1, else 1 | | 1 | `:170` |
| `RD_EN_CYC_CORE` | `(BL_PUMICE + DFI_RATE - 1) / DFI_RATE` | (4 + 3) / 4 | 1 | `:180` |
| `DFI_DATA_WIDTH`, `DW` | `DRAM_BEAT_WIDTH * DFI_RATE` | 64 * 4 | 256 | `:182-183` |
| `SW`, `DFI_STRB_WIDTH` | `DW / 8` | 256 / 8 | 32 | `:184`, `:192` |
| `IW`, `AW` | `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | | 8, 32 | `:185-186` |
| `UW` | 1 (the top passes `AXI_USER_WIDTH`) | | 1; 8 on the board | `:187` |
| `RKW` | `$clog2(NUM_RANKS)`, 1 at one rank | | 1 | `:188` |
| `BKW` | `$clog2(NUM_BANKS)` | `$clog2(8)` | 3 | `:189` |
| `PHW` | `$clog2(DFI_RATE)`, 1 at `DFI_RATE` 1 | `$clog2(4)` | 2 | `:190` |
| `N_LU` | `NUM_BANKS`; declared, no longer read by any instance | | 8 | `:191` |
| `DFI_EN_WIDTH`, `DFI_VALID_WIDTH` | `DFI_RATE` | | 4 | `:193-194` |
| `DFI_ADDR_BUS_W` | `ROW_WIDTH * DFI_RATE` | 15 * 4 | 60 | `:195` |
| `DFI_BANK_BUS_W` | `BKW * DFI_RATE` | 3 * 4 | 12 | `:196` |
| `DFI_CTRL_BUS_W` | `DFI_RATE` | | 4 | `:197` |
| `DFI_CS_BUS_W` | `NUM_RANKS * DFI_RATE` | 1 * 4 | 4 | `:198` |
| `MEMTYPE` | `MEMTYPE_DDR3` | | DDR3 | `:396` |
| `PTRW` | `$clog2(NUM_ENTRIES)`: slot index width | `$clog2(16)` | 4 | `:398` |
| `REC_COL_STRIDE` | `(BURST_WORDS * (DW / 8)) >> BYTE_OFFSET_WIDTH`: column step per DRAM burst, the store's `COL_STRIDE` | (1 * 32) >> 2 | 8 | `:563`, `:716` |
| `REC_BCW` | `$clog2(BURST_WORDS)`, 1 at `BURST_WORDS` 1: width of the return window's `skip` / `keep` | | 1 | `:564` |
| `CMD_DW` | `$bits(dram_op_e) + RKW + BKW + ROW_WIDTH + COL_WIDTH + 1`, plus `PHW + 2 + BKW + ROW_WIDTH` at `DUAL_ISSUE` | (5 + 1 + 3 + 15 + 10 + 1) + (2 + 2 + 3 + 15) = 35 + 22 | 57 (35 at `DUAL_ISSUE` 0) | `:402-403` |
| `SUBW_MAX` | `$clog2(N_SUBCMD + 1)` | `$clog2(2)` | 1 | `:405` |
| `CMD_DELAY_EFF` | `5 + 2 * BURST_WORDS` at `CMD_DELAY` 0, else `CMD_DELAY` | 5 + 2 * 1 | 7 | `:406` |
| `INFLW` | `$clog2(max(RD_RET_DEPTH, NUM_ENTRIES) + 1) + 1`: quiesce counter width | `$clog2(33) + 1` = 6 + 1 | 7 | `:831` |
| `DFI_RD_FIFO_EFF` | `DFI_RD_FIFO_DEPTH` if > 0 and no crossing, else `RD_RET_DEPTH * BURST_WORDS` | board (no crossing): 4; core default (crossing): 32 * 1 | 4 on the board, 32 at the core default | `:1252-1253` |
| `DFI_WD_FIFO_NEED` | `CMD_DELAY_EFF + 1 + BURST_WORDS` | 7 + 1 + 1 | 9 | `:1254` |
| `DFI_WD_FIFO_EFF` | `DFI_WD_FIFO_DEPTH` if no crossing or already >= need, else the next power of two of the need | 16 >= 9 | 16 in both builds | `:1255-1256` |
| `DFI_CMD_FIFO_EFF` | `DFI_CMD_FIFO_DEPTH` if no crossing or >= 32, else 32 | board: 4; core default: 4 < 32 | 4 on the board, 32 at the core default | `:1257-1258` |
| `T_PHY_WRDATA_MAX` | 3: depth of the write-data offset delay line | | 3 | `:1388` |

: Table 5.10: Derived parameters and localparams

The width of `dram_op_e` is 5 bits
(`common-ip/rtl/includes/mc_common_pkg.sv:59`). `BL_PUMICE` is an
inherited identifier; it counts DFI phases per DRAM burst, since one DFI
phase carries `DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH` = 2 device beats here.
One DFI word is therefore one BL8 burst: 4 phases of 64 bits = 256 bits =
8 beats of the 32-bit DQ bus
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:36-41`).

`RD_EN_CYC_CORE` is set explicitly because a formula that counts device
beats (`ceil(DRAM_BL / DFI_RATE)`) gives 2 on this geometry; the second,
empty, cycle's `rddata_valid` would then be captured as the next read's
data, since the read aligner mints a capture credit per enabled cycle
(`:171-179`).

### Fixed settings gabbro gives each block

Besides its own parameters, `gabbro_core` hard-codes a setting on every
block, or takes it from the package or, for the scheduler plane, from the
settings file `gabbro_sched_cfg.svh`. Table 5.11 lists all of them; the chapter of each
block explains what each setting does.

| Instance | Parameter = value | Line |
|---|---|---|
| `u_axi_plane` | `AXI_DATA_WIDTH` = `DW`; `AXI_USER_WIDTH` = `UW`; `BYTE_OFFSET_WIDTH`; `AXI_BEATS_PER_BURST` = `BURST_WORDS`; `NUM_ENTRIES`; `RD_RET_DEPTH`; `RD_RETURN_RING` = 1 (the read return ring); `RD_RET_BYPASS` = `GABBRO_RD_RET_BYPASS` (1); `RD_RET_FALLTHRU` = `GABBRO_RD_RET_FALLTHRU` (1); `AGG_DEPTH` = 0 (no aggregation CAM); `NARROW_EN`; `SKID_DEPTH_R` = `SKID_DEPTH_W` = `AXI_SKID_DEPTH`. `REC_MAX_BURSTS` is left at the plane's default, 255 (`common-ip/rtl/macro/mc_axi4_plane.sv:74`) | `:584-603` |
| `u_fifo_store` (`mc_store_bank_fifo`) | `NUM_ENTRIES`, `BANK_FIFO_DEPTH`, `HEAD2_EN`, `BANK_CAP_MIXED`, `HAS_AGE`; `NUM_QUEUES` = `STORE_QUEUES` (0, one queue per bank per direction); `COL_STRIDE` = `REC_COL_STRIDE` (8); `AXI_BEATS_PER_BURST` = `BURST_WORDS`; `RD_RET_DEPTH`; `WR_DATA_BUF_WORDS` = `GABBRO_WR_DATA_BUF_WORDS` (16; a port-compatibility parameter the core FIFO store does not use, `common-ip/rtl/fub/mc_bank_fifo_store.sv:163`); `HEAD_BYPASS` = `GABBRO_STORE_HEAD_BYPASS` (1); `AR_DIRECT` = `GABBRO_STORE_AR_DIRECT` (1); `POP_REG` = `GABBRO_STORE_POP_REG` (0) | `:709-728` |
| `u_init` | `NUM_BANKS`, `ROW_WIDTH`; `RESTART_QUIESCE` = `CFG_RESTART_QUIESCE` (1) | `:856-859` |
| `u_mode_reg` | `NUM_RANKS` | `:894-895` |
| `u_refresh` | `NUM_BANKS` | `:935-936` |
| `u_sched_plane` | `PP_TELEMETRY` = 0; `HAS_STALL_STATS` = 0; `CMD_DELAY` = `CMD_DELAY_EFF`; `FAST_RD_RELEASE` = `CFG_FAST_RD_RELEASE` (1); `FAST_REARM_SPAN`; `DIR_OWNS_ROWS` = `CFG_DIR_OWNS_ROWS` (1); `DIR_HOLD_IDLE` = `CFG_DIR_HOLD_IDLE` (8); `HAS_RD_PRIO` = `CFG_HAS_RD_PRIO` (1); `RESTART_QUIESCE` = `CFG_RESTART_QUIESCE` (1); `HAS_ZQ` = 1; `HAS_INIT_SEQUENCER` = 0; `HAS_MODE_REGISTER` = 0; `HAS_REFRESH_CTRL` = 0; `MAINT_EXTRA_WIDTH` = 1; `CLOSE_ON_DRAIN` = `CFG_CLOSE_ON_DRAIN` (1); `BANK_AP_DRAIN_ARMED` = `CFG_BANK_AP_DRAIN_ARMED` (0); `BANK_DRAIN_CLOSE_ARMED` = `CFG_BANK_DRAIN_CLOSE_ARMED` (0); `BANK_ROW_FIRE_STALE` = `CFG_BANK_ROW_FIRE_STALE` (0); `PP_OPEN_DRAIN_ARM` = `CFG_PP_OPEN_DRAIN_ARM` (0); `DIR_ADAPT` = `CFG_DIR_ADAPT` (0); `DEMAND_PIPE` = `CFG_DEMAND_PIPE` (0); `BANK_AP_SIBLING_HOLD` = `CFG_BANK_AP_SIBLING_HOLD` (1); `DUAL_ISSUE`; `SCHED_CORE`; `HAS_CMD_HISTORY` = 0; `LANE_AGED`; `PRE_COURTESY_AGED` | `:977-1015` |
| `u_train_plane` | `NUM_CS`; `CSW` = `$clog2(NUM_CS)`, 1 at one chip select | `:1206-1208` |
| `u_dfi_plane` | `NUM_CS`; `DFI_BEATS_PER_BURST` = `BL_PUMICE`; `N_SUBCMD`, `SUB_COL_STRIDE`, `SUB_PHASE_STRIDE`, `SUBW_MAX`, `BURST_WORDS`; `RD_EN_CYC` = `RD_EN_CYC_CORE`; `RD_MAX_OUTSTANDING` = `RD_RET_DEPTH`; FIFO depths = the `*_EFF` values; `DFI_CDC_EN`; `CMD_FALLTHRU` = `GABBRO_DFI_CMD_FALLTHRU` (1); `DUAL_ISSUE`; `CMD_HISTORY_EN` = 0; `HIST_T_RFC` = `HIST_T_RTW` = `HIST_T_WTR` = 0 | `:1270-1295` |
| `u_odt_sync` | `WIDTH` = 1; `FLOP_COUNT` = 3 | `:1364` |
| `u_perf` | `NUM_BANKS`, `ROW_WIDTH`, `NUM_ENTRIES`, `AXI_ID_WIDTH`; `HEAD_LAG` = 1; `R_PER_ID` = 0 (R is in AR order) | `:1429-1435` |
| `u_age_perf` | no parameters | `:1476` |
| `u_ocelus_plane` | `HAS_MON`; `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH`; `MON_ADDR_WIDTH` = 32; `ACLK_MHZ` = `MON_ACLK_MHZ`; `UNIT_ID`, `AGENT_RD/WR/CORE` | `:1496-1505` |

: Table 5.11: Settings `gabbro_core` gives each block

The scheduler plane receives `BANK_AP_SIBLING_HOLD` = 1 (`:1010`): since
2026-12-28 gabbro builds the close-page sibling hold, as granite does. A
close-page auto-precharge is withheld while a same-row entry is behind the
column in its own queue or at the other direction's head
(`common-ip/rtl/fub/mc_cmd_arb_bank.sv:187-194`, `:2204-2216`). Up to the
build of 2026-12-27 the core passed no such setting and the plane's default
0 applied; the configuration note
`perf-efficient-ip/gabbro-ddr3-lpddr3/config/product_config.md:32-35`
records the hold as built. The `GABBRO_*` package constants and the
`CFG_*` settings are listed with their meaning in Chapter 17. The internals behind each setting are in the common
MAS:
[`mc_axi4_plane`](../../shared_mas/ch_axi4_plane/01_axi4_plane.md),
[storage plane and stores](../../shared_mas/ch_store_bank_fifo/01_store.md),
[`mc_scheduler_plane`](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md),
[`mc_dfi_3p1_plane`](../../shared_mas/ch_dfi_3p1_plane/01_dfi_3p1_plane.md),
[`mc_ocelus_plane` and `mc_perf_counters`](../../shared_mas/ch_ocelus_plane/01_ocelus_plane.md).

## Build-time options and elaboration checks

### `STORE_BACKEND`

| Value | Generate block | Store | Scheduler requirement | Notes |
|---|---|---|---|---|
| 1 (default, the product) | `g_fifo_store` | `mc_store_bank_fifo` | `SCHED_CORE` must be BANK_PICK, else `$error` (`:705-708`) | Drives the FR-FCFS vectors to 0 (`:792-804`) and the two merge statistics to 0 (`:788-789`); produces the pool-age events `w_age_evt` (`:786`) |
| 0 (archived) | `g_no_store` | none | n/a | `$error` at elaboration (`:805-810`). Was `mc_xddr2_entry_store` + two `mc_bank_head_records`; archived 2026-12-27 by the Micro Architect's ruling (`common-ip/rtl/fub/archive/mc_xddr2_entry_store.sv`) |

: Table 5.12: Storage backends

Any non-zero `STORE_BACKEND` builds the FIFO store, because the selection
is `!= 0` (`:704`, `:805`); 0 stops elaboration.

### Options the single axi4-plane does not carry

`STORE_MERGE_EN`, `HAS_SNARF` and `SHARED_ADDR_MAP` are still parameters of
`gabbro_core` (`:102`, `:105`, `:124`) and of the top, but the single
`mc_axi4_plane` builds no read / write combining, no snarf and no shared
address mapper (`common-ip/rtl/macro/mc_axi4_plane.sv:50`). Setting any of
the three to 1 stops elaboration:

```
gabbro_core: STORE_MERGE_EN, HAS_SNARF and SHARED_ADDR_MAP must be 0 -- the single mc_axi4_plane builds no combining, no snarf and no shared address mapper
```

(`:580-582`). All three are 0 in the board build and at the core default, so
no gabbro configuration that was built before stops building.

The `STORE_BACKEND` checks and this one are the elaboration checks in
`gabbro_core`. The axi4-plane adds its own: `NARROW_EN` needs the ring,
`REC_MAX_BURSTS` must be 1 to 256, and an aggregation CAM needs the FIFO
return (`common-ip/rtl/macro/mc_axi4_plane.sv:197-205`); gabbro's settings
(`RD_RETURN_RING` 1, `AGG_DEPTH` 0, the default 255) satisfy all three. The top adds one more, the host-to-`DW` width ratio
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv:233-238`),
and the scheduler plane checks that `RESTART_QUIESCE` is used with an
external init sequencer and one rank
(`common-ip/rtl/macro/mc_scheduler_plane.sv:513-516`), which gabbro
satisfies (`:997-999`, `NUM_RANKS` 1).

### Other generate-time options

| Option | Effect at elaboration | Lines |
|---|---|---|
| `SCHED_CORE` | Selects the pick core inside `mc_scheduler_plane`; BANK_PICK (default) reads head records and is the only core legal with the FIFO store | `:79`, `:705-708`, `:1012` |
| `DUAL_ISSUE` | `g_cmd2_word` or `g_cmd1_word` (the command word layout); the row lane in the scheduler plane and the second formatter in the DFI plane; `cmd2_*` counted by the performance block | `:504-511`, `:1011`, `:1291`, `:1443-1444` |
| `DFI_CDC_EN` | DFI plane crossing on or off; the DFI FIFO depths raised at 1; `g_odt_sync` (a 3-flop synchronizer) or `g_odt_reg` (one register) for the static-ODT level | `:1252-1258`, `:1289`, `:1363-1377` |
| `FIXED_TIMINGS` | Constant timings; the CSR ports remain but are ignored | `:408-428` |
| `GABBRO_PERF_CNT` | `g_perf` (both counter blocks) or `g_no_perf` (`perf_stat_o` and `perf_age_stat_o` = 0) | `:1428-1490` |
| `HAS_MON` | Contents of `mc_ocelus_plane` | `:1497` |
| `HAS_AGE`, `HEAD2_EN`, `BANK_FIFO_DEPTH`, `BANK_CAP_MIXED` | Inside the FIFO store | `:710-715` |
| `NARROW_EN`, `AXI_SKID_DEPTH` | Inside the axi4-plane | `:601-603` |
| `STORE_MERGE_EN`, `HAS_SNARF`, `SHARED_ADDR_MAP` | `$error` when 1 | `:580-582` |
| `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE`, `BANK_TW`, `BANK_EVT_REG`, `LANE_AGED`, `PRE_COURTESY_AGED` | Inside the scheduler plane | `:978-982`, `:1014-1015` |

: Table 5.13: Generate-time options

## Ports

The port list is at `:200-393`. Every configuration port is an `aclk`-domain
input the top drives from a CSR field (Chapter 4, Table 4.12); every status
port returns to a read-only CSR field (Chapter 4, Table 4.13).

| Group | Ports | Lines | Consumer or source |
|---|---|---|---|
| Clocks and resets | `aclk`, `aresetn`, `dfi_clk`, `dfi_rstn` | `:200-203` | all blocks; used as given, no synchronizer in the core |
| Scheduler and page policy | `page_policy_i`, `page_mode_i`, `page_tr_init_i`, `sched_order_mode_i`, `sched_row_sel_i`, `sched_col_sel_i`, `sched_access_pref_i`, `sched_wr_high_wm_i`, `sched_wr_batch_max_i`, `sched_wr_low_wm_i`, `sched_rd_prio_en_i`, `sched_wr_starve_i`, `sched_wr_burst_i`, `sched_prio_sub_i`, `sched_qos_en_i` | `:206-220` | `u_sched_plane` |
| Pool-age threshold | `sched_age_thresh_i` (8 bits) | `:221` | the store only (`:758`); `mc_scheduler_plane` has no age-threshold input |
| Address map | `bank_lsb_i`, `hash_en_i`, `hash_seed_i` | `:224-226` | `u_axi_plane` |
| JEDEC timings | `t_rcd_i`, `t_rp_i`, `t_ras_i`, `t_rc_i`, `t_wr_i`, `t_rtp_i`, `t_rp_ap_rd_i`, `t_rp_ap_wr_i`, `t_faw_i`, `t_rrd_i`, `t_wtr_i`, `t_rtw_i`, `t_ccd_i` (8 bits each) | `:229-232` | `u_sched_plane`, through the timing selection |
| Refresh | `t_refi_i`, `refi_reload_i`, `t_rfc_i`, `refresh_burst_i`, `ref_postpone_i`, `ref_pullin_i`, `ref_elastic_en_i`, `ref_pullin_idle_streak_i`, `ref_postpone_demand_streak_i`, `ref_tcr_en_i`, `ref_trefi_derate_i` | `:235-245` | `u_refresh`; `t_rfc_i`, `t_refi_i`, `refi_reload_i` and `refresh_burst_i` also reach `u_sched_plane` |
| Refresh status | `ref_pending_o`, `obs_ref_refi_cnt_o`, `obs_ref_drain_remaining_o`, `obs_ref_grants_total_o`, `obs_ref_pullin_credit_o`, `obs_ref_postpone_events_o`, `obs_ref_pullin_events_o` | `:246-252` | `u_refresh` |
| Init | `t_init_wait_i`, `t_dll_wait_i`, `t_mrd_wait_i`, `t_xpr_wait_i`, `t_zqinit_wait_i`, `mr0_i` .. `mr3_i`, `init_restart_i` | `:256-262` | `u_init` |
| Init status | `cl_o`, `cwl_o`, `bl_o`, `mr_wr_o`, `wrlvl_en_o`, `init_done_o` | `:263-266` | `u_mode_reg`, `u_init` |
| DFI framing | `rd_phase_i`, `wr_phase_i`, `row_phase_i` (`PHW` bits), `dual_issue_en_i`, `t_phy_wrlat_i`, `t_rddata_en_i`, `t_phy_wrdata_i`, `odt_static_i`, `gear_i`, `bl_i` | `:269-283` | `u_dfi_plane`, the row-lane gate, the DFI-side stages, the burst geometry |
| ZQ calibration | `zq_en_i`, `zq_interval_i`, `t_zqcs_i`, `zq_placement_i`, `zq_overdue_max_i`; `zq_busy_o`, `zq_total_o`, `zq_interval_cnt_o`, `zq_overdue_o` | `:286-294` | `u_train_plane`; `t_zqcs_i` also `u_sched_plane` |
| Write leveling | `wrlvl_strobe_i`, `wrlvl_cs_sel_i`, `t_wldqsen_i`, `t_wlmrd_i`, `t_wlmrd_max_i`, `t_wlo_i`, `t_wloe_i`; `wrlvl_result_valid_o`, `wrlvl_result_o`, `wrlvl_attempts_o`, `wrlvl_flips_o`, `wrlvl_timeout_o`, `wrlvl_ever_done_o`, `wrlvl_state_o` | `:297-310` | `u_train_plane` |
| Performance counters | `perf_snap_i`, `perf_qd_wr_thresh_i`, `perf_qd_rd_thresh_i`; `perf_stat_o` (`mc_perf_stat_t`), `perf_age_stat_o` (`mc_age_perf_stat_t`) | `:313-317` | `g_perf` |
| Store combining telemetry | `stat_wr_merge_o`, `stat_rd_merge_o` (32 bits) | `:320-321` | constant 0: the single axi4-plane builds no combining (`:788-789`) |
| Ocelus | `mon_cfg_i` (`mc_mon_cfg_t`), `mon_stat_o` (`mc_mon_stat_t`), `mon_irq_o`, `m_axil_mon_*` | `:324-337` | `u_ocelus_plane` |
| Host AXI4 | `s_axi_*` at `DW` bits | `:340-363` | `u_axi_plane`; tapped by `u_perf` and `u_ocelus_plane` |
| DFI 3.1 pin bus | `dfi_address_o`, `dfi_bank_o`, `dfi_cas_n_o`, `dfi_ras_n_o`, `dfi_we_n_o`, `dfi_cs_n_o`, `dfi_odt_o`, `dfi_cke_o`, `dfi_reset_n_o`, `dfi_wrdata_o`, `dfi_wrdata_en_o`, `dfi_wrdata_mask_o`, `dfi_rddata_en_o`, `dfi_wrdata_cs_n_o`, `dfi_rddata_cs_n_o`, `dfi_rddata_i`, `dfi_rddata_valid_i`, `dfi_init_start_o`, `dfi_init_complete_i` | `:366-386` | `u_dfi_plane`, `u_init`, the DFI-side stages |
| DFI 3.1 write leveling | `dfi_phylvl_req_cs_n_o`, `dfi_phylvl_ack_cs_n_i`, `dfi_phy_wrlvl_cs_n_o`, `dfi_wrlvl_strobe_o`, `dfi_prime_dq_i` | `:388-392` | `u_dfi_plane` |

: Table 5.14: `gabbro_core` port groups

The package types are in `common-ip/rtl/includes/mc_common_pkg.sv`:
`mc_head_rec_t` (`:186`), `mc_mon_cfg_t` (`:363`), `mc_mon_stat_t`
(`:373`), `mc_perf_stat_t` (`:397`), `mc_age_evt_t` (`:416`),
`mc_age_perf_stat_t` (`:434`) and `mc_pick_evt_t` (`:451`); those line
numbers are in the package file.

## Glue logic in `gabbro_core`

### Figure 5.2: gabbro_core glue on the Genesys2 board build: config fan-in, command word, restart quiesce, DFI-side stages and counters

![gabbro_core glue on the Genesys2 board build: config fan-in, command word, restart quiesce, DFI-side stages and counters](../assets/graphviz/32_gabbro_core_glue.png)

**Source:** [32_gabbro_core_glue.dot](../assets/graphviz/32_gabbro_core_glue.dot)

This figure draws everything in `gabbro_core` that is not an instance, with the instances it sits between shown for context. It covers the sections that follow, including "Restart quiesce", "Static ODT stage", "Write-data offset stage" and "Observability taps".

Left column: the configuration ports pass through the timing select and floors and the burst-geometry and dual-issue gate (both combinational) into the scheduler plane; the scheduler's command and row-lane outputs are packed into the 57-bit word and enter the DFI plane's command FIFO, the first register on that path. Below the DFI plane the write-data offset stage (a delay line of up to three registers selected by `t_phy_wrdata_i`) and the static ODT stage (one register on `dfi_clk`, ORed into `dfi_odt_o`) are the core's own DFI-side registers.

Centre column: the two in-flight counters `r_rd_infl` and `r_wr_infl` count what a column has started and not yet finished; with the bank-open image they form `w_quiesce_done`, which the init sequencer waits for before a runtime restart. Right column: the event taps feed the performance counters, which the board build builds (`GABBRO_PERF_CNT` 1 in the board Makefile; the core default is 0 and then both status outputs are 0), and the Ocelus plane, dashed because the board build has `HAS_MON` 0.

### Timing selection

Each JEDEC timing the scheduler sees is `FIXED_TIMINGS ? T_x : t_x_i`
(`:410-428`). Under `FIXED_TIMINGS` both auto-precharge tRP inputs take
`T_RP` (`:416-417`). `w_t_refi` feeds the refresh controller and the
scheduler plane, `w_t_rfc` the scheduler plane (`:940`, `:1069`, `:1071`).
The CSR ports stay connected either way, so the top's wiring does not
change.

### tCCD floor

`w_t_ccd_eff = max(w_t_ccd_raw, BURST_WORDS)` (`:432-433`), which drives the
scheduler's `t_ccd_i` (`:1062`). The source marks it load-bearing: the DFI
3.1 command path does not pace columns itself (`:430-431`). With
`BURST_WORDS` 1 the floor is 1.

### Runtime burst geometry

A combinational block derives the DFI plane's sub-command controls from the
CSR burst length `bl_i` and the gear `gear_i` (`:435-449`):

- `w_bl_pumice = bl_i >> BL_SHIFT`;
- `w_active_rate = 1 << gear_i`;
- `w_n_subcmd = w_active_rate / w_bl_pumice` when `w_bl_pumice` is non-zero
  and smaller than the rate, else 1;
- `w_sub_col_stride = bl_i`; `w_sub_phase_stride = w_bl_pumice`.

With `DFI_PHASE.bl` 8 and `gear_i` 2 (rate 4), `w_bl_pumice` is 4 and
`w_n_subcmd` is 1. These drive `n_subcmd_i`, `sub_col_stride_i` and
`sub_phase_stride_i` on the DFI plane (`:1320-1322`). `w_n_subcmd` also
gates the row lane.

### Command word packing

The scheduler's command fields are packed into one vector `w_cmd_data` of
`CMD_DW` bits for the DFI plane's command input (`:504-511`, `:1301`).
Fields from most to least significant:

| Build | Layout (MSB to LSB) | Bits (Genesys2) |
|---|---|---|
| `DUAL_ISSUE` = 1 (`g_cmd2_word`) | `row_phase_i` (PHW), `cmd2_act`, `cmd2_pre`, `cmd2_bank` (BKW), `cmd2_row` (ROW_WIDTH), `ap`, `col` (COL_WIDTH), `row` (ROW_WIDTH), `bank` (BKW), `rank` (RKW), `op` (5) | 2 + 1 + 1 + 3 + 15 + 1 + 10 + 15 + 3 + 1 + 5 = 57 |
| `DUAL_ISSUE` = 0 (`g_cmd1_word`) | `ap`, `col`, `row`, `bank`, `rank`, `op` | 1 + 10 + 15 + 3 + 1 + 5 = 35 |

: Table 5.15: Command word layout

Two differences from granite's word: there is no MRR bit (the scheduler's
`cmd_extra_o` is left open, `:1169`), and the dual-issue form carries
`row_phase_i` with the command, so the phase every row command rides
travels through the DFI crossing with it (`:399-401`). In the single-issue
form the row-lane nets, `row_phase_i` and `dual_issue_en_i` are collected
into an unused-signal wire (`:509-510`).

### Row-lane enable

`w_dual_en = DUAL_ISSUE && dual_issue_en_i && (row_phase_i != rd_phase_i)
&& (row_phase_i != wr_phase_i) && (w_n_subcmd == 1)` (`:517-520`). It
drives the scheduler's `dual_issue_en_i` (`:1021`). The row lane therefore
never shares a phase with a column, and never runs when one column needs
more than one sub-command. The reason for the phase rule is in the source:
an ACT merged onto a write phase decodes as an MRS (`:512-516`). granite's
gate has an additional memory-type term; gabbro's has none because the core
is DDR3 only.

### Store-side tie-offs

- FIFO store: the FR-FCFS vectors `w_{wr,rd}_sch_v`, `_bank`, `_older`,
  `_agex`, `_qos`, `_hrel` and `w_wr_sch_pend` are driven 0 (`:792-804`).
  The store drives `w_{wr,rd}_sch_row` and `_col` (`:776-779`).
- The merge statistics `stat_wr_merge_o` and `stat_rd_merge_o` are driven 0
  (`:788-789`).
- The axi4-plane's and the store's `busy_o` outputs are open (`:697`,
  `:785`), as is the scheduler plane's (`:1186`).
- On the axi4-plane, `ar_rec_mlast_o`, `dbg_ar_slverr_o`, `agg_wr_merge_o`
  and `agg_rd_merge_o` are open and every `agg_*` input is 0 (`:668`,
  `:680-681`, `:689`, `:691-696`).

### Restart quiesce

`CTRL.init_force_restart` re-runs the init sequence from RESET# with the
controller live. The init sequencer and the scheduler plane are both built
with `RESTART_QUIESCE` = `CFG_RESTART_QUIESCE`, which is 1 (`:859`, `:997`): `init_done` drops, the
scheduler stops taking demand and closes every open bank through its normal
PRE path, and the sequencer holds RESET# high until the core reports
`quiesce_done_i` (`:812-828`). The core forms that condition from two
in-flight counters (`:831-849`):

- `r_rd_infl` counts reads issued and not yet fully returned: +1 on
  `w_rd_issue_v`, -1 when the last DFI word of a read is handed to the AXI
  plane (`w_ret_v && w_ret_rdy && w_ret_last`) (`:839-840`);
- `r_wr_infl` counts writes committed whose data has not yet been handed to
  the DFI plane: +1 on `w_wr_commit_v && w_wr_commit_rdy`, -1 on
  `w_cm_v && w_cm_rdy && w_cm_last` (`:841-842`);
- `w_quiesce_done = !(|w_bank_row_active[0]) && (r_rd_infl == 0) &&
  (r_wr_infl == 0)` (`:848-849`).

Both counters are `INFLW` = 7 bits, one bit wider than the largest count
needs, so a full count cannot wrap to 0 and report a false quiesce
(`:829-831`). The read count runs to the return, not to the issue, because
a read still on the wire when RESET# falls never returns and the read
aligner would wait for it forever (`:824-826`). The DFI plane's
`rd_ret_busy_o` is not in the term: it is a `dfi_clk`-domain count,
unsynchronized here, and `r_rd_infl` already covers it (`:845-847`).
Commands and write data still in the DFI FIFOs drain during the
sequencer's DFI-init wait, which a quiescing restart spends with RESET#
still high (`:826-828`). The sequencer's side is in Chapter 10.

### Init wiring

The init sequencer's DDR2-only waits are tied 0 (`t_rp_wait_i`,
`t_rfc_wait_i`, `:871-872`), its legacy ZQCL handshake is unused
(`zqcl_req_o` open, `zqcl_grant_i` 0; the ZQCL is an init command,
`:888-889`), and `init_busy_o` is open (`:890`). The mode-register
shadow is written only by the sequencer (`mr_we_i`, `mr_index_i`,
`mr_data_i`); its rank input is 0, its own MRS request port is unused
(`mr_grant_i` 0, request outputs open), and its `al_o`, `drv_strength_o`
and `odt_o` decodes are open (`:900-914`). `dfi_cke_o` is the sequencer's
single CKE bit replicated across every rank and phase (`:534`).

### Refresh demand

`w_demand` is 1 when any entry is queued in either direction: the OR of the
per-entry valid vectors, ORed with the valid bit of every bank's write head
and read head (`:928-933`). On the FIFO store the vectors are 0 and the
head records carry the term. It is the
refresh controller's `demand_i` (`:948`), which the elastic refresh mode
uses to decide when to postpone and when to pull in (Chapter 11). The
refresh controller is enabled by `init_done_o` (`:945`); its per-bank
refresh inputs are tied off because DDR3 refresh is all-bank
(`trefi_pb_i` 0, `refpb_mode_i` 0, `grant_was_pb_i` 0, `:941-943`,
`:960`).

### Scheduler tie-offs

The scheduler plane's unused inputs are tied at the instance
(`:1016-1201`):

| Input(s) | Tie | Reason |
|---|---|---|
| `dir_adapt_en_i`, `dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_starve_i` | `CFG_DIR_ADAPT` and the four `CFG_DIR_*` thresholds, all 0 | The adaptive direction switch is not built; the plane does not read these (`:1022-1027`) |
| `fast_rd_en_i`, `fast_rearm_span_i` | `CFG_FAST_RD_RELEASE` (1), `CFG_FAST_REARM_SPAN` (1) | Fast release and span re-arm always selected when built (`:1029-1030`) |
| `memtype_i` | `MEMTYPE_DDR3` | DDR3 only (`:1031`) |
| `t_ccd_l_i`, `t_ccd_s_i`, `t_rrd_l_i`, `t_rrd_s_i` | 0 | No bank groups on DDR3 (`:1063-1066`) |
| `ref_postpone_i`, `ref_pullin_i`, `ref_mode_i`, `ref_trefi_pb_i`, `ref_trfc_pb_i` | 0 | Refresh is `u_refresh`'s; the plane keeps only tRFC for the REF recovery (`:1067-1077`) |
| `t_rp_wait_i`, `t_rfc_wait_i`, `dfi_init_complete_i` | 0 | External-init mode: init is `u_init`'s (`:1078-1090`) |
| `ap_mode_en_i`, `ap_close_i`, `timeout_pre_req_i`, `timeout_pre_bank_i` | 0 | No external auto-precharge or timeout-precharge source (`:1105-1108`) |
| `rd_sch_pend_i` | 0 | (`:1115`) |
| `maint_req_i`, `maint_op_i`, `maint_bank_i`, `maint_row_i`, `maint_col_i`, `maint_extra_i`, `maint_busy_i`, `maint_hold_i` | 0 / `OP_NOP` | No LPDDR2 maintenance path; DDR3 ZQ uses the `zq_*` port (`:1174-1183`) |

: Table 5.16: Scheduler input tie-offs

The plane still receives `t_init_wait_i`, `t_dll_wait_i`, `t_mrd_wait_i`,
`mr0_i` .. `mr3_i` and `init_restart_i` (`:1079-1088`), which the source
marks unused in external-init mode. The external sources are connected:
`init_done_i` and `init_cmd_*_i` from `u_init` (`:1095-1099`),
`refresh_req_i` / `_drain_i` / `_kind_i` / `_bank_i` from `u_refresh` with
`refresh_grant_o` back (`:1100-1104`), and `zq_req_i` / `zq_grant_o` /
`t_zqcs_i` with the training plane (`:1198-1200`). The plane's statistics,
stall, streak-block, init, mode-register, `rd_opening_o`, `cmd_extra_o`,
`cmd_bg_o`, `maint_grant_o`, `dbg_ref_pending_o` and `busy_o` outputs are
open (`:1017`, `:1034-1049`, `:1089-1094`, `:1135-1140`, `:1169`, `:1176`,
`:1186`, `:1195-1197`). The plane's `restart_quiesce_en_i` input is not
connected and takes its default of 1
(`common-ip/rtl/macro/mc_scheduler_plane.sv:240-243`).

### DFI data packing and chip selects

The DFI plane's write-data input is `{w_cm_last, w_cm_strb, w_cm_data}` and
its read output is unpacked as `{w_ret_last, w_ret_resp, w_ret_data}`
(`:1304`, `:1307`). The DFI 3.1 data-phase chip selects
`dfi_wrdata_cs_n_o` and `dfi_rddata_cs_n_o` are constant 0: one rank, so
rank 0 is always selected (`:1260-1262`).

### Static ODT stage

The DFI plane's own ODT output is the DDR3 formatter's, a constant 0
(`:1264-1266`, `:1329`). The core adds a static ODT on top of it
(`:1354-1378`):

- `w_odt_on_src = odt_static_i & init_done_o` (`:1362`): low through the
  power-up sequence and every init MRS and ZQCL, high once init is done,
  low again in the cycle a runtime restart drops `init_done`;
- the level is carried to `dfi_clk` by a 3-flop `cdc_synchronizer` on a
  crossing build (`g_odt_sync`, `:1363-1369`) or by one register reset to 0
  on a one-clock build (`g_odt_reg`, `:1370-1377`);
- `dfi_odt_o = w_plane_dfi_odt | {DFI_CS_BUS_W{w_odt_on}}` (`:1378`): every
  rank and phase high while the level is on. The OR keeps a per-command
  (dynamic) ODT from the plane in control if a later plane drives one.

`odt_static_i` is `PHY_TIMING.odt_static`, reset 1
(`perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:262`). The
source gives the reason: without ODT driven, the MR1 RTT_nom and MR2 RTT_WR
terminations never act (`:278-281`).

### Write-data offset stage

DFI 3.1 allows write data to trail its enable by `tphy_wrdata` cycles. The
DFI plane's serializer drives the enable and the data in the same cycle;
the core delays only the data and the mask (`:1380-1407`):

- a delay line of `T_PHY_WRDATA_MAX` = 3 stages, clocked by `dfi_clk`, with
  no reset, shifts `w_plane_dfi_wrdata` and `w_plane_dfi_wrdata_mask`
  (`:1388-1398`);
- `t_phy_wrdata_i` 0 passes the plane's output unregistered; 1, 2 or 3
  selects stage 0, 1 or 2, so the data lands that many DFI cycles after
  each of its enable cycles (`:1399-1407`);
- `dfi_wrdata_en_o` comes straight from the plane and is not delayed
  (`:1331`).

The stages need no reset because the PHY consumes only the cycles an enable
marked (`:1385-1386`). `t_phy_wrdata_i` is `PHY_TIMING.t_phy_wrdata`, reset
0; the register source says the board PHY wants 1
(`perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:260`). The
select is `t_phy_wrdata_i` used directly in the `dfi_clk` domain; the
source calls it quasi-static (`:1387`). On the board the delay line is 3 x
(256 + 32) = 864 flops; its synthesized area is not yet measured on gabbro.

### Observability taps

- The performance counters count commands at the DFI plane's accept
  (`w_cmd_v && w_cmd_rdy`) and the row lane's `cmd2_act` / `cmd2_pre`,
  gated by `DUAL_ISSUE`; the row outcome is taken at the pick from
  `w_pick_evt`; the AXI read taps are the core's own `s_axi_ar*` /
  `s_axi_r*` pins (`:1412-1427`, `:1439-1457`).
- The pool-age and queue-depth counter block takes the store's `w_age_evt`,
  the same snapshot strobe `perf_snap_i`, and the two depth thresholds
  `perf_qd_wr_thresh_i` / `perf_qd_rd_thresh_i` (`:1476-1484`).
- Without the counters, both status structs are 0 and `perf_snap_i`,
  `w_pick_evt`, `w_age_evt` and the two thresholds are collected into an
  unused-signal wire (`:1485-1490`).
- Ocelus store-pressure events are no longer formed in the core; they are
  outputs of the two planes (`:1546-1548`):
  `ev_store_wr_full` = the store's `ev_aw_stall_o` (`:754`), a write burst
  held in the write expander that the core store does not take
  (`r_w_vld && !w_aw_ready`,
  `common-ip/rtl/macro/mc_store_bank_fifo.sv:345`);
  `ev_store_rd_full` = the store's `ev_ar_stall_o` (`:755`), the same on
  the read expander (`mc_store_bank_fifo.sv:346`);
  `ev_ring_full` = the axi4-plane's `ev_ring_full_o` (`:687`), no free
  return entry (`!rd_alloc_ready_o`,
  `common-ip/rtl/macro/mc_axi4_plane.sv:711`).
  The `ev_aw_ragged` tap is now the plane's `dbg_aw_slverr_o`: an AW
  answered SLVERR (a FIXED or WRAP burst), not a ragged AW (`:688`). The port monitors tap the
  core's own `s_axi_*` pins (`:1509-1530`). Two event inputs are tied:
  `ev_cal_err_i` = 0 (no DQ calibration on DDR3) and `ev_init_state_i` = 0
  (the DDR3 init sequencer exports no state) (`:1531`, `:1538`).
  `ev_zq_overdue_i` is the training plane's `zq_overdue_o` and
  `ev_ref_pending_i` the refresh controller's backlog (`:1532-1533`).

## Open questions and stale comments

- **Asymmetric qualifiers on the two quiesce counters.** `r_rd_infl`
  increments on `w_rd_issue_v` alone, while `r_wr_infl` increments on
  `w_wr_commit_v && w_wr_commit_rdy` (`:839-842`), and the performance
  counters count a read issue as `w_rd_issue_v && w_rd_issue_rdy`
  (`:1449`). On the FIFO store `rd_issue_ready_o` is the axi4-plane's
  `rd_iss_ready`
  (`common-ip/rtl/fub/mc_bank_fifo_store.sv:1186-1187`, reached through
  `mc_store_bank_fifo`, `common-ip/rtl/macro/mc_store_bank_fifo.sv:306`,
  `:318`). The BANK_PICK
  core tests `rd_issue_ready_i` when it forms the read request
  (`common-ip/rtl/fub/mc_cmd_arb_bank.sv:1254`), one stage before the
  fire. It tests it again at the fire only when `REC_LOCK` is 1
  (`:1848-1858`); `REC_LOCK` defaults to 0 (`:343`) and gabbro does not
  set it. `rd_issue_valid_o` is the fire of a read column with no ready
  term (`:2118`). The comment at `:1848-1857` says that off the record
  store the ready is the issue FIFO's room and is never closed; on gabbro
  it is the axi4-plane's `rd_iss_ready`, and whether that can fall between
  the request and the fire was not established. If it can, `r_rd_infl`
  counts a read the store did not take, never returns to 0, and
  `w_quiesce_done` stays low: a runtime re-init would not start. The
  FR-FCFS core tests `rd_issue_ready_i` in the cycle it picks the read
  column (`common-ip/rtl/fub/mc_cmd_arb_frfcfs.sv:2410`).
- **`GABBRO_ENTRY_STORE_DEPTH` is not used.** The package declares it (8)
  and no RTL, testbench or board file references it
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:60`).
- **`GABBRO_WR_DATA_BUF_WORDS` has no effect on the product build.** The
  package comment asks for it to be re-derived at board bring-up
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:62-65`),
  but the FIFO store declares `WR_DATA_BUF_WORDS` for port compatibility
  only (`common-ip/rtl/fub/mc_bank_fifo_store.sv:163`).
- **`u_axi_plane` receives `BYTE_OFFSET_WIDTH` = 2**, derived from the
  32-bit DQ width (`:162`, `:593`), while one AXI beat is 32 bytes. The
  core derives the store's column stride from the same value
  (`REC_COL_STRIDE = (BURST_WORDS * (DW / 8)) >> BYTE_OFFSET_WIDTH` = 8,
  `:563`), so the two agree with each other; whether 2 is the value the
  plane's address mapper should have for a 256-bit beat is a question for
  Chapter 6.
- **Parameters with no consumer after the refactor.** `INTAKE_FIFO_DEPTH`
  (`:103`) and `N_LU` (`:191`) are declared and read by nothing in
  `gabbro_core`; the package constants `GABBRO_RD_AR_STAGE_REG` and
  `GABBRO_RD_MERGE_MARK_REG`
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:90-92`)
  are no longer passed to any instance.
- **Comments that still describe the store before the refactor.** The net
  comment reads "AXI4 plane <-> entry store inter-plane nets" (`:556`) and
  the store banner says the backend selects "the entry store + records"
  (`:701-702`). The instance is `mc_store_bank_fifo` (`:709`).
- **The `ev_aw_ragged` tap changed meaning.** It is now driven by the
  plane's `dbg_aw_slverr_o`, an AW answered SLVERR (`:688`). The Ocelus
  event code and its name were not changed with it.
- **`sched_age_thresh_i` goes to the store only.** The port sits in the
  "scheduler / page policy config" group (`:205-221`) but in the default
  build its only consumer is the FIFO store (`:758`). The grouping is
  historical.
- **Garbled comment.** The performance-counter tap comment reads "the read
  issue (w_rd_issue_v / slot), the bank image, and (w_rd_head, either
  storage backend) and the store's per-slot rows" (`:1419-1423`); a word is
  missing after "and".
- **Comments name measurements that were not taken on gabbro.** The DFI
  FIFO depth derivations refer to the sibling core "for the measurements
  behind each" (`:1250-1251`), and the package states its scheduler, store
  and AXI knobs are carried from granite and "have not been re-measured on
  DDR3"
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:15-17`).
  The values in Tables 5.4 to 5.7 are therefore inherited settings, not
  gabbro measurements.
- **`T_*` constants are not board-validated** (`:153-154`). `FIXED_TIMINGS`
  1 is an untested configuration on the board.
- **`dfi_reset_n_o` and `dfi_cke_o` are `aclk`-domain levels** presented on
  the DFI bus without a synchronizer (`:42-46`, `:534`, `:864`). On a
  split-clock build (`DFI_CDC_EN` 1, the core default) the integrator must
  treat them as quasi-static. The static-ODT level, by contrast, is
  synchronized (`:1363-1369`).
- **`t_phy_wrdata_i` is an `aclk`-domain CSR value used as a mux select in
  the `dfi_clk` domain** with no synchronizer (`:1399-1407`). The source
  calls it quasi-static; a change while writes are in flight on a
  split-clock build is not protected.
- **The component README is stale against the RTL.** It still describes
  a scaffold with a full storage plane
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/README.md:24-45`). The core builds
  DDR3 only, with the per-bank FIFO store and no memtype port (`:27`;
  `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:100-101`).

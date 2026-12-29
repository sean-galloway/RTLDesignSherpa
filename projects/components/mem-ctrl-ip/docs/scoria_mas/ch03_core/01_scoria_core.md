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


# The Core: `scoria_core`

`scoria_core` is the controller (`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv`,
1679 lines). It has no CSR block: every setting is a port, driven by
`scoria_csr` in `scoria_top`. It instantiates the planes in request order
and wires them together; the only logic of its own is the restart-quiesce
counters, the DFI-side static ODT and write-data offset stages, and
combinational framing.

### Figure 5.1: scoria_core: the instances in order and the nets between them

![scoria_core: the instances in order and the nets between them](../assets/graphviz/31_scoria_core.png)

**Source:** [31_scoria_core.dot](../assets/graphviz/31_scoria_core.dot)

Figure 5.1 shows every instance. The center column is the request path:
host port, axi4-plane, storage-plane, scheduler plane, DFI 3.1 plane, the
DFI-side stages, the pins. The init sequencer writes the mode register
shadow and asks the scheduler plane for its commands. Refresh control and
the training plane ask the scheduler plane for REF and ZQCS. Read beats
return from the DFI plane to the axi4-plane (green).

## Instances

| Instance | Module | Lines | Notes |
|---|---|---|---|
| `u_axi_plane` | `mc_axi4_plane` | `:712-797` | `RD_RETURN_RING` 0, `NARROW_EN` 0 |
| `u_store` | `mc_store_cam` | `:799-901` | the record CAM store |
| `g_rq` | logic | `:956-984` | restart-quiesce counters (`RESTART_QUIESCE` = 1) |
| `u_init` | `mc_xddr3_init_sequencer` | `:991-1028` | ZQCL request port open, grant tied 0 (`:1024-1025`) |
| `u_mode_reg` | `mc_xddr3_mode_register` | `:1030-1053` | rank 0 only; the request ports unused |
| `u_refresh` | `mc_xddr3_refresh_ctrl` | `:1069-1102` | demand = `w_demand` (`:1061`) |
| `u_sched_plane` | `mc_scheduler_plane` | `:1113-1399` | `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER`, `HAS_REFRESH_CTRL` all 0: the three blocks above are outside the plane |
| `u_train_plane` | `mc_xddr3_training_plane` | `:1404-1443` | ZQCS and write leveling |
| `u_dfi_plane` | `mc_dfi_3p1_plane` | `:1472-1550` | FIFO depths derived at `:1453-1459` |
| static ODT | logic (`g_odt_sync` or `g_odt_reg`) | `:1556-1577` | on `dfi_clk` |
| write-data offset | logic | `:1579-1602` | `T_PHY_WRDATA_MAX` = 3, on `dfi_clk` |
| `u_ocelus_plane` | `mc_ocelus_plane` | `:1608-1700` | only when `HAS_MON` = 1 |

: Table 5.1: Instances of scoria_core

## Parameters

The module header and parameter list are at `:102-218`.

| Parameter | Default | Meaning |
|---|---|---|
| `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` | 8, 32 | the host port |
| `NUM_RANKS`, `NUM_CS` | 1, `NUM_RANKS` | ranks and chip selects |
| `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH` | 8, 14, 10 | DRAM geometry (the board uses row width 15) |
| `DFI_RATE` | 2 | DFI phases per controller clock (the board uses 4) |
| `DRAM_BEAT_WIDTH`, `DRAM_DEVICE_WIDTH` | 64, `DRAM_BEAT_WIDTH` | bits per DFI phase; device data width |
| `DRAM_BL` | 8 | DRAM burst length |
| `NUM_ENTRIES` | 16, `CFG_NUM_ENTRIES` (`:123`) | records per direction in the store (8 until 2026-12-28; the board point passes 16) |
| `REC_MAX_BURSTS` | 255 (`:124`) | longest record, in DRAM bursts |
| `REC_FAIR_AGE` | 2048, `CFG_REC_FAIR_AGE` (`:125`) | the store's "old record" age, in cycles |
| `N_SRAM_SLOTS` | `NUM_ENTRIES` | write-data slots |
| `RD_RET_DEPTH` | 32 (`:127`) | return FIFO entries, one per DRAM burst |
| `CMD_DELAY` | 0 (`:128`) | 0 selects the automatic value, 5 + 2 * `BURST_WORDS` (`:541`) |
| `AGE_WIDTH` | 16 | record age counter width |
| `SCHED_CORE` | `BANK_PICK` (`:141`) | the only value that elaborates (`g_bad_core`). The scheduler plane's `SCHED_CORE` is bound to `CFG_SCHED_CORE`, not to this parameter |
| `DUAL_ISSUE` | 1, `CFG_DUAL_ISSUE` (`:142`) | build the row lane (a second ACT or PRE beside a column command) |
| `FAST_RD_RELEASE` | 1, `CFG_FAST_RD_RELEASE` (`:143`) | build the fast read release in the command release |
| `HEAD_REC_STORE` | 1 | must be 1 |
| `HAS_STREAK_CAP` | 1 | must be 1 |
| `RESTART_QUIESCE` | 1, `CFG_RESTART_QUIESCE` (`:156`) | build the restart-quiesce logic |
| `HEAD_HIT_FIRST`, `BANK_CAM_DEPTH`, `BANK_CAM_WR_POOL` | 0, 0, 0 | must be 0 |
| `HAS_SNARF`, `NARROW_EN`, `WR_MERGE_EN`, `RD_MERGE_EN` | 0 | must be 0 |
| `RUNTIME_PICK_MODES`, `ROW_HIT_HELD` | 1, 1: `CFG_RUNTIME_PICK_MODES`, `CFG_ROW_HIT_HELD` (`:144-145`) | passed to the scheduler plane; inert on BANK_PICK |
| `WR_B_AW_ORDER` | 1 | not read by the core |
| `DFI_CDC_EN` | 1 | 1 builds the clock crossing in the DFI plane; the board builds 0 |
| `DFI_CMD_FIFO_DEPTH`, `DFI_WD_FIFO_DEPTH`, `DFI_RD_FIFO_DEPTH` | 32, 32, 4 | DFI plane FIFO depths |
| `HAS_MON` | 0 | build the Ocelus plane |
| `MON_ACLK_MHZ`, `MON_UNIT_ID`, `MON_AGENT_RD`, `MON_AGENT_WR`, `MON_AGENT_CORE` | 100, `8'h20`, `16'h0010`, `16'h0011`, `16'h0012` | Ocelus identity |
| `CMD_HISTORY_EN`, `HIST_T_*_CORE` | 0 | simulation command-history checker |

: Table 5.2: scoria_core parameters

scoria's scheduler settings are in one file,
`research-ip/scoria-ddr3-lpddr3/rtl/includes/scoria_sched_cfg.svh`, included
at the head of the parameter list of `scoria_core`, `scoria_top` and
`scoria_top_geared`. It declares the same 57 `CFG_*` names (29 until
memory-controllers MC-063), in the same order, as every other controller's
file: one for each of the 51 policy parameters of `mc_scheduler_plane` and
six run-time ties (`CFG_DIR_WR_HI`, `CFG_DIR_WR_LO`, `CFG_DIR_IDLE`,
`CFG_DIR_STARVE`, `CFG_FAIR_CAP`, `CFG_REC_FAIR_AGE`). The reference for the
research class is pumice's. Three scoria values differ from pumice's:
`CFG_RESTART_QUIESCE` is 1 (pumice 0), because a DDR3 restart drops RESET#
and the banks must be closed first; `CFG_RUNTIME_PICK_MODES` is 1 (pumice 0)
and `CFG_FR_FAST_CLASSIFY` is 1 (pumice 0), both read by the per-entry core
only, which scoria does not build, and both marked "not yet aligned" in the
file. The shared scheduler chapter's section
["Which controller sets what"](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md)
(Tables 8.2a, 8.2b and 8.2 of the common-ip MAS) compares the files, and Tables 8.2c to 8.2e
there give all 57 values and how each controller binds them.
The include is at `:106-107`. The core reads the `CFG_*` values in four
places: the seven parameter defaults marked in Table 5.2; the defaults of
the ports `fast_rearm_span_i`, `dir_adapt_en_i`, `dir_wr_hi_i`,
`dir_wr_lo_i`, `dir_idle_i` and `dir_starve_i` (`:245`, `:276-280`); the
constant `HR_LOOKUP` (`:530`); and the scheduler plane instance
(`:1131-1189`). The instance binds every one of the plane's 51 policy
parameters. 45 are bound as `.X(CFG_X)`. Six are bound in the test form, a
core parameter `X` whose default is `CFG_X` and `.X(X)` at the instance, so a
test can override them: `NUM_ENTRIES`, `DUAL_ISSUE`, `FAST_RD_RELEASE`,
`RESTART_QUIESCE`, `RUNTIME_PICK_MODES` and `ROW_HIT_HELD`. No literal and no
alias constant is left in the binding;
`research-ip/scoria-ddr3-lpddr3/dv/tests/macro/test_scoria_sched_binding.py`
holds that. `CFG_FAIR_CAP` is a register reset only and is not read by the
RTL; `common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds the
register resets equal to the file.

Derived values: `BURST_WORDS` (AXI beats per DRAM burst, `:193`),
`N_SUBCMD` (`:194`), `RD_EN_CYC_CORE` (`:199`), `DW` (`:201-202`) and the
command word width `CMD_DW` (`:537-538`). The settings that stop
elaboration are listed in the overview chapter (`:499-518`).

Fixed inside the core (`localparam`, `:520-541`): `HR_LOOKUP` =
`CFG_CAM_LOOKUP` = 1, the row-hit lookup lane, for the store (`:530`);
`REC_COL_STRIDE` (`:533`); `CMD_DW`; `CMD_DELAY_EFF` (`:541`). Until MC-063
the core also held `SCHED_CORE_EFF`, `HR_EXACT`, `BP_DRAIN_CLOSE_ARMED` and
five `BP_DIR_*` constants as aliases of settings; they are removed. The
plane's parameters are bound to the `CFG_*` names directly, and the adaptive
read / write switch values are now ports (below), driven by the
`SCHED_DIR_ADAPT` and `SCHED_DIR_STARVE` registers.

## Ports

| Group | Ports | Lines |
|---|---|---|
| Clocks and resets | `aclk`, `aresetn`; `dfi_clk`, `dfi_rstn` | `:219-224` |
| Page policy and pick knobs | page policy, timeout, the `SCHED_POLICY` and `SCHED_WR_WM` values, including `fast_rearm_span_i` (new in MC-063, default `CFG_FAST_REARM_SPAN`) | `:230-245` |
| Runtime pick-core knobs | the `SCHED_KNOBS` and `SCHED_FR_DIR` values; `sched_rd_prio_en_i` (`SCHED_POLICY.dir_mode`), `sched_wr_starve_i`, `sched_wr_burst_i` (`SCHED_DIR_RP`). The last three were `bank_rd_prio_i`, `bank_wr_starve_i`, `bank_wr_burst_i` until MC-063 | `:246-272` |
| Adaptive read / write switch | `dir_adapt_en_i`, `dir_wr_hi_i` [5:0], `dir_wr_lo_i` [5:0], `dir_idle_i` [7:0], `dir_starve_i` [11:0], `dir_close_i` [3:0], `dir_close_excl_i` (new in MC-063; defaults `CFG_DIR_ADAPT`, `CFG_DIR_WR_HI`, `CFG_DIR_WR_LO`, `CFG_DIR_IDLE`, `CFG_DIR_STARVE`, 0, 0) | `:273-282` |
| Fairness | `fair_bc4_otf_i`, `fair_en_i`, `fair_cap_i` | `:283-288` |
| Restart quiesce | `restart_quiesce_en_i` | `:289-291` |
| Telemetry | stall causes, page and command counts, per-bank counts, merge counts (tied 0) | `:292-316` |
| Address map | `bank_lsb_i`, hash enable and seed | `:317-321` |
| JEDEC timings | in controller clock cycles | `:322-326` |
| Refresh | interval, tuning, mode, status | `:327-350` |
| Init | restart, waits, mode register values, `init_done_o` | `:351-362` |
| ZQ calibration | configuration and status | `:363-373` |
| Write leveling | configuration and status | `:374-389` |
| DFI framing | phases, `t_phy_wrdata`, static ODT, gear, burst length | `:390-404` |
| Ocelus | configuration, counts, `m_axil_mon_*` | `:405-420` |
| Host AXI4 | `s_axi_*`, DW bits | `:421-446` |
| DFI 3.1 pins | command, write data, read data, RESET#, data-phase chip selects, write-leveling handshake | `:447-477` |

: Table 5.3: scoria_core ports by group

## The record interface wiring

The axi4-plane and the store are joined by the record interface, connected
net for net (`:768-795` on the plane, `:820-844` on the store).

| Nets | Direction | Carries |
|---|---|---|
| `w_aw_rec_v`, `w_aw_rec_rdy`, `w_aw_rec` | plane to store | one write record |
| `w_swd_v`, `w_swd_rdy`, `w_swd_data`, `w_swd_strb`, `w_swd_last` | plane to store | the padded write beats |
| `w_wdone_v`, `w_wdone_rdy`, `w_wdone_id` | store to plane | B release |
| `w_ar_rec_v`, `w_ar_rec_rdy`, `w_ar_rec`, `w_ar_rec_mlast` | plane to store | one read record |
| `w_rda_v`, `w_rda_rdy`, `w_rda_id`, `w_rda_skip`, `w_rda_keep`, `w_rda_last`, `w_rda_mlast` | store to plane | one return FIFO entry per issued read burst |
| `w_wr_live`, `w_rd_live` | store to plane | live record counts (`agg_wr_live_i`, `agg_rd_live_i`) |

: Table 5.4: The record interface nets in scoria_core

The ticket path used only by the read return ring is tied off:
`rd_alloc_ticket_o` open, `rd_iss_valid_i` 0, `rd_iss_ready_o` open,
`rd_iss_ticket_i` 0 (`:790-793`). The aggregation inputs are 0 and its
outputs open (`:762-767`).

The store and the scheduler plane are joined by the head records
(`w_wr_head`, `w_wr_head2`, `w_rd_head`, `w_rd_head2`), the lookup lanes
(`w_wr_lu`, `w_rd_lu`), the per-slot facts, the block masks, the winner
bank `w_cand_bank`, and the commit and issue handshakes (`:845-892`). The
scheduler plane's row image returns to the store for rank 0 only
(`w_bank_row_active[0]`, `w_bank_open_row[0]`, `:867-868`). Committed write
data leaves the store on `w_cm_*` to the DFI plane (`:893-897`). The merge
statistics are tied to 0 (`:612-613`).

## Combinational framing in the core

- The tCCD floor `w_t_ccd_eff` (`:546-547`) and the runtime sub-word framing
  for the active gear and burst length (`:549-564`).
- `w_dual_en`, the run-time enable of the row lane (`:570-573`).
- The command word packed for the DFI plane (`:639-646`).
- `dfi_cke_o` from the init sequencer (`:660`).
- `w_refpb_en`: per-bank refresh is selected only when `REF_CTRL.mode` is 2
  and the memory type is LPDDR3 (`:671`).
- `w_demand` for the refresh control (`:1061`).

## Restart quiesce

### Figure 5.2: Restart quiesce in scoria_core: three in-flight counters and the bank image decide when RESET# may fall

![Restart quiesce in scoria_core: three in-flight counters and the bank image decide when RESET# may fall](../assets/graphviz/32_scoria_restart_quiesce.png)

**Source:** [32_scoria_restart_quiesce.dot](../assets/graphviz/32_scoria_restart_quiesce.dot)

A run-time restart (`CTRL.init_force_restart`) makes the init sequencer
drive RESET# low. With `RESTART_QUIESCE` = 1 and `CTRL.restart_quiesce_en`
set, the sequencer first waits for `w_quiesce_done`. Figure 5.2 shows the
logic that produces it (`g_rq`, `:956-984`).

| Register | Counts up on | Counts down on | Line |
|---|---|---|---|
| `r_rd_infl` | a read issue accepted | the last beat of a read burst taken by the axi4-plane | `:968-969` |
| `r_wr_infl` | a write commit accepted | the last write-data beat taken by the DFI plane | `:970-971` |
| `r_cmd_infl` (6 bits, `:954`) | `w_ev_accept`, a command accepted at the pick | `w_cmd_v && w_cmd_rdy`, the command handed to the DFI plane | `:972-973` |
| `r_rq_en` | sampled from `restart_quiesce_en_i` on the rising edge of `init_restart_i` | | `:974-975` |

: Table 5.5: Restart-quiesce registers

`w_quiesce_done` is true when no bank of rank 0 has a row open and all three
counters are 0 (`:978-979`). When `RESTART_QUIESCE` is 0, `g_no_rq` ties the
logic off (`:980-984`).

`r_cmd_infl` exists because the quiesce precharges clear the scheduler
plane's bank image at the pick, but each command reaches the DFI plane
`CMD_DELAY` cycles later, through the command release line. Without the
counter, the bank image reads "all closed" while the precharges are still in
the release line, and RESET# could fall before they leave the controller.
The comment at `:936-950` records this. It also records what the counter
does not cover: the DFI plane's own command latency, after the hand-off,
must still be covered by the sequencer's `INIT_WAIT`.

The `restart_quiesce` and `restart_legacy_idle` cells of
`dv/tests/top/test_scoria_core_modes.py` run a restart with and without the
enable.

## Clock and reset domains

| Domain | Clock, reset | What runs on it |
|---|---|---|
| Controller | `aclk`, `aresetn` | the axi4-plane, the store, the scheduler plane, init, mode register, refresh, training, the restart-quiesce counters, the controller side of the DFI plane, the Ocelus plane |
| DFI | `dfi_clk`, `dfi_rstn` | the PHY side of the DFI plane, the static ODT stage, the write-data offset stage, the DFI pins |

: Table 5.6: Clock domains of scoria_core

With `DFI_CDC_EN` = 1 the two clocks may be unrelated and the DFI plane
builds its crossing; the static ODT enable crosses through a 3-flop
`cdc_synchronizer` (`g_odt_sync`). With `DFI_CDC_EN` = 0 the two clock ports
carry the same clock, and the ODT enable is a plain register (`g_odt_reg`)
(`:1556-1577`). The board builds `DFI_CDC_EN` 0. Both resets arrive already
synchronized from `scoria_top`. `dfi_reset_n_o` and `dfi_cke_o` are driven
by the init sequencer on `aclk`.

## Open questions

- `r_cmd_infl` is 6 bits wide by a hand-written comment (`:952-954`) sized
  for the scheduler plane's default command FIFO depth of 16 plus the
  release stage. It is not derived from the plane's parameter.
- `w_quiesce_done` and the row image to the store look at rank 0 only
  (`:867-868`, `:978`). scoria builds one rank; a multi-rank build has not
  been checked.
- `WR_B_AW_ORDER` is a parameter of the core that the core does not read.

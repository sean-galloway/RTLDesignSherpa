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

# Command scheduler macro — `mc_scheduler_plane` instantiation

**Module:** `mc_scheduler_plane` (common IP)  
**Location:** `projects/components/mem-ctrl-ip/common-ip/rtl/macro/mc_scheduler_plane.sv`  
**Category:** Plane-2 macro in `pumice_core`  
**Instance:** `u_sched_plane` (`rtl/top/pumice_core.sv:1066-1298`)  
**Child FUBs (pumice build):** `mc_xddr2_refresh_ctrl`, `mc_page_policy`, `mc_bank_timers` (`mc_bank_timer` per bank), `mc_global_timers`, `mc_row_hit_track`, `mc_cmd_arb_frfcfs`, `gaxi_fifo_sync` command FIFO. Init and the mode-register shadow are in `mc_init_plane` (`u_init_plane`, `pumice_core.sv:1024-1060`).

## Purpose

`pumice_core` instantiates the common `mc_scheduler_plane` directly, on `aclk`, between `u_store_plane` (`mc_storage_plane`) and `u_dfi_plane` (`mc_dfi_2p1_plane`). It owns the pick machinery, the bank and global timers, the DDR2/LPDDR2 refresh controller, the runtime page-policy engine, and the output command FIFO, and it emits one abstract command `{mrr, ap, col, row, bank, rank, op}` per accepted pick.

Until 2026-10-09 this was a pumice-local plane that bundled all of those functions. The Phase-2 extraction moved the pick machinery and timers into the common `mc_scheduler_plane`, and a thin `pumice_scheduler_plane` wrapper kept the DDR2/LPDDR2 children for one day. On 2026-10-11 those children moved into common-ip as the `mc_xddr2_*` FUBs and `mc_page_policy`, the common plane gained `HAS_*` selectors to compose them, and the wrapper was removed. Pumice now configures the plane purely by parameter and port wiring.

The common scheduler microarchitecture is documented in [Chapter 4 of the common MAS](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md); the family plane-stack and descriptor-seam architecture are defined in the [common HAS](../../../../../common-ip/docs/common_has/common_has_index.md).

## Children built in the pumice configuration

`pumice_core` builds the plane in its external-init mode (`HAS_INIT_SEQUENCER = 0`, `HAS_MODE_REGISTER = 0`; init lives in `u_init_plane`) and leaves the other `HAS_*` selectors at their defaults, so the plane elaborates:

| Instance | Module | Selector | Role |
|---|---|---|---|
| `u_refresh` | `mc_xddr2_refresh_ctrl` | `HAS_REFRESH_CTRL = 1` | `tREFI` down-counter, postpone/pull-in, and REFab/REFpb selection (enabled only after init). |
| `u_page_policy` | `mc_page_policy` | `HAS_PAGE_POLICY = 1` | Runtime page-policy engine producing the auto-precharge / timeout-precharge controls and the page telemetry. |
| `u_bank_timers` | `mc_bank_timers` | always | One FSM-free `mc_bank_timer` per (rank, bank). |
| `u_global_timers` | `mc_global_timers` | always | tFAW / tRRD / tWTR / tRTW / tCCD. |
| `u_hit_track` | `mc_row_hit_track` | `ROW_HIT_HELD = 1` (pumice passes `ROW_HIT_HELD && !WR_MERGE_EN`) | Row hit held per CAM slot, fed to the arbiter as `rd_sch_hit_i` / `wr_sch_hit_i`. |
| `u_arbiter` | `mc_cmd_arb_frfcfs` | `SCHED_CORE = FRFCFS` (0) | The per-entry arbiter, the A/B reference. The default is `SCHED_CORE = BANK_PICK` with `HEAD_REC_STORE = 1` (since 2026-12-08), which builds BANK_PICK (`g_bank_pick.u_bank_pick`, `mc_cmd_arb_bank`) instead ([ch02/26](../ch02_blocks/26_cmd_arb_bank.md)). |
| `u_cmd_release` | `mc_cmd_release` | always | Scheduler-to-DFI command FIFO (`CMD_FIFO_DEPTH`, default 16), the `CMD_DELAY` release and the fast read release with its re-arm (`FAST_REARM_SPAN`, `SCHED_POLICY.fast_rearm_span`; memory-controllers BUG-009). |

`HAS_CMD_HISTORY` stays 0, so the scheduler-side `mc_cmd_history_checker` (`u_cmd_history`) is not built in pumice; pumice's `CMD_HISTORY_EN` arms the DFI-wire checker inside `mc_dfi_cmd_path` instead. Init comes from outside the plane: `init_done_i` is `u_init_plane`'s `init_done_o`, `init_cmd_{valid,op,bank,row}_i` carry `u_init_plane`'s commands into the arbiter, and the plane's own `dfi_init_start_o`, `init_done_o`, `cl_o`, `cwl_o` and `bl_o` are left open (`dfi_init_complete_i = 0`). Refresh and the page policy are internal, so their override inputs are tied off: `refresh_req_i = 0`, `ap_mode_en_i = 0`, `timeout_pre_req_i = 0`, and the rest to zero.

### Head-record CAM store build and `DEMAND_PIPE`

`pumice_core` passes the head-record CAM store configuration (pumice TASK-063) to the plane: `SCHED_CORE` = `SCHED_CORE_EFF` (BANK_PICK when `HEAD_REC_STORE = 1`), `HEAD_EXACT` = `HR_EXACT`, `CAM_LOOKUP` = `HR_LOOKUP` (`'0` without the store), `DIR_ADAPT` = `HEAD_REC_STORE`, and MC-034's BANK_PICK knobs (`BANK_AP_DRAIN_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE`, `HAS_RD_PRIO`) ORed with `HEAD_REC_STORE`. The store's lookup lanes arrive on `wr_lu_i` / `rd_lu_i`, and the direction-policy ports `dir_adapt_en_i`, `dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_starve_i`, `dir_close_i`, `dir_close_excl_i` come from `SCHED_DIR_ADAPT` / `SCHED_DIR_STARVE` (their resets are the `pumice_core` port defaults: 1, 0, 4, 32, 512, 0, 0). With `HEAD_REC_STORE = 0` (the default) none of this is built or read.

`DEMAND_PIPE = 1` is a constant in `pumice_core` (round 7). On the per-entry arbiter the plane's open-row demand vector, which vetoes the page policy's idle-timeout close for a bank with queued demand for its open row, compares every entry's row against its bank's open row and OR-reduces per bank. With the per-AXI-ID return ring as the default that cone became the 75 MHz board build's worst path (+0.009 ns). `DEMAND_PIPE` registers the per-entry demand bits with their bank and ORs them a cycle later, so the veto is two cycles old instead of one, which is as good for an idle timer. The default bitstream then closed at +0.169 ns (+0.111 ns with the ring's round-7 release), and the proxy is cycle-identical on every cell. It has no effect on a BANK_PICK build, whose demand comes from the head records.

### Maintenance-slot mapping

`mc_training_plane` presents one maintenance request at a time. `pumice_core` wires it onto the plane's generic maintenance slot:

- `maint_req_i`      ← `trn_cmd_req_o` (`w_trn_req`)
- `maint_op_i`       ← `trn_cmd_op_o`
- `maint_bank_i`     ← `trn_cmd_bank_o`
- `maint_row_i`      ← `trn_cmd_row_o`
- `maint_col_i`      ← `'0`
- `maint_extra_i[0]` ← `trn_cmd_mrr_o`
- `maint_busy_i`     ← `cal_busy_o` (`w_cal_busy`)

`maint_grant_o` returns to the training plane as `trn_cmd_grant_i`, and the MRR flag comes back on `cmd_extra_o`, which `pumice_core` packs as `w_cmd_mrr`. The arbiter priority inside `mc_scheduler_plane` is init > refresh > maintenance > demand; see the [training-plane chapter](05_training_plane_macro.md) and the [training interface contracts](../ch04_apb_config/05_training_interface_contracts.md).

### Tie-offs and constants

Because pumice is a DDR2/LPDDR2 single-rank rock, several common features are disabled or tied off in `pumice_core`:

- `NUM_BG = 1` (default); `t_ccd_l_i`, `t_ccd_s_i`, `t_rrd_l_i`, `t_rrd_s_i` are tied to `8'd0`; `cmd_bg_o` is left open.
- `HAS_ZQ = 1'b0` (default): `zq_req_i` is tied to `1'b0`, `t_zqcs_i` to `16'd0`, and `stall_zq_o` / `zq_grant_o` are left open. ZQ calibration is handled by `mc_training_plane`, not the scheduler.
- `MAINT_EXTRA_WIDTH = 1` (default): the single-bit MRR flag is the only maintenance extra payload.
- `t_ccd_i` is driven from `w_t_ccd_eff`, the CSR value floored at `BURST_WORDS` (`pumice_core.sv:494-495`).
- `busy_o` is left open. `bank_row_active_o` / `bank_open_row_o` return to `mc_storage_plane` for the head records' hit flag; `cmd_accept_o`, `cmd_accept_op_o` and the `dbg_*` taps feed `mc_ocelus_plane`; the stall counters and page statistics (`stall_*_o`, `stat_*_o`) are routed out to `pumice_top`'s CSR telemetry.

## External boundaries

- **CAM schedulable-entry ports (to `mc_storage_plane`):** per-direction per-entry vectors (`*_sch_valid/bank/row/col/older/age_exceed/qos/head_rel`, plus `wr_sch_pend`), the per-bank head records, the AR / AW push `{bank, row}` for `mc_row_hit_track`, write `commit_*` and read `issue_*` handshakes.
- **Command stream out (to `mc_dfi_2p1_plane`):** `cmd_valid/ready` + `{mrr, ap, col, row, bank, rank, op}`.
- **Maintenance channel in (from `mc_training_plane`):** `maint_req` + payload + `maint_grant` back.
- **Init in (from `mc_init_plane`):** `init_done_i` and the `init_cmd_*` command injection. The mode-register shadow (`cl_o` / `cwl_o` / `bl_o`) and the DFI init handshake belong to `mc_init_plane`, not this plane.
- **Config in:** JEDEC timings, refresh/programming parameters, `page_policy_i`, `page_mode_i`, `page_tr_init_i`, and scheduler knobs — all delivered from the CSR by name.

## Pumice integration details that stay

- **Single controller clock:** the plane runs on `aclk`; the only controller-to-PHY datapath crossing is inside `mc_dfi_2p1_plane`.
- **External CAMs:** the schedulable-entry / commit / issue ports remain external; the CAMs live in `mc_storage_plane`.
- **Training priority and gating:** demand commands are blocked while `maint_busy_i` is asserted and the training request obeys the init > refresh > training > demand priority cone.

## Tests

The common `mc_scheduler_plane` owns the macro-level description of the pick machinery, bank/global timers, and command FIFO; see the [common MAS](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md). In pumice, scheduler behaviour is exercised through `pumice_core` / `pumice_top` (`dv/tests/top/`). The two scheduler-level macro tests, `test_pumice_scheduler_plane.py` and `test_pumice_sched_matrix.py`, still named the removed `pumice_scheduler_plane` wrapper; both were removed from the pumice area 2026-10-13 (pumice tests target only pumice DUTs); no common-ip replacement exists yet. The page-policy sweep the matrix carried now lives in the pumice_top pairwise covering array (`dv/tests/top/test_pumice_config_sweep.py`).

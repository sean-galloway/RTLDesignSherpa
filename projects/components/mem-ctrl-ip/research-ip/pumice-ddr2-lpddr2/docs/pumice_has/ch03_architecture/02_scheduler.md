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

# Command Scheduler

The command-scheduling plane is the common `mc_scheduler_plane` (`common-ip/rtl/macro/mc_scheduler_plane.sv`), instantiated directly by `pumice_core` as `u_sched_plane` (`rtl/top/pumice_core.sv:601`). It runs on the single controller clock (`aclk`), builds its default DDR2/LPDDR2 bring-up and policy children, and emits one abstract DRAM command stream `{op, rank, bank, row, col, ap, mrr}` into the scheduler-to-DFI command interface.

Until 2026-10-09 this block was a pumice-local plane that contained `pumice_cmd_arbiter`, `pumice_bank_timers`, and `global_timers`; the pick machinery and timing FUBs were extracted into the common core during the Phase-2 common-IP campaign, and a thin `pumice_scheduler_plane` wrapper kept the DDR2/LPDDR2 children. On 2026-10-11 those children moved into common-ip as well and the wrapper was removed. Pumice now selects its scheduler purely by parameter.

The plane does not hold the transaction queue. The schedulable-entry vectors (valid, bank, row, col, age, oldest, qos) and the commit/issue handshakes are external because the CAMs live in `mc_storage_plane`. The family plane-stack and descriptor-seam contract are in the family HAS ([Plane Stack](../../../../../common-ip/docs/common_has/ch02_architecture/01_plane_stack.md), [Descriptor Seam](../../../../../common-ip/docs/common_has/ch02_architecture/02_descriptor_seam.md)). The scheduler plane itself is documented in the family MAS ([`mc_scheduler_plane`](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md)); this chapter only describes how pumice configures and connects it, and the measured history that remains pumice-owned.

## Composition

`pumice_core` leaves the `HAS_*` child selectors at their defaults, so `mc_scheduler_plane` builds:

- `mc_xddr2_init_sequencer` (`HAS_INIT_SEQUENCER = 1`) — JEDEC MRS cold-boot init; gates traffic until done (see `05_init_power.md`).
- `mc_xddr2_mode_register` (`HAS_MODE_REGISTER = 1`) — CL / CWL / BL decode shadow, updated by init MRS writes.
- `mc_xddr2_refresh_ctrl` (`HAS_REFRESH_CTRL = 1`) — tREFI tracking + postpone/pull-in accumulator (see `04_refresh.md`).
- `mc_page_policy` (`HAS_PAGE_POLICY = 1`) — runtime auto-precharge engine.
- `mc_bank_timers`, `mc_global_timers` and one pick core — `mc_cmd_arb_bank` (BANK_PICK on the head-record CAM store, the default) or `mc_cmd_arb_frfcfs` (the per-entry arbiter, `SCHED_CORE = 0`) — the pick machinery and JEDEC timers (see "Pick core configurations" below).
- `mc_cmd_release` — the scheduler-to-DFI command FIFO, the `CMD_DELAY` release and the fast read release with its re-arm (memory-controllers BUG-009).

`HAS_CMD_HISTORY` is left at 0, so the scheduler-side `mc_cmd_history_checker` is not built in pumice; the `CMD_HISTORY_EN` knob arms the DFI-wire checker inside `mc_dfi_cmd_path` instead (Ch 3.6). Because the children are built in, `pumice_core` ties the plane's external init / refresh / page-policy override inputs off (`init_done_i = 1`, `refresh_req_i = 0`, `ap_mode_en_i = 0`, ...); they exist for products that supply their own children. The timing and scheduler CSR inputs come straight from `pumice_top`'s CSR block.

## Pick core configurations

Every pumice build schedules FR-FCFS. Two implementations are selectable (pumice TASK-063; the goal is one, BANK_PICK, using the CAM wherever it buys performance):

| Configuration | Parameters | Pick core and store | Status |
|---|---|---|---|
| Per-entry arbiter (the default until 2026-12-08) | `SCHED_CORE = 0` (`HEAD_REC_STORE` follows it to 0) | the per-entry arbiter (`mc_cmd_arb_frfcfs`) over every pooled CAM entry, with the BUG-007 / ISSUE-012 option set (`fr38`), `ROW_HIT_HELD`, `DEMAND_PIPE` | the A/B reference, selectable; 75 MHz closed at +0.111 ns with the per-ID ring (`fr38r7c`; Nexys A7, 0.2 ns clock-uncertainty budget in the XDC) |
| **Default** (the board bitstream, since 2026-12-08): head-record CAM store | `SCHED_CORE = 1`; `HEAD_REC_STORE` follows it (1), `HEAD_REC_EXACT = 0` (lagged records), `CAM_LOOKUP` = row hit, `BANK_CAM_DEPTH = 0` | BANK_PICK (`mc_cmd_arb_bank`) on the pooled CAM's head records, with the row-hit lookup lane (`CAM_LOOKUP`), the per-bank counts, MC-034's BANK_PICK knobs and the adaptive read / write switch (`DIR_ADAPT`, CSRs `SCHED_DIR_ADAPT` / `SCHED_DIR_STARVE`) | 0.995 of the per-entry arbiter over 189 board cells, every cell clean (bitstream `hrcam13`, +0.386 ns); multigen 0.997, concurrent 0.999, windows 0.960; windows mixed (0.90-0.93) and random reads open |
| Per-bank CAM store | `HEAD_REC_STORE = 1`, `BANK_CAM_DEPTH > 0` | BANK_PICK on `NUM_BANKS` CAMs of `BANK_CAM_DEPTH` entries per direction (memory-controllers MC-034), lagged records | research |

: Pumice pick core configurations

The Micro Architect made BANK_PICK on the head-record CAM store the default on 2026-12-08 (the `hrcam13` configuration with the per-ID ring). The per-entry arbiter stays intact and selectable as the A/B reference: `SCHED_CORE = 0` alone builds it, because `HEAD_REC_STORE` defaults to `SCHED_CORE == BANK_PICK`. The head records, the lookup lane and the switch are described in the common MAS ([chapter 3](../../../../../common-ip/docs/common_mas/ch03_storage_plane/01_mc_storage_plane.md), [chapter 4 section 8.3](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md)) and in the pumice MAS.

**`DEMAND_PIPE`.** `pumice_core` builds the plane with `DEMAND_PIPE = 1`: on the per-entry arbiter the open-row demand vector that vetoes the page policy's idle-timeout close takes one more register stage (per-entry demand bits with their bank, then the per-bank OR). That fan-out of the open-row image to every entry's row compare was the 75 MHz board build's worst path once the per-ID return ring was the default (+0.009 ns); with the stage it closed at +0.169 ns, cycle-identical in the proxy (round 7).

## Mapping the training channel onto the generic maintenance slot

The scheduler plane exposes one generic maintenance slot: `maint_req_i`/`maint_grant_o`, `maint_op_i`, `maint_bank_i`, `maint_row_i`, `maint_col_i`, `maint_extra_i`, `maint_busy_i`. `pumice_core` wires the `mc_training_plane` command channel onto that slot:

| Training plane signal | Scheduler maintenance slot |
|---|---|
| `trn_cmd_req_o` | `maint_req_i` |
| `trn_cmd_grant_i` | `maint_grant_o` |
| `trn_cmd_op_o` | `maint_op_i` |
| `trn_cmd_bank_o` | `maint_bank_i` |
| `trn_cmd_row_o` | `maint_row_i` |
| (tied `'0`) | `maint_col_i` |
| `trn_cmd_mrr_o` | `maint_extra_i[0]` |
| `cal_busy_o` | `maint_busy_i` |

The single-bit `mrr` flag is carried in `maint_extra_i[0]` and recovered on the command output as `cmd_extra_o`, which `pumice_core` packs into the command word as `w_cmd_mrr`. No training logic is implemented inside the scheduler plane; the slot is a request/grant pipe that `mc_training_plane` drives (see `09_training.md`).

## DDR2/LPDDR2 children and CSR surface

`mc_xddr2_init_sequencer`, `mc_xddr2_mode_register`, and `mc_xddr2_refresh_ctrl` are the DDR2/LPDDR2-generation children (`xddr2`); other family products disable them with the `HAS_*` parameters and supply their own. `mc_page_policy` is the runtime page-policy engine; it consumes the `page_mode_i`/`page_tr_init_i` CSRs and produces the auto-precharge controls consumed by `mc_cmd_arb_frfcfs`.

The static page-policy override `page_policy_i` (OPEN / CLOSE / HAPPY_HYBRID) is still accepted at the plane's top level; the arbiter honors it when the runtime engine is disabled. The `HAPPY_HYBRID` enum encoding and the standalone `page_predictor.sv` are retired; the encoding maps to the build default. The adaptive modes `adapt_time` and `adapt_access` were RETIRED 2026-09-27, TASK-014.

## Measured history preserved in the common pick machinery

Pumice does not alter the common `mc_cmd_arb_frfcfs` pick core. The following measured bug-history sentences from the merge inventory ([mc_scheduler_knobs.md](../../../../../common-ip/docs/mc_scheduler_knobs.md) §6.4) are preserved verbatim because they govern the fire-stage authority that pumice relies on:

- **pumice BUG-021**: dropping an ACT whose only obstacle was the rank-global tFAW/tRRD window regressed close-page throughput from the accepted 30.77% calibration to 28.57%; holding recovered to 30.14%.
- **ISSUE-002**: moving tFAW/tRRD to the classify mask drained the 3-stage pipeline and dropped close-page throughput from 30.77% to ~18%.

The common MAS chapter lists the remaining fire-stage invariants (scoria BUG-001, BUG-002 / tZQCS, the one-cycle blind spot, and the parked-victim PRE guard) and their line-level RTL evidence.

## v1 Scope Notes

The scheduler plane is built with `pumice_core`'s `NUM_RANKS` (default 1); multi-rank pick remains a future exercise. Write-batch watermarking is passed through the `sched_wr_high_wm_i`/`sched_wr_batch_max_i`/`sched_wr_low_wm_i` CSRs into the plane. Power-down coordination is not implemented; it is documented as a TODO in `05_init_power.md`.

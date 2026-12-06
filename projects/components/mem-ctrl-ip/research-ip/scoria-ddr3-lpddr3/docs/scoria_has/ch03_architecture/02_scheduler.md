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

The command-scheduling plane is the common `mc_scheduler_plane`
(`common-ip/rtl/macro/mc_scheduler_plane.sv`). `scoria_core` instantiates it
directly (`scoria_core.sv:927-1145`), with the DDR3 init, mode-register and
refresh blocks outside it at core level, as `gabbro_core.sv:1112-1141` does.
The old `scoria_scheduler_plane` wrapper and `scoria_page_policy` are retired.

The plane runs on `aclk` and emits one abstract command stream
`{op, rank, bank, row, col, ap, extra}` into the command FIFO toward the DFI
plane. It holds no transaction queue: the schedulable entries live in the
storage plane.

## Composition and parameters

| Parameter | Scoria | Same as | Effect |
|-------------------------|------------------------|--------------------------|-----------------------------------|
| `SCHED_CORE` | `MC_SCHED_FRFCFS` (default) or `MC_SCHED_BANK_PICK` (`scoria_core.sv:102`, `:966`) | pumice (`pumice_core.sv:66`) | which pick core is built (`mc_scheduler_plane.sv:107`) |
| `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER` | 0 (`scoria_core.sv:939-940`) | gabbro | the DDR3 init and MR shadow are external, driving the plane's init port |
| `HAS_REFRESH_CTRL` | 0 (`scoria_core.sv:941`) | gabbro | `mc_xddr3_refresh_ctrl` is external, driving `refresh_req_i` / `refresh_grant_o` |
| `HAS_PAGE_POLICY` | 1 (plane default, `mc_scheduler_plane.sv:112`) | pumice, gabbro | builds `mc_page_policy` (`mc_scheduler_plane.sv:673-712`) |
| `HAS_ZQ` | 1 (`scoria_core.sv:937`) | gabbro | exposes `zq_req_i` / `zq_grant_o` / `t_zqcs_i` (`mc_scheduler_plane.sv:269-271`) |
| `FR_RD_PRIO` | 1 (`scoria_core.sv:113`) | pumice (`pumice_core.sv:182`) | FR-FCFS read-priority direction register |
| `HAS_RD_PRIO` | `BANK_RD_PRIO`, default 0 (`scoria_core.sv:131`, `:946`) | pumice's default; gabbro sets 1 | BANK_PICK read-priority direction register; off in a default scoria BANK_PICK build |
| `DUAL_ISSUE` | 1 (`scoria_core.sv:103`) | pumice, gabbro | the row lane: an ACT / PRE to another bank in the same DFI word as a column |
| `ROW_HIT_HELD` | 1, built only with `WR_MERGE_EN = 0` (`scoria_core.sv:121`, `:963`) | pumice (`pumice_core.sv:216`) | FR-FCFS classify holds a row hit (MC-033 cut 1) |
| `RUNTIME_PICK_MODES` | 1 (`scoria_core.sv:106`) | pumice | the `SCHED_POLICY` pick knobs are live |

: Scheduler-plane parameters in scoria

The remaining FR-FCFS and auto-precharge knobs (`FR_REF_EARLY`, `FR_ANRE_LANE`,
`FR_PRE_HOLD_HIT`, `PP_OPEN_DRAIN_ARM`, `AP_*`, `PRE_EARLY`, `CLOSE_ON_DRAIN`,
`FAST_RD_RELEASE`, `FR_WR_STARVE` / `FR_WR_BURST` / `FR_DIR_IDLE`) take
pumice_core's values (`scoria_core.sv:101-133`).

## The two pick cores

**`mc_cmd_arb_frfcfs` (FR-FCFS, default).** First-ready, first-come
first-served over the CAM store's per-entry vectors: among entries whose
command is legal this cycle, row hits first, then the oldest. It is the
research core; pumice runs it on the board. It carries the read-priority
direction register (`r_dir_w`, `mc_cmd_arb_frfcfs.sv:1190`, updated at
`:1907-1959`): reads own the column bus by default, writes take it at the
write high watermark and give it back at the low watermark or after a burst
cap.

**`mc_cmd_arb_bank` (BANK_PICK, selectable).** One candidate per bank from
per-bank head records, a direction register `r_dir`
(`mc_cmd_arb_bank.sv:601`), and a fire stage built for the product clock. It
is gabbro's and granite's core. Scoria builds it on its CAM store through the
head-record adapters (Chapter 2.5), which is how an FR-FCFS result is compared
with the product core on identical storage.

Both cores issue the same command set, consume the same timer readiness and
the same page-policy vector, and arbitrate the same maintenance inputs. That
shared surface is what the DDR3 modes attach to (Chapter 3.8).

## Maintenance inputs and their priority

| Source | Port on the plane | Scoria source | Notes |
|---------------|---------------------------------------|-----------------------------------|---------------------|
| init | external init port (`HAS_INIT_SEQUENCER = 0`) | `mc_xddr3_init_sequencer` | overrides normal scheduling while `init_done` is low |
| refresh | `refresh_req_i` / `refresh_grant_o`, drain, kind, bank | `mc_xddr3_refresh_ctrl` | the core closes open banks, then REF; holds tRFC |
| ZQCS | `zq_req_i` / `zq_grant_o` / `t_zqcs_i` (`scoria_core.sv:1142-1144`) | `mc_xddr3_zq_ctrl` in the training plane | granted only with all banks idle; tZQCS blocks commands after it |
| generic maintenance slot | `maint_req_i`, `maint_grant_o`, `maint_op_i`, `maint_bank_i`, `maint_row_i`, `maint_col_i`, `maint_extra_i`, `maint_busy_i` (`mc_scheduler_plane.sv:274-281`) | tied off (`scoria_core.sv:1122-1129`, as `gabbro_core.sv:1286-1293`); the rowhammer guard, Planned (MC-040) | pumice carries its LPDDR2 training plane on this slot |
| demand | the storage plane's vectors | AXI reads and writes | |

: Command sources into the pick

Priority is init, then refresh, then maintenance, then demand. A maintenance
grant waits for a safe point (no row-affecting command in flight, tRFC
elapsed); `maint_busy_i` blocks demand while a maintenance sequence is
running, inside the cores' final safety gate
(`mc_cmd_arb_frfcfs.sv:598-608`, `mc_cmd_arb_bank.sv:1268`), never in their
pick cone.

## Fire-stage authority

The rule that keeps the scheduler correct: **a command reaches the FIFO only
if it passed the final safety gate in the cycle it fires**, and everything
that records a command (bank timers, page policy, CAM retire, telemetry) keys
off that same fire event. Pumice BUG-003 was a pick that the gate rejected
being pushed anyway; it produced illegal column commands and a second issue of
the same read. Both cores satisfy `fire == cmd_valid && cmd_ready` by
construction. Scoria BUG-001 and BUG-002 (a ZQCS racing an ACT, and tZQCS
enforcement) were found here first and are fixed in the common cores; the
common MAS chapter 4 lists the invariants with line evidence.

## Policy CSRs

Scoria carries pumice's three runtime policy axes (Chapter 5.3):
`SCHED_POLICY` (ordering mode, priority sub-mode, row and column selection,
access preference, QoS, age threshold, dual issue, fast read release),
`SCHED_WR_WM` (write high / low watermarks, batch cap), and
`PAGE_POLICY_CFG` / `PAGE_TIMEOUT_CFG` (page mode and idle timeout). All
are in the regenerated RDL, `dual_issue` and `fast_rd_release` included, and
`scoria_top` drives them by name (`scoria_top.sv:450-463`).

## Telemetry

`PAGE_STATS_*`, `SCHED_STATS_ACT` / `PRE`, `REF_STATS_*`, the `STALL_*`
counters (including scoria's `STALL_ZQ`), and `OBS_ROW_HIT[8]` are in the RDL
and fed from the plane (`scoria_top.sv:298-318`). Gabbro builds the plane with
`PP_TELEMETRY = 0` and `HAS_STALL_STATS = 0` to save area; scoria, as a
research controller, leaves both at the plane's default of 1
(`mc_scheduler_plane.sv:114`, `:122`).

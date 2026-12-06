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

# Scheduler Plane (`mc_scheduler_plane`, common-ip)

**Module:** `common-ip/rtl/macro/mc_scheduler_plane.sv` / **Instance:** `scoria_core.sv:927` (`u_sched_plane`), instantiated directly / **Status:** built

> **Owned by common-ip.** Microarchitecture:
> `common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md`.
> This page records how scoria builds and wires the plane, and the four
> interfaces the DDR3 modes of Chapter 3 attach to.

---

## Purpose

The plane picks one DRAM command per cycle (two with the row lane) from the
store's schedulable entries and the maintenance sources, enforces every JEDEC
spacing rule upstream of the DFI plane, and pushes the command into its output
FIFO. The DFI plane downstream never stalls on timing.

## Composition in scoria

| Child | Built when | In scoria |
|----------------------------|----------------------|------------------------------|
| `mc_cmd_arb_frfcfs` | `SCHED_CORE == MC_SCHED_FRFCFS` (`:1031`) | the default pick core (Chapter 2.10) |
| `mc_cmd_arb_bank` | `SCHED_CORE == MC_SCHED_BANK_PICK` (`:883`) | selectable through `SCHED_CORE` (`scoria_core.sv:966`); runs on the CAM store's head records |
| `mc_bank_timers`, `mc_global_timers` | always | per-bank and rank-global JEDEC timers (Chapter 2.9) |
| `mc_page_policy` | `HAS_PAGE_POLICY = 1` (`:673-712`) | 1, the plane default (Chapter 2.11) |
| `mc_xddr2_init_sequencer` / `_mode_register` | `HAS_INIT_SEQUENCER` / `HAS_MODE_REGISTER = 1` | 0: the DDR3 sequencer and shadow are external (`scoria_core.sv:939-940`) |
| `mc_xddr2_refresh_ctrl` | `HAS_REFRESH_CTRL = 1` (`:620`) | 0: `mc_xddr3_refresh_ctrl` is external (`scoria_core.sv:941`) |
| `gaxi_fifo_sync` command FIFO + `CMD_DELAY` token line | always | release delay so write data leads its command; `CMD_DELAY` = `CMD_DELAY_EFF` (`scoria_core.sv:936`) |
| `mc_cmd_history_checker` | `HAS_CMD_HISTORY = 1` | 0 (plane default); `CMD_HISTORY_EN` is passed (`scoria_core.sv:935`) and arms the DFI-wire checker in the command path |

: Table 2.4.1: mc_scheduler_plane children as scoria builds them

## External ports scoria drives

**Init pass-through** (`:235-240`). `init_done_i`, `init_cmd_valid_i`,
`init_cmd_op_i`, `init_cmd_bank_i`, `init_cmd_row_i` come from
`mc_xddr3_init_sequencer` (`scoria_core.sv:1038-1042`). While `init_done` is low the pick core issues the
injected commands unarbitrated; MRS data rides `init_cmd_row_i` because MR0
needs bit 10, which a 10-bit column would truncate.

**Refresh pass-through** (`:261-266`). `refresh_req_i`, `refresh_drain_i`,
`refresh_kind_i`, `refresh_bank_i` come from `mc_xddr3_refresh_ctrl`;
`refresh_grant_o` goes back (`scoria_core.sv:1043-1047`). The precharge-then-REF sequence and the tRFC
recovery counter live in the pick core.

**ZQ port** (`HAS_ZQ = 1`, `:269-271`). `zq_req_i` / `zq_grant_o` /
`t_zqcs_i` connect to `mc_xddr3_zq_ctrl` through `mc_xddr3_training_plane`
(`scoria_core.sv:1142-1144`).
Both pick cores hold every command for `tZQCS` after a granted ZQCS in their
final safety gate (scoria BUG-002, carried by the common cores).

**Maintenance slot** (`:274-281`). `maint_req_i`, `maint_grant_o`,
`maint_op_i`, `maint_bank_i`, `maint_row_i`, `maint_col_i`, `maint_extra_i`,
`maint_busy_i`. Pumice carries its LPDDR2 training channel on it; gabbro ties it
off (`gabbro_core.sv:1286-1293`) and scoria does the same
(`scoria_core.sv:1122-1129`). MC-040 is the first
DDR3 client (Chapter 3.5).

**Page-policy pass-through** (`ap_close_i`, `:175`). Used only when
`HAS_PAGE_POLICY = 0`; scoria builds the policy inside the plane and ties the
pass-through off (`scoria_core.sv:1048-1051`).

## Output command stream

`cmd_valid_o` / `cmd_ready_i`, `cmd_op_o`, rank, bank, row, `cmd_col_o`,
`cmd_ap_o`, `cmd_extra_o` (the maintenance extra bits, `:337-346`), and the
row-lane fields `cmd2_act_o`, `cmd2_pre_o`, `cmd2_bank_o`, `cmd2_row_o`
(`:350-353`) when `DUAL_ISSUE = 1`. The column payload has no burst-chop bit:
MC-037 adds it (Chapter 3.2).

## The four attachment interfaces

The DDR3 modes of Chapter 3 each attach at an interface this plane already
presents to both pick cores. Collected here so the plane page is the map. Plane lines are in
`mc_scheduler_plane.sv`; core lines are in `mc_cmd_arb_frfcfs.sv` and
`mc_cmd_arb_bank.sv` respectively.

| Mode | Interface (plane lines) | FR-FCFS consumes it as | BANK_PICK consumes it as |
|-----------|-----------------------|-------------------|--------------------------|
| MC-037 | column payload, `:337-346`; adds A12 | the entry's fields, passed through | the head record's fields, passed through |
| MC-038 | refresh port `:261-266` plus a new `ref_soon` | direction register `r_dir_w` (`:1190`, `:1907-1959`) | direction register `r_dir` (`:601`) |
| MC-039 | per-bank `ap_close`, `w_pp_ap_close` `:710` | `w_ap_bank` (`:456`) | `w_win_ap_policy`, `w_sel_ap` (`:1113`, `:1563`) |
| MC-040 | maintenance slot `:274-281` | `maint_*` ports (`:315-322`) | `maint_*` ports, `w_maint_safe` (`:330-337`, `:1268`) |

: Table 2.4.2: Scheduler-plane interfaces the DDR3 modes attach to

## FSM policy

No FSM. The plane is structure; the pick cores are priority logic and pipeline
registers; the timers are counters.

## Timing

All `aclk`. The critical cone runs from the store vectors through timer
readiness and the pick to the final safety gate and the FIFO push. The command
FIFO and the `CMD_DELAY` token line add fixed latency, no combinational depth.

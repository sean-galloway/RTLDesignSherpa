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

# The Scheduler Plane in granite, `mc_scheduler_plane`

This chapter covers `u_sched_plane`, the one `mc_scheduler_plane` that
`granite_core` instantiates. It lists every parameter granite gives the
plane, every child the plane builds (or does not build) for those
parameters, down to the leaf modules, and every CSR field that reaches the
plane. The way the shared blocks work inside is the common MAS's
([common MAS chapter 4, the scheduler plane](../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md)).
This chapter says what granite builds of them.

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`. Every file is read at commit acdf31cdd with the memory-controllers MC-058 change set applied (the documented tree, [Document information](../ch00_front_matter/00_document_info.md)). For `granite_core.sv`, `granite_top_geared.sv` and
`mc_cmd_arb_bank.sv`, which carry uncommitted edits in the working tree, the
line numbers are those of the committed file. Three files are
outside `mem-ctrl-ip` and are cited from the repository root:
`rtl/amba/gaxi/gaxi_fifo_sync.sv`, `rtl/common/counter_bin.sv` and
`rtl/common/fifo_control.sv`.

Short path names used in this chapter:

- GC = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv`
- GT = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv`
- GP = `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv`
- RDL = `perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`

## Purpose in granite

The scheduler plane turns the storage plane's per-bank head records into
DRAM commands. It sends at most one main command per MC cycle into an
in-order command FIFO, and that FIFO feeds the DFI plane (SP:1860-1947).
With the row lane built and enabled, the same command word can also carry one
demand ACT or PRE to a different bank (SP:1883-1892, AB:83-115).

granite builds the BANK_PICK pick core, `mc_cmd_arb_bank`. `SCHED_CORE`
defaults to `MC_SCHED_BANK_PICK` (GC:48), granite_top_geared does not
override it (GT:500-547), and the plane elaborates `g_bank_pick`
(SP:1511-1679). The FR-FCFS core `mc_cmd_arb_frfcfs` is not built. The pick
reads the per-bank head records `{head, head2}` for each direction from
`mc_bank_fifo_store` (GC:1183-1184, GC:1197-1198). The FIFO store requires
BANK_PICK and refuses to elaborate otherwise (GC:749-751).

The row lane (DUAL_ISSUE) is built: `DUAL_ISSUE = 1` (GC:80). It runs only
when the effective enable `w_dual_en` is true. That needs the build, the CSR
`SCHED_POLICY.dual_issue`, DDR2 memtype, a `row_phase` different from both
`rd_phase` and `wr_phase`, and one column command per DFI word (GC:426-429).
Inside the core the lane fires only beside a main-lane column (AB:2083-2092).

The plane runs in external-init mode. `HAS_INIT_SEQUENCER = 0` and
`HAS_MODE_REGISTER = 0` (GC:1075-1076). `u_init_plane` owns the JEDEC init
sequence and injects its commands through `init_cmd_*_i` (GC:1160-1164).
The plane passes them straight to the core (SP:761-774). `init_done_i` gates
all demand (AB:1975-1976).

Maintenance has priority over demand. The core forms one override command
each cycle, in this order (AB:1758-1817):

1. Init commands, while `init_done_i` is low (AB:1764-1777).
2. Refresh: the drain PREs that close open banks, then REF once every bank
   is ACT-ready (AB:1778-1800). granite builds REFab only (section 8.3.6).
3. ZQCS, which is not built (`HAS_ZQ = 0`, GC:1072, so the AB:1801 branch is
   constant false).
4. Generic maintenance from the training plane (LPDDR2 ZQ MRW and the DQ
   calibration MRR): the drain PREs first (AB:1804-1809), then the command
   itself once every bank is idle and the column spacing has run out
   (AB:1810-1816).

When an override is valid, the fire stage serves it instead of the demand
winner. The page policy's idle-timeout PRE fires only when neither the
override nor a demand command fires (AB:2065-2081).

## Instance parameters

The plane is instantiated as `u_sched_plane` at GC:1052-1263. The full
instance path from the top is `u_core.u_sched_plane` (GT:548). Table 8.1
lists every parameter granite_core passes. Table 8.2 lists every parameter
that granite leaves at the plane's default. The values are granite's build
defaults; granite_top_geared passes through only the geometry and the
granite_core knobs it names (GT:500-547).

| Parameter | granite value | Source (GC line) | Meaning |
|---|---|---|---|
| `HAS_PAGE_POLICY` | 1 | GC:1053 (GC:95) | Build `mc_page_policy` (SP:861-916) |
| `PP_TIMEOUT_CLOSE` | 1 | GC:1054 (GC:108) | Page policy idle-timeout close built (SP:867) |
| `PP_TELEMETRY` | 0 | GC:1055 | Page-policy stat counters not built; granite wires no `*_STATS` CSRs |
| `BANK_TW` | 5 | GC:1056 (GC:109) | Per-bank timer width; a CSR value above 31 arms the out-of-range guard (SP:963) |
| `BANK_EVT_REG` | 1 | GC:1057 (GC:110) | Bank timer counters load one register after the fire strobe (SP:964) |
| `HAS_STALL_STATS` | 0 | GC:1058 | The core's eight stall counters read 0 (AB:2808-2825) |
| `NUM_RANKS` | 1 | GC:1059 (GC:31) | One rank |
| `NUM_BANKS` | 8 | GC:1060 (GC:32) | Eight banks, 16 pairs |
| `ROW_WIDTH` | 14 | GC:1061 (GC:33) | Row address width |
| `COL_WIDTH` | 10 | GC:1062 (GC:34) | Column address width |
| `AXI_ID_WIDTH` | 8 (`IW`) | GC:1063 (GC:29, GC:162) | AXI ID width (streak cap only; not built) |
| `NUM_ENTRIES` | 16 | GC:1064 (GC:39, GP:33 `GRANITE_SEAM_N`) | Store slots per direction; sets the commit / issue slot width |
| `AGE_WIDTH` | 16 | GC:1065 (GC:42) | Passed; not read by the BANK_PICK path |
| `CMD_DELAY` | `CMD_DELAY_EFF` = 5 + 2 x `BURST_WORDS` when `CMD_DELAY` is 0 (the default) | GC:1066 (GC:321, GC:41) | Command release delay, pick to DFI, so a write's data leads its command. 13 at the DV default geometry (`DFI_RATE` 2, BL8, beat = device width, so `BURST_WORDS` 4, GC:152-154) |
| `FAST_RD_RELEASE` | 1 | GC:1067 (GP:69) | Build the zero-delay release while no write is in the line |
| `FAST_REARM_SPAN` | 1 | GC:1068 (GC:49, GP:74) | Build the span re-arm of the fast release |
| `DIR_OWNS_ROWS` | 1 | GC:1069 (GP:118) | The direction holding the bus may close the other direction's row until the batch cap (AB:222-245, AB:945-948) |
| `DIR_HOLD_IDLE` | 8 | GC:1070 (GP:119) | Direction register holds up to 8 idle cycles while it has a queued head (AB:1321-1324) |
| `HAS_RD_PRIO` | 1 | GC:1071 (GP:125) | Build the read-priority direction mode; selected at run time by `SCHED_POLICY.dir_mode` (AB:2346-2375) |
| `HAS_ZQ` | 0 | GC:1072 | No ZQCS port; the tZQCS counter never loads (AB:866-879) |
| `HAS_INIT_SEQUENCER` | 0 | GC:1075 | External init: pass-through from `u_init_plane` (SP:761-774) |
| `HAS_MODE_REGISTER` | 0 | GC:1076 | No MR shadow here; `cl_o`, `cwl_o`, `bl_o` read 0 (SP:801-805) |
| `MAINT_EXTRA_WIDTH` | 1 | GC:1077 | One sideband bit with a maintenance command (the MRR flag, GC:1233, GC:1244) |
| `CLOSE_ON_DRAIN` | 1 | GC:1078 | Exact close-on-drain auto-precharge (AB:80-81, AB:2211) |
| `BANK_AP_SIBLING_HOLD` | 1 (`GRANITE_AP_SIBLING_HOLD`) | GC:1079 (GP:133) | Close-page AP withheld while a same-row entry is live behind the column in either direction (AB:187-194) |
| `DUAL_ISSUE` | 1 | GC:1080 (GC:80) | Row lane built |
| `SCHED_CORE` | `MC_SCHED_BANK_PICK` (1) | GC:1081 (GC:48, `common-ip/rtl/includes/mc_common_pkg.sv:137`) | BANK_PICK pick core |
| `HAS_CMD_HISTORY` | 0 | GC:1082 | No command-history scoreboard |
| `REF_HAS_POSTPONE` | 0 | GC:1083 | Refresh postpone credit not built (strict) |
| `REF_HAS_PULLIN` | 0 | GC:1084 | Refresh pull-in credit not built |
| `REF_HAS_REFPB` | 0 | GC:1085 | REFab only |
| `REF_HAS_DRAIN_BURST` | 0 | GC:1086 | No refresh drain-burst counter |
| `GATED_ROW` | 0 (`STORE_BACKEND == 2`, and `STORE_BACKEND` is 1) | GC:1087 (GC:61) | Records' `gated` bit not read |
| `LANE_AGED` | 0 | GC:1088 (GC:98-102) | The row lane's tie-break ignores the store's age (MC-058; section "Order across bank queues") |
| `PRE_COURTESY_AGED` | 0 | GC:1089 (GC:103-107) | An aged candidate does not lift the precharge courtesy (MC-058) |

: Table 8.1: Parameters granite_core passes to `u_sched_plane`

The parameters granite does not pass take the plane's defaults. The effect
column describes what that default means for granite.

| Parameter | Default | Default at | Effect in granite |
|---|---|---|---|
| `CMD_HISTORY_EN`, `HIST_T_*` | 0, 0..8 | SP:29-37 | No history checker (SP:1972) |
| `NUM_BG` | 1 | SP:39 | No bank-group L/S pairs (SP:1008) |
| `CMD_FIFO_DEPTH` | 16 | SP:45 | Depth of the command FIFO in `mc_cmd_release` |
| `BANK_AP_DRAIN_ARMED` | 0 | SP:60 | No predictor-armed AP under the runtime policy |
| `BANK_DRAIN_CLOSE_ARMED` | 0 | SP:61 | Close-on-drain in mode 0 is not gated by the predictor |
| `BANK_ROW_FIRE_STALE` | 0 | SP:63 | Main-lane row command not held stale the extra cycle |
| `PREPICK_AP_LAST`, `AP_NEXT_ROW_EARLY`, `AP_GUARD_SAME_ROW` | 1, 0, 0 | SP:64-66 | FR-FCFS only; inert |
| `PRE_EARLY` .. `FR_DIR_IDLE`, `FR_FAST_CLASSIFY` | 0 / 512 / 128 / 32 | SP:83-97 | FR-FCFS only; inert. `FR_*` also seed the knob latch, which granite does not build |
| `PP_OPEN_DRAIN_ARM` | 0 | SP:92 | The drain-close predictor arms in the timer modes only |
| `ROW_HIT_HELD` | 0 | SP:98 | `mc_row_hit_track` not built (it is FR-FCFS only anyway, SP:607) |
| `RUNTIME_PICK_MODES` | 1 | SP:111 | Passed only to the FR-FCFS core (SP:1717); inert |
| `HAS_REFRESH_CTRL` | 1 | SP:119 | The plane's own `mc_xddr2_refresh_ctrl` is built |
| `RESTART_QUIESCE` | 0 | SP:139 | No close-all on a runtime init restart; demand still waits for `init_done_i` (AB:1969-1976) |
| `RUNTIME_POLICY_KNOBS` | 0 | SP:148 | Policy knobs are the parameters; `knobs_i` unread (SP:1141-1147) |
| `HAS_STREAK_CAP`, `STREAK_COL_N` | 0, 2048 | SP:165, SP:173 | No row-hit streak cap; records pass straight through (SP:1492-1509) |
| `HEAD_EXACT` | 0 | SP:185 | Records lag the store by one cycle; the core's `EXACT_REC` = `HEAD_EXACT` or `GATED_ROW` = 0 (SP:1533), so the pop shadow is built |
| `CAM_LOOKUP` | `'0` | SP:186 | No CAM lookup lanes |
| `DIR_ADAPT` | 0 | SP:190 | No adaptive switch; the `dir_*` thresholds are unread (AB:2475-2481) |
| `REC_LOCK` | 0 | SP:199 | No record lock |
| `DEMAND_PIPE` | 0 | SP:217 | FR-FCFS demand vector only; inert |

: Table 8.2: Plane parameters granite leaves at their defaults

`FIXED_TIMINGS`, `HEAD2_EN` and `STORE_BACKEND` are granite_core
parameters, not plane parameters. `FIXED_TIMINGS` (GC:141, default 0)
selects what the plane's `t_*_i` inputs carry (section 8.5). `HEAD2_EN`
(GC:82, default 1) is a FIFO-store parameter: with it at 1 the store
presents a real `head2` record, which the pop shadow and the sibling hold
read (section 8.4).

## Child instances

### Hierarchy

Table 8.3 lists every instance inside `u_sched_plane` at granite's
parameters, down to the leaf modules. Paths are relative to
`u_core.u_sched_plane`.

| Instance path | Module | File | Built in granite |
|---|---|---|---|
| `g_hit_track.u_hit_track` | `mc_row_hit_track` | `common-ip/rtl/fub/mc_row_hit_track.sv` | No: needs `ROW_HIT_HELD` and FR-FCFS (SP:607-609) |
| `g_init.u_init` | `mc_xddr2_init_sequencer` | `common-ip/rtl/fub/mc_xddr2_init_sequencer.sv` | No: `HAS_INIT_SEQUENCER = 0` (SP:720) |
| `g_mode_reg.u_mode_reg` | `mc_xddr2_mode_register` | `common-ip/rtl/fub/mc_xddr2_mode_register.sv` | No: `HAS_MODE_REGISTER = 0` (SP:778) |
| `g_refresh.u_refresh` | `mc_xddr2_refresh_ctrl` | `common-ip/rtl/fub/mc_xddr2_refresh_ctrl.sv` | Yes: `HAS_REFRESH_CTRL = 1` (SP:809) |
| `g_page_policy.u_page_policy` | `mc_page_policy` | `common-ip/rtl/fub/mc_page_policy.sv` | Yes: `HAS_PAGE_POLICY = 1` (SP:862) |
| `u_bank_timers` | `mc_bank_timers` | `common-ip/rtl/fub/mc_bank_timers.sv` | Yes, always (SP:958) |
| `u_bank_timers.g_rank[0].g_bank[0..7].u_bt` | `mc_bank_timer` (x8) | `common-ip/rtl/fub/mc_bank_timer.sv` | Yes (mc_bank_timers.sv:179-187) |
| `u_bank_timers.g_ovf_guard` | (logic in `mc_bank_timers`) | `common-ip/rtl/fub/mc_bank_timers.sv` | Yes: `TW = 5 < 8` (mc_bank_timers.sv:263) |
| `u_global_timers` | `mc_global_timers` | `common-ip/rtl/fub/mc_global_timers.sv` | Yes, always (SP:1012); `g_no_ls_pairs` (mc_global_timers.sv:395) |
| `g_streak_cap.u_blk_mask` | `mc_sched_blk_mask` | `common-ip/rtl/fub/mc_sched_blk_mask.sv` | No: `HAS_STREAK_CAP = 0` (SP:1152) |
| `g_bank_pick.u_bank_pick` | `mc_cmd_arb_bank` | `common-ip/rtl/fub/mc_cmd_arb_bank.sv` | Yes: BANK_PICK (SP:1511) |
| `g_bank_pick.u_bank_pick.g_lane2.u_row_lane` | `mc_row_lane` | `common-ip/rtl/fub/mc_row_lane.sv` | Yes: `DUAL_ISSUE = 1` (AB:2106-2110) |
| `g_arbiter.u_arbiter` | `mc_cmd_arb_frfcfs` | `common-ip/rtl/fub/mc_cmd_arb_frfcfs.sv` | No: `SCHED_CORE` is BANK_PICK (SP:1680, SP:1689-1720) |
| `u_cmd_release` | `mc_cmd_release` | `common-ip/rtl/fub/mc_cmd_release.sv` | Yes, always (SP:1910) |
| `u_cmd_release.u_cmd_fifo` | `gaxi_fifo_sync` | `rtl/amba/gaxi/gaxi_fifo_sync.sv` (repo root) | Yes (mc_cmd_release.sv:72) |
| `u_cmd_release.u_cmd_fifo.write_pointer_inst`, `.read_pointer_inst` | `counter_bin` (x2) | `rtl/common/counter_bin.sv` (repo root) | Yes (`rtl/amba/gaxi/gaxi_fifo_sync.sv:83-105`) |
| `u_cmd_release.u_cmd_fifo.fifo_control_inst` | `fifo_control` | `rtl/common/fifo_control.sv` (repo root) | Yes (`rtl/amba/gaxi/gaxi_fifo_sync.sv:111-117`) |
| `g_cmd_history.u_cmd_history` | `mc_cmd_history_checker` | `common-ip/rtl/fub/mc_cmd_history_checker.sv` | No: `HAS_CMD_HISTORY = 0` (SP:1972) |

: Table 8.3: Every instance in granite's scheduler plane

`mc_cmd_arb_bank`, `mc_row_lane`, `mc_bank_timer`, `mc_global_timers`,
`mc_page_policy`, `mc_xddr2_refresh_ctrl`, `counter_bin` and `fifo_control`
have no child instances. The plane also contains logic that is not a child
module: the demand vector (SP:648-656), the `rd_ret_busy_i` synchronizer
(SP:1061-1072), the knob-latch tie-off (SP:1141-1147), the streak-cap
pass-through (SP:1492-1509), the command-word pack (SP:1860-1892) and the
output unpack and event taps (SP:1944-1969).

### `mc_cmd_arb_bank`, the pick core

What it does in granite: each cycle it classifies the candidate of each of
the 16 (bank, direction) pairs as COL, PRE or ACT. It picks one winner with
a round-robin search and class alternation, under the direction register.
It fires the winner when the live timers allow, or fires a maintenance
override in its place (AB:14-53). On a column fire it tells the store to
commit (writes) or issue (reads) the record's slot (AB:2255-2258). The full
mechanism is in common MAS chapter 4, sections 8 and 8.3.

Instance: `g_bank_pick.u_bank_pick` (SP:1512-1540). Parameters as granite
builds it: `NUM_RANKS` 1, `NUM_BANKS` 8, `ROW_WIDTH` 14, `COL_WIDTH` 10,
`NUM_ENTRIES` 16, `HAS_ZQ` 0, `AP_DRAIN_ARMED` 0, `DRAIN_CLOSE_ARMED` 0,
`AP_SIBLING_HOLD` 1, `ROW_FIRE_STALE` 0, `CLOSE_ON_DRAIN` 1,
`MAINT_EXTRA_WIDTH` 1, `LA` 2 (`BANK_LA_EFF`, SP:957), `HAS_STALL_STATS` 0,
`DIR_OWNS_ROWS` 1, `DIR_HOLD_IDLE` 8, `HAS_RD_PRIO` 1, `DUAL_ISSUE` 1,
`RESTART_QUIESCE` 0, `RUNTIME_POLICY_KNOBS` 0, `EXACT_REC` 0, `CAM_LOOKUP`
'0, `DIR_ADAPT` 0, `REC_LOCK` 0, `GATED_ROW` 0, `LANE_AGED` 0, `PRE_COURTESY_AGED` 0 (SP:1513-1539).
`REF_WAIT_RD_RETURN` is not passed and stays 0 (AB:213).

Generate branches at these values: `g_no_rec_x` (AB:731-737), `g_no_zq`
(AB:879), `g_lane2_pick` / `g_lane2` / `g_lane2_out` (AB:1644, AB:2106,
AB:2180), `g_ovr_now` (AB:1910-1918), `g_rd_prio` (AB:2346), `g_no_dir_adapt`
(AB:2475), `g_no_rec_lock` (AB:2656) and `g_no_stall_stats` (AB:2825).

Inputs from CSRs (through the plane): `page_policy_i`, `dual_issue_en_i`
(already gated by GC:426-429), the page policy's outputs, the timing CSRs
`t_rfc_i`, `t_ccd_i`, `t_rcd_i`, `t_rp_i`, `t_wr_i`, `t_rtp_i` and
`ref_trfc_pb_i`, `sched_wr_batch_max_i` as `dir_batch_max_i`, and
`sched_rd_prio_en_i`, `sched_wr_starve_i` and `sched_wr_burst_i`
(SP:1543-1643). With `RUNTIME_POLICY_KNOBS = 0` the last three pass
straight through (SP:1142-1144). The `dir_t_rtw_i` and `dir_t_wtr_i` ports
are wired to `t_rtw_i` and `t_wtr_i` (SP:1570-1571), but only `DIR_ADAPT`
reads them, so they are inert in granite.

### `mc_row_lane`, the DUAL_ISSUE row lane

What it does in granite: from the core's registered requests it picks one
demand ACT or PRE whose bank has no column pending. ACT goes before PRE,
then the age tie-break, then the rotor. It holds the pick in a register and
fires it beside a main-lane column fire, never to the main winner's bank
(`common-ip/rtl/fub/mc_row_lane.sv:14-31`, AB:2096-2105). The lane's ACT row
comes from the same slot lookup as the main lane's (AB:2179-2186). The
lane's fire feeds the bank timers' second event set (SP:988-991) and the
global timers' ACT strobe (SP:1036-1037).

Instance: `g_bank_pick.u_bank_pick.g_lane2.u_row_lane` (AB:2107-2146).
Parameters: `NUM_BANKS` 8, `ACT_SAME_DIR` 0, so an ACT may be in either
direction. This is the bank core's measured choice
(`common-ip/rtl/fub/mc_row_lane.sv:40-48`). Its runtime enable is
`w_dual = DUAL_ISSUE && dual_issue_en_i` (AB:1055). The PRE rides only in
the direction that holds the bus (`ride_wr_i = r_dir`, AB:2117). CSR inputs:
`SCHED_POLICY.dual_issue` together with the `DFI_PHASE` and memtype gate in
granite_core (GC:426-429, GT:612-613).

### `mc_bank_timers` and `mc_bank_timer`

What it does in granite: one `mc_bank_timer` per bank keeps the bank's open
row and its tRCD, tRAS, tRC, tRP and tRTP/tWR (preblk) countdown timers.
It also keeps the auto-precharge pending bit, which closes the row
internally and loads the AP-path tRP (mc_bank_timer.sv:19-28,
mc_bank_timer.sv:229). It drives `safe_act`, `safe_rd/wr` and `safe_pre`
live (mc_bank_timer.sv:330-335), plus a lookahead twin for each, `LA`
cycles early (mc_bank_timer.sv:424-427). The core reads the lookahead at
decode and the live bits at fire (AB:925-972, AB:1998-2006).

Instance: `u_bank_timers` (SP:958-1006). Parameters: `NUM_RANKS` 1,
`NUM_BANKS` 8, `ROW_WIDTH` 14, `BANK_LA` 2, `BANK_LA_AP` 1 (BANK_PICK,
SP:962), `TW` 5, `EVT_REG` 1. Each `u_bt` therefore builds `SET_LAG = 1` and
`ZF_REG = 1` (mc_bank_timers.sv:186-187). `TW = 5 < 8` builds `g_ovf_guard`.
If any of the eight bank-timing CSRs exceeds 31, the guard holds every bank
not-ready for twice the largest value after each command
(mc_bank_timers.sv:263-326). A large CSR is therefore enforced long, never
short.

CSR inputs: `t_rcd_i`, `t_rp_i`, `t_ras_i`, `t_rc_i`, `t_wr_i`, `t_rtp_i`,
`t_rp_ap_rd_i` and `t_rp_ap_wr_i` (SP:968-975). Events come from the core's
`evt_*` strobes (SP:976-983) and the row lane's `a2_*` (SP:984-987).

### `mc_global_timers`

What it does in granite: the cross-bank windows. tFAW is a four-slot
sliding window per rank, tRRD a countdown per rank, and tWTR, tRTW and tCCD
are single global countdowns (mc_global_timers.sv:7-32,
mc_global_timers.sv:281-289). A programmed N is enforced as exactly N MC
cycles (mc_global_timers.sv:13-25). An ACT from the row lane counts toward
tFAW and tRRD (SP:1035-1037).

Instance: `u_global_timers` (SP:1012-1053). Parameters: `NUM_RANKS` 1,
`NUM_BANKS` 8, `NUM_BG` 1, `BGW` 1, `HAS_LS_PAIRS` 0 (SP:1008, SP:1012-1017).
The BANK_PICK core uses `tfaw_ok`, `trrd_ok`, `twtr_ok` and `trtw_ok`
(SP:1625-1628). The global `tccd_window_ok` output is computed but not read:
it is in the BANK_PICK branch's unused list (SP:1672). The core enforces
tCCD with its own forward counter (section 8.5). CSR inputs: `t_faw_i`,
`t_rrd_i`, `t_wtr_i`, `t_rtw_i` and `t_ccd_i` (SP:1021-1025). The four L/S
pair inputs are tied to 0 by granite_core (GC:1130-1133).

### `mc_xddr2_refresh_ctrl`

What it does in granite: a tREFI countdown that adds one pending refresh
each time it expires, up to 8 (mc_xddr2_refresh_ctrl.sv:184-222). While a
refresh is pending the request to the core stays high
(mc_xddr2_refresh_ctrl.sv:366-377). It is enabled by `init_done`
(SP:825). The core's grant takes one pending refresh off.

Instance: `g_refresh.u_refresh` (SP:810-848). Parameters: `NUM_BANKS` 8 and
`HAS_POSTPONE`, `HAS_PULLIN`, `HAS_REFPB` and `HAS_DRAIN_BURST` all 0
(GC:1083-1086). Branches built: `g_refpb_off`, `g_post_off`, `g_pull_off`,
`g_grant_early_off`, `g_drain_off`, `g_rotor_off` and `g_idle_off`. So
granite has REFab only, a strict request (no postpone under demand), no
pull-in, and no drain-burst window: `refresh_drain_active_o` is constant 0
(mc_xddr2_refresh_ctrl.sv:134-345).

CSR inputs: `t_refi_i` (`TIMINGS_RFC_REFI.tREFI`) and `refi_reload_i` (a
top-level pin, GT:137, GT:590). The `refresh_burst_i` input
(`PHY_TIMING.refresh_burst`, GT:592) is unused under `g_drain_off`
(mc_xddr2_refresh_ctrl.sv:265-271). `ref_trefi_pb_i` is tied 0 at the top
(GT:595). `ref_postpone_i`, `ref_pullin_i` and `ref_mode_i` are tied 0 by
granite_core (GC:1138-1140).

### `mc_page_policy`

What it does in granite: it decodes `PAGE_POLICY_CFG.policy_mode` into the
core's auto-precharge controls. It keeps the per-bank drain-close history
(`drain_close_ok_o`) and runs the per-bank idle timers that raise the
background timeout PRE request (mc_page_policy.sv:11-37,
mc_page_policy.sv:271-297). Queued demand for a bank's open row vetoes that
bank's timeout close. The BANK_PICK demand comes from the head records'
`hit` bits (SP:648-656), registered once (SP:643-647).

| `policy_mode` | `ap_mode_en_o` | `ap_close_o` | `ap_conflict_only_o` | Idle timeout |
|---|---|---|---|---|
| 0 build default | 0 | 0 | 0 | off |
| 1 static_open | 1 | 0 | 0 | off |
| 2 static_close | 1 | all 1 | 0 | off |
| 3 fixed_open | 1 | 0 | 0 | on |
| 4 hybrid (reset) | 0 | 0 | 1 | on |

: Table 8.4: Page-policy outputs per mode (mc_page_policy.sv:196-236, mc_page_policy.sv:271-297)

Instance: `g_page_policy.u_page_policy` (SP:863-916). Parameters:
`NUM_RANKS` 1, `NUM_BANKS` 8, `ROW_WIDTH` 14, `HAS_TIMEOUT_CLOSE` 1,
`HAS_TELEMETRY` 0, `OPEN_DRAIN_ARM` 0, `RUNTIME_OPEN_DRAIN_ARM` 0 and
`PRED_CMD_REG` 1 (BANK_PICK, SP:874). `DRAIN_ARM_MAX_COLS` stays at 8
(mc_page_policy.sv:59). It watches the fire-side command stream
(`a_cmd_valid && a_cmd_ready`) and the row lane (SP:885-896). CSR inputs:
`policy_mode_i` = `PAGE_POLICY_CFG.policy_mode` and `tr_init_i` =
`PAGE_TIMEOUT_CFG.tr_init` (GT:555-556). Its `stat_*` outputs read 0 and
are left open (GC:1109-1116).

### `mc_cmd_release` and its FIFO

What it does in granite: this is the in-order command FIFO between the pick
and the DFI command path. It holds each command `CMD_DELAY` cycles so a
write's data reaches the DFI first, using a token per command
(mc_cmd_release.sv:82-108). `FAST_RD_RELEASE` lets commands bypass the
delay while no write is in the line. It enters that mode only after the
line has idled for `CMD_DELAY` plus the largest programmed spacing, and a
serial scan over the timing CSRs computes that spacing
(mc_cmd_release.sv:89-104, mc_cmd_release.sv:128-160). `FAST_REARM_SPAN`
re-arms the bypass once every spacing an earlier delayed command started has
expired (mc_cmd_release.sv:236, GP:70-74). `hold_i` (the LPDDR2 ZQ hold)
keeps the line quiet.

Instance: `u_cmd_release` (SP:1910-1942). Parameters: `CMD_W` = 55 at the
default geometry, `CMD_FIFO_DEPTH` 16, `CMD_DELAY` = `CMD_DELAY_EFF`,
`FAST_RD_RELEASE` 1, `FAST_REARM_SPAN` 1. `CMD_W` is the 5-bit op + RKW 1 +
BKW 3 + BGW 1 + row 14 + col 10 + AP 1 + extra 1 = 36 bits, plus the row
lane's act, pre, bank and row = 19 bits (SP:1867-1869,
`common-ip/rtl/includes/mc_common_pkg.sv:59-78`). Branches built:
`g_cmd_delay`, `g_fast`, `g_span` and `g_tok_bal`.

Leaves: `u_cmd_fifo`, a `gaxi_fifo_sync` with `DATA_WIDTH` = `CMD_W` and
`DEPTH` 16 (mc_cmd_release.sv:72). `MEM_STYLE` and `REGISTERED` stay at
their defaults (FIFO_AUTO, 0), so the FIFO builds `gen_auto` / `g_mux`, a
flop array with a combinational read (`rtl/amba/gaxi/gaxi_fifo_sync.sv:27-30`,
`rtl/amba/gaxi/gaxi_fifo_sync.sv:193-210`). Inside it are two `counter_bin`
pointers and one `fifo_control`.

CSR inputs: `fast_rd_en_i` and `fast_rearm_span_i` are tied 1 (GC:1096-1097).
The scan reads all the timing CSRs (SP:1935-1941). `t_rfc_pb_i` and
`t_zqcs_i` are 0 in granite (GT:596, GC:1262).

### Children granite does not build

- `mc_cmd_arb_frfcfs` (SP:1689): the research FR-FCFS core. It is not built
  because `SCHED_CORE` is BANK_PICK. Its parameters (`PRE_EARLY` ..
  `FR_FAST_CLASSIFY`, `ROW_HIT_HELD`, `RUNTIME_PICK_MODES`) are inert in
  granite.
- `mc_row_hit_track` (SP:610): FR-FCFS only (SP:607).
- `mc_xddr2_init_sequencer` (SP:721) and `mc_xddr2_mode_register` (SP:779):
  granite's init is in `u_init_plane` (GC:1073-1076).
- `mc_sched_blk_mask` (SP:1481): needs `HAS_STREAK_CAP`.
- `mc_cmd_history_checker` (SP:1973): needs `HAS_CMD_HISTORY` and
  `CMD_HISTORY_EN`.
- The knob latch `g_knob_latch` (SP:1087): needs `RUNTIME_POLICY_KNOBS`.

## The pick in granite

### Pairs, head and head2

A pair is p = 2 x bank + dir, with dir 0 for reads and 1 for writes
(AB:20). Pair 2b takes `rd_head_i[b]` and `rd_head2_i[b]`; pair 2b+1 takes
`wr_head_i[b]` and `wr_head2_i[b]` (AB:638-646). The candidate of a pair is
its head record, or its `head2` record in the one cycle after that pair's
column fired (AB:647-648). With `CAM_LOOKUP` '0 there is no lookup-lane
override (AB:636, AB:657). The record's `hit` is classified by the store
against the scheduler's registered row image, so it is one cycle stale
(AB:672-676, `common-ip/rtl/fub/mc_bank_fifo_store.sv:1464`,
`common-ip/rtl/fub/mc_bank_fifo_store.sv:1498`). The command's row and
column are looked up by the record's slot from the store's slot fields, not
read from the record (AB:430-439, AB:2233-2240).

### The pop shadow

The records lag the store by one cycle (`EXACT_REC = 0`). In the cycle
after a column fires, the pair's head record still shows the popped entry.
The fire stage therefore remembers that pair, one-hot in `r_shadow`, and
serves it from `head2` for that cycle (AB:56-64, AB:625-630). The register
loads on every column fire (AB:2764-2766). This is what sustains one column
per cycle on a single bank. The fire stage re-checks the candidate's hit
for the same reason: the entry it fires may be two pops past the one the
decode classified (AB:59-62). `cand_second_o` exports the shadow bit to
the store with the candidate's coordinates (AB:2259-2262).

### Decode, arbiter and fire

Decode (AB:912-990) registers, per pair, a request and a class:

- **COL**: a row hit whose bank's lookahead `rdwr` is ready (AB:926-940).
- **PRE**: a miss on an open row whose lookahead `pre` is ready, under the
  precharge courtesy below (AB:941-949).
- **ACT**: a closed bank, or an auto-precharging row whose self-close plus
  tRP lands within the pipe, with no tRFC or maintenance block
  (AB:950-972).

A pair whose bank is under a refresh or tRFC demand block requests nothing
(AB:924-925).

The arbiter (AB:1001-1439) alternates classes: after a row command it
prefers columns, after a column it prefers row commands (AB:1400-1437).
Within a class it takes the next-op hint first, then the current direction's
columns, then any column the direction register allows. It searches
round-robin from past the effective winner's pair, with the age flag as the
tie-break (AB:1122-1138, AB:1417-1420). A row command that can ride the row
lane does not take the main slot (AB:1421-1424). Write-column requests need
the store's `wr_commit_ready_now_i` (AB:1150-1152), and read-column requests
need `rd_issue_ready_i` (AB:1295-1296).

The fire stage (AB:1965-2081) re-checks the winner against the live state:

- For a column: the record is still valid and still a hit, the write sink
  has room, the bank is live `rdwr`-ready, the forward tCCD counter is 0,
  and the turnaround is clear: `trtw_ok` and no read fired last cycle for a
  write, `twtr_ok` and no write fired last cycle for a read (AB:1981-2000).
- For an ACT: the bank is closed, live ACT-ready, and `tfaw_ok` and
  `trrd_ok` are both true (AB:2001-2003).
- For a PRE: the row is open, the candidate is not a hit, and the bank is
  live PRE-ready (AB:2004-2006).

A winner that misses only on a timer that opens within the pipe holds.
Otherwise it is released and the decode re-presents it (AB:2022-2042).

### Order across bank queues

Within one bank queue, requests issue in arrival order: only the head (and
`head2`, the next entry, in the pop shadow) is a candidate. Across queues,
granite takes the oldest first as a tie-break (memory-controllers MC-058, the
Micro Architect 2026-12-25). `HAS_AGE = 1` (GC:97) builds the store's pool
age, and each head record carries `age_exceed`
([Chapter 7](../ch04_host_and_store/02_store.md), "The pool age"):

- The store keeps one pool age over all 16 queues: an entry lands at the
  largest live age plus one (the largest when a retirement lands at the same
  edge), at 0 into an empty pool; every retirement steps every live age
  toward 0, so the oldest entries sit at age 0, and over time several can.
- A head is aged once it has sat at age 0 for `SCHED_POLICY.age_thresh` - 1
  cycles; the field resets to 4 (RDL:678-679) and 0 turns ageing off.
- Inside the class set the arbiter has selected, the pick keeps only the
  aged members when it has any and round-robins among them (`age_refine`
  before `rr_onehot`, AB:767-790, AB:1418-1420). With several aged, the
  rotor decides; with none, the round-robin is plain.

The age is the tie-break only. Two parameters, both new with MC-058 and
both 0 in granite (GC:98-107, passed at GC:1088-1089; SP:200-204,
SP:1538-1539; AB:353-369), keep it out of the two places where it cost
bandwidth in the A/B:

- `LANE_AGED = 0`: the row lane's tie-break does not read the aged set
  (AB:1277). The lane shares the main row select's rotor and cannot fire to
  the main winner's bank, so with ages on both picked the same aged ACT and
  the lane stopped firing (model: lane ACTs 723,600 to 0 on bank-interleave
  `col_major_bl8`).
- `PRE_COURTESY_AGED = 0`: an aged candidate does not lift the precharge
  courtesy (AB:946). With the age as the tie-break every oldest head is
  aged, so the courtesy vanished and the oldest miss closed rows the other
  stream was using (concurrent `col_major_bl8`: demand PRE 12 to 1,568,
  356 to 154 MB/s).

Measured on the 285-cell characterization suite, against `age_thresh` 0
(MC-058): reset 4 gives 0.999x bandwidth and 0.955x mean read latency;
1 gives 0.994x / 0.937x (single-direction column streams lose a cycle at
each bank change); 16 gives 1.000x / 0.985x; 64 never fires. The latency
gain holds end to end: the AR stall count does not rise (15,171 against
15,055 cycles on bank-interleave `col_major_interleaved_bl8`). The age had
been dropped on 2026-10-29 (granite TASK-003 item 5), when at `age_thresh` 1
with the lane and the courtesy reading it, it cost 9 to 12 percent on
8-thread streams.

### The direction register

`r_dir` (0 = reads, 1 = writes) holds the bus for one direction. Its next
state (AB:2484-2544) checks these conditions in order:

1. A column of the other direction fires: the register flips to it
   (AB:2493-2495). The exception is the leftover fire in the cycle right
   after a flip, which leaves the register as it is (AB:2491-2492).
2. Read-priority mode is on and a write head has waited `wr_starve` cycles:
   the register turns to the writes (AB:2496-2500, AB:2346-2375).
3. The current direction has drained: no column is pending, the other
   direction has a column, the `DIR_HOLD_IDLE` hold has expired, and no row
   command of the current direction is live. The register turns
   (AB:2510-2536).
4. The batch cap is reached and the other direction has a column: the
   register turns (AB:2537-2539).

The cap is `dir_batch_max_i` in symmetric mode. In read-priority mode there
is no cap on reads and `wr_burst_i` caps writes (AB:2756-2762). granite
drives `dir_batch_max_i` from the build constant `DIR_BATCH_MAX` = 255
(GT:77, GT:565, GP:60).

`DIR_HOLD_IDLE = 8` keeps the bus with a direction that has a queued head,
for up to 8 cycles without a command of its own (AB:1303-1324, AB:2546-2553).
Other-direction columns may fire only when `w_xdir_ok` is true. That needs
the current direction to have no pending column and no idle hold, or the
batch cap to be done (AB:1325-1327).

### Direction ownership of rows (`DIR_OWNS_ROWS = 1`)

The precharge courtesy: a pair does not PRE a row that the other
direction's candidate hits. The exception is the owner's lift below; an
aged candidate is not one in granite, `PRE_COURTESY_AGED = 0` (AB:941-949,
AB:946). With `DIR_OWNS_ROWS = 1`, the pair of the
direction holding the bus may close the other direction's row, until
`r_batch_done`. From the cap on, the courtesy applies again (AB:232-238,
AB:947). Row-command preference follows the direction too: the holder's row
commands go first until the cap, then the other direction's (`w_row_yield`,
AB:1234-1239, AB:1356-1366).

### Auto-precharge rules

AP is decided at the fire stage for a column (AB:2192-2215, AB:2245-2248).
The sibling term is `w_sel_sib`: a same-row entry behind the column in its
own queue (`behind_same_row`) or a hit at the other direction's candidate
(AB:2199).

- **Runtime policy on** (`ap_mode_en_i` = 1, page modes 1, 2 and 3): AP is
  set when the policy closes the bank (`ap_close_i`, mode 2 only) and, with
  `AP_SIBLING_HOLD = 1`, no sibling is live (AB:2204). The `AP_DRAIN_ARMED`
  term is 0 in granite. So modes 1 and 3 never auto-precharge.
- **Runtime policy off** (page modes 0 and 4): AP is set in either of two
  cases (AB:2210-2215):
  - `page_policy_i` is CLOSE (`REFRESH_TUNING.page_policy_or` = 2) and no
    sibling is live.
  - Close-on-drain: no same-row entry is behind the column in its own queue.
    In hybrid mode 4 (`ap_conflict_only_i`), a column whose queue is empty
    behind it closes only where `drain_close_ok_i` has armed the bank.

  The close-on-drain term does not look at the other direction's head.
  Only the CLOSE term applies the sibling hold.

The same expression is computed at the arbiter for the short-hop
speculation, so a PRE can be speculated behind a column that will not
auto-precharge (AB:1519-1531).

### What a column fire does to the store

When a write column fires, `wr_commit_valid_o` pulses with
`wr_commit_slot_o` set to the candidate's slot. When a read column fires,
`rd_issue_valid_o` pulses with `rd_issue_slot_o` (AB:2255-2258). The slot
is the record's, which is `head2`'s slot under the pop shadow. The core
also exports the column the fire stage holds this cycle, as coordinates:
`wr_commit_cand_o` or `rd_issue_cand_o`, `cand_bank_o` and `cand_second_o`.
These come from registers, so the store's merge search never waits on the
fire (AB:464-477, AB:2259-2262). granite_core wires all of these to the FIFO
store (GC:1185-1188, GC:1205-1211).

### Next-op hint and short-hop speculation

A fire raises a one-cycle hint for its pair's next command when that hop's
timer is within the pipe depth: ACT to COL (tRCD), PRE to ACT (tRP), or a
last-of-row COL with no AP to PRE (tWR or tRTP) (AB:2290-2324). A hop shorter
than the pipe (t at most `LA - 1` = 1) is instead speculated from the held
winner at the winner register's D input (AB:1057-1064, AB:1510-1539). The
row lane's fire raises its own hint when the main lane raised none
(AB:2325-2335).

## JEDEC timing enforcement

granite_core drives every plane timing input through a mux (GC:323-346).
With `FIXED_TIMINGS = 0` (the default, GC:141) the input is the CSR. With
`FIXED_TIMINGS = 1` it is the `T_*` constant, and both AP-path tRPs take
`T_RP` (GC:331-332). The tCCD the plane sees is floored to `BURST_WORDS`
(GC:345-346). The tRTW the core sees is floored at the top to
`t_rddata_en + ceil(DRAM_BL / DFI_RATE) - t_phy_wrlat` (GT:489-497).

| Constraint | Enforced by | Where | CSR (FIXED_TIMINGS = 0) | Constant (FIXED_TIMINGS = 1) |
|---|---|---|---|---|
| tRCD | `mc_bank_timer` rcd timer gates `safe_rd/wr` | mc_bank_timer.sv:20, mc_bank_timer.sv:332 | `TIMINGS_RC_RCD_RP_RAS.tRCD` (RDL:196) | `T_RCD` = 2 |
| tRP | `mc_bank_timer` rp timer gates `safe_act` | mc_bank_timer.sv:23, mc_bank_timer.sv:330 | `TIMINGS_RC_RCD_RP_RAS.tRP` (RDL:197) | `T_RP` = 2 |
| tRAS | `mc_bank_timer` ras timer gates `safe_pre` and the AP self-close | mc_bank_timer.sv:21, mc_bank_timer.sv:335 | `TIMINGS_RC_RCD_RP_RAS.tRAS` (RDL:198) | `T_RAS` = 4 |
| tRC | `mc_bank_timer` rc timer gates `safe_act` | mc_bank_timer.sv:22, mc_bank_timer.sv:330 | `TIMINGS_RC_RCD_RP_RAS.tRC` (RDL:195) | `T_RC` = 5 |
| tWR | `mc_bank_timer` preblk timer (WR) gates `safe_pre` | mc_bank_timer.sv:24, mc_bank_timer.sv:335 | `TIMINGS_CL_CWL_WR.tWR` (RDL:231) | `T_WR` = 4 |
| tRTP | `mc_bank_timer` preblk timer (RD) gates `safe_pre` | mc_bank_timer.sv:24, mc_bank_timer.sv:335 | `TIMINGS_RTP_RTW.tRTP` (RDL:242) | `T_RTP` = 2 |
| tRP after RDA / WRA | `mc_bank_timer` rp timer, loaded with the path's value at the self-close | mc_bank_timer.sv:229, mc_bank_timers.sv:154-161 | `TIMINGS_RP_AP.tRP_AP_RD` / `tRP_AP_WR` (RDL:268-269) | `T_RP` |
| tFAW | `mc_global_timers` four-slot window gates the ACT fire (`tfaw_ok`) | mc_global_timers.sv:7-11, mc_global_timers.sv:281, AB:2003 | `TIMINGS_RRD_FAW_WTR_CCD.tFAW` (RDL:219) | `T_FAW` = 4 |
| tRRD | `mc_global_timers` counter gates the ACT fire (`trrd_ok`) | mc_global_timers.sv:27-28, mc_global_timers.sv:284-285, AB:2003 | `TIMINGS_RRD_FAW_WTR_CCD.tRRD` (RDL:218) | `T_RRD` = 2 |
| tWTR | `mc_global_timers` counter (`twtr_ok`) plus the core's one-cycle write-fire history gate a read column | mc_global_timers.sv:287, AB:2000 | `TIMINGS_RRD_FAW_WTR_CCD.tWTR` (RDL:220) | `T_WTR` = 4 |
| tRTW | `mc_global_timers` counter (`trtw_ok`) plus the core's one-cycle read-fire history gate a write column | mc_global_timers.sv:288, AB:1999 | `TIMINGS_RTP_RTW.tRTW`, floored at the top (RDL:243, GT:495-497) | `T_RTW` = 20 |
| tCCD | The core's forward counter `r_tccd_fwd`, loaded with tCCD - 1 on a column fire (the global tCCD window is unused) | AB:1940-1963, SP:1672 | `TIMINGS_RRD_FAW_WTR_CCD.tCCD`, floored to `BURST_WORDS` (RDL:221, GC:346) | `T_CCD` = 1, floored |
| tREFI | `mc_xddr2_refresh_ctrl` countdown, reloaded with tREFI - 1 | mc_xddr2_refresh_ctrl.sv:150-205 | `TIMINGS_RFC_REFI.tREFI` (RDL:210) | `T_REFI` = 585 |
| tRFC | The core's 16-bit `r_rfc_cnt`, loaded at the REF grant. While it runs it blocks demand to the refreshed banks, and REF is held until it is idle | AB:828-865, AB:1731 | `TIMINGS_RFC_REFI.tRFC` (RDL:209) | `T_RFC` = 11 |

: Table 8.5: Which block enforces each JEDEC constraint in granite

The lookahead twins (`*_la`) of the bank timers let a request reach the
fire stage exactly as the live gate opens. They are advisory, and the fire
stage reads only the live bits (AB:22-26, AB:39-41). The refresh override
issues REF only when every bank is live ACT-ready, which covers tRP and tRC
before the REF (AB:1721-1732). The `T_*` defaults are the Nexys A7 DDR2
part at the 75 MHz board clock (GC:132-140).

## CSR inputs the plane consumes

Table 8.6 lists every CSR field that reaches `u_sched_plane`, its effect in
granite and its reset value (RDL). Wiring is at GT:553-613 and, where a
field is gated or tied, in granite_core. The timing CSRs are in Table 8.5.

| Field | Plane port | Effect in granite | Reset |
|---|---|---|---|
| `PAGE_POLICY_CFG.policy_mode` | `page_mode_i` | Page-policy mode, Table 8.4 | 4, hybrid (RDL:759) |
| `PAGE_TIMEOUT_CFG.tr_init` | `page_tr_init_i` | Idle MC cycles before the timeout PRE in modes 3 and 4; 0 disables it | 2 (RDL:777) |
| `REFRESH_TUNING.page_policy_or` | `page_policy_i` (decoded at GT:480-487) | 1 = OPEN, 2 = CLOSE, otherwise OPEN. Read by the AP rule when the runtime policy is off (AB:2210) | 0 (RDL:413) |
| `SCHED_POLICY.dual_issue` | `dual_issue_en_i` (as `w_dual_en`, GC:426-429) | Row-lane enable | 1 (RDL:672) |
| `DFI_PHASE.row_phase`, `rd_phase`, `wr_phase` | (gate in GC:426-429) | The lane runs only with `row_phase` off both column phases | 0, 0, 0 (RDL:285-308): lane inert at reset |
| `PHY_TIMING.memtype` | `memtype_i` | Gates the lane (DDR2 only) | 0, DDR2 (RDL:334) |
| `SCHED_POLICY.dir_mode` | `sched_rd_prio_en_i` | 0 = symmetric direction register, 1 = read priority | 0 (RDL:684) |
| `SCHED_DIR_RP.wr_starve` | `sched_wr_starve_i` | Read-priority mode: write-starvation bound, cycles (0 = never) | 512 (RDL:815) |
| `SCHED_DIR_RP.wr_burst` | `sched_wr_burst_i` | Read-priority mode: write hold cap, columns (0 = none) | 128 (RDL:822) |
| `SCHED_WR_WM.wr_batch_max` | `sched_wr_batch_max_i` | Symmetric-mode batch cap. The field is read-only; the plane gets the build constant `DIR_BATCH_MAX` (GT:565) | 255 (RDL:746) |
| `SCHED_WR_WM.wr_high_wm`, `wr_low_wm` | `sched_wr_high_wm_i`, `sched_wr_low_wm_i` | Inert: FR-FCFS only (SP:1669-1670) | 2, 1 (RDL:730-735) |
| `SCHED_POLICY.order_mode`, `prio_sub`, `row_sel`, `col_sel`, `access_pref`, `qos_en` | `sched_order_mode_i` .. `sched_qos_en_i` | Inert: FR-FCFS only (SP:1669-1671) | all 0 (RDL:640-667) |
| `PHY_TIMING.refresh_burst` | `refresh_burst_i` | Inert: `REF_HAS_DRAIN_BURST = 0` (mc_xddr2_refresh_ctrl.sv:265-271) | 1 (RDL:336) |
| `TIMINGS_CL_CWL_WR.tRFCpb` | (not wired; `ref_trfc_pb_i` tied 0, GT:596) | None | 70 (RDL:232) |
| `INIT_TIMING0/1.*`, `MR0..MR3.VAL` | `t_*_wait_i`, `mr*_i` | Unread by the plane: `HAS_INIT_SEQUENCER = 0` (SP:771-773). `u_init_plane` reads them | RDL:484-496, RDL:356-383 |

: Table 8.6: CSR fields that reach the scheduler plane

`SCHED_POLICY.age_thresh` (RDL:678-679, reset 4) goes to the store, not to
the plane (GC:816). The store turns it into each record's `age_exceed`,
which the core reads as its tie-break inside a class (section "Order across
bank queues"). The plane's non-CSR control inputs are tied in
granite_core: `fast_rd_en_i` and `fast_rearm_span_i` to 1 (GC:1096-1097),
the external page-policy and refresh pass-throughs to 0 (GC:1165-1172),
`zq_req_i` and `t_zqcs_i` to 0 (GC:1260-1262), and `rd_sch_pend_i` to 0
(GC:1179). The maintenance port comes from `u_train_plane`: `maint_busy_i`
is `cal_busy` and `maint_hold_i` is `zq_busy_o` (GC:1238-1246).

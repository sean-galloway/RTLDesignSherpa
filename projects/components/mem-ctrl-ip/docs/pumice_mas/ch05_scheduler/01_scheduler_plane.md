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

# The Scheduler Plane in pumice, `mc_scheduler_plane`

This chapter covers `u_sched_plane`, the one `mc_scheduler_plane` that
`pumice_core` instantiates. It lists every parameter pumice gives the plane,
every child the plane builds (or does not build) for those parameters, and
every CSR field that reaches it. It then walks one pick from the head
records to the command word.

## Block diagram

### Figure 10.1: pumice scheduler plane on the board build: exact head records in from the record store, the streak cap, the pick with its row lane, the timers and row image, refresh and maintenance requests, the command word through the release line to the DFI plane, commit and issue back to the record store

![pumice scheduler plane on the board build: exact head records in from the record store, the streak cap, the pick with its row lane, the timers and row image, refresh and maintenance requests, the command word through the release line to the DFI plane, commit and issue back to the record store](../assets/graphviz/10_pumice_sched_plane.png)

**Source:** [10_pumice_sched_plane.dot](../assets/graphviz/10_pumice_sched_plane.dot)

The figure reads top to bottom. The interfaces are across the top: the record store (head records per bank and direction, the row-hit lane records, the slot vectors, sink room), the init plane and the training plane. Below them the plane registers a per-bank open-row demand bit for the page policy, runs the streak cap on the slot vectors, and holds the refresh controller. Beside them is the policy knob latch (`g_knob_latch`), which holds the pick knobs and the read priority the registers ask for and hands the pick a new set only at a quiet point (512 idle cycles). Everything meets at the pick, the wide trapezium: `mc_cmd_arb_bank`, with the row lane `mc_row_lane` inside it. Under the pick are the state its fires load and read back: eight bank timers with the row image, and the global timers. The heavy edge is the command: the fire is packed into one command word, pushed into the 16-word release line, and leaves at the plane-edge bar to `mc_dfi_2p1_plane`.

The registered boundaries are the head records (flopped in the record store), every timer, page-policy, refresh and streak-cap output, and the command FIFO at the plane edge. The fire itself is combinational from registers: the commit or issue slot going back to the record store, the event strobes into the timers and the push into the command FIFO all leave in the cycle the pick fires.

The figure draws the board build: `ROW_WIDTH` 13, a 53-bit command word, a release delay of 7 cycles. At the `pumice_core` defaults the structure is the same with `ROW_WIDTH` 14, a 55-bit word and a delay of 13.

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`, read in the documented tree: commit
`ae51a748f` with the fixes of 2026-12-27 applied (chapter 2). The fixes do
not touch `mc_cmd_arb_bank.sv`: its line numbers are the committed file's
(`git show ae51a748f:<path>`). The PC, PT, SP, RDL, SRDL and `pumice_top_geared.sv` line
numbers are those of the tree of 2026-12-28, which adds the scheduler
settings file and the scheduler convergence, memory-controllers MC-063 (see
"Instance parameters").

Short path names used in this chapter:

- PC = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv`
- PT = `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top.sv`
- RDL = `research-ip/pumice-ddr2-lpddr2/rtl/macro/pumice_csr.rdl`
- SRDL = `common-ip/regs/mc_sched_csr.rdl` (the scheduler register block's shared definitions)
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`
- PKG = `common-ip/rtl/includes/mc_common_pkg.sv`

The other blocks are cited by file name; all are in `common-ip/rtl/fub/`.

The build documented is the board build: Nexys A7,
`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/rtl/ddr2_char_top.sv`,
through `ddr2_char_harness` and `ddr2_char_macro` (`u_ctrl`, a
`pumice_top_geared`) to `pumice_top` and `pumice_core`. Where the
`pumice_core` default differs from the board value, both are given.

## Per controller, not shared

granite builds the same `mc_scheduler_plane` with different values, so each
controller has its own chapter and figures. One figure is shared: the global
timers (Figure 10.7), which pumice and granite build with identical
parameters.

## Purpose in pumice

The plane turns the head records of the storage-plane (`mc_store_cam`,
`u_store` in `pumice_core`, PC:860-964; "the record store" below) into one DRAM command per
aclk cycle, plus at most one extra ACT or PRE to another bank beside a
column (the row lane). It owns all JEDEC command spacing, the open-row image
of the eight banks, refresh, the page policy, and the fairness cap across
AXI ids. It does not own the records, the data, the init sequence or
training: it receives requests for init and training commands and fits them
between its own.

What crosses between the record store and the scheduler:

| Direction | Signal group | Content | Where |
|---|---|---|---|
| in | `wr_head_i`, `rd_head_i` [8] | One `mc_head_rec_t` per bank and direction: `vld`, `slot`, `hit`, `gated`, `gsoon`, `more`, `more2`, `behind_empty`, `behind_same_row`, `age_exceed` | PC:1271-1276, PKG:142-184 |
| in | `wr_head2_i`, `rd_head2_i` [8] | Second record per bank. Under exact records the candidate never takes it (the pop shadow that selects it is never set); the only use is `wr_head2_i[b].vld`, counted into the adaptive switch's write depth | AB:648, AB:2766, AB:2408 |
| in | `wr_lu_i`, `rd_lu_i` [1][8] | Row-hit lane: per bank, the oldest record on the bank's open row (`MC_LU_ROW_HIT` 0, `MC_LU_N` 1) | PKG:225-226, AB:659-669 |
| in | slot vectors, both directions | Per CAM slot (16): valid, pend (write side only; `rd_sch_pend_i` is tied 0, PC:1246), bank, row [13], col [10], old; `slot_x` flags `MORE`, `MORE2`, `COLOK`, `GSOON`, `OLDEST`. The older, age-exceed and QoS vectors are also connected but nothing on BANK_PICK reads them (SP:1731-1734) | PC:1240-1270, PKG:249-257 |
| in | `rd_push_id_i`, `wr_push_id_i` | AXI id of the record pushed this cycle, for the streak cap | SP:1235 |
| in | `wr_commit_ready_now_i`, `rd_issue_ready_i` | Sink room for a column. The pick core reads the `_now` write flag (AB:1987, SP:1634); `wr_commit_ready_i` (PC:1251) is connected but unread on BANK_PICK (SP:1735) | PC:1252, PC:1291 |
| out | `rd_issue_valid_o`, `rd_issue_slot_o` | A read column fired for this slot (the record's burst is issued) | AB:2255-2262 |
| out | `wr_commit_valid_o`, `wr_commit_slot_o` | A write column fired for this slot | AB:2255-2262 |
| out | `cand_bank_o` | Bank of the firing pair | AB:2255-2262, PC:1295-1298 |
| out | `rd_opening_o` | Read slots whose row is being opened (2 cycles from the ACT fire) | AB:2905-2920 |
| out | `rd_sch_blk_o`, `wr_sch_blk_o` [16], `sch_blk_act_o`, `sch_blk_chg_o` + banks | The streak cap's block mask; the record store leaves blocked slots out of the head records | SP:1469-1511, PC:1284-1289 |
| in | `ins_hold_i` [8] | Per bank, from the record store's `ins_hold_o`: ORed with the streak cap's blocked banks into the pick core's drain hold, which withholds a close-on-drain auto-precharge | PC:1290, PC:947, SP:1513 |
| out | `bank_row_active_o`, `bank_open_row_o` | The open-row image the record store classifies `hit` against | SP:2017-2018, PC:1344-1345 |

: Table 10.1: What crosses between the record store and the scheduler plane in pumice

A record leaves the head records when its last column has fired: the issue
or commit strobe is the retire event for that burst, and the record store
advances the record itself (chapter 8). The scheduler keeps no copy of a
record across cycles except the slot number its request was decoded for
(`r_rslot`, AB:998).

## Instance parameters

`u_sched_plane` is instantiated at PC:1077-1355; the parameter list is
PC:1079-1151.

The scheduler settings come from one file,
`research-ip/pumice-ddr2-lpddr2/rtl/includes/pumice_sched_cfg.svh`: 57
`CFG_*` localparams that `pumice_core`, `pumice_top` and `pumice_top_geared`
include at the head of their parameter list (PC:38, PT:23,
`pumice_top_geared.sv:65`). 51 of them are the plane's policy parameters
and 6 are run-time ties (`CFG_DIR_WR_HI`, `CFG_DIR_WR_LO`, `CFG_DIR_IDLE`,
`CFG_DIR_STARVE`, `CFG_FAIR_CAP`, `CFG_REC_FAIR_AGE`), which give the
defaults of the core's `dir_*` and `fair_cap_i` ports and of the store's
fairness age. Since the scheduler convergence (memory-controllers MC-063,
2026-12-28) every policy parameter of the plane is bound from the file, one
setting per parameter and in the file's order:

- 43 are bound straight to the setting, `.X(CFG_X)`. `pumice_core` has no
  parameter and no localparam for them; the `HR_EXACT` and `BP_*` aliases
  that stood between the file and the plane are gone.
- 8 are bound in the test form: `pumice_core` keeps a parameter whose
  default is the setting, `parameter X = CFG_X`, and binds `.X(X)`, so a
  test or a build can override it. They are `NUM_ENTRIES`, `CAM_LOOKUP`,
  `DUAL_ISSUE`, `FAST_RD_RELEASE`, `FAST_REARM_SPAN`, `CLOSE_ON_DRAIN`,
  `RESTART_QUIESCE` and `RUNTIME_PICK_MODES` (Table 8.2d of the common-ip MAS).

The names, the 57 values of every controller, the declared drift and the
run-time inputs are in the shared chapter,
[Which controller sets what](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md#which-controller-sets-what)
(Tables 8.2a to 8.2e of the common-ip MAS), and are not repeated here. pumice is the reference
controller of the research class: its file is the one the scoria and
andesite files are compared against, so pumice has no drift of its own.
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds the same
names in every file, the declared drift, the binding form, and that
pumice's register resets equal the file. No setting changed value when the
file grew from 29 to 57 settings.

One setting changes what pumice builds. `CFG_RUNTIME_POLICY_KNOBS` is 1, so
the plane builds its knob latch `g_knob_latch` (the plane default, and
pumice's build until MC-063, was 0: build constants). The pick knobs and
the read-priority values now come from registers (`SCHED_KNOBS`,
`SCHED_FR_DIR`, `SCHED_POLICY.dir_mode`, `SCHED_DIR_RP`) on 23 core ports,
and the latch takes them only at a quiet point: no demand and no command
other than a periodic refresh for 512 consecutive cycles, outside the
refresh's tRFC window (SP:1133-1170). Its reset values are the same
settings, so a build whose registers are never written behaves as the
build-constant form did. See "CSR inputs the plane consumes".

Table 10.2 lists the bindings this chapter's text refers to, with what each
does in pumice.

| Parameter | Board value | `pumice_core` default | Effect in pumice | Where |
|---|---|---|---|---|
| `NUM_RANKS` | 1 | 1 | One rank of timers | PC:1079 |
| `NUM_BANKS` | 8 | 8 | 8 bank timers, 16 pairs | PC:1080 |
| `ROW_WIDTH` | 13 | 14 | Row field of the command word and the row image | PC:1081, PC:52 |
| `COL_WIDTH` | 10 | 10 | Column field | PC:1082 |
| `AXI_ID_WIDTH` | 8 | 8 | Id width of the streak cap | PC:1083 |
| `NUM_ENTRIES` | 16 | 16 (`CFG_NUM_ENTRIES`, test form) | Slots per direction | PC:1093, PC:62 |
| `CMD_DELAY` | 7 | 13 | `CMD_DELAY_EFF` = 5 + 2 x `BURST_WORDS`; `BURST_WORDS` is 1 on the board and 4 at the default geometry | PC:1087, PC:591 |
| `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER` | 0, 0 | same | `g_no_init`, `g_no_mode_reg`: init comes from `u_init_plane` | PC:1088-1089, SP:776, SP:816 |
| `CLOSE_ON_DRAIN` | 1 | 1 (`CFG_CLOSE_ON_DRAIN`, test form) | The last same-row column may carry auto-precharge. Reset value of the knob `SCHED_KNOBS.close_on_drain` | PC:1104, PC:186 |
| `BANK_AP_DRAIN_ARMED`, `BANK_DRAIN_CLOSE_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE` | 1, 1, 1, 1 | same (`CFG_BANK_AP_DRAIN_ARMED`, `CFG_BANK_DRAIN_CLOSE_ARMED`, `CFG_BANK_AP_SIBLING_HOLD`, `CFG_BANK_ROW_FIRE_STALE`) | Close-on-drain only where the predictor armed the bank; no AP while a sibling is live; a fired row command masks its stale request. Three of them are reset values of `SCHED_KNOBS` bits; `BANK_DRAIN_CLOSE_ARMED` has no knob | PC:1105-1108 |
| `LANE_AGED`, `PRE_COURTESY_AGED` | 1, 1 | same (`CFG_LANE_AGED`, `CFG_PRE_COURTESY_AGED`) | Age tie-break in the row lane; an aged record's PRE does not wait for the other direction. Equal to the plane defaults (SP:217-219) | PC:1109-1110 |
| `HAS_RD_PRIO` | 1 | same (`CFG_HAS_RD_PRIO`) | `g_rd_prio`: reads hold the bus, writes get a starvation escape | PC:1113, AB:2346-2375 |
| `RD_PRIO_EN`, `WR_STARVE`, `WR_BURST` | 1, 512, 128 | same (`CFG_RD_PRIO_EN`, `CFG_WR_STARVE`, `CFG_WR_BURST`) | Reset values of the knob latch's read-priority registers: read priority on, write starvation bound 512 cycles, write hold cap 128 columns. New plane parameters in MC-063 | PC:1114-1116, SP:163-165 |
| `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` | 0, 0 | same (`CFG_DIR_OWNS_ROWS`, `CFG_DIR_HOLD_IDLE`) | Off; the adaptive switch's blocked-owner close replaces them. Reset values of the knobs `SCHED_KNOBS.bank_dir_owns_rows` and `bank_dir_hold_idle` | PC:1117-1118 |
| `DIR_ADAPT` | 1 | same (`CFG_DIR_ADAPT`) | `g_dir_adapt`: the adaptive read / write switch | PC:1119, AB:2382-2475 |
| `HAS_STREAK_CAP`, `STREAK_COL_N` | 1, 2048 | same (`CFG_HAS_STREAK_CAP`, `CFG_STREAK_COL_N`) | `g_streak_cap`, with its column backstop | PC:1121-1122 |
| `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE`, `PP_TELEMETRY` | 1, 1, 1 | same (the `CFG_*` of the same name) | `g_page_policy` with the idle timers and the counters | PC:1124-1126, SP:877 |
| `PP_OPEN_DRAIN_ARM` | 1 | same (`CFG_PP_OPEN_DRAIN_ARM`) | The page-policy predictor also runs in mode 0. Reset value of the knob `SCHED_KNOBS.pp_open_drain_arm` | PC:1127 |
| `DEMAND_PIPE` | 1 | same (`CFG_DEMAND_PIPE`) | No effect on this core (open question 1) | PC:1128, SP:672-688 |
| `BANK_TW` | 8 | same (`CFG_BANK_TW`) | 8-bit bank countdowns; no out-of-range guard (granite: 5 bits, with the guard). Equal to the plane default (SP:132) | PC:1130, mc_bank_timers.sv:327-335 |
| `BANK_EVT_REG` | 1 | same (`CFG_BANK_EVT_REG`) | Bank timer set strobes lag one cycle. Equal to the plane default (SP:139) | PC:1131 |
| `HAS_STALL_STATS` | 1 | same (`CFG_HAS_STALL_STATS`) | `g_stall_stats`: seven stall counters | PC:1132, AB:2808-2824 |
| `RUNTIME_POLICY_KNOBS` | 1 | same (`CFG_RUNTIME_POLICY_KNOBS`) | `g_knob_latch`: the pick knobs and the read priority come from registers, taken at a quiet point | PC:1134, SP:1134 |
| `FAST_RD_RELEASE`, `FAST_REARM_SPAN` | 1, 1 | 1, 1 (`CFG_FAST_RD_RELEASE`, `CFG_FAST_REARM_SPAN`, test form) | Fast read release and its span re-arm are built; both have a run-time CSR | PC:1101-1102, PC:184-185 |
| `DUAL_ISSUE` | 1 | 1 (`CFG_DUAL_ISSUE`, test form) | `g_lane2`: the row lane; 18 more bits in the command word | PC:1100, PC:200 |
| `SCHED_CORE` | BANK_PICK | same (`CFG_SCHED_CORE`) | `g_bank_pick`; the FR-FCFS branch `g_arbiter` is not built | PC:1094, SP:1569, SP:1738 |
| `HEAD_EXACT` | 1 | same (`CFG_HEAD_EXACT`) | Exact records: no pop shadow; `u_blk_mask` is a pass-through | PC:1095, SP:1540 |
| `REC_LOCK` | 1 | same (`CFG_REC_LOCK`) | The record lock, the registered override, the registered streak fire and mask | PC:1097 |
| `GATED_ROW` | 0 | same (`CFG_GATED_ROW`) | Not built | PC:1098 |
| `CAM_LOOKUP` | row-hit lane | same (`CFG_CAM_LOOKUP`, test form) | The lane record may replace a head that is not a row hit | PC:1096, PC:155 |
| `RESTART_QUIESCE` | 0 | 0 (`CFG_RESTART_QUIESCE`, test form) | Not built | PC:1111, PC:209 |
| `CMD_HISTORY_EN`, `HAS_CMD_HISTORY` | 0, 0 | 0, 0 | `HAS_CMD_HISTORY` is passed as `CMD_HISTORY_EN != 0`: a nonzero `CMD_HISTORY_EN` builds the command-history scoreboard `g_cmd_history`; not built on the board | PC:1085-1086, SP:229, SP:2040 |
| Per-entry core only: `RUNTIME_PICK_MODES` (test form), `PREPICK_AP_LAST`, `AP_NEXT_ROW_EARLY`, `AP_GUARD_SAME_ROW`, `PRE_EARLY`, `AP_ON_CONFLICT`, `FR_*` (9), `ROW_HIT_HELD` | Table 8.2c of the common-ip MAS | same (the `CFG_*` of the same name) | Read only by the branch pumice does not build | PC:1136-1151, PC:171 |
| `AGE_WIDTH` | passed | passed | Read only by the FR-FCFS branch (SP:1755) | PC:1084 |

: Table 10.2: Parameters pumice_core passes to the scheduler plane

Parameters pumice does not pass take the plane's defaults:

| Parameter | Default pumice gets | Effect | Where |
|---|---|---|---|
| `NUM_BG` | 1 | No bank groups (DDR2, LPDDR2) | SP:47 |
| `CMD_FIFO_DEPTH` | 16 | 16-word command FIFO | SP:53 |
| `HAS_ZQ` | 0 | No ZQ timer in the plane; `t_zqcs` is tied 0 | SP:65, PC:1339-1342 |
| `MAINT_EXTRA_WIDTH` | 1 | Width of the maintenance port's extra field | SP:66 |
| `HAS_REFRESH_CTRL` | 1 | `g_refresh` | SP:128, SP:824 |
| `REF_HAS_POSTPONE`, `_PULLIN`, `_REFPB`, `_DRAIN_BURST` | 1, 1, 1, 1 | Every refresh option is compiled in | SP:231-234 |
| `HIST_T_RCD`, `_RP`, `_RAS`, `_WTR`, `_RRD`, `_FAW`, `_RTW`; `HIST_T_RFC` | 0 (seven); 8 | The scoreboard's windows when it is built: a window of 0 turns its check off | SP:38-45 |

: Table 10.3: Scheduler plane parameters pumice leaves at their defaults

None of the parameters in Table 10.3 is a policy setting: they are
geometry, wiring and checker windows, and have no `CFG_*`. Until MC-063 the
table also held `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE`, `PP_TELEMETRY`,
`HAS_STALL_STATS`, `STREAK_COL_N`, `GATED_ROW` and `RUNTIME_POLICY_KNOBS`
(and before that `BANK_TW`, `BANK_EVT_REG`, `LANE_AGED`,
`PRE_COURTESY_AGED`). `pumice_core` now binds each from the settings file
(Table 10.2). All carry the value the plane default gave, except
`RUNTIME_POLICY_KNOBS`, which went from 0 to 1.

## Child instances

### Hierarchy

| Instance (under `u_core.u_sched_plane`) | Module | Built | Notes |
|---|---|---|---|
| `g_bank_pick.u_bank_pick` | `mc_cmd_arb_bank` | yes | SP:1569-1598 |
| `g_bank_pick.u_bank_pick.g_lane2.u_row_lane` | `mc_row_lane` | yes | AB:2106-2146 |
| `u_bank_timers` | `mc_bank_timers` | yes | SP:981 |
| `u_bank_timers.g_rank[0].g_bank[0..7].u_bt` | `mc_bank_timer` | yes, 8 | mc_bank_timers.sv:179-233 |
| `u_global_timers` | `mc_global_timers` | yes | SP:1042 |
| `g_refresh.u_refresh` | `mc_xddr2_refresh_ctrl` | yes | SP:824-831 |
| `g_page_policy.u_page_policy` | `mc_page_policy` | yes | SP:877-890 |
| `g_streak_cap` (+ `u_blk_mask`) | plane logic, `mc_sched_blk_mask` | yes; the mask is `APPLY` 0 | SP:1210-1549 |
| `u_cmd_release` (+ `u_cmd_fifo`) | `mc_cmd_release`, `gaxi_fifo_sync` | yes | SP:1974, mc_cmd_release.sv:72-82 |
| `g_arbiter` | FR-FCFS core | no | SP:1738 |
| `g_hit_track` | `mc_row_hit_track` | no (`g_no_hit_track`) | SP:624-649 |
| `g_init`, `g_mode_reg` | init sequencer, mode register | no | SP:735-816 |
| `g_knob_latch` | plane logic: the run-time policy knob latch | yes (`CFG_RUNTIME_POLICY_KNOBS` 1, since MC-063) | SP:1134-1198 |
| `g_cmd_history.u_cmd_history` | `mc_cmd_history_checker` | no (`CMD_HISTORY_EN` 0); built in simulation when `CMD_HISTORY_EN` is nonzero | SP:2040-2066 |

: Table 10.4: Children of the scheduler plane in pumice

### `mc_cmd_arb_bank`, the pick core

#### Figure 10.2: pumice mc_cmd_arb_bank on the board build, stages 0 and 1: one candidate per pair from the exact records, decoded into a registered request

![pumice mc_cmd_arb_bank on the board build, stages 0 and 1: one candidate per pair from the exact records, decoded into a registered request](../assets/graphviz/11_pumice_sched_arb_req.png)

**Source:** [11_pumice_sched_arb_req.dot](../assets/graphviz/11_pumice_sched_arb_req.dot)

The figure reads top to bottom along the left column: head and lane records in, one candidate per pair, the record facts, then the decode register. On the right are the two things that hold a request back: the bank timers' lookahead bits and the demand blocks raised by refresh, tRFC and maintenance. The decode register is the first register inside the pick core.

#### Figure 10.3: pumice mc_cmd_arb_bank on the board build, stage 2: the request sets, the class select and round-robin, the record lock, the winner register

![pumice mc_cmd_arb_bank on the board build, stage 2: the request sets, the class select and round-robin, the record lock, the winner register](../assets/graphviz/12_pumice_sched_arb_pick.png)

**Source:** [12_pumice_sched_arb_pick.dot](../assets/graphviz/12_pumice_sched_arb_pick.dot)

The registered requests enter at the top and are split into masked sets per class. The trapezium is the pick: one class is selected, then one pair inside it. The record lock beside it decides whether the pick may replace the pair that is already winning. The winner register at the bottom is the second register; the fire stage (Figure 10.13) reads it.

A pair is `p = 2 x bank + dir`, with dir 0 for reads and 1 for writes: 16
pairs. A request has one of three classes: `CL_ACT`, `CL_COL`, `CL_PRE`.
The stages are the candidate (0, combinational from the record store's
flops), the decode register (1), the winner register (2) and the fire (3).
`LA` is 2, the number of registers between a record and its fire, and the
bank timers' lookahead bits are 2 cycles early for the same reason;
`LA_SHORT` is 1 (AB:611). Section "The pick in pumice" walks the stages.

Instance: `u_bank_pick` (SP:1598). Parameters resolved for pumice: see
Tables 10.2 and 10.3; `EXACT_REC` = `HEAD_EXACT || GATED_ROW` = 1 (SP:1591).

### `mc_row_lane`, the DUAL_ISSUE row lane

#### Figure 10.4: pumice row lane: one demand ACT or PRE to another bank, picked from the registered requests with the aged pairs first, held in the lane register and fired only beside a main-lane column

![pumice row lane: one demand ACT or PRE to another bank, picked from the registered requests with the aged pairs first, held in the lane register and fired only beside a main-lane column](../assets/graphviz/14_pumice_sched_row_lane.png)

**Source:** [14_pumice_sched_row_lane.dot](../assets/graphviz/14_pumice_sched_row_lane.dot)

The lane takes the same registered requests as the main pick. It removes every bank that has a column pending, keeps ACT requests of either direction and PRE requests of the direction holding the bus, prefers ACT over PRE, and picks one pair. The pick is held in the lane register and fires only in a cycle where the main lane fires a column, and only when the lane's own bank and global timers are open.

What differs from granite: the core feeds `aged_i` with `w_req_aged_lane`
(AB:2119), which is a pair whose request is `age_exceed` (`LANE_AGED` 1) or
whose request is the ACT of the oldest live read record (`r_oact`,
AB:986-987, AB:1277). granite builds the lane with `LANE_AGED` 0.

Instance: AB:2106-2146, `ACT_SAME_DIR` 0. Candidates
mc_row_lane.sv:137-153, pick :156-166, register :171-189, fire and hold
:192-209. The lane is enabled at run time by `SCHED_POLICY.dual_issue`
(reset 1; SRDL:107, RDL:679, PT:582), and only while the memory type is DDR2 and
the lane's command phase differs from both the read and the write command
phase (`w_dual_en`, PC:621-623). Its ACT row is read in the core
from the slot vector by the record's slot (AB:2180-2191). A lane ACT or PRE
travels in the same command word as the column it rides with.

### `mc_bank_timers` and `mc_bank_timer`

#### Figure 10.5: pumice bank timers on the board build, block level: eight per-bank timers of 8 bits, the shared load values, no out-of-range guard

![pumice bank timers on the board build, block level: eight per-bank timers of 8 bits, the shared load values, no out-of-range guard](../assets/graphviz/15_pumice_sched_bank_timers.png)

**Source:** [15_pumice_sched_bank_timers.dot](../assets/graphviz/15_pumice_sched_bank_timers.dot)

The timing CSRs are turned once into registered load values and compare flags that all eight banks share. The fire strobes of both lanes are decoded to the bank they name. Each bank timer returns its live readiness, its lookahead readiness and its row image.

#### Figure 10.6: pumice bank timer on the board build, one of eight: the row image, five 8-bit countdowns, the auto-precharge self-close, live and lookahead readiness

![pumice bank timer on the board build, one of eight: the row image, five 8-bit countdowns, the auto-precharge self-close, live and lookahead readiness](../assets/graphviz/15b_pumice_sched_bank_timer_one.png)

**Source:** [15b_pumice_sched_bank_timer_one.dot](../assets/graphviz/15b_pumice_sched_bank_timer_one.dot)

The bank state (row valid, open row, AP pending) loads on the live strobe. The countdowns load one cycle later, from the set-lag registers. The flag registers hold "count is 0" and "count is at most 2", computed from the next count; while a lagged load is pending the flags read the loaded value's compare instead.

Per bank there are five countdowns: tRCD, tRAS, tRC, tRP and a
pre-block timer that carries tRTP after a read and tWR after a write
(mc_bank_timer.sv:226-231). A column with AP sets `r_ap_pending`; the bank
closes itself when the pre-block timer and tRAS are both 0, and then loads
tRP with the AP-path value (mc_bank_timer.sv:294-326). Readiness:
`safe_act` needs a closed bank with tRP and tRC at 0; `safe_rd` and
`safe_wr` need an open row, tRCD at 0 and no AP pending; `safe_pre` needs an
open row, tRAS and the pre-block timer at 0 and no AP pending
(mc_bank_timer.sv:330-335). The lookahead twins say the same two cycles
early (mc_bank_timer.sv:372-427).

pumice against granite, in bits: pumice's countdowns are 8 bits wide
(`BANK_TW` 8, `CFG_BANK_TW`, PC:1130), so every 8-bit timing CSR value fits and
`g_no_guard` is built (mc_bank_timers.sv:327-335); granite's are 5 bits and
it builds the guard that holds the bank when a CSR value above 31 is
programmed (mc_bank_timers.sv:263). Shared load values:
mc_bank_timers.sv:139-172.

### `mc_global_timers`

#### Figure 10.7: Scheduler plane global timers: tFAW, tRRD, tWTR, tRTW and tCCD across all eight banks

![Scheduler plane global timers: tFAW, tRRD, tWTR, tRTW and tCCD across all eight banks](../../shared_mas/assets/graphviz/sched_global_timers.png)

**Source:** [sched_global_timers.dot](../../shared_mas/assets/graphviz/sched_global_timers.dot)

The figure is the shared one: pumice builds `mc_global_timers` with the same parameters as granite (one rank, eight banks, no L/S pairs). It is five independent columns, one per constraint. An ACT from either lane loads the tFAW window and the tRRD countdown; a write column loads tWTR and tCCD; a read column loads tRTW and tCCD. Each column ends in a registered ok flag.

tFAW is a four-slot sliding window, the rest are single countdowns, and a
programmed N is enforced as exactly N cycles; the ok outputs are registered
(mc_global_timers.sv:307-324). The pick core reads `tfaw_ok`, `trrd_ok`,
`twtr_ok` and `trtw_ok`. The tCCD flag is computed and not read: the
BANK_PICK branch lists it as unused (SP:1730) and the core enforces tCCD
with its own counter `r_tccd_fwd` (AB:1958-1963). Instance: SP:1042. The
L/S pair timings are tied 0 (PC:1183-1199).

### `mc_xddr2_refresh_ctrl`

#### Figure 10.8: pumice refresh controller inside the scheduler plane: the tREFI countdown, the backlog and pull-in credit, postpone, the drain burst and the REFpb rotor

![pumice refresh controller inside the scheduler plane: the tREFI countdown, the backlog and pull-in credit, postpone, the drain burst and the REFpb rotor](../assets/graphviz/17_pumice_sched_refresh_ctrl.png)

**Source:** [17_pumice_sched_refresh_ctrl.dot](../assets/graphviz/17_pumice_sched_refresh_ctrl.dot)

The left column produces a tick every tREFI. The middle holds the backlog of refreshes owed and the credit of refreshes done early. The request rule compares the backlog with the postpone limit while there is demand, and releases everything once 16 cycles pass without demand. All outputs are registered before they reach the pick core.

pumice builds all four options; granite builds none of them (strict REFab
only). In pumice:

- Interval: tREFI, reloaded with N - 1 so a CSR value N gives a refresh
  every N cycles (mc_xddr2_refresh_ctrl.sv:133-149).
- Backlog `r_pending` saturates at 8. A tick spends a banked credit if one
  exists, else adds to the backlog; a grant retires a backlog entry, else
  banks a credit up to 8 (mc_xddr2_refresh_ctrl.sv:181-226).
- Postpone: while demand is present the request needs the backlog to
  exceed `REF_CTRL.postpone_limit`, clamped to 6
  (mc_xddr2_refresh_ctrl.sv:155, :359-361).
- Pull-in: once idle is confirmed (16 cycles without demand, :327) the
  request also rises while the credit is below `REF_CTRL.pullin_limit`,
  clamped to 8 (:169).
- Drain burst: a quota of min(`PHY_TIMING.refresh_burst`, backlog), at
  least 1; while it is non-zero with a backlog and the request up,
  `refresh_drain_active_o` tells the pick to keep granting REF
  (:241-264).
- REFpb: a 3-bit bank rotor that advances when a REFPB is granted
  (:284-306). REFpb is selected only when `REF_CTRL.mode` is 2 and the
  memory type CSR `PHY_TIMING.memtype` is LPDDR2 (SP:600, PT:373-374).
  The board is run as DDR2, with `memtype` at its reset value 0, so on the board
  the kind stays REFab and the rotor stays 0. The LPDDR2 path, REFpb
  included, is simulated only; board work on it waits for an LPDDR board.

At reset both limits are 0 and `refresh_burst` is 1, so the reset behaviour
is strict: request as soon as one refresh is owed, one REF per request
(RDL:730-742, RDL:297-301). Demand is "any bank has a valid read or write
head" (SP:665-667). `grant_was_pb_i` is the op being pushed, not the FIFO
head (SP:845-853). `refi_reload_i` is tied 0 (PT:557). Outputs are
registered (:364-388).

### `mc_page_policy`

#### Figure 10.9: Page policy in pumice on the board build: the row predictor, the per-bank idle timers and the timeout-close scan, the telemetry counters, with the policy-mode decode

![Page policy in pumice on the board build: the row predictor, the per-bank idle timers and the timeout-close scan, the telemetry counters, with the policy-mode decode](../assets/graphviz/18_pumice_sched_page_policy.png)

**Source:** [18_pumice_sched_page_policy.dot](../assets/graphviz/18_pumice_sched_page_policy.dot)

The fired command is registered once and feeds the predictor on the left; the predictor's output is the per-bank close-on-drain permission. The idle timers in the middle count down while a row sits open without demand; the trapezium picks the lowest expired bank and requests a background PRE. The mode decode on the right turns the CSR into three auto-precharge controls. The counters at the lower left only observe.

| `policy_mode` | Name | Auto-precharge | Idle timeout | Predictor |
|---|---|---|---|---|
| 0 | build default | per the build (close-on-drain where armed) | off | on |
| 1 | static open | `ap_mode_en` | off | off |
| 2 | static close | `ap_mode_en`, every bank closes | off | off |
| 3 | fixed open (reset) | `ap_mode_en` | on | on |
| 4 | hybrid | conflict only | on | on |

: Table 10.5: Page policy modes in pumice

Modes: mc_page_policy.sv:196-199, :236, :272-285. The predictor arms a bank
at an ACT when the row changed and the previous row served at most 8
columns, or was not closed by a timeout PRE (mc_page_policy.sv:455-545).
With `OPEN_DRAIN_ARM` 1 it also runs in mode 0 and is cleared on a mode
change (:284-285). The idle timer reloads `PAGE_TIMEOUT_CFG.tr_init` on any
command to the bank or on open-row demand; `tr_init` resets to 0, which
never expires (:554-622, SRDL:212, RDL:697-699). So at reset pumice is in mode 3 with no
timeout close, and rows close by the armed close-on-drain or by a demand
PRE. granite resets to mode 4.

pumice builds the telemetry (`PP_TELEMETRY` 1; granite builds it 0):
32-bit counters for column commands, ACTs after a conflict PRE, other ACTs,
ACT, PRE, REF, REF with demand, and per-bank row hits
(mc_page_policy.sv:637-698), read as `PAGE_STATS_*`, `SCHED_STATS_*`,
`REF_STATS_*` and `OBS_ROW_HIT[8]` (PT:242, PT:318-324). The legacy
`REFRESH_TUNING.page_policy_or` still reaches the core as `page_policy_i`
(PT:380-387).

### The streak cap (`g_streak_cap`)

#### Figure 10.10: pumice streak cap in the scheduler plane: after 32 same-row records, the waiting records of other ids become a batch and everything else is blocked

![pumice streak cap in the scheduler plane: after 32 same-row records, the waiting records of other ids become a batch and everything else is blocked](../assets/graphviz/16_pumice_sched_streak_cap.png)

**Source:** [16_pumice_sched_streak_cap.dot](../assets/graphviz/16_pumice_sched_streak_cap.dot)

The column fire is registered and counted against the streaming bank, row and id on the left. The waiting set in the middle is every valid slot of another id that is not on the streaming row; a read slot must also be able to issue a column (`COLOK`, SP:1330-1331). When the trigger fires, the waiting set is loaded as the batch and every other slot is blocked; when the batch has left, the mask clears.

This block is plane logic, not a module (SP:1210-1549). granite does not
build it (`HAS_STREAK_CAP` defaults to 0, SP:180). It exists because a row-hit stream of one id can hold a bank
indefinitely while records of other ids wait.

- An 8-bit id is kept beside each of the 16 slots per direction
  (SP:1214-1241).
- The streak counts records that finished on the streaming (bank, row),
  one count per record's last column (SP:1436); a second counter counts
  columns and saturates at 2048 (SP:1312-1315, SP:1437).
- Trigger (SP:1368-1373): the cap is enabled, no batch is running, a
  waiter exists, and either the record streak has reached
  `SCHED_FAIR_CFG.streak_cap` (reset 32) with a waiter that has been in
  the store 2048 cycles (`REC_FAIR_AGE`, PC:71, PC:873), or the column
  counter reached 2048.
- During a batch only its members are schedulable. The mask
  `r_rd_blk` / `r_wr_blk` goes to the record store, which leaves blocked
  slots out of the head records (SP:1344-1359, SP:1469-1471); the plane's
  own `u_blk_mask` is a pass-through (SP:1540).
- Done (SP:1389-1392): the cap is disabled, or 1023 cycles have passed, or
  no member is left; a member firing its last column this cycle counts as
  gone.
- To the pick core: the lock break, one cycle after a trigger or done
  (SP:1524-1530), and a per-bank drain hold for banks holding a blocked
  live record (SP:1513).

### `mc_cmd_release` and its FIFO

#### Figure 10.11: Command release line in pumice on the board build: the 53-bit command word, the 16-entry in-order FIFO and the token delay that releases each command 7 cycles after the pick

![Command release line in pumice on the board build: the 53-bit command word, the 16-entry in-order FIFO and the token delay that releases each command 7 cycles after the pick](../assets/graphviz/19_pumice_sched_cmd_release.png)

**Source:** [19_pumice_sched_cmd_release.dot](../assets/graphviz/19_pumice_sched_cmd_release.dot)

The left column is the command: packed, pushed, popped, unpacked. The right is when it may leave: each push puts a token into a 7-stage shift register, and the head is valid only when a token has matured. The fast read release on the far right lets a push skip the delay.

The command word is 53 bits on the board: op 5, extra 1, rank 1, bank 3,
bank group 1, row 13, column 10, AP 1 (35 bits), plus the row lane's ACT,
PRE, bank 3 and row 13 (18 bits) (SP:1925-1950). At `ROW_WIDTH` 14
it is 55 bits. The delay exists so that write data can lead its command: 5
+ 2 x `BURST_WORDS` cycles, 7 on the board, 13 at the default geometry
(PC:591). FIFO mc_cmd_release.sv:72-82, token shift :108-126, valid, pop
and token count :327-333. The FIFO never reorders. `busy_o` is high while
init is not done, a refresh is requested, the FIFO holds a word or any row
is open (SP:2020-2021); pumice leaves it unconnected (PC:1337).

#### Figure 10.12: Fast read release in pumice on the board build: a push skips the delay once every spacing started by an earlier command has run out

![Fast read release in pumice on the board build: a push skips the delay once every spacing started by an earlier command has run out](../assets/graphviz/19b_pumice_sched_cmd_release_fast.png)

**Source:** [19b_pumice_sched_cmd_release_fast.dot](../assets/graphviz/19b_pumice_sched_cmd_release_fast.dot)

The left side works out, per op, the longest spacing a command of that op starts (the span). When a command pops, its span is loaded into a wait counter. Once the wait is 0, the line is empty and nothing is held, the next push that is not a write takes no release delay: its token matures in the push cycle, and the command is at the FIFO output one cycle later. A write push clears the fast state.

Scan and span registers mc_cmd_release.sv:128-201, :236-304; hold tail
:174-181. In granite both selects are tied to its settings file's
values, both 1. In pumice they are CSRs:
`SCHED_POLICY.fast_rd_release` and `fast_rearm_span`, both reset 1
(SRDL:112-117, RDL:680-681, PT:583-584), so the reset behaviour is the same as granite's
and the older idle-run rule (dashed in the figure) can be selected at run
time. tRFCpb comes from `REF_TIMING_PB.trfc_pb` (SP:2000); tZQCS is 0.
`hold_i` is the training plane's `zq_busy_o` (PC:1328-1336).

### Children pumice does not build

- ZQ: `HAS_ZQ` 0 (SP:65); the ZQ port is tied off (PC:1339-1342). LPDDR2
  ZQ belongs to the training plane.
- Init sequencer and mode register: owned by `u_init_plane`
  (PC:1088-1089).
- FR-FCFS core, row-hit tracker, vector demand: `SCHED_CORE` is fixed to
  BANK_PICK (`CFG_SCHED_CORE`, PC:1094); a build that asks otherwise is an elaboration error
  (PC:530).
- Restart quiesce
  (`RESTART_QUIESCE` 0; the plane rejects it together with the plane's own
  init sequencer or with more than one rank, SP:528-531), `GATED_ROW` (0).
  A separate check requires BANK_PICK, exact heads and the streak cap for
  `REC_LOCK` (SP:533-535); pumice meets it.
- The command-history scoreboard `g_cmd_history` (`mc_cmd_history_checker`,
  simulation only): `pumice_core` passes `HAS_CMD_HISTORY` as
  `CMD_HISTORY_EN != 0` (PC:1086), and `CMD_HISTORY_EN` is 0 on the board.
  When built it records the plane's command output at its handshake
  (`cmd_valid_o && cmd_ready_i`) and, in the same cycle, the row lane's ACT
  or PRE with the lane's bank (SP:2056-2064), so a PRE issued on the row
  lane counts as that bank's close when a later REFab is checked. A REFab
  with any row open stops the simulation with `$fatal`
  (mc_cmd_history_checker.sv:245-250). The windows are the plane defaults
  (Table 10.3): tRFC of 8 cycles is checked and the other seven checks are
  off (mc_cmd_history_checker.sv:253-313).
- Power-down and self-refresh: the plane has no logic for either.

## The pick in pumice

### The candidate and the row-hit lane

Per pair the candidate is the head record. If the row-hit lane record for
that bank is valid and the head is neither an ungated row hit nor
`age_exceed`, the lane record is the candidate instead (AB:648-669). This
is how a record behind the head can use the open row while the head waits
for a different row, without the scheduler searching the store. The pop
shadow that granite uses to step to head2 is never set under exact records
(AB:2766): the record store's heads are already correct in the cycle after
a fire.

### Gated and gate-soon read heads

A read record may not issue a column until every older record of its AXI
id has finished issuing; the record store marks such a record `gated`, and
`gsoon` when the gate is about to open. The core derives two bits
(AB:714-720):

- `w_cok` = not gated: the record may fire a column now.
- `w_cgs` = not gated, or gated with `gsoon`: the record may be decoded as
  a column request, so it is in the winner register when the gate opens.

The decode uses `w_cgs` (Figure 10.2). The arbiter stage uses `w_cok` if the
record's slot changed since the decode, else `w_cgs` (AB:1269). The fire
uses `w_cok` only (Figure 10.13). A gated record that is not gate-soon makes
no column request; its ACT and PRE requests are unaffected, so the row can
be opened ahead of the gate. If the lane record was taken past a gated hit
head (`w_lane_held`), its column never carries AP (AB:2195-2215).

### Decode, arbiter and fire

#### Figure 10.13: pumice mc_cmd_arb_bank on the board build, stage 3, the fire: the registered maintenance override, the live JEDEC gate, auto-precharge and the command out

![pumice mc_cmd_arb_bank on the board build, stage 3, the fire: the registered maintenance override, the live JEDEC gate, auto-precharge and the command out](../assets/graphviz/13_pumice_sched_arb_fire.png)

**Source:** [13_pumice_sched_arb_fire.dot](../assets/graphviz/13_pumice_sched_arb_fire.dot)

Three sources compete at the trapezium, in fixed order: the override register on the left (refresh, maintenance, and init which bypasses the register), the demand winner in the middle with its live gate, and the page policy's timeout PRE. The auto-precharge rule on the right adds the AP bit to a winning column. The command mux and the row lane feed the bar: the command word, and the strobes back to the record store and the timers.

Decode (stage 1, AB:912-999). Per pair, from the candidate and the
lookahead bits:

1. A hit (or the row this record's own ACT just opened) with column
   lookahead ready and `w_cgs`: a column request.
2. An open row that is a miss, PRE lookahead ready, and the courtesy
   lifted: a PRE request. The courtesy holds a PRE while the other
   direction's candidate still hits the row; it is lifted if this record is
   `age_exceed` (`PRE_COURTESY_AGED`, AB:946) or it is the blocked owner's
   close.
3. A bank that is auto-precharging and will be ACT-ready within 2 cycles,
   or a closed bank with ACT lookahead ready: an ACT request.

No request is made for a bank under a demand block: refresh requested or
draining, tRFC running, maintenance requested, or the maintenance quiet
window (`maint_hold_i`, or the 2 cycles after a maintenance grant,
AB:812-826) (Figure 10.2). Two flags
ride with the request: `r_aged` (the record is `age_exceed`, AB:977) and
`r_oact` (an ACT for the oldest live read record, AB:986-987).

Arbiter (stage 2). A request is usable when it is not self-stale and, for
a column, the sink has room (`w_req_ok`); the usable requests are sorted
into per-class sets by direction and age (AB:1249-1278). The streak cap's
drain hold does not mask a request; it only withholds a close-on-drain
auto-precharge (AB:2207, AB:2212). The class is
selected first, then a pair inside it (AB:1424-1437, AB:1460 on):

- The two classes alternate. After a row command, or when a row request
  can ride the row lane, columns are preferred; after a column, row
  commands are preferred. With one class pending the other falls through.
- Preferring columns, the order is: a column hint, the columns of the
  direction holding the bus, columns of either direction if the direction
  logic allows the turn (`w_xdir_ok` = `w_adapt_go` under the adaptive
  switch, AB:1325-1327), another hint, then row commands.
- Preferring rows, the order is: a row hint, row commands, another hint,
  the holder's columns, then either direction's columns if `w_xdir_ok`.
- Row commands of the holder's direction come before the other
  direction's; the other's go first once the holder's batch is done or it
  is starved with only row requests (`w_row_yield`, AB:1239; row preference
  AB:1356-1366).
- Inside the chosen set the aged requests win; among equals the pick is
  round-robin: the lowest pair at or above the rotor, else the lowest
  (`rr_onehot`, AB:778-787). In the row sets "aged" also covers the ACT of
  the oldest live read record (`r_oact`). The rotor moves on a fire (AB:2732).

The age rule in one sentence: the record store decides which record is old
(`age_exceed`, from `SCHED_POLICY.age_thresh`, PT:502) and which read is
the oldest in the pool; the scheduler only gives those requests the tie
inside a class and lifts the PRE courtesy for them. Age never overrides
the alternation, the hint or the direction.

The record lock (`REC_LOCK`, AB:2554-2659). Once a record with more bursts
(`more`) wins a column, its pair stays the winner for the record's
remaining columns: the winner register reloads the same pair instead of the
round-robin pick. The lock ends when the record has no more bursts, when
another pair holds an aged request (`w_lk_aged_win`, AB:2607, AB:2616), on
the streak cap's lock break, or when refresh, a drain, the override or a
maintenance request is up. A fresh pick of the locked pair is dropped for
one cycle when that pair has just fired its record's last burst
(`w_lk_mis`, AB:2603). The lock is kept only in the
direction that holds the bus next. Without it, a multi-burst record would
lose a cycle to the rotor at each burst.

Winner register load AB:2690-2710. A fired request masks itself for the
cycles its registered copy is stale (`r_self_stale`, AB:2713-2729). The
next-op hint (AB:2297-2336, AB:1370-1397) puts a dependent command (the
column behind its ACT, the ACT behind its PRE) in the winner register so
it fires the cycle its timer opens: a hop of exactly 2 cycles is hinted
through the decode. Short-hop speculation (AB:1536-1616) loads the held
winner's next command without a decode pass. With `REC_LOCK` 1 pumice
builds one case only, the next column of the same pair: tCCD of 1 or
less, a same-row entry behind, no AP on the firing column, and either no
other request or the lock's own terms holding (AB:1568-1592). The ACT to
column, PRE to ACT and column to PRE speculations are compiled out
(`!REC_LOCK`, AB:1550-1566).

Fire (stage 3). The live gate is the JEDEC authority (AB:1968-2021):

- Column: the record is valid, still a hit and ungated, the sink has room,
  the bank is `safe_rd` / `safe_wr`, `r_tccd_fwd` is 0, and tRTW is ok with
  no read last cycle (for a write) or tWTR is ok with no write last cycle
  (for a read).
- ACT: the bank is closed and `safe_act`, tFAW and tRRD ok, no tRFC, no
  calibration busy.
- PRE: the row is open, the record is not a hit, `safe_pre`.

A winner whose gate is closed holds, bounded by its lookahead
(`w_hold_next`, AB:2038-2042). `w_fire` needs the command FIFO ready
(AB:2076). The fire selects override, then winner, then the timeout PRE
(AB:2069-2077, command mux AB:2217-2251).

### What is registered where

| Boundary | Registers crossed | Where |
|---|---|---|
| Record store to candidate | The head records, lane records and slot vectors are flops in the record store; the candidate select is combinational | AB:648-669 |
| Candidate to request | Decode register `r_req`, `r_cls`, `r_is_col`, `r_aged`, `r_oact`, `r_rslot` (stage 1) | AB:912-999 |
| Request to winner | Winner register `r_win` (stage 2) | AB:2690-2710 |
| Winner to command FIFO | None: the fire, the command mux and the word pack are combinational into the FIFO write | AB:2217-2262, SP:1925-1950 |
| Fire back to the record store | None: issue / commit valid and slot are combinational from the winner register and the candidate | AB:2255-2262 |
| Fire to the bank timers | The bank state loads on the live strobe; the countdowns load one cycle later (`EVT_REG` 1) | mc_bank_timer.sv:159-171 |
| Maintenance to fire | Override register `r_ovr` (init commands bypass it) | AB:1845-1909 |
| Scheduler to DFI plane | The command FIFO (16 x 53 bits) and the release delay: 7 cycles from push to `cmd_valid_o`; 1 cycle for a fast read push, because the FIFO's read-valid is registered | mc_cmd_release.sv:108-126, :327-333; `rtl/amba/gaxi/gaxi_fifo_sync.sv:134` (repo root) |

: Table 10.6: Registered boundaries from the record store to the DFI plane in pumice

So a record that becomes a head with its bank already open and idle fires
its column on the third edge after it appears (decode, winner, fire), and
the command reaches the DFI plane's input 7 cycles later on the board, or
1 cycle later through the fast read release.

### The direction register

#### Figure 10.14: Direction register of the pumice pick core: which of reads or writes holds the bus, and when the adaptive switch turns it

![Direction register of the pumice pick core: which of reads or writes holds the bus, and when the adaptive switch turns it](../assets/graphviz/13b_pumice_sched_direction.png)

**Source:** [13b_pumice_sched_direction.dot](../assets/graphviz/13b_pumice_sched_direction.dot)

The counters at the top measure how long the holder has been idle, how long the other side has waited and how many write heads are queued. The switch permission below them combines those into `w_adapt_go`. The trapezium is the next-direction rule; the register under it is `r_dir`. The box at the bottom lists what the direction gates elsewhere in the core.

`r_dir` is 0 for reads, 1 for writes. Next state, first match wins
(AB:2488-2544):

1. A column of the other direction fires: turn to it.
2. Read priority (`SCHED_POLICY.dir_mode` 1, the reset): reads hold, and
   writes are starved (a write head has waited `SCHED_DIR_RP.wr_starve`
   cycles, reset 512, with no write column, AB:2346-2375): turn to writes.
3. Adaptive (`SCHED_DIR_ADAPT.en` 1): `w_adapt_go` and the other side has
   a live column request: turn.
4. Otherwise stay and count the column into the batch.

`w_adapt_go` (AB:2382-2475) needs the other side live and one of: the
holder is not live; the holder has been idle for max(`idle`, the
turnaround time) cycles; the other side has waited `starve` cycles; reads
hold, have fired a column since they took the bus (`r_rd_turn` clear,
AB:2431-2432, AB:2473) and the write drain is armed (write depth at or
above `wr_hi`, cleared at or below `wr_lo`; `wr_hi` 0 turns it off); or
writes hold, the drain is
off and the write batch reached `SCHED_DIR_RP.wr_burst` columns, reset 128
(AB:2753-2762). At reset:
`idle` 32, `starve` 128, `wr_hi` 0, `wr_lo` 4, `close` 0 (RDL:934-945).
The read-priority mode and its two bounds were build constants until
MC-063; they are registers now and reach the pick core through the knob
latch (SP:1189-1191).

granite builds `DIR_OWNS_ROWS` 1 and `DIR_HOLD_IDLE`; pumice builds both 0
and uses the adaptive switch with the blocked-owner close instead: when the
holder has been idle `close` cycles and is still live, it may PRE a row the
other direction still hits (`w_own_blk`).

### Auto-precharge rules

A winning column carries AP (AB:2195-2215) never when its record has more
bursts behind it and never for a lane record taken past a gated head.
Otherwise:

- Policy on (modes 1 to 3): AP if the mode closes every bank (mode 2) and
  no sibling is live; or if the bank is armed for close-on-drain
  (`drain_close_ok`), there is no drain hold and no sibling.
- Policy off (modes 0 and 4): AP if the legacy `page_policy_i` is CLOSE and
  no sibling is live; or the build's close-on-drain, where the predictor
  armed the bank (`DRAIN_CLOSE_ARMED` 1), there is no drain hold and no
  same-row entry is behind (AB:2210-2215).

A sibling is a same-row entry behind the record or a hit in the other
direction.

A sibling is a same-row entry behind this one, or the other direction's
candidate hitting the row.

## JEDEC timing enforcement

pumice has no fixed-timing build option: every plane timing input is a CSR
(PC:1183-1199). Two values are floored on the way: tCCD to `BURST_WORDS`
(1 on the board, 4 at the default geometry; PC:597-598) and tRTW to the
read-enable latency plus the burst length in MC cycles minus the write
latency, clamped to the range 0 to 255 (PT:418-434; chapter 4).

| Constraint | Enforced by | Where | CSR field (reset) |
|---|---|---|---|
| tRCD | `mc_bank_timer` rcd countdown gates `safe_rd` / `safe_wr` | mc_bank_timer.sv:330-335 | `TIMINGS_RC_RCD_RP_RAS.tRCD` (15) |
| tRP | `mc_bank_timer` rp countdown gates `safe_act` | mc_bank_timer.sv:330-335 | `TIMINGS_RC_RCD_RP_RAS.tRP` (15) |
| tRAS | `mc_bank_timer` ras countdown gates `safe_pre` and the AP self-close | mc_bank_timer.sv:294, :330-335 | `TIMINGS_RC_RCD_RP_RAS.tRAS` (40) |
| tRC | `mc_bank_timer` rc countdown gates `safe_act` | mc_bank_timer.sv:330-335 | `TIMINGS_RC_RCD_RP_RAS.tRC` (60) |
| tWR | `mc_bank_timer` pre-block countdown after a write | mc_bank_timer.sv:226-231 | `TIMINGS_CL_CWL_WR.tWR` (15) |
| tRTP | `mc_bank_timer` pre-block countdown after a read | mc_bank_timer.sv:226-231 | `TIMINGS_RTP_RTW.tRTP` (4) |
| tRP after RDA / WRA | `mc_bank_timer` rp countdown, loaded at the self-close | mc_bank_timer.sv:296-326 | `TIMINGS_RP_AP.tRP_AP_RD`, `tRP_AP_WR` (15, 15) |
| tFAW | `mc_global_timers` four-slot window, gates an ACT in either lane | mc_global_timers.sv:307-324 | `TIMINGS_RRD_FAW_WTR_CCD.tFAW` (35) |
| tRRD | `mc_global_timers` countdown, gates an ACT in either lane | mc_global_timers.sv:307-324 | `TIMINGS_RRD_FAW_WTR_CCD.tRRD` (6) |
| tWTR | `mc_global_timers` countdown plus the core's last-cycle write-fire flag | mc_global_timers.sv:307-324, AB:2785-2791 | `TIMINGS_RRD_FAW_WTR_CCD.tWTR` (4) |
| tRTW | `mc_global_timers` countdown plus the core's last-cycle read-fire flag | mc_global_timers.sv:307-324, AB:2785-2791 | `TIMINGS_RTP_RTW.tRTW` (6), floored at the top |
| tCCD | The core's `r_tccd_fwd`, loaded with tCCD - 1 on a column fire | AB:1958-1963 | `TIMINGS_RRD_FAW_WTR_CCD.tCCD` (4), floored to `BURST_WORDS` |
| tREFI | `mc_xddr2_refresh_ctrl` countdown | mc_xddr2_refresh_ctrl.sv:133-149 | `TIMINGS_RFC_REFI.tREFI` (1950) |
| tRFC, tRFCpb | The core's 16-bit `r_rfc_cnt`, loaded at the REF grant; blocks demand to the refreshed banks and holds the next REF. A REFPB loads tRFCpb only when it is non-zero, else tRFC (AB:829-830) | AB:828-842 | `TIMINGS_RFC_REFI.tRFC` (16), `REF_TIMING_PB.trfc_pb` (0) |

: Table 10.7: Which block enforces each JEDEC constraint in pumice

The reset values are from RDL:178-234 (`TIMINGS_RP_AP`: SRDL:238-239, RDL:231-234). The lookahead bits are advisory; the
fire reads only the live bits.

## Refresh preemption

Refresh does not interrupt a command; it removes demand and then takes the
fire.

1. `refresh_req` rises (registered, Figure 10.8). From that cycle the
   decode makes no new request for any bank (REFab) or for the target bank
   (REFpb): the demand block (Figure 10.2). The record lock ends
   (AB:2554-2659).
2. The override's next state (AB:1758-1817) issues a PRE to each open
   bank, lowest first, as each becomes `safe_pre`. Columns already in the
   winner register may still fire first if their gate is open; no new ones
   follow.
3. When every bank is ACT-ready, tRFC is idle and no ACT fired last cycle
   (`w_ref_safe`, AB:1727-1742), the override is REF. It goes through the
   override register (one cycle, AB:1845 on) and fires when the command
   FIFO is ready.
4. `refresh_grant_o` pulses in the push cycle (AB:2272-2273). The refresh
   controller retires one backlog entry; the core loads `r_rfc_cnt` with
   tRFC. While it runs, ACTs are blocked. The grant needs `init_done`:
   while it is low the override carries only the init plane's commands
   (AB:1764-1777), and a REF among those belongs to the init sequence and
   does not retire a backlog entry.
5. If the drain flag is up the override stays and issues the next REF when
   tRFC is idle; otherwise demand resumes.

The same override carries the training plane's maintenance command, at
lower priority than refresh: PRE each open bank, then the command once all
banks are ACT-ready, tRFC is idle, the column spacing has run out and reads
have been quiet 24 cycles (`MAINT_RD_QUIET`, AB:1949-1957). Init commands
have the highest priority and bypass the register while `init_done` is low
(AB:1855, AB:1905-1909). The timeout PRE of the page policy has the lowest priority
of all and fires only in a cycle with no override and no demand winner
(AB:2069-2074).

## CSR inputs the plane consumes

| Register (offset) | Field | Reset | Drives | Where |
|---|---|---|---|---|
| `TIMINGS_RC_RCD_RP_RAS` (0x010) | tRC, tRCD, tRP, tRAS | 60, 15, 15, 40 | Bank timers | RDL:178-181 |
| `TIMINGS_RFC_REFI` (0x014) | tRFC, tREFI | 16, 1950 | `r_rfc_cnt`, refresh interval | RDL:192-193 |
| `TIMINGS_RRD_FAW_WTR_CCD` (0x018) | tRRD, tFAW, tWTR, tCCD | 6, 35, 4, 4 | Global timers, `r_tccd_fwd` | RDL:201-204 |
| `TIMINGS_CL_CWL_WR` (0x01C) | tWR | 15 | Bank timers. The register's `tRFCpb` field (reset 70, RDL:215) is not connected (open question 8) | RDL:214 |
| `TIMINGS_RTP_RTW` (0x054) | tRTP, tRTW | 4, 6 | Bank timers, global timers | RDL:225-226, PT:552 |
| `TIMINGS_RP_AP` (0x078) | tRP_AP_RD, tRP_AP_WR | 15, 15 | tRP after an AP self-close | SRDL:238-239, RDL:231-234 |
| `PHY_TIMING` (0x064) | memtype, refresh_burst | 0, 1 | REFpb select, drain quota | RDL:297-301, PT:559 |
| `SCHED_POLICY` (0x068) | dual_issue, fast_rd_release, fast_rearm_span | 1, 1, 1 | Row lane enable, fast release, its re-arm rule | SRDL:107-117, RDL:678-684, PT:582-584 |
| `SCHED_POLICY` (0x068) | dir_mode | 1 | Read-priority mode of the direction register, through the knob latch | SRDL:129, RDL:683, PT:608 |
| `SCHED_POLICY` (0x068) | order_mode, prio_sub, row_sel, col_sel, access_pref, qos_en | 0 | Nothing on this core (open question 5) | SRDL:75-102 |
| `SCHED_WR_WM` (0x06C) | wr_high_wm, wr_low_wm, wr_batch_max | 2, 1, 16 | The two watermarks: nothing on this core (open question 5). `wr_batch_max`: the direction batch cap, used only with `dir_mode` 0 (open question 6) | SRDL:167-177, RDL:686-691 |
| `SCHED_DIR_RP` (0x194) | wr_starve, wr_burst | 512, 128 | Read priority: write starvation bound and write hold cap, through the knob latch | SRDL:264-271, RDL:955-958, PT:609-610 |
| `SCHED_KNOBS` (0x1A0) | close_on_drain, pp_open_drain_arm, bank_ap_drain_armed, bank_ap_sibling_hold, bank_row_fire_stale, bank_dir_owns_rows, bank_dir_hold_idle | 1, 1, 1, 1, 1, 0, 0 | Pick-core and page-policy knobs, through the knob latch | SRDL:315-333, RDL:960-978, PT:588-607 |
| `SCHED_KNOBS` (0x1A0), `SCHED_FR_DIR` (0x1A4) | the ten `fr_*` bits; wr_starve, wr_burst, dir_idle | chapter 16 | Nothing on this core: knobs of the per-entry core | SRDL:316-325, SRDL:349-352, RDL:980-984 |
| `PAGE_POLICY_CFG` (0x070) | policy_mode | 3 | Page policy mode | SRDL:194, RDL:693-695, PT:491 |
| `PAGE_TIMEOUT_CFG` (0x074) | tr_init | 0 | Idle timeout reload (0 = off) | SRDL:212, RDL:697-699, PT:492 |
| `REFRESH_TUNING` (0x048) | page_policy_or | 0 | Legacy `page_policy_i` | RDL:414, PT:380-387 |
| `REF_CTRL` (0x140) | mode, postpone_limit, pullin_limit | 0, 0, 0 | Refresh kind, postpone, pull-in | RDL:730-742, PT:560-564 |
| `REF_TIMING_PB` (0x144) | trefi_pb, trfc_pb | 0, 0 | REFpb interval; tRFC after a REFPB and its release-line span | RDL:757-758, PT:564 |
| `SCHED_DIR_ADAPT` (0x1D0) | en, close_excl, close, wr_hi, wr_lo, idle | 1, 0, 0, 0, 4, 32 | Adaptive direction switch | SRDL:407-415, RDL:934-941, PT:531-537 |
| `SCHED_DIR_STARVE` (0x1D4) | starve | 128 | Other-side wait limit | SRDL:427, RDL:943-945 |
| `SCHED_FAIR_CFG` (0x1AC) | streak_en, streak_cap | 1, 32 | Streak cap | SRDL:376-379, RDL:988-992, PT:529-530 |
| `CTRL` (0x000) | restart_quiesce_en | 0 | Nothing: `RESTART_QUIESCE` 0 | RDL:83 |

: Table 10.8: CSR fields that reach the scheduler plane in pumice, with reset values

`SCHED_POLICY.age_thresh` (reset 0) does not enter the scheduler plane; it
goes to the record store, which sets `age_exceed` (PT:502).

The scheduler registers are one block shared by every controller; the
fields, the rules and every reset are in the shared chapter
[The scheduler register block](../../shared_mas/ch_sched_registers/01_sched_registers.md),
and pumice's wiring of each field is in chapter 16.

**When a write takes effect.** `SCHED_KNOBS`, `SCHED_FR_DIR`,
`SCHED_DIR_RP` and `SCHED_POLICY.dir_mode` go through the knob latch
(`g_knob_latch`, SP:1134-1198): the plane copies them into its own
registers only when no record is valid or pending in either direction and
the core offers no command other than a periodic refresh, for 512
consecutive cycles (`KNOB_QUIET`, SP:1133, SP:1167-1168). A refresh does
not restart that count (memory-controllers BUG-023; before it, a refresh
interval of 512 cycles or less meant the write was never taken, which is
pumice at 50 MHz, 390 cycles, and in LPDDR2 mode at 75 MHz, 292). The
copy is held while a refresh is offered and for tRFC behind it
(`r_maint_hold`, SP:1169-1170, SP:1183-1186), so a write is taken at the
first cycle outside a refresh window after 512 demand-free cycles. The
rule is in the shared scheduler chapter, "The policy knob latch". Until
then the pick core runs on the previous values; out of
reset those are the settings-file values, which are also the register
resets. Read priority enable, write starvation and write burst were
constants in pumice until MC-063 (1, 512 cycles, 128 columns); the values
out of reset are unchanged. The other registers of Table 10.8 reach the
plane directly.

Status the plane returns to CSRs: `STALL_BP`, `STALL_REFRESH`,
`STALL_TURNAROUND`, `STALL_TCCD`, `STALL_ACTLIMIT`, `STALL_BANKTIMER`,
`STALL_NOREQ` at 0x160 to 0x178 (PT:235-241, RDL:836-866; one counter per
idle fire cycle, attributed in the priority order refresh, no request,
back-pressure, turnaround, tCCD, ACT limit, ZQ, bank timer, AB:2808-2824),
and the page-policy counters listed under `mc_page_policy`. The pick event
`pick_evt_o` goes to the perf counters (SP:2023-2036, PC:1523; chapter 14).

## Open questions and stale comments

1. `DEMAND_PIPE (CFG_DEMAND_PIPE)`, 1, is passed with a comment that it is a 75 MHz
   timing stage (PC:1128). On BANK_PICK it is read only inside
   `g_demand_vec` (SP:672-688), which pumice does not build. The parameter
   has no effect.
2. The BANK_PICK branch's unused list names `w_pp_drain_ok` and the
   `wr/rd_sch_*` vectors (SP:1727-1737), yet the pick core connects
   `drain_close_ok_i` (SP:1608) and the streak cap reads the vectors. Stale,
   harmless.
3. The global tCCD countdown and its flag are logic nothing reads
   (SP:1730).
4. `rd_ret_busy_i` is synchronised through two flops (SP:1087-1096) and
   gates nothing: `REF_WAIT_RD_RETURN` defaults to 0 (AB:213) and the plane
   does not pass it. The core's `r_rd_pipe_busy` (AB:1706-1713) is likewise
   unread in this build.
5. The FR-FCFS-only CSR fields (`SCHED_POLICY` order_mode, prio_sub,
   row_sel, col_sel, access_pref, qos_en; `SCHED_WR_WM` wr_high_wm,
   wr_low_wm) are writable and inert. Their names suggest they steer the
   scheduler.
6. `SCHED_WR_WM.wr_batch_max` (reset 16) reaches `dir_batch_max_i`
   (SP:1686) and is the hold cap only when read priority is off. With
   `SCHED_POLICY.dir_mode` 1, the reset, a read hold has no cap and a write
   hold is capped by `SCHED_DIR_RP.wr_burst`, reset 128 (AB:2760-2762). So
   out of reset the field has no effect; it takes effect when a host
   clears `dir_mode`.
7. `wr_commit_cand_o`, `rd_issue_cand_o` and `cand_second_o` are left
   open (PC:1295-1298); `cand_second_o` is constant 0 under exact records.
8. `TIMINGS_CL_CWL_WR.tRFCpb` (reset 70, RDL:215) is writable and connected
   to nothing in the pumice RTL. The tRFC after a REFPB comes from
   `REF_TIMING_PB.trfc_pb` (reset 0, PT:564), and at 0 the core falls back
   to tRFC (AB:829-830). A host that programs the first field changes
   nothing.

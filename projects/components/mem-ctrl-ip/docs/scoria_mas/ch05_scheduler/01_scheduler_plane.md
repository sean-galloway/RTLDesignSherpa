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


# The Scheduler Plane as scoria Builds It: `mc_scheduler_plane`

scoria builds the family's common scheduler core, `mc_scheduler_plane`, as
`u_sched_plane` (`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:1105-1368`).
The module is the one pumice builds, with the same pick core. Its internals
(the pick, the direction register, the streak cap, the command release and
its FIFO, JEDEC timing enforcement, refresh preemption) are described in the
pumice book's chapter "The Scheduler Plane in pumice, `mc_scheduler_plane`"
and are not repeated here. This chapter gives what scoria passes, where
scoria differs from pumice, and which run-time knobs are live.

Citations to the module use SP for `common-ip/rtl/macro/mc_scheduler_plane.sv`
and AB for `common-ip/rtl/fub/mc_cmd_arb_bank.sv`.

### Figure 10.1: mc_scheduler_plane as scoria builds it: BANK_PICK on exact head records, with init, refresh and ZQ requests from outside the plane

![mc_scheduler_plane as scoria builds it: BANK_PICK on exact head records, with init, refresh and ZQ requests from outside the plane](../assets/graphviz/10_scoria_sched_plane.png)

**Source:** [10_scoria_sched_plane.dot](../assets/graphviz/10_scoria_sched_plane.dot)

Figure 10.1 shows the plane as scoria configures it. Head records arrive
from the store. Three request sources are outside the plane: the init
sequencer, the refresh control and the training plane's ZQCS request. The
plane's own init, mode-register and refresh generate branches are not built
(`HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER`, `HAS_REFRESH_CTRL` = 0,
`scoria_core.sv:1117-1119`; SP `g_no_init` `:761`, `g_no_mode_reg` `:801`,
`g_no_refresh` `:849`). The pick core is `mc_cmd_arb_bank`
(`g_bank_pick.u_bank_pick`, SP`:1511-1665`). Accepted commands pass through
the command FIFO and `mc_cmd_release` (SP`:1863-1941`) to the DFI plane.
`cmd_accept_o` is taken at the pick (SP`:1953`); the core uses it for the
restart-quiesce command counter.

## Parameters scoria passes

| Parameter | scoria | Effect on scoria |
|---|---|---|
| `SCHED_CORE` | `BANK_PICK` | builds `mc_cmd_arb_bank`; `mc_cmd_arb_frfcfs` (SP`:1680-1710`) is not built |
| `HEAD_EXACT` | 1 | exact head records from the store |
| `REC_LOCK` | 1 (`:1157`) | the record lock |
| `CAM_LOOKUP` | row-hit lane (`:1158`) | one lookup lane |
| `HAS_ZQ` | 1 (`:1115`) | the ZQ request port (`:1365-1367`) |
| `HAS_STREAK_CAP` | 1 | `g_streak_cap` (SP`:1152`) |
| `HAS_RD_PRIO` | 1 (`:1128`) | read priority is built; enabled at run time by `SCHED_KNOBS.bank_rd_prio` |
| `DIR_ADAPT` | 1 (`:1131`) | the adaptive read / write switch is built, and held on by a constant |
| `DUAL_ISSUE` | 1 | the row lane |
| `FAST_RD_RELEASE` | 1 | fast read release in the command release |
| `RESTART_QUIESCE` | 1 | the plane's side of restart quiesce; enable from `r_rq_en` (`:1166`) |
| `RUNTIME_POLICY_KNOBS` | 1 (`:1148`) | the knob latch |
| `CLOSE_ON_DRAIN` | 1 (`:1123`) | knob-latch reset of `close_on_drain` |
| `BANK_DRAIN_CLOSE_ARMED` | 1 (`:1127`) | fixed at build |
| `BANK_AP_DRAIN_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE` | 1, 1, 1 (`:1124-1126`) | knob-latch resets, equal to scoria's CSR resets and to pumice's build values (changed from 0 on 2026-12-28) |
| `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` | 0, 0 | knob-latch resets |
| `PP_OPEN_DRAIN_ARM` | 1 (`:1143`) | knob-latch reset of `pp_open_drain_arm` |
| `PREPICK_AP_LAST`, `AP_NEXT_ROW_EARLY`, `AP_GUARD_SAME_ROW`, `PRE_EARLY`, `AP_ON_CONFLICT`, `FR_RD_PRIO`, `FR_REF_EARLY`, `FR_ANRE_LANE`, `FR_PRE_HOLD_HIT`, `FR_AP_DRAIN_OPEN`, `FR_WR_STARVE`, `FR_WR_BURST`, `FR_DIR_IDLE` | 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 512, 128, 32 | knob-latch resets only. Read by the FR-FCFS core, which scoria does not build: inert |
| `FR_FAST_CLASSIFY` | 1 (`:1142`) | a parameter of `mc_cmd_arb_frfcfs` (SP`:1710`): inert |
| `DEMAND_PIPE` | 1 (`:1132`) | acts only in `g_demand_vec` (SP`:657-673`); BANK_PICK builds `g_demand_rec` (SP`:648-656`): inert |
| `ROW_HIT_HELD` | 1 | `ROW_HIT_HELD_EFF` is 0 on BANK_PICK (SP`:607`): inert |
| `RUNTIME_PICK_MODES` | 1 | the pick-mode inputs are unread on BANK_PICK (SP`:1667-1677`): inert |
| `HAS_CMD_HISTORY` | not passed: default 0 | the plane's command-history scoreboard (SP`:1972`) is not built, whatever `CMD_HISTORY_EN` is |
| `CMD_FIFO_DEPTH`, `STREAK_COL_N`, `FAST_REARM_SPAN` | not passed: defaults 16, 2048, 0 | |

: Table 10.1: mc_scheduler_plane parameters in scoria_core

## Where scoria differs from pumice

- **Init, mode register and refresh are outside the plane.** scoria uses
  the DDR3 blocks `mc_xddr3_init_sequencer`, `mc_xddr3_mode_register` and
  `mc_xddr3_refresh_ctrl` and connects them to the plane's request ports
  (`:1236-1245`). The plane's refresh CSR copies are driven with the
  postpone, pull-in and per-bank interval values at 0 (`:1210-1218`).
- **ZQ.** `HAS_ZQ` is 1; the ZQCS request comes from the training plane.
- **Knob-latch resets.** scoria passes `BANK_AP_DRAIN_ARMED`,
  `BANK_AP_SIBLING_HOLD` and `BANK_ROW_FIRE_STALE` as 1, the reset values of
  its own `SCHED_KNOBS` fields. The latch therefore resets to what the CSR
  block resets to, and a host that never writes `SCHED_KNOBS` sees no
  change when the latch first takes the CSR values. The three were 0 until
  2026-12-28; they now equal pumice's build values. The board comparison
  behind the change is in "Area and timing" and in memory-controllers
  ISSUE-031. `SCHED_KNOBS.bank_rd_prio` stays at reset 0, where pumice
  builds read priority at 1: on the board it raises four multi-generator
  column-major cells and lowers three mixed cells, and is left to a ruling.
- **The adaptive read / write switch is constant.** scoria has no CSR for
  it. The enable and the thresholds are the core's constants
  (`:1292-1298`): enable 1, write-high 0, write-low 4, idle 32, starve 128,
  close 0.
- **Bank groups.** `t_ccd_l`, `t_ccd_s`, `t_rrd_l`, `t_rrd_s` are tied to 0
  (`:1204-1207`) and `cmd_bg_o` is open (`:1364`).
- **Auto-precharge mode and timeout inputs** are tied to 0 (`:1246-1249`).
- **Fairness.** `fair_en_i` is `SCHED_FAIR_CFG.streak_en` gated by
  `!bc4_otf` (`:1168`). Burst chop is not built; setting `bc4_otf` only
  turns the cap off.
- **The row lane** is enabled only when the memory type is DDR3
  (`w_dual_en`, `:562-565`).

## The knob latch

### Figure 10.2: Knob latch (g_knob_latch): CSR knob values reach the pick only after 512 quiet cycles

![Knob latch (g_knob_latch): CSR knob values reach the pick only after 512 quiet cycles](../assets/graphviz/12_scoria_knob_latch.png)

**Source:** [12_scoria_knob_latch.dot](../assets/graphviz/12_scoria_knob_latch.dot)

With `RUNTIME_POLICY_KNOBS` = 1 the plane does not use the CSR knob values
directly. Figure 10.2 shows `g_knob_latch` (SP`:1075-1140`).

- The core packs the `SCHED_KNOBS` and `SCHED_FR_DIR` fields into
  `w_knobs`, a `mc_sched_knobs_t` (`scoria_core.sv:899-922`;
  `common-ip/rtl/includes/mc_common_pkg.sv:285-310`).
- `w_busy` is true when any store slot is valid or pending, a command is
  being picked, or the row lane fires (SP`:1116-1117`).
- `r_quiet` counts cycles with `w_busy` false, up to `KNOB_QUIET` = 512
  (SP`:1086`, `:1127-1128`).
- `w_take` is true when the plane is not busy and the count has reached 512
  (SP`:1118`). On `w_take` the latch loads `knobs_i`, the read-priority
  enable and its two thresholds (SP`:1129-1134`).
- At reset the latch holds `KNOB_RST`, built from the plane's parameters
  (SP`:1088-1108`), read priority off, starve 512 and burst 128
  (SP`:1121-1125`).

A knob written while traffic runs therefore has no effect until the
controller has been idle for 512 cycles. `SCHED_FAIR_CFG`, `SCHED_POLICY`,
`SCHED_WR_WM` and the page policy do not pass through the latch.

## Live and inert run-time knobs

Table 10.2 gives every scheduler knob of the CSR block and what it does on
scoria. "Latch" means the value passes through the knob latch.

| CSR field | Path | On scoria |
|---|---|---|
| `SCHED_KNOBS.close_on_drain` | latch | live (AB`:598-603`) |
| `SCHED_KNOBS.pp_open_drain_arm` | latch | live: the page policy's `open_drain_arm_i` (SP`:879`) |
| `SCHED_KNOBS.bank_ap_drain_armed`, `bank_ap_sibling_hold`, `bank_row_fire_stale`, `bank_dir_owns_rows` | latch | live (AB`:598-603`) |
| `SCHED_KNOBS.bank_rd_prio` | latch (`r_rp_en`) | live: read priority enable (AB`:2351`) |
| `SCHED_BANK_DIR.wr_starve`, `wr_burst` | latch | live: read-priority thresholds (AB`:2503-2506`) |
| `SCHED_KNOBS.bank_dir_hold_idle` | latch | no effect while the adaptive switch is on: the hold-idle term (AB`:1327-1329`) is not selected when `dir_adapt_en_i` is 1 (AB`:1331-1333`, `:2470`), and scoria ties it to 1. Read from the code, not simulated |
| `SCHED_KNOBS.fr_*` (ten fields) | latch | inert: read only by `mc_cmd_arb_frfcfs` |
| `SCHED_FR_DIR.*` | latch | inert: same |
| `SCHED_FAIR_CFG.streak_en`, `streak_cap` | direct | live: the streak cap |
| `SCHED_FAIR_CFG.bc4_otf` | direct | 1 turns the streak cap off; burst chop is not built |
| `SCHED_POLICY.dual_issue` | direct | live: row lane enable (DDR3 only) |
| `SCHED_POLICY.fast_rd_release` | direct | live |
| `SCHED_POLICY.age_thresh` | direct, to the store | live: sets `age_exceed` in the head records, which the pick reads (AB`:659`, `:952`, `:983`) |
| `SCHED_POLICY.order_mode`, `prio_sub`, `row_sel`, `col_sel`, `access_pref`, `qos_en` | direct | inert: unread on BANK_PICK (SP`:1667-1677`) |
| `SCHED_WR_WM.wr_batch_max` | direct | live: `dir_batch_max_i` (SP`:1625`) |
| `SCHED_WR_WM.wr_high_wm`, `wr_low_wm` | direct | inert: unread on BANK_PICK (SP`:1667-1677`) |
| `PAGE_POLICY_CFG.policy_mode`, `PAGE_TIMEOUT_CFG` | direct | live: the page policy |

: Table 10.2: Scheduler knobs, live and inert on scoria

## Ports tied off

`rd_sch_pend_i` is 0 (`:1257`); the head-release inputs are 0 (`:1261`,
`:1275`); the push bank and row inputs are 0 (`:1276-1279`); the maintenance
request port is tied off (`:1343-1351`); `cmd_extra_o` and `pick_evt_o` are
open (`:1329-1341`, `:1357`). The direction debug outputs feed the Ocelus
plane (`:1358-1361`).

## Open questions

- `FR_FAST_CLASSIFY` = 1 and `DEMAND_PIPE` = 1 are passed but change
  nothing on BANK_PICK. Whether they are kept on purpose is not recorded.
- The effect of `bank_dir_hold_idle` was read from the code and not
  simulated.
- The adaptive switch thresholds are constants. Whether scoria should have
  CSR fields for them, as pumice does, is open.

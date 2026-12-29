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
`u_sched_plane` (`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:1113-1399`).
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
`scoria_core.sv:1125-1127`; SP `g_no_init` `:776`, `g_no_mode_reg` `:816`,
`g_no_refresh` `:864`). The pick core is `mc_cmd_arb_bank`
(`g_bank_pick.u_bank_pick`, SP`:1569-1723`). Accepted commands pass through
the command FIFO and `mc_cmd_release` (SP`:1921-1999`) to the DFI plane.
`cmd_accept_o` is taken at the pick (SP`:2021`); the core uses it for the
restart-quiesce command counter.

## Parameters scoria passes

The plane has 51 policy parameters. `scoria_core` binds every one of them
from the settings file `scoria_sched_cfg.svh` (`:1131-1189`): 45 as
`.X(CFG_X)` and six in the test form, where the core has a parameter `X`
whose default is `CFG_X` and the instance has `.X(X)`. Table 10.1 gives the
value of each and what it does on scoria; "test form" marks the six.

| Parameter | scoria | Effect on scoria |
|---|---|---|
| `NUM_ENTRIES` | 16, test form (`:1131`) | store slots per direction the plane sees |
| `SCHED_CORE` | 1, `BANK_PICK` (`:1132`) | builds `mc_cmd_arb_bank`; `mc_cmd_arb_frfcfs` (`g_arbiter`, SP`:1738`) is not built |
| `HEAD_EXACT` | 1 (`:1133`) | exact head records from the store |
| `CAM_LOOKUP` | 1, the row-hit lane (`:1134`) | one lookup lane |
| `REC_LOCK` | 1 (`:1135`) | the record lock |
| `GATED_ROW` | 0 (`:1136`) | a gated record is not a row candidate |
| `DUAL_ISSUE` | 1, test form (`:1138`) | the row lane |
| `FAST_RD_RELEASE` | 1, test form (`:1139`) | fast read release in the command release |
| `FAST_REARM_SPAN` | 1 (`:1140`) | the span re-arm of the fast release is built; its run-time select `fast_rearm_span_i` is `SCHED_POLICY.fast_rearm_span`, reset 1 (`:1195`). The select was tied to the constant until memory-controllers MC-063 |
| `CLOSE_ON_DRAIN` | 1 (`:1142`) | knob-latch reset of `close_on_drain` |
| `BANK_AP_DRAIN_ARMED`, `BANK_AP_SIBLING_HOLD`, `BANK_ROW_FIRE_STALE` | 1, 1, 1 (`:1143`, `:1145`, `:1146`) | knob-latch resets, equal to scoria's CSR resets and to pumice's build values (changed from 0 on 2026-12-28) |
| `BANK_DRAIN_CLOSE_ARMED` | 1 (`:1144`) | fixed at build |
| `LANE_AGED`, `PRE_COURTESY_AGED` | 1, 1 (`:1147-1148`) | the values a BANK_PICK build had by default before the settings file named them |
| `RESTART_QUIESCE` | 1, test form (`:1149`) | the plane's side of restart quiesce; enable from `r_rq_en` (`:1198`) |
| `HAS_RD_PRIO` | 1 (`:1151`) | read priority is built; enabled at run time by `SCHED_POLICY.dir_mode` |
| `RD_PRIO_EN`, `WR_STARVE`, `WR_BURST` | 1, 512, 128 (`:1152-1154`) | knob-latch resets of the read-priority enable and its two thresholds; new plane parameters in MC-063. Equal to the resets of `SCHED_POLICY.dir_mode` and `SCHED_DIR_RP` |
| `DIR_OWNS_ROWS`, `DIR_HOLD_IDLE` | 0, 0 (`:1155-1156`) | knob-latch resets |
| `DIR_ADAPT` | 1 (`:1157`) | the adaptive read / write switch is built; its enable and thresholds are the `SCHED_DIR_ADAPT` and `SCHED_DIR_STARVE` registers |
| `HAS_STREAK_CAP` | 1 (`:1159`) | `g_streak_cap` |
| `STREAK_COL_N` | 2048 (`:1160`) | the streak cap's column backstop; the plane default, now passed |
| `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE`, `PP_TELEMETRY` | 1, 1, 1 (`:1162-1164`) | the page-policy engine, its idle-timeout close and its counters |
| `PP_OPEN_DRAIN_ARM` | 1 (`:1165`) | knob-latch reset of `pp_open_drain_arm` |
| `DEMAND_PIPE` | 1 (`:1166`) | acts only in `g_demand_vec`; BANK_PICK builds `g_demand_rec`: inert |
| `BANK_TW`, `BANK_EVT_REG` | 8, 1 (`:1168-1169`) | per-bank timer width; bank timers load one register after the fire strobe |
| `HAS_STALL_STATS` | 1 (`:1170`) | the stall counters behind the `STALL_*` registers |
| `RUNTIME_POLICY_KNOBS` | 1 (`:1172`) | the knob latch |
| `RUNTIME_PICK_MODES` | 1, test form (`:1174`) | the pick-mode inputs are unread on BANK_PICK: inert |
| `PREPICK_AP_LAST`, `AP_NEXT_ROW_EARLY`, `AP_GUARD_SAME_ROW`, `PRE_EARLY`, `AP_ON_CONFLICT` | 0, 1, 1, 1, 1 (`:1175-1179`) | knob-latch resets only. Read by the per-entry core, which scoria does not build: inert |
| `FR_AP_DRAIN_OPEN`, `FR_ANRE_LANE`, `FR_REF_EARLY`, `FR_PRE_HOLD_HIT`, `FR_RD_PRIO`, `FR_WR_STARVE`, `FR_WR_BURST`, `FR_DIR_IDLE` | 0, 1, 1, 1, 1, 512, 128, 32 (`:1180-1183`, `:1185-1188`) | knob-latch resets only: inert |
| `FR_FAST_CLASSIFY` | 1 (`:1184`) | a parameter of `mc_cmd_arb_frfcfs`: inert |
| `ROW_HIT_HELD` | 1, test form (`:1189`) | acts only with the per-entry core: inert |

: Table 10.1: The 51 policy parameters of mc_scheduler_plane as scoria_core binds them

Not policy, and so not in the settings file: `HAS_ZQ` 1 (`:1123`, the ZQ
request port `:1396-1397`); `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER`,
`HAS_REFRESH_CTRL` 0 (`:1125-1127`); the geometry and `CMD_DELAY`
(`:1115-1122`). `HAS_CMD_HISTORY` is not passed, so the plane's
command-history scoreboard is not built whatever `CMD_HISTORY_EN` is, and
`CMD_FIFO_DEPTH` is not passed, so it is the default 16.

scoria's scheduler settings are in one file,
`research-ip/scoria-ddr3-lpddr3/rtl/includes/scoria_sched_cfg.svh`, included
at the head of the parameter list of `scoria_core`, `scoria_top` and
`scoria_top_geared`. It declares the same 57 `CFG_*` names (29 until
memory-controllers MC-063), in the same order, as every other controller's
file: the 51 policy parameters of Table 10.1 and six run-time ties
(`CFG_DIR_WR_HI` 0, `CFG_DIR_WR_LO` 4, `CFG_DIR_IDLE` 32, `CFG_DIR_STARVE`
128, `CFG_FAIR_CAP` 32, `CFG_REC_FAIR_AGE` 2048), which are register resets
or, for the last, the store's parameter. The reference for the research
class is pumice's. Three scoria values differ from pumice's, each with its
reason in the file:

| Setting | scoria | pumice | Reason given in the file | Effect on scoria |
|---|---|---|---|---|
| `CFG_RESTART_QUIESCE` | 1 | 0 | a DDR3 restart drops RESET#, so the banks must be closed first | live: the restart quiesce |
| `CFG_RUNTIME_PICK_MODES` | 1 | 0 | not yet aligned | none: read by the per-entry core only |
| `CFG_FR_FAST_CLASSIFY` | 1 | 0 | not yet aligned | none: a parameter of the per-entry core |

: Table 10.2: The three scheduler settings where scoria differs from pumice

The shared scheduler chapter's section
["Which controller sets what"](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md)
compares the files: Tables 8.2a and 8.2b of the common-ip MAS give the settings that differ
between controllers, Table 8.2c there all 57 values, and Tables 8.2d and 8.2e
the binding form and the knob latch per controller.
No value of the 29 settings that existed before MC-063 changed in scoria's
file, and each of the 28 added settings has the value the instance already
passed or the plane's default, so the pick logic scoria builds is the same.
What MC-063 changed for scoria is in the registers: two resets, the
read-priority reset of the knob latch, and the adaptive switch and the span
select becoming register fields (the registers chapter, Table 17.7).
`research-ip/scoria-ddr3-lpddr3/dv/tests/macro/test_scoria_sched_binding.py`
holds the binding, and
`common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds the files and
the register resets aligned.

## Where scoria differs from pumice

- **Init, mode register and refresh are outside the plane.** scoria uses
  the DDR3 blocks `mc_xddr3_init_sequencer`, `mc_xddr3_mode_register` and
  `mc_xddr3_refresh_ctrl` and connects them to the plane's request ports
  (`:1268-1277`). The plane's refresh CSR copies are driven with the
  postpone, pull-in and per-bank interval values at 0 (`:1242-1250`).
- **ZQ.** `HAS_ZQ` is 1; the ZQCS request comes from the training plane.
- **Knob-latch resets.** For every field of `mc_sched_knobs_t`, and since
  MC-063 for the read-priority enable and its thresholds as well, the latch
  resets to what the CSR block resets to, so a host that never writes the
  scheduler registers sees no change when the latch first takes the CSR
  values. `BANK_AP_DRAIN_ARMED`, `BANK_AP_SIBLING_HOLD` and
  `BANK_ROW_FIRE_STALE` were 0 until 2026-12-28; they now equal pumice's
  build values. The board comparison behind that change is in "Area and
  timing" and in memory-controllers ISSUE-031.
- **Read priority.** The enable is `SCHED_POLICY.dir_mode`, reset 1
  (`CFG_RD_PRIO_EN`, pumice's value), with the thresholds
  `SCHED_DIR_RP.wr_starve` 512 and `wr_burst` 128. Until MC-063 the enable
  was scoria's own field `SCHED_KNOBS.bank_rd_prio` and the thresholds were
  in `SCHED_BANK_DIR` at `0x1A8`; scoria now uses the family's fields. The
  enable is not a field of `mc_sched_knobs_t`: the latch holds it in
  `r_rp_en`, which now resets to the plane parameter `RD_PRIO_EN`
  (SP`:1175`), 1 on scoria. Before MC-063 `r_rp_en` reset to the literal 0,
  so read priority was off from reset until the latch first took the CSR
  values, after 512 quiet cycles; it is now on from reset. On the board,
  against the build with read priority at reset 0, read priority raises
  four multi-generator column-major cells and lowers three `windows` mixed
  cells; the numbers are in "Area and timing", and they were measured
  before MC-063.
- **Fast re-arm on the span rule.** `FAST_REARM_SPAN` is 1 since
  2026-12-28 (pumice's value). The run-time select is
  `SCHED_POLICY.fast_rearm_span`, reset 1, since MC-063.
- **The adaptive read / write switch is on registers.** Until MC-063 scoria
  had no CSR for it and the enable and thresholds were constants in the
  core. They are now the core ports `dir_adapt_en_i`, `dir_wr_hi_i`,
  `dir_wr_lo_i`, `dir_idle_i`, `dir_starve_i`, `dir_close_i` and
  `dir_close_excl_i` (`:1323-1329`), driven by `SCHED_DIR_ADAPT` and
  `SCHED_DIR_STARVE`, as on pumice. The resets are the old constants:
  enable 1, write-high 0, write-low 4, idle 32, starve 128, close 0,
  close-exclusive 0. The pick core reads these ports directly, not through
  the knob latch.
- **Bank groups.** `t_ccd_l`, `t_ccd_s`, `t_rrd_l`, `t_rrd_s` are tied to 0
  (`:1236-1239`) and `cmd_bg_o` is open (`:1395`).
- **Auto-precharge mode and timeout inputs** are tied to 0 (`:1278-1281`).
- **Fairness.** `fair_en_i` is `SCHED_FAIR_CFG.streak_en` gated by
  `!bc4_otf` (`:1200`). `fair_cap_i` is `SCHED_FAIR_CFG.streak_cap`
  (`:1201`), reset 32 columns since 2026-12-28 (`CFG_FAIR_CAP`, pumice's
  value; 16 before). Burst chop is not built; setting `bc4_otf` only
  turns the cap off.
- **The row lane** is enabled only when the memory type is DDR3, the row
  phase differs from both column phases and one column command is packed
  per DFI word (`w_dual_en`, `:571-573`). `SCHED_POLICY.dual_issue` resets
  to 1 since MC-063 (0 before), but the three phase fields of `DFI_PHASE`
  reset equal, so the lane is still off out of reset.

## The knob latch

### Figure 10.2: Knob latch (g_knob_latch): CSR knob values reach the pick only after 512 quiet cycles

![Knob latch (g_knob_latch): CSR knob values reach the pick only after 512 quiet cycles](../assets/graphviz/12_scoria_knob_latch.png)

**Source:** [12_scoria_knob_latch.dot](../assets/graphviz/12_scoria_knob_latch.dot)

With `RUNTIME_POLICY_KNOBS` = 1 the plane does not use the CSR knob values
directly. Figure 10.2 shows `g_knob_latch` (SP`:1134-1199`). The latch is
described for all controllers in the shared scheduler chapter (Table 8.2e of the common-ip MAS);
what follows is scoria's wiring.

- The core packs the `SCHED_KNOBS` and `SCHED_FR_DIR` fields into
  `w_knobs`, a `mc_sched_knobs_t` (`scoria_core.sv:907-930`;
  `common-ip/rtl/includes/mc_common_pkg.sv:285-310`).
- `w_maint` is true when the pick core offers periodic maintenance: a REF,
  a REFPB or a ZQCS (SP`:1165-1166`).
- `w_busy` is true when any store slot is valid or pending, a command that
  is not periodic maintenance is being picked, or the row lane fires
  (SP`:1167-1168`).
- `r_quiet` counts cycles with `w_busy` false, up to `KNOB_QUIET` = 512
  (SP`:1133`, `:1180-1181`).
- `r_maint_hold` is loaded when a maintenance command is accepted, with
  `t_rfc_i` behind a REF or a REFPB and `t_zqcs_i` behind a ZQCS, and counts
  down to 0 (SP`:1183-1186`). The pick core loads its own tRFC and tZQCS
  counters from the same inputs in the same cycle (AB`:835-849`, `:877-882`).
- `w_take` is true when the plane is not busy, no maintenance command is
  offered, the count has reached 512 and `r_maint_hold` is 0
  (SP`:1169-1170`). On `w_take` the latch loads `knobs_i`, the read-priority
  enable `sched_rd_prio_en_i` and its two thresholds `sched_wr_starve_i` and
  `sched_wr_burst_i` (SP`:1187-1192`).
- At reset the latch holds `KNOB_RST`, built from the plane's parameters
  (SP`:1135-1155`), and the read-priority enable, starve and burst from
  `RD_PRIO_EN`, `WR_STARVE` and `WR_BURST` (SP`:1175-1178`): 1, 512 and 128
  on scoria. Every latched value therefore resets to its register's reset
  and nothing changes at the first take. Until MC-063 the three
  read-priority registers reset to the literals 0, 512 and 128.

A refresh or a ZQCS does not restart the count (memory-controllers
BUG-023). Before that fix it did, and the latch could take only when the
refresh interval was longer than about 513 controller cycles; scoria's
board point, 7.8 us at 100 MHz, is 780. Now the take is the first cycle
outside a refresh or ZQCS window after 512 demand-free cycles, at any
refresh interval.

A knob written while traffic runs therefore has no effect until the
controller has been idle for 512 cycles. That holds for `SCHED_KNOBS`,
`SCHED_FR_DIR`, `SCHED_DIR_RP` and `SCHED_POLICY.dir_mode`. The other
`SCHED_POLICY` fields, `SCHED_FAIR_CFG`, `SCHED_WR_WM`, `SCHED_DIR_ADAPT`,
`SCHED_DIR_STARVE` and the page policy do not pass through the latch.

## Live and inert run-time knobs

Table 10.3 gives every scheduler knob of the CSR block and what it does on
scoria. "Latch" means the value passes through the knob latch. Offsets, bits
and resets are in the registers chapter (Table 17.5) and, for the family, in
the shared chapter
[The scheduler register block](../../shared_mas/ch_sched_registers/01_sched_registers.md).

| CSR field | Path | On scoria |
|---|---|---|
| `SCHED_KNOBS.close_on_drain` | latch | live (AB`:598-603`) |
| `SCHED_KNOBS.pp_open_drain_arm` | latch | live: the page policy's `open_drain_arm_i` |
| `SCHED_KNOBS.bank_ap_drain_armed`, `bank_ap_sibling_hold`, `bank_row_fire_stale`, `bank_dir_owns_rows` | latch | live (AB`:598-603`) |
| `SCHED_POLICY.dir_mode` | latch (`r_rp_en`) | live: read priority enable (AB`:2351`). Was `SCHED_KNOBS.bank_rd_prio` until MC-063 |
| `SCHED_DIR_RP.wr_starve`, `wr_burst` | latch | live: read-priority thresholds (AB`:2503-2506`). The register was `SCHED_BANK_DIR` until MC-063 |
| `SCHED_KNOBS.bank_dir_hold_idle` | latch | no effect while the adaptive switch is on: the hold-idle term (AB`:1327-1329`) is not selected when `dir_adapt_en_i` is 1 (AB`:1331-1333`, `:2470`), and `SCHED_DIR_ADAPT.en` resets to 1. Read from the code, not simulated |
| `SCHED_DIR_ADAPT.en`, `wr_hi`, `wr_lo`, `idle`, `close`, `close_excl`; `SCHED_DIR_STARVE.starve` | direct | live: the adaptive read / write switch. New registers on scoria in MC-063 |
| `SCHED_KNOBS.fr_*` (ten fields) | latch | inert: read only by `mc_cmd_arb_frfcfs` |
| `SCHED_FR_DIR.*` | latch | inert: same |
| `SCHED_FAIR_CFG.streak_en`, `streak_cap` | direct | live: the streak cap |
| `SCHED_FAIR_CFG.bc4_otf` | direct | 1 turns the streak cap off; burst chop is not built |
| `SCHED_POLICY.dual_issue` | direct | live: row lane enable (DDR3 only, and only with a row phase clear of the column phases) |
| `SCHED_POLICY.fast_rd_release` | direct | live |
| `SCHED_POLICY.fast_rearm_span` | direct | live: the re-arm rule of the fast release. New field on scoria in MC-063 |
| `SCHED_POLICY.age_thresh` | direct, to the store | live: sets `age_exceed` in the head records, which the pick reads (AB`:659`, `:952`, `:983`) |
| `SCHED_POLICY.order_mode`, `prio_sub`, `row_sel`, `col_sel`, `access_pref`, `qos_en` | direct | inert: unread on BANK_PICK (SP`:1725-1735`) |
| `SCHED_WR_WM.wr_batch_max` | direct | live: `dir_batch_max_i` |
| `SCHED_WR_WM.wr_high_wm`, `wr_low_wm` | direct | inert: unread on BANK_PICK (SP`:1725-1735`) |
| `PAGE_POLICY_CFG.policy_mode`, `PAGE_TIMEOUT_CFG` | direct | live: the page policy. `PAGE_TIMEOUT_CFG.tr_init` resets to 0 since MC-063 (2 before): no idle timer |

: Table 10.3: Scheduler knobs, live and inert on scoria

## Ports tied off

`rd_sch_pend_i` is 0 (`:1289`); the head-release inputs are 0 (`:1293`,
`:1307`); the push bank and row inputs are 0 (`:1308-1311`); the maintenance
request port is tied off (`:1374-1382`); `cmd_extra_o` and `pick_evt_o` are
open (`:1360-1372`, `:1388`). The direction debug outputs feed the Ocelus
plane (`:1389-1392`).

## Open questions

- `CFG_FR_FAST_CLASSIFY` = 1 and `CFG_RUNTIME_PICK_MODES` = 1 differ from
  pumice's 0 and change nothing on BANK_PICK. The settings file marks both
  "not yet aligned". `CFG_DEMAND_PIPE` = 1 equals pumice's and is also
  inert on BANK_PICK.
- The effect of `bank_dir_hold_idle` was read from the code and not
  simulated.
- The `SCHED_DIR_ADAPT` and `SCHED_DIR_STARVE` fields reach the pick core
  without the knob latch. What a write to them does while traffic runs was
  not simulated.
- `SCHED_POLICY.dual_issue` and `PAGE_TIMEOUT_CFG.tr_init` changed reset in
  MC-063 and the read-priority enable is now on from reset. The board
  results in "Area and timing" are from before these changes; there is no
  board result for MC-063.

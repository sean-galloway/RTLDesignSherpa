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


# The scheduler plane: `mc_scheduler_plane`

`mc_scheduler_plane` (`common-ip/rtl/macro/mc_scheduler_plane.sv`) is the plane that decides which DDR command goes out in each controller clock cycle. It sits between the storage-plane and the DFI plane. It reads the storage-plane's registered per-bank head records, the refresh, ZQ, maintenance and init requests and the timing CSRs, and it produces one command word per cycle: a main-lane command (any DRAM op) and, in a `DUAL_ISSUE` build, a row-lane ACT or PRE to another bank beside it. The word waits in a release FIFO and leaves to the DFI plane. The plane owns every JEDEC spacing between commands: the bank timers, the global timers and the fire stage of the pick core are the only place those windows are enforced.

All six controllers build it: granite, gabbro, diorite, pumice and scoria instantiate it in their cores; andesite instantiates it inside its own wrapper `andesite_scheduler_plane`. diorite's core was added on 2026-12-29 (memory-controllers MC-066) and, like andesite, has run in simulation only. Every one of them builds the same pick core, `mc_cmd_arb_bank` (`SCHED_CORE` = `MC_SCHED_BANK_PICK`), and every one of them binds the plane's policy parameters the same way, from its settings file (see "Which controller sets what").

## Block diagram

### Figure SP.1: `mc_scheduler_plane`: head records in, one command word out

![mc_scheduler_plane: head records in, one command word out](../assets/graphviz/sched_plane_overview.png)

**Source:** [sched_plane_overview.dot](../assets/graphviz/sched_plane_overview.dot)

Read it from the top. The head records enter in the centre; with the streak cap built they pass the block mask first. The pick core takes the records, the refresh request (from the refresh controller inside the plane, or from outside), and the ZQ, maintenance and init requests, and fires at most one command word per cycle. Each fire goes three ways: down into the command release line, sideways to the bank and global timers (which answer with the ready bits the next decision reads) and to the page policy, and back up to the storage-plane as a write commit or a read issue (the green edge). The release line holds the word for `CMD_DELAY` cycles, or releases it at once when the fast release is armed, and hands it to the DFI plane.

Dashed blocks are build options: the knob latch (`RUNTIME_POLICY_KNOBS`), the streak cap (`HAS_STREAK_CAP`), the refresh controller (`HAS_REFRESH_CTRL`) and the page policy (`HAS_PAGE_POLICY`). The tables in "Which controller sets what" say who builds which.

**This chapter is shared.** It describes the plane once, controller-neutral (the Micro Architect, 2026-12-27: a plane built the same way by several controllers has one set of Markdown files and one set of figures). What one controller passes, its instance and its measurements are in that controller's book: the chapters "The Scheduler Plane in granite", "The Scheduler Plane in gabbro", "The Scheduler Plane in pumice", "The Scheduler Plane as scoria Builds It" and andesite's "The Scheduler Plane, `andesite_scheduler_plane`".

Citations are `file:line`, read in the working tree of 2026-12-28 with the scheduler convergence (memory-controllers MC-063) applied on top of commit `28a9e041e`. Short forms: `sp:N` is `common-ip/rtl/macro/mc_scheduler_plane.sv`, `ab:N` is `common-ip/rtl/fub/mc_cmd_arb_bank.sv`, `rl:N` is `common-ip/rtl/fub/mc_row_lane.sv`, `bm:N` is `common-ip/rtl/fub/mc_sched_blk_mask.sv`, `bts:N` is `common-ip/rtl/fub/mc_bank_timers.sv`, `bt:N` is `common-ip/rtl/fub/mc_bank_timer.sv`, `gt:N` is `common-ip/rtl/fub/mc_global_timers.sv`, `cr:N` is `common-ip/rtl/fub/mc_cmd_release.sv`, `pp:N` is `common-ip/rtl/fub/mc_page_policy.sv`, `rc:N` is `common-ip/rtl/fub/mc_xddr2_refresh_ctrl.sv` and `pkg:N` is `common-ip/rtl/includes/mc_common_pkg.sv`. Paths are relative to `projects/components/mem-ctrl-ip/`.

The system-level view is the [family HAS](../../family_has/family_has_index.md). The head records are defined in the storage-plane chapters ([`mc_store_bank_fifo`](../ch_store_bank_fifo/01_store.md), [`mc_store_cam`](../ch_store_cam/01_store_cam.md)); the init sequencer and mode register are in [the init plane chapter](../ch_init_plane/01_init_plane.md); the counters that read `pick_evt_o` are in [the performance counters chapter](../ch_perf_counters/01_perf_counters.md).

**What the plane does not do.**

- **It does not store requests.** It holds no address, id or data of a request beyond the AXI id copy the streak cap keeps per slot (`sp:1214-1241`). The command payload (row, column) is read from the storage-plane's per-slot vectors by the fired record's slot (`ab:2175-2197`).
- **It does not format DFI.** The command word leaves as `cmd_*` and `cmd2_*`; phases, CS and address pins are the DFI plane's.
- **No controller builds an init sequencer or a mode register inside it.** All five pass `HAS_INIT_SEQUENCER` 0 and `HAS_MODE_REGISTER` 0; the init command arrives on `init_cmd_*_i` (`sp:345-350`).

## What the plane builds under each store kind

The pick core never sees the storage-plane's entries. It sees, per bank and per direction, a head record and a second record (`mc_head_rec_t`, `pkg:142-184`), and it forms one candidate per **pair**, where pair = 2 x bank + direction, 0 read and 1 write (`ab:20`, `ab:638-646`). The two approved storage-planes deliver those records with different timing, and the plane is parameterised to match.

### Figure SP.2: One candidate per pair, from lagged or from exact records

![One candidate per pair, from lagged or from exact records](../assets/graphviz/sched_plane_candidates.png)

**Source:** [sched_plane_candidates.dot](../assets/graphviz/sched_plane_candidates.dot)

| | `mc_store_bank_fifo` (granite, gabbro, diorite) | `mc_store_cam` (pumice, scoria, andesite) |
|---|---|---|
| What one record is | One queue entry: one DRAM burst | One record: the part of one AR or AW in one page chunk, one or more bursts, stepped in place |
| `head`, `head2` | First and second entry of the bank's queue | The two oldest schedulable records of the bank |
| Record timing | Lagged: one cycle behind a pop | Exact after every edge |
| Plane parameters | `HEAD_EXACT` 0, `REC_LOCK` 0, `CAM_LOOKUP` 0, `HAS_STREAK_CAP` 0 | `HEAD_EXACT` 1, `REC_LOCK` 1, `CAM_LOOKUP` = row-hit lane, `HAS_STREAK_CAP` 1 |
| Core `EXACT_REC` | 0: pop shadow built | 1: no pop shadow |
| Fields `gated`, `more`, `more2`, `gsoon` | Constant 0 | Driven; the core reads them |
| Row-hit lookup lane `rd_lu_i` / `wr_lu_i` | Not connected (default 0, `sp:439-440`) | Connected: a younger row hit when the head is not one |
| Per-slot facts `rd_slot_x_i` / `wr_slot_x_i` | Not connected (default 0, `sp:452-453`) | Connected: `MC_HX_MORE`, `MORE2`, `COLOK`, `GSOON`, `OLDEST` (`pkg:249-257`) |
| Streak cap block mask | Not built | Sent to the store (`rd_sch_blk_o`, `wr_sch_blk_o`); the store leaves blocked records out |

: Table SP.1: What the scheduler plane is given by each storage-plane

**Lagged records and the pop shadow.** With `EXACT_REC` 0 the record still shows the popped head in the cycle after a column fires. The core keeps a one-hot register `r_shadow` of the pair whose column fired last cycle and serves that pair from `head2` for one cycle (`ab:625-630`, `ab:648`, load at `ab:2772`). That is what lets one bank issue a column in consecutive cycles. Because the candidate may be two pops past the entry the decode classified, the fire stage re-checks the candidate's hit (`ab:1992`). The core reports "the candidate is the second record" to the store on `cand_second_o` (`sp:479`); granite, gabbro and diorite connect it (`diorite_core.sv:1187`), the CAM controllers leave it open.

**Exact records and the record lock.** With `EXACT_REC` 1 the shadow is constant 0 (`ab:651`). The plane passes `EXACT_REC` = `HEAD_EXACT || GATED_ROW` (`sp:1591`). `REC_LOCK` requires the BANK_PICK core, `HEAD_EXACT` and `HAS_STREAK_CAP`, or the plane stops elaboration (`sp:533-535`); the core in turn requires `EXACT_REC` for `REC_LOCK` and for `GATED_ROW` (`ab:706-708`, `ab:726-728`).

**The row-hit lane.** With `CAM_LOOKUP[MC_LU_ROW_HIT]` set, a pair whose lane record is valid takes the lane as its candidate unless the head is itself a usable hit or is age-exceeded; under `REC_LOCK` a same-id-gated hit head does not hide the lane (`ab:657-662`). The core also has a re-take rule for a lagged store with lookups (`r_shadow_lu`, `ab:668-671`). No controller builds that combination today: the three bank-FIFO controllers pass no `CAM_LOOKUP`, and the three CAM controllers are exact.

**The block mask.** `mc_sched_blk_mask` (`u_blk_mask`, `sp:1539-1549`) is combinational. With `APPLY` 1 it clears `.vld` of every head, second and lane record whose slot is blocked by the streak cap (`bm:50-64`). The plane passes `APPLY` = `!HEAD_EXACT`, so on the exact store it is a pass-through: the store has already left the blocked records out. It is drawn in Figure SP.2; it has no state.

**The demand view.** The plane derives two things from the head records for its other children (`sp:663-671`): `w_demand`, any head record valid, which the refresh controller and the page policy telemetry read; and the open-row demand per bank, a head record that is a hit, registered (`sp:658-662`) and read by the page policy's idle timers.

## Which controller sets what

### One binding

No policy value is written in a core. Each controller has one settings file, `<controller>_sched_cfg.svh` in its `rtl/includes/`, included at the head of its core's parameter list (andesite also includes it in `andesite_scheduler_plane`). Every file declares the same 57 `CFG_*` names, with the same types, in the same order, so `diff pumice_sched_cfg.svh scoria_sched_cfg.svh` shows the drift between two controllers and nothing else.

Since memory-controllers MC-063 (2026-12-28) every policy parameter `X` of `mc_scheduler_plane` has a line `CFG_X` in the file, and all six instances bind it `.X(CFG_X)` (andesite's in `andesite_scheduler_plane.sv:614-676`, diorite's in `diorite_core.sv:997-1055`). One other form is allowed, for a value a test or a top overrides: the core keeps a parameter with the plane's own name whose default is the setting, `parameter bit X = CFG_X`, and binds `.X(X)`. No literal, no alias and no expression is left in any binding. Before MC-063 the files held 29 settings and the instances bound 5 (pumice), 14 (scoria), 8 (andesite), 13 (granite) and 13 (gabbro) policy parameters from them; the rest were literals, aliases or expressions.

The 57 settings are 51 policy parameters of the plane and 6 run-time ties. A run-time tie is not a plane parameter: it is the value of a plane input port (`dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_starve_i`, `fair_cap_i`) or, for `CFG_REC_FAIR_AGE`, a parameter of `mc_store_cam`. Where the controller has the register, the setting is the register's reset; where it has none, the port is tied to the setting.

| Class | Reference file | Files compared against it |
|---|---|---|
| Research | `research-ip/pumice-ddr2-lpddr2/rtl/includes/pumice_sched_cfg.svh` | `scoria_sched_cfg.svh`, `andesite_sched_cfg.svh` |
| Perf-efficient | `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_sched_cfg.svh` | `gabbro_sched_cfg.svh`, `diorite_sched_cfg.svh` (`diorite_core` binds every line of it since 2026-12-29, MC-066) |

: Table SP.2a: The scheduler settings files

A value that differs from its class reference must carry a `DRIFT` comment that quotes the reference value and gives the reason; a value that is a register reset must equal the reset in the generated register map. `common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds both rules, and since MC-063 also: every plane policy parameter has a setting and every setting is a policy parameter or a declared run-time tie; every instance binds in one of the two forms above, with an empty exception list; every field of the scheduler register block resets to its setting; and the register maps keep one offset per register (the holes rule, see [the scheduler register block](../ch_sched_registers/01_sched_registers.md)).

Drift that remains on 2026-12-29:

| Controller | Setting | Value (reference) | Reason given in the file |
|---|---|---|---|
| scoria | `CFG_RESTART_QUIESCE` | 1 (pumice 0) | a DDR3 restart drops RESET#: the banks must be closed first |
| scoria | `CFG_RUNTIME_PICK_MODES` | 1 (pumice 0) | not yet aligned (MC-063); read by the per-entry core only, inert at BANK_PICK |
| scoria | `CFG_FR_FAST_CLASSIFY` | 1 (pumice 0) | scoria TASK-010 set it for its 100 MHz build; not yet aligned (MC-063); read by the per-entry core only, inert at BANK_PICK |
| andesite | `CFG_DUAL_ISSUE` | 0 (pumice 1) | `mc_dfi_4p0_plane` has no row lane |
| gabbro | `CFG_RESTART_QUIESCE` | 1 (granite 0) | a DDR3 restart drops RESET#: the banks must be closed first |
| gabbro | `CFG_NUM_ENTRIES` | 16 (granite 8) | the DDR3 write-to-reopen is 11 controller cycles against granite's 8; a pool of 8 leaves each bank queue one deep, the head sees no follower and every command closes its row (board -6.1 percent at 8, -0.2 percent at 16 with 8-deep queues); since 2026-12-29, memory-controllers MC-065 |
| diorite | `CFG_NUM_ENTRIES` | 16 (granite 8) | DDR4 revisits a bank no faster than DDR3 in controller cycles, so diorite starts from gabbro's pool of 16 and gabbro's 8-deep queues (`BANK_FIFO_DEPTH` 8, `diorite_core.sv:110`); a 16-bank device may need 32; not measured, to be priced in the model first (`diorite_sched_cfg.svh:18`) |
| diorite | `CFG_DUAL_ISSUE` | 0 (granite 1) | `mc_dfi_4p0_plane` has no row-lane port and takes one command per DFI cycle, so a second command per cycle has nowhere to go (MC-066; `diorite_sched_cfg.svh:25`) |

: Table SP.2b: Declared drift from the class reference

The two scoria rows marked "not yet aligned" are settings the BANK_PICK build does not read; they were bound as literals before MC-063 and became visible as drift when their lines were added to the file. andesite's only drift is `CFG_DUAL_ISSUE`. Before MC-063 andesite left 11 per-entry-core parameters at the plane's defaults (`PREPICK_AP_LAST` 1; `AP_NEXT_ROW_EARLY`, `AP_GUARD_SAME_ROW`, `PRE_EARLY`, `AP_ON_CONFLICT`, `FR_ANRE_LANE`, `FR_REF_EARLY`, `FR_PRE_HOLD_HIT`, `FR_RD_PRIO`, `ROW_HIT_HELD` 0; `RUNTIME_PICK_MODES` 1); they now carry pumice's values (0; 1 for the nine; 0). None of the 11 is read by a BANK_PICK build except as a reset value of the knob latch. pumice and granite carry no drift (they are the references). diorite carries two, both in Table SP.2b; every other line of its file is granite's value. Unlike gabbro it does not set `CFG_RESTART_QUIESCE`: the DDR4 init sequencer has no restart quiesce (MC-066, `diorite_core.sv:66-67`).

The values, read from the six files:

| Setting | pumice | scoria | andesite | granite | gabbro | diorite | Meaning |
|---|---|---|---|---|---|---|---|
| **Store contract and pick core** | | | | | | | |
| `CFG_NUM_ENTRIES` | 16 | 16 | 16 | 8 | 16 | 16 | Records (research) or seam entries (perf-efficient) per direction. Since 2026-12-29 (memory-controllers MC-065) granite is 8, and gabbro and diorite are 16, each with a `DRIFT` comment; all six were 16 before |
| `CFG_SCHED_CORE` | 1 | 1 | 1 | 1 | 1 | 1 | Pick core, `mc_common_pkg` `MC_SCHED_*`: 1 = BANK_PICK (mc_cmd_arb_bank), 0 = the per-entry core |
| `CFG_HEAD_EXACT` | 1 | 1 | 1 | 0 | 0 | 0 | The store's head records are exact (mc_cmd_arb_bank EXACT_REC) |
| `CFG_CAM_LOOKUP` | 1 | 1 | 1 | 0 | 0 | 0 | CAM lookups the pick core consumes, `mc_common_pkg` `MC_LU_*` bit mask (1 = MC_LU_ROW_HIT) |
| `CFG_REC_LOCK` | 1 | 1 | 1 | 0 | 0 | 0 | `mc_cmd_arb_bank` `REC_LOCK`: the record lock (MC-043) |
| `CFG_GATED_ROW` | 0 | 0 | 0 | 0 | 0 | 0 | `mc_cmd_arb_bank` `GATED_ROW`: a gated record is a row candidate only (MC-051) |
| **Row lane and command release** | | | | | | | |
| `CFG_DUAL_ISSUE` | 1 | 1 | 0 | 1 | 1 | 0 | Build the row lane. 0 on both DDR4 controllers: the DFI 4.0 plane has no row lane (MC-066) |
| `CFG_FAST_RD_RELEASE` | 1 | 1 | 1 | 1 | 1 | 1 | Build the fast read release |
| `CFG_FAST_REARM_SPAN` | 1 | 1 | 1 | 1 | 1 | 1 | Fast release re-arms on the span rule (BUG-009) |
| **Pick core, BANK_PICK** | | | | | | | |
| `CFG_CLOSE_ON_DRAIN` | 1 | 1 | 1 | 1 | 1 | 1 | Last same-row column carries auto-precharge |
| `CFG_BANK_AP_DRAIN_ARMED` | 1 | 1 | 1 | 0 | 0 | 0 | `mc_cmd_arb_bank` AP_DRAIN_ARMED (MC-034) |
| `CFG_BANK_DRAIN_CLOSE_ARMED` | 1 | 1 | 1 | 0 | 0 | 0 | `mc_cmd_arb_bank` DRAIN_CLOSE_ARMED (pumice ISSUE-029) |
| `CFG_BANK_AP_SIBLING_HOLD` | 1 | 1 | 1 | 1 | 1 | 1 | `mc_cmd_arb_bank` `AP_SIBLING_HOLD`: hold the close-page AP for a same-row sibling |
| `CFG_BANK_ROW_FIRE_STALE` | 1 | 1 | 1 | 0 | 0 | 0 | `mc_cmd_arb_bank` ROW_FIRE_STALE (MC-034) |
| `CFG_LANE_AGED` | 1 | 1 | 1 | 0 | 0 | 0 | `mc_cmd_arb_bank` `LANE_AGED`: the row lane reads the aged set (MC-058) |
| `CFG_PRE_COURTESY_AGED` | 1 | 1 | 1 | 0 | 0 | 0 | `mc_cmd_arb_bank` PRE_COURTESY_AGED (MC-058) |
| `CFG_RESTART_QUIESCE` | 0 | 1 | 0 | 0 | 1 | 0 | Close every bank and hold demand across a restart |
| **Bus direction, BANK_PICK** | | | | | | | |
| `CFG_HAS_RD_PRIO` | 1 | 1 | 1 | 1 | 1 | 1 | Build the read-priority direction register (MC-024) |
| `CFG_RD_PRIO_EN` | 1 | 1 | 1 | 0 | 0 | 0 | Read priority enabled out of reset |
| `CFG_WR_STARVE` | 512 | 512 | 512 | 512 | 512 | 512 | Read priority: write starvation bound, cycles |
| `CFG_WR_BURST` | 128 | 128 | 128 | 128 | 128 | 128 | Read priority: write hold cap, columns |
| `CFG_DIR_OWNS_ROWS` | 0 | 0 | 0 | 1 | 1 | 1 | The bus direction may close the other direction's row |
| `CFG_DIR_HOLD_IDLE` | 0 | 0 | 0 | 8 | 8 | 8 | Hold the direction on a queued head, idle cycles |
| `CFG_DIR_ADAPT` | 1 | 1 | 1 | 0 | 0 | 0 | Build the adaptive read / write switch |
| `CFG_DIR_WR_HI` | 0 | 0 | 0 | 0 | 0 | 0 | Adaptive switch: write-queue high threshold (run-time tie) |
| `CFG_DIR_WR_LO` | 4 | 4 | 4 | 0 | 0 | 0 | Adaptive switch: write-queue release threshold (run-time tie) |
| `CFG_DIR_IDLE` | 32 | 32 | 32 | 0 | 0 | 0 | Adaptive switch: idle cycles before the other side takes the bus (run-time tie) |
| `CFG_DIR_STARVE` | 128 | 128 | 128 | 0 | 0 | 0 | Adaptive switch: starvation bound, cycles (run-time tie) |
| **Streak cap and record fairness** | | | | | | | |
| `CFG_HAS_STREAK_CAP` | 1 | 1 | 1 | 0 | 0 | 0 | Build the row-hit streak cap with batch fairness by AXI id (MC-037) |
| `CFG_STREAK_COL_N` | 2048 | 2048 | 2048 | 2048 | 2048 | 2048 | Streak cap column backstop, columns (MC-043) |
| `CFG_REC_FAIR_AGE` | 2048 | 2048 | 2048 | 0 | 0 | 0 | Record lock: age at which the streak cap acts, cycles (run-time tie) |
| `CFG_FAIR_CAP` | 32 | 32 | 32 | 0 | 0 | 0 | Streak cap out of reset, columns (run-time tie) |
| **Page policy** | | | | | | | |
| `CFG_HAS_PAGE_POLICY` | 1 | 1 | 1 | 1 | 1 | 1 | Build the run-time page-policy engine (mc_page_policy) |
| `CFG_PP_TIMEOUT_CLOSE` | 1 | 1 | 1 | 1 | 1 | 1 | Page policy: build the idle-timeout close |
| `CFG_PP_TELEMETRY` | 1 | 1 | 1 | 0 | 0 | 0 | Page policy: build the telemetry counters |
| `CFG_PP_OPEN_DRAIN_ARM` | 1 | 1 | 1 | 0 | 0 | 0 | Page policy: drain-close predictor arms in page mode 0 |
| `CFG_DEMAND_PIPE` | 1 | 1 | 1 | 0 | 0 | 0 | `mc_scheduler_plane` DEMAND_PIPE: the open-row demand vector one register later |
| **Timers and statistics** | | | | | | | |
| `CFG_BANK_TW` | 8 | 8 | 8 | 5 | 5 | 5 | Per-bank timer width, bits |
| `CFG_BANK_EVT_REG` | 1 | 1 | 1 | 1 | 1 | 1 | Bank timers load one register after the fire strobe |
| `CFG_HAS_STALL_STATS` | 1 | 1 | 1 | 0 | 0 | 0 | Build the stall counters (mc_cmd_arb_bank HAS_STALL_STATS) |
| **Run-time knob latch** | | | | | | | |
| `CFG_RUNTIME_POLICY_KNOBS` | 1 | 1 | 1 | 0 | 0 | 0 | Build the knob latch: the pick knobs and the read priority come from registers, taken at a quiescent point |
| **Per-entry core only (not built at SCHED_CORE = BANK_PICK)** | | | | | | | |
| `CFG_RUNTIME_PICK_MODES` | 0 | 1 | 0 | 1 | 1 | 1 | SCHED_POLICY order / row / column / access knobs are live |
| `CFG_PREPICK_AP_LAST` | 0 | 0 | 0 | 1 | 1 | 1 | The pre-pick close-on-drain hint (MC-031) |
| `CFG_AP_NEXT_ROW_EARLY` | 1 | 1 | 1 | 0 | 0 | 0 | The row turn behind an auto-precharge one cycle shorter (MC-032) |
| `CFG_AP_GUARD_SAME_ROW` | 1 | 1 | 1 | 0 | 0 | 0 | The AP column guard only for a candidate on a different row (BUG-007) |
| `CFG_PRE_EARLY` | 1 | 1 | 1 | 0 | 0 | 0 | The demand PRE classifies with its bank's last column in the pipe (BUG-007) |
| `CFG_AP_ON_CONFLICT` | 1 | 1 | 1 | 0 | 0 | 0 | Auto-precharge when another row's demand is queued on the bank (BUG-007) |
| `CFG_FR_AP_DRAIN_OPEN` | 0 | 0 | 0 | 0 | 0 | 0 | Close on drain under legacy open page (BUG-007; measured, not taken) |
| `CFG_FR_ANRE_LANE` | 1 | 1 | 1 | 0 | 0 | 0 | The early ACT also beside pending columns when the row lane runs (BUG-007) |
| `CFG_FR_REF_EARLY` | 1 | 1 | 1 | 0 | 0 | 0 | The refresh drain PRE and the ACT behind a REF classify early (BUG-007) |
| `CFG_FR_PRE_HOLD_HIT` | 1 | 1 | 1 | 0 | 0 | 0 | No demand PRE while the open row has live demand (ISSUE-012) |
| `CFG_FR_FAST_CLASSIFY` | 0 | 1 | 0 | 0 | 0 | 0 | The classify cone restructured for 100 MHz, cycle-identical (scoria TASK-010) |
| `CFG_FR_RD_PRIO` | 1 | 1 | 1 | 0 | 0 | 0 | Read-priority direction register in place of the write-drain watermarks (BUG-007) |
| `CFG_FR_WR_STARVE` | 512 | 512 | 512 | 512 | 512 | 512 | Read priority: cycles a write may wait |
| `CFG_FR_WR_BURST` | 128 | 128 | 128 | 128 | 128 | 128 | Read priority: write columns per hold |
| `CFG_FR_DIR_IDLE` | 32 | 32 | 32 | 32 | 32 | 32 | Read priority: idle cycles before the other side takes the bus |
| `CFG_ROW_HIT_HELD` | 1 | 1 | 1 | 0 | 0 | 0 | The row hit held per store slot (mc_row_hit_track, MC-033 cut 1) |

: Table SP.2c: The 57 scheduler settings and their value in each controller

`CFG_NUM_ENTRIES` was 16 in all six files until 2026-12-29. On that day the Micro Architect ruled twice (memory-controllers MC-065). The first ruling set 8 entries per direction for the controllers that build the bank FIFO store, so granite is 8 (line 16 of `granite_sched_cfg.svh`; diorite was 8 as well for a few hours) and the research class stays at 16; that is a difference between the two classes, which the alignment rule allows, because each file is compared with its own class reference. The second ruling, after the gabbro board trials, is for gabbro alone: "Pool 16, queues 8 deep". gabbro's `CFG_NUM_ENTRIES` is therefore 16 (line 16 of `gabbro_sched_cfg.svh`), which now differs from granite, its class reference, and carries a `DRIFT` comment that quotes granite's 8 and gives the reason (Table SP.2b). The queue depth is not a scheduler setting: it is the core and top parameter `BANK_FIFO_DEPTH`, 8 on gabbro (`gabbro_core.sv:97`, `gabbro_top_geared.sv:74`) and 0 on granite, where the queue follows the pool. The measurements are in the bank FIFO store chapter, section "Pool size and queue depth (MC-065, 2026-12-29)".

The Micro Architect, 2026-12-29: "my view on the settings is a moving target. the settings when this started a few days ago seemed like they should be identical. Now we know some settings will need to be updated for different technologies." The rule that follows: a setting starts at its class reference's value, and a difference that a technology needs is expected and is written as a `DRIFT` line with its reason; the store sizes are the first such case. diorite therefore carries gabbro's pool of 16 from 2026-12-29, with a `DRIFT` comment (line 18 of `diorite_sched_cfg.svh`): DDR4 revisits a bank no faster than DDR3 in controller cycles, so diorite starts from gabbro's pool of 16 and gabbro's 8-deep queues; a 16-bank device may need 32; not measured, to be priced in the model first. Its core exists since the same day and takes both values: `NUM_ENTRIES` = `CFG_NUM_ENTRIES` and `BANK_FIFO_DEPTH` 8 (`diorite_core.sv:96`, `:110`). Neither has been measured on diorite: it has no model run, no synthesis and no board.

Three of the settings are plane parameters added by MC-063: `RD_PRIO_EN`, `WR_STARVE` and `WR_BURST`, the reset values of the knob latch's read-priority registers (`sp:163-165`). Before MC-063 the latch reset them to the literals 0, 512 and 128, so a controller with the latch ran with read priority off from reset until the first quiet point, whatever its register said. The research class now resets them to 1, 512 and 128. They are read only when `RUNTIME_POLICY_KNOBS` is 1.

**Earlier measurement.** The values of scoria and andesite were set to pumice's, and gabbro's to granite's, on 2026-12-28 before MC-063. That alignment was measured on the Genesys2 at 100 MHz, 189 cells clean on each build. scoria: mean total 2,557.0 MB/s on the 2026-12-06 stack, 3,569.9 aligned, read latency mean 105.8 to 140.4 cycles, 105 cells up by 2 percent or more and none down. gabbro, sibling hold on: 2,611.0 to 3,501.4 MB/s, read latency mean 122.3 to 71.9 cycles, 65 cells up and none down (`every/close_page/row_major_bl8` 597.3 to 6,100.1 MB/s). andesite and diorite have no board and no model; andesite's values are pumice's and diorite's are granite's with the two drifts above, all unmeasured. The controller books carry the per-profile tables. The board passes of the MC-063 builds (pumice and granite on the Nexys A7, scoria and gabbro on the Genesys2; 0 mismatches on every build, mean bandwidth within 1.2 MB/s of the build before) are in the convergence chapter, "What was built and measured".

### What the core binds

Geometry and wiring are not policy and stay bound by the core: `NUM_RANKS`, `NUM_BANKS`, `NUM_BG`, `ROW_WIDTH`, `COL_WIDTH`, `AXI_ID_WIDTH`, `AGE_WIDTH`, `CMD_DELAY`, `CMD_FIFO_DEPTH`, `MAINT_EXTRA_WIDTH`, `HIST_T_*`, `CMD_HISTORY_EN`, `HAS_CMD_HISTORY`, `HAS_ZQ`, `HAS_REFRESH_CTRL`, `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER` and `REF_HAS_*`. Table SP.2 gives the ones that differ between controllers; "def" marks a value equal to the plane's default. The plane is instantiated in `granite_core.sv:762`, `gabbro_core.sv:978`, `diorite_core.sv:978`, `pumice_core.sv:1077`, `scoria_core.sv:1113` (each `u_sched_plane`) and in `andesite_scheduler_plane.sv:574` (`u_core`).

| Parameter | Plane default | granite | gabbro | diorite | pumice | scoria | andesite |
|---|---|---|---|---|---|---|---|
| `NUM_BANKS` | 8 | def | def | 16, the flat index {BG, BA} (`diorite_core.sv:981`) | def | def | 16, the flat index {BG, BA} (`andesite_core.sv:835`) |
| `NUM_BG` | 1 | def | def | 4 (`diorite_core.sv:982`) | def | def | 4 |
| `CMD_DELAY` | 6 | 5 + 2 x burst words when the core's `CMD_DELAY` is 0 | same rule | same rule (`diorite_core.sv:396`, `:987`) | same rule | same rule | same rule, computed in `andesite_core` and passed to the wrapper (`andesite_core.sv:460`, `:846`); the wrapper's own default is 6 |
| `CMD_FIFO_DEPTH` | 16 | def | def | def (not passed) | def | def | def: `andesite_core` does not pass it, so the wrapper's default 16 applies (`andesite_scheduler_plane.sv:68`, `:600`) |
| `HAS_ZQ` | 0 | 0 | 1 | 1 | def | 1 | 1 |
| `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER` | 1, 1 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 | 0, 0 |
| `HAS_REFRESH_CTRL` | 1 | def | 0 | 0 | def | 0 | 0 |
| `REF_HAS_POSTPONE`, `_PULLIN`, `_REFPB`, `_DRAIN_BURST` | 1 | 0, 0, 0, 0 | not built | not built | def | not built | not built |
| `HAS_CMD_HISTORY` | 0 | 0 | 0 | 0 | `CMD_HISTORY_EN` != 0 | def | def |
| `CMD_HISTORY_EN`, `HIST_T_*` | 0 | def | def | def | `CMD_HISTORY_EN` from the core | `CMD_HISTORY_EN` from the core | all from the core |
| `MAINT_EXTRA_WIDTH` | 1 | 1 | 1 | 6: the DDR4 training plane's MPC opcode (`diorite_core.sv:992`) | def | 1 | 6 |

: Table SP.2: `mc_scheduler_plane` geometry and wiring parameters as each controller's core binds them

Both DDR4 controllers pass 16 banks and 4 bank groups: the bank index is the flat {BG, BA}, `bank[3:2]` the group and `bank[1:0]` the bank in it, and the plane's bank-group stand-in takes the group from the upper bank bits. Until memory-controllers BUG-026 (2026-12-29) andesite passed 8 banks with 4 groups, a geometry no DDR4 part has. Each core, `andesite_top` and `andesite_top_geared` now stop elaboration on any other geometry (`g_bad_geo`: `andesite_core.sv:412-414`, `diorite_core.sv:400-402`).

The parameters each core keeps in the test form (`parameter X = CFG_X`, bound `.X(X)`):

| Controller | Parameters in the test form |
|---|---|
| granite, gabbro | `NUM_ENTRIES`, `DUAL_ISSUE`, `FAST_REARM_SPAN`, `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE`, `BANK_TW`, `BANK_EVT_REG` |
| diorite | `NUM_ENTRIES`, `FAST_REARM_SPAN`, `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE`, `BANK_TW`, `BANK_EVT_REG` (`diorite_core.sv:96`, `:101`, `:118`, `:123`, `:126-127`); `DUAL_ISSUE` is bound from `CFG_DUAL_ISSUE` directly |
| pumice | `NUM_ENTRIES`, `CAM_LOOKUP`, `DUAL_ISSUE`, `FAST_RD_RELEASE`, `FAST_REARM_SPAN`, `CLOSE_ON_DRAIN`, `RESTART_QUIESCE`, `RUNTIME_PICK_MODES` |
| scoria | `NUM_ENTRIES`, `DUAL_ISSUE`, `FAST_RD_RELEASE`, `RESTART_QUIESCE`, `RUNTIME_PICK_MODES`, `ROW_HIT_HELD` |
| andesite | `NUM_ENTRIES` |

: Table SP.2d: Policy parameters a core exposes under the plane's own name

Every core refuses another pick core. granite, gabbro and diorite stop elaboration unless `CFG_SCHED_CORE` is BANK_PICK with the bank-FIFO store (`granite_core.sv:616`, `gabbro_core.sv:707`, `diorite_core.sv:674-676`); pumice and scoria do the same for the record CAM store (`pumice_core.sv:531`, `scoria_core.sv:501`) and scoria also requires `HAS_STREAK_CAP` 1 (`scoria_core.sv:516`). andesite has no check of its own: its `REC_STORE` parameter and the per-entry branch behind it were removed by MC-063, and its wrapper binds `SCHED_CORE` from `CFG_SCHED_CORE` like the others.

### How the run-time values reach the plane

| Input | pumice, scoria, andesite | granite, gabbro | diorite |
|---|---|---|---|
| `knobs_i` | `SCHED_KNOBS`, `SCHED_FR_DIR`, through the knob latch | not read (`RUNTIME_POLICY_KNOBS` 0) | not connected (`RUNTIME_POLICY_KNOBS` 0) |
| `sched_rd_prio_en_i`, `sched_wr_starve_i`, `sched_wr_burst_i` | `SCHED_POLICY.dir_mode`, `SCHED_DIR_RP`, through the knob latch | `SCHED_POLICY.dir_mode`, `SCHED_DIR_RP`, direct | as granite (`diorite_top_geared.sv:732-734`) |
| `dir_adapt_en_i`, `dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_starve_i` | `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`, direct | the settings (`DIR_ADAPT` 0: not read) | the settings (`diorite_core.sv:1063-1067`; not read) |
| `dir_close_i`, `dir_close_excl_i` | `SCHED_DIR_ADAPT.close`, `.close_excl` | not connected | not connected |
| `fair_en_i`, `fair_cap_i` | `SCHED_FAIR_CFG` (scoria: `fair_en_i && !fair_bc4_otf_i`) | not connected (`HAS_STREAK_CAP` 0) | not connected (`HAS_STREAK_CAP` 0) |
| `dual_issue_en_i` | pumice, scoria: `SCHED_POLICY.dual_issue` and the core's lane condition. andesite: `SCHED_POLICY.dual_issue` directly, inert because `DUAL_ISSUE` is 0 | `SCHED_POLICY.dual_issue` and the core's lane condition | `CFG_DUAL_ISSUE` (0), tied in the core (`diorite_core.sv:1061`); the register bit is not wired |
| `fast_rd_en_i`, `fast_rearm_span_i` | `SCHED_POLICY.fast_rd_release`, `.fast_rearm_span` | `SCHED_POLICY.fast_rd_release`, `.fast_rearm_span` | the same (`diorite_top_geared.sv:809-810`) |

: Table SP.2e: Where each controller takes the plane's run-time policy inputs from

The registers are described once, in [the scheduler register block](../ch_sched_registers/01_sched_registers.md).

**andesite, since 2026-12-29.** andesite has a register map (`regs/andesite_csr.rdl`) and a top that holds it (`andesite_top`). `andesite_core` gained 37 run-time scheduler inputs, each declared with its `CFG_*` setting as the port default (`andesite_core.sv:153-195`), and `andesite_scheduler_plane` takes them as ports (`andesite_scheduler_plane.sv:96-114`) where it used to tie the plane's inputs to the settings. `andesite_top` drives all 37 from the scheduler register block (`andesite_top.sv:431-468`). A bench that instantiates the core alone and leaves the inputs unconnected runs the settings, which are also the registers' reset values. Before that day andesite had no map and every one of these inputs was tied to its setting inside the wrapper.

## Parameters

Tables SP.2c and SP.2 list the parameters a controller chooses. The rest, and the three added by MC-063:

| Parameter | Default | Meaning | Lines |
|---|---|---|---|
| `NUM_RANKS` | 1 | Ranks; the bank timers and global timers are per rank. The pick core reads rank 0 | `sp:36` |
| `NUM_BANKS`, `ROW_WIDTH`, `COL_WIDTH` | 8, 14, 10 | Geometry | `sp:46-49` |
| `AXI_ID_WIDTH` | 8 | Width of the id the streak cap keeps per slot | `sp:50` |
| `AGE_WIDTH` | 16 | Width of the per-entry age vectors (per-entry arbiter only) | `sp:52` |
| `CMD_FIFO_DEPTH` | 16 | Words in the release FIFO | `sp:53` |
| `RD_PRIO_EN`, `WR_STARVE`, `WR_BURST` | 0, 512, 128 | Reset values of the knob latch's read-priority enable, write starvation bound (cycles) and write hold cap (columns). Read only with `RUNTIME_POLICY_KNOBS` 1 (MC-063) | `sp:163-165`, `sp:1175-1178` |
| `STREAK_COL_N` | 2048 | Column backstop of the streak cap under `REC_LOCK` | `sp:187` |
| `CMD_HISTORY_EN`, `HIST_T_*` | 0 | Simulation scoreboard `mc_cmd_history_checker`; built when `HAS_CMD_HISTORY` and `CMD_HISTORY_EN` != 0 | `sp:37-45`, `sp:229`, `sp:2040-2066` |
| `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER` | 1, 1 | `mc_xddr2_init_sequencer`, `mc_xddr2_mode_register` inside the plane; every controller passes 0 | `sp:126-127`, `sp:735-821` |
| `PP_TIMEOUT_CLOSE` | 1 | Page policy idle-timeout close | `sp:130` |
| `N_LU`, `RKW`, `NUM_CS`, `CSW`, `BKW`, `PTRW`, `IW`, `BGW_EFF` | derived | Widths | `sp:236-243` |
| `PREPICK_AP_LAST`, `AP_NEXT_ROW_EARLY`, `AP_GUARD_SAME_ROW`, `PRE_EARLY`, `AP_ON_CONFLICT`, `FR_*`, `ROW_HIT_HELD`, `RUNTIME_PICK_MODES`, `DEMAND_PIPE` | various | Read only by the per-entry arbiter branch; no effect on a BANK_PICK build except as the reset values of the knob latch | `sp:72-74`, `sp:94-112`, `sp:119`, `sp:228`, `sp:1135-1155` |

: Table SP.3: The remaining `mc_scheduler_plane` parameters

Two parameter rules are checked at elaboration: `RESTART_QUIESCE` needs `HAS_INIT_SEQUENCER` 0 and one rank (`sp:528-531`), and the `REC_LOCK` rule given above.

## Ports

Grouped by interface. Clock and reset are `aclk` and `aresetn` (`sp:245-246`).

| Group | Signals | Direction | Lines |
|---|---|---|---|
| Mode and enables | `page_policy_i`, `dual_issue_en_i`, `fast_rd_en_i`, `fast_rearm_span_i`, `knobs_i`, `restart_quiesce_en_i` | in | `sp:249-258` |
| Fairness | `fair_en_i` (default `REC_LOCK`), `fair_cap_i` (default 32 under `REC_LOCK`, else 0), `rd_push_id_i`, `wr_push_id_i` | in | `sp:261-264` |
| Scheduler and page CSRs | `sched_wr_batch_max_i`, `sched_rd_prio_en_i`, `sched_wr_starve_i`, `sched_wr_burst_i`, `page_mode_i`, `page_tr_init_i`; the `sched_order_mode_i` to `sched_qos_en_i` group is read by the per-entry arbiter only | in | `sp:267-281` |
| Page policy pass-through | `ap_mode_en_i`, `ap_close_i`, `timeout_pre_req_i`, `timeout_pre_bank_i`: used when `HAS_PAGE_POLICY` is 0 | in | `sp:284-287` |
| Statistics | `stall_*_o` (8 counters), `stat_page_*_o`, `stat_act_o`, `stat_pre_o`, `stat_ref_o`, `stat_ref_busy_o`, `stat_row_hit_o` | out | `sp:290-307` |
| Timing CSRs | `memtype_i`, `t_rcd_i`, `t_rp_i`, `t_rp_ap_rd_i`, `t_rp_ap_wr_i`, `t_ras_i`, `t_rc_i`, `t_wr_i`, `t_rtp_i`, `t_faw_i`, `t_rrd_i`, `t_wtr_i`, `t_rtw_i`, `t_ccd_i`, and the long / short pairs `t_ccd_l/s_i`, `t_rrd_l/s_i` | in | `sp:310-331` |
| Init | `t_*_wait_i`, `mr0_i` to `mr3_i`, `init_restart_i` (internal sequencer); `init_done_i`, `init_cmd_valid_i`, `init_cmd_op_i`, `init_cmd_bank_i`, `init_cmd_row_i` (pass-through); `dfi_init_start_o`, `dfi_init_complete_i`, `init_done_o`, `cl_o`, `cwl_o`, `bl_o` | in / out | `sp:334-358` |
| Refresh | `t_refi_i`, `refi_reload_i`, `t_rfc_i`, `refresh_burst_i`, `ref_postpone_i`, `ref_pullin_i`, `ref_mode_i`, `ref_trefi_pb_i`, `ref_trfc_pb_i` (internal controller); `refresh_req_i`, `refresh_drain_i`, `refresh_kind_i`, `refresh_bank_i` (pass-through); `refresh_grant_o` | in / out | `sp:361-376` |
| ZQ | `zq_req_i`, `zq_grant_o`, `t_zqcs_i` | in / out | `sp:379-381` |
| Maintenance | `maint_req_i`, `maint_op_i`, `maint_bank_i`, `maint_row_i`, `maint_col_i`, `maint_extra_i`, `maint_busy_i`, `maint_hold_i`; `maint_grant_o` | in / out | `sp:384-392` |
| Per-slot vectors, write | `wr_sch_valid_i`, `wr_sch_bank_i`, `wr_sch_row_i`, `wr_sch_col_i`, `wr_sch_pend_i`, `wr_sch_old_i`; `wr_commit_ready_i`, `wr_commit_ready_now_i`; `wr_commit_valid_o`, `wr_commit_slot_o` | in / out | `sp:395-409`, `sp:422` |
| Per-slot vectors, read | `rd_sch_valid_i`, `rd_sch_bank_i`, `rd_sch_row_i`, `rd_sch_col_i`, `rd_sch_pend_i`, `rd_sch_old_i`; `rd_issue_ready_i`; `rd_issue_valid_o`, `rd_issue_slot_o`, `rd_opening_o` | in / out | `sp:411-424`, `sp:470-473` |
| Head records | `wr_head_i`, `wr_head2_i`, `rd_head_i`, `rd_head2_i`, `wr_lu_i`, `rd_lu_i`, `rd_slot_x_i`, `wr_slot_x_i` | in | `sp:434-440`, `sp:452-453` |
| Adaptive direction | `dir_adapt_en_i`, `dir_wr_hi_i`, `dir_wr_lo_i`, `dir_idle_i`, `dir_starve_i`, `dir_close_i`, `dir_close_excl_i` | in | `sp:442-448` |
| Streak cap to the store | `wr_sch_blk_o`, `rd_sch_blk_o`, `sch_blk_act_o`, `sch_blk_chg_o`, `sch_blk_chg_rd_bank_o`, `sch_blk_chg_wr_bank_o`; `ins_hold_i` from `mc_store_cam` `ins_hold_o` | out / in | `sp:457-469` |
| Candidate | `wr_commit_cand_o`, `rd_issue_cand_o`, `cand_bank_o`, `cand_second_o` | out | `sp:476-479` |
| Read return | `rd_ret_busy_i`, synchronised through two flops in the plane | in | `sp:483`, `sp:1087-1096` |
| Command to the DFI plane | `cmd_valid_o` / `cmd_ready_i`, `cmd_op_o`, `cmd_rank_o`, `cmd_bank_o`, `cmd_bg_o`, `cmd_row_o`, `cmd_col_o`, `cmd_ap_o`, `cmd_extra_o`; row lane `cmd2_act_o`, `cmd2_pre_o`, `cmd2_bank_o`, `cmd2_row_o` | out / in | `sp:486-502` |
| Bank image and status | `bank_row_active_o`, `bank_open_row_o`, `busy_o`, `cmd_accept_o`, `cmd_accept_op_o`, `pick_evt_o` | out | `sp:505-515` |
| Debug taps | `dbg_dir_flip_o`, `dbg_dir_o`, `dbg_dir_cause_o`, `dbg_dir_batch_o`, `dbg_ref_pending_o`, `dbg_accept_to_pre_o` | out | `sp:518-523` |

: Table SP.4: `mc_scheduler_plane` ports by interface

The per-entry ports `*_sch_older_i`, `*_sch_age_exceed_i`, `*_sch_qos_i`, `*_sch_head_rel_i` and `*_push_bank_i` / `*_push_row_i` are read only by the per-entry arbiter branch (`sp:399-403`, `sp:415-430`, `sp:1727-1737`).

`pick_evt_o` (`mc_pick_evt_t`, `pkg:439-449`) is the fired command at the pick, before the release delay: main lane valid, op, auto-precharge, bank, row, and the row lane's ACT / PRE with bank and row (`sp:2025-2036`). Observers that classify against pick-time state read it rather than the FIFO output.

## Child hierarchy

| Instance | Module | Built when | Lines |
|---|---|---|---|
| `g_bank_pick.u_bank_pick` | `mc_cmd_arb_bank` | `SCHED_CORE` = BANK_PICK | `sp:1569-1737` |
| `g_bank_pick.u_bank_pick.g_lane2.u_row_lane` | `mc_row_lane` | `DUAL_ISSUE` | `ab:2112-2157` |
| `u_bank_timers` | `mc_bank_timers`, one `mc_bank_timer` per rank and bank | always | `sp:972-1017` |
| `u_global_timers` | `mc_global_timers` | always | `sp:1023-1077` |
| `u_cmd_release` | `mc_cmd_release` with `gaxi_fifo_sync` `u_cmd_fifo` | always | `sp:1968-2002` |
| `u_page_policy` | `mc_page_policy` | `HAS_PAGE_POLICY` | `sp:876-949` |
| `u_refresh` | `mc_xddr2_refresh_ctrl` | `HAS_REFRESH_CTRL` | `sp:823-874` |
| `g_streak_cap`, `u_blk_mask` | plane logic, `mc_sched_blk_mask` | `HAS_STREAK_CAP` | `sp:1210-1567` |
| `g_knob_latch` | plane logic | `RUNTIME_POLICY_KNOBS` | `sp:1133-1205` |
| `g_cmd_history.u_cmd_history` | `mc_cmd_history_checker` | `HAS_CMD_HISTORY` and `CMD_HISTORY_EN` != 0 | `sp:2040-2066` |
| `u_init`, `u_mode_reg` | `mc_xddr2_init_sequencer`, `mc_xddr2_mode_register` | `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER`: no controller | `sp:735-821` |
| `g_arbiter.u_arbiter`, `g_hit_track` | `mc_cmd_arb_frfcfs`, `mc_row_hit_track` | `SCHED_CORE` = FRFCFS: no controller | `sp:1738-1907`, `sp:624-652` |

: Table SP.5: Children of `mc_scheduler_plane`

## The pick core: `mc_cmd_arb_bank`

### Figure SP.3: `mc_cmd_arb_bank`: decode, select and fire

![mc_cmd_arb_bank: decode, select and fire](../assets/graphviz/sched_arb_bank_stages.png)

**Source:** [sched_arb_bank_stages.dot](../assets/graphviz/sched_arb_bank_stages.dot)

The core has three stages and every stage is fed by flops (`ab:15-20`).

**Stage 1, decode (`ab:893-996`).** Each pair's candidate is classified against its bank and registered as a request with a class. A candidate that is a row hit asks for a column when the bank's read / write ready lookahead is up (`ab:944-946`). A miss on an open row asks for a PRE when the precharge lookahead is up and the courtesy rule lets it (see "The rules"); if the row is closing by auto-precharge it asks for the ACT instead (`ab:951-969`). A candidate on a closed bank asks for an ACT when the ACT lookahead is up and no tRFC, tZQCS or maintenance busy holds (`ab:975-977`). A pair whose bank is under a refresh or tRFC demand block asks for nothing (`ab:930-931`). The lookahead is the bank timers' ready `LA` cycles ahead; the plane builds the timers with a lookahead of 2 for this core (`sp:972-1017`), the depth of the decode and select registers, so a request reaches the fire stage as the live gate opens (`ab:23-26`). The request also records "aged" (the candidate's `age_exceed`, `ab:983`) and, under `REC_LOCK`, "the oldest read record's ACT" (`ab:992-993`).

**Stage 2, select (`ab:1257-1443`).** One pair wins. A column request stands only while its sink has room: the write commit path for a write, `rd_issue_ready_i` for a read (`ab:1259-1261`). The two classes alternate: after a row command the select prefers columns, after a column it prefers row commands; with one class pending the other falls through (`ab:1406-1414`, `ab:1430-1443`). In a `DUAL_ISSUE` build "a row can ride the lane" counts as "after a row command", so the main lane keeps taking columns (`ab:1427-1430`). Inside the column class the next-op hint leads, then the columns of the direction that holds the direction register, then the other direction's columns when the direction logic allows (`w_xdir_ok`). Inside a set, an aged request wins over an unaged one and the round-robin search starts at the rotor (`ab:1423-1426`). The winner is a pair index and a class; no payload is in this loop (`ab:34-36`).

**The winner register (`ab:2696-2716`).** It loads the held winner, a register-only speculation, or the fresh pick. A winner that is valid, still applies, is not demand-blocked and whose bank opens within the lookahead, but did not fire, is held for the next cycle (`ab:2047-2048`). A held column of the other direction that is waiting on the turnaround gives way as soon as the holder has a column pending again (`ab:2044-2046`).

**Stage 3, fire (`ab:1982-2087`).** The fire stage is the JEDEC authority (`ab:38-41`). It re-reads the live bank ready bit for the winner's class and bank, the forward tCCD count, tWTR for a read after a write and tRTW for a write after a read, tFAW and tRRD for an ACT, the live row-active bit, the candidate's hit, the demand blocks and the sink (`ab:1983-2015`). It then fires the override if one is valid and safe, else the demand winner, else a page policy timeout PRE (`ab:2082-2087`). A fire produces `cmd_*`, the event strobes to the timers, and the commit or issue to the store with the record's slot (`ab:2223-2294`).

**The next-op hint (`ab:2296-2342`, `ab:2778-2789`).** A fire tells the select what the same pair wants next (ACT then column, PRE then ACT) one cycle before the decode can see the fire in the timers. The hint is raised only when the hop's timer is within the lookahead (`ab:57-65`). A column hint obeys the direction gate and the sink like any column (`ab:1377-1403`).

**The record lock (`REC_LOCK`, `ab:2560-2665`).** On the record store one record issues one burst per column. With the lock the next search starts at the pair whose record continues, the column-to-column speculation fires for that record, a column needs the record's `COLOK` (the read CAM's same-id gate) while a gated record is still a row candidate, and no column of a record with a burst behind it carries auto-precharge (`ab:131-149`, `ab:2209`). The lock ends at the record's last burst, at the direction batch cap when the other direction has a column, on an aged request elsewhere, on refresh or maintenance, and on the streak cap's break `rec_lock_brk_i` (`ab:150-152`).

**Statistics and debug.** With `HAS_STALL_STATS` the core counts stall causes (`ab:2808-2836`); granite and gabbro build it without. `rd_opening_o` reports a read ACT in progress per bank (`ab:2911-2926`).

## The row lane: `mc_row_lane`

The lane is a second winner register for row commands only: one demand ACT or PRE to another bank, fired only beside a main-lane column (`ab:86-97`, `ab:2099-2111`). The block diagram is the controller books' shared figure, drawn with granite's and gabbro's values (`LANE_AGED` 0):

### Figure SP.4: The row lane, `mc_row_lane` (drawn with granite and gabbro values)

![The row lane: one demand ACT or PRE to another bank, fired only beside a main-lane column](../assets/graphviz/sched_row_lane.png)

**Source:** [sched_row_lane.dot](../assets/graphviz/sched_row_lane.dot)

- **Candidates (`rl:140-153`).** A row request can ride when its bank has no column request pending. An ACT of either direction can ride; a PRE rides only for the direction that holds the bus.
- **Pick (`rl:156-166`).** ACT before PRE; inside the class the aged pairs first, then the rotor. Which requests count as aged is the core's choice: with `LANE_AGED` 1 the record's `age_exceed`, and under `REC_LOCK` the oldest read record's ACT (`ab:1283`). granite and gabbro pass `LANE_AGED` 0, so their tie-break is tied off.
- **Register and hold (`rl:171-189`, `rl:207-209`).** The lane keeps its pair while the class still applies and it is waiting on a timer; otherwise it releases and the decode presents the request again. The pair is masked out of the main select for its life in the lane and the cycle after its fire (`ab:108-109`).
- **Fire (`rl:192-201`).** Live gate: an ACT needs the bank closed, ACT ready, tFAW and tRRD; a PRE needs the row open and PRE ready. The core adds: a main-lane column fires this cycle, the lane's bank is not the main winner's bank, no demand block on the bank (`ab:2099-2111`). So a word carries at most one row command, and tFAW and tRRD see one ACT per cycle: the plane feeds `evt_act || a2_act` to the global timers (`sp:1055`) and the lane's ACT / PRE to the bank timers on `evt2_*` (`sp:1000-1003`).

`dual_issue_en_i` is the runtime enable on a `DUAL_ISSUE` build; andesite and diorite do not build the lane (`CFG_DUAL_ISSUE` 0, a declared drift of each: `mc_dfi_4p0_plane` has no row lane, MC-066). The enable resets on in the four DDR2 and DDR3 register maps (`SCHED_POLICY.dual_issue` 1; scoria and gabbro reset it 0 before MC-063) and off in andesite's and diorite's.

### Waveform SP.1: The row lane, one 8-column row with the lane off and on (drawn, not captured)

![Row lane: one 8-column row, lane off and on](../assets/wavedrom/01_row_lane_slots.png)

**Source:** [01_row_lane_slots.json](../assets/wavedrom/01_row_lane_slots.json)

The figure is an illustration, not a simulation capture. With the lane off the next row's ACT takes a command slot of its own, so one 8-column row costs 9 slots. With it on the ACT rides beside a column and the row costs 8. Which DFI phase carries the lane's command is the DFI plane's choice and is described in the DFI plane chapters.

## The direction register and the adaptive switch

### Figure SP.5: The direction register: who holds the column slot and what turns it

![The direction register of the pick core](../assets/graphviz/sched_arb_bank_dir_switch.png)

**Source:** [sched_arb_bank_dir_switch.dot](../assets/graphviz/sched_arb_bank_dir_switch.dot)

`r_dir` (0 reads, 1 writes) names the direction whose columns go first. The next state is a priority list (`ab:2494-2550`):

1. A column of the old direction that fires in the cycle after a turn does not turn the bus back (`ab:2497-2498`).
2. A column of the other direction fires: the register follows it and the batch count restarts at 1 (`ab:2499-2501`).
3. `HAS_RD_PRIO` with `rd_prio_en_i`: reads hold the bus and a write head has waited `wr_starve_i` cycles with no write column: turn to writes (`ab:2502-2506`, counter at `ab:2352-2381`).
4. `DIR_ADAPT` with `dir_adapt_en_i`: turn when `w_adapt_go` and the other side has a column ready (`ab:2507-2515`).
5. Otherwise: the holder has no column pending, the other side has one, the idle hold has run out and the holder has no row work in progress: turn (`ab:2516-2542`).
6. The batch cap is reached and the other side has a column: turn (`ab:2543-2545`).

**Batch cap.** `r_dir_batch` counts columns of the holder. Without read priority the cap is `dir_batch_max_i` both ways (the plane wires it to `sched_wr_batch_max_i`, `sp:1686`); with read priority there is no cap on a read hold and `wr_burst_i` on a write hold. 0 means no cap (`ab:2762-2768`).

**Idle hold.** `DIR_HOLD_IDLE` (or `knobs_i.dir_hold_idle`) keeps the other direction's columns out while the holder has queued heads and fired a command within that many cycles (`ab:1327-1333`, `ab:2554-2559`). granite and gabbro build 8; the CAM controllers build 0 and use the adaptive switch.

**Row commands follow the direction.** The holder's row requests are preferred; at the batch cap, or when the adaptive switch reports the waiting side starved and that side has only row requests, the preference turns round (`w_row_yield`, `ab:1245`, `ab:1362-1372`). `DIR_OWNS_ROWS` additionally lets the holder close a row the other direction is still hitting, until the batch cap (`ab:953`).

**The adaptive switch (`DIR_ADAPT`, `ab:2388-2488`).** Built by pumice, scoria and andesite. Its thresholds are registers on all three (`SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`; andesite's since 2026-12-29, the settings before). Counters and flags, all registered:

| State | Meaning | Lines |
|---|---|---|
| `r_cur_idle` [8] | Cycles since the holder fired a column; cleared by a turn | `ab:2439-2441` |
| `r_oth_wait` [12] | Cycles the other side has waited with a live head and no column | `ab:2442-2445` |
| `r_stalled` | `r_cur_idle` >= max(`dir_idle_i`, the turnaround: tRTW when reads hold, tWTR when writes hold) | `ab:2420-2425`, `ab:2462` |
| `r_starved` | `dir_starve_i` != 0 and `r_oth_wait` >= `dir_starve_i` | `ab:2464` |
| `r_drain` | Write depth (valid write heads and second records) reached `dir_wr_hi_i`; cleared at `dir_wr_lo_i` or when `dir_wr_hi_i` is 0 | `ab:2466-2467` |
| `r_rd_turn` | The bus turned to reads and no read column has fired since | `ab:2437-2438` |
| `r_own_blk` | `r_cur_idle` >= `dir_close_i`: the holder may close the other side's row | `ab:2463`, `ab:2475-2476` |

: Table SP.6: State of the adaptive direction switch

The other direction may take the bus (`w_adapt_go`, `ab:2477-2480`) when it has a live head and one of: the holder has no live head; the holder is stalled; the other side is starved; reads hold, the write drain is armed and `r_rd_turn` is clear; or writes hold, the drain is not armed and the batch cap is reached. At a turn the flags load the compare on the cleared counters under the new holder's threshold, so the turn is not undone the next cycle (`ab:2446-2461`). While `r_rd_turn` is set the write drain cannot take the bus back, so a starvation turn to reads gives the reads at least their first column (`ab:2397-2408`).

The controller books show the direction register with their own values in the figure `sched_arb_bank_direction`.

## The fire stage's override: init, refresh, ZQ, maintenance

### Figure SP.6: The override path of the fire stage

![The override path of the fire stage](../assets/graphviz/sched_arb_bank_override.png)

**Source:** [sched_arb_bank_override.dot](../assets/graphviz/sched_arb_bank_override.dot)

An override takes the command slot ahead of any demand winner. Its priority, top first (`ab:1764-1823`):

1. **Init.** While `init_done_i` is low, the init command on `init_cmd_*_i` passes through.
2. **Restart quiesce.** While `init_done_i` is low, no init command is offered, and `RESTART_QUIESCE` with `restart_quiesce_en_i` is on: a PRE to an open bank whose PRE ready is up, one bank per cycle (`ab:1776-1783`). With the knob on, no demand command fires while `init_done_i` is low (`ab:1982`, `ab:2014`).
3. **Refresh.** While `refresh_req_i` or `refresh_drain_i`: for an all-bank refresh, a PRE to each open bank in turn, then REF once every bank is ACT ready, no demand ACT fired last cycle, and no rank busy or maintenance quiet holds (`ab:1737-1738`, `ab:1797-1806`). For a per-bank refresh, a PRE to the target bank if it is open, then REFPB under the same checks for that bank (`ab:1739-1740`, `ab:1785-1796`).
4. **ZQ and maintenance drain.** `zq_req_i` (with `HAS_ZQ`) or `maint_req_i` with a row open: a PRE to an open bank (ISSUE-023, ISSUE-038).
5. **ZQCS.** `HAS_ZQ` and `zq_req_i`, once every bank is ACT ready and no tRFC or tZQCS window is open.
6. **Maintenance command.** `maint_req_i` with every bank ACT ready, no tRFC or tZQCS window, and the column spacing an MRR needs after the last column (`ab:1749-1757`, `ab:1816-1822`).

Under `REC_LOCK` the override is decided one cycle ahead and registered; the fire stage serves the register and re-checks only its live safety, including that a maintenance requester still asks (`ab:1851-1915`, `ab:2053-2069`).

**Demand blocks.** While a refresh is requested or draining, no demand command fires to the affected banks: every bank for an all-bank refresh, the target bank for a per-bank one (`ab:813-821`). A maintenance request, a ZQ request, `maint_hold_i`, and the two cycles after a maintenance grant block demand to every bank (`ab:820`, `ab:828-832`). After the REF grant a counter holds the tRFC window (`t_rfc_i`, or `t_rfc_pb_i` after a REFPB when it is not 0) and blocks demand to the refreshed banks, because REF does not clear the timers' row image (`ab:834-871`). After a ZQCS grant a counter holds `t_zqcs_i` and blocks demand to every bank (`ab:872-884`). The decode and the fire both read the blocks (`ab:930`, `ab:1986`).

**The read-return term.** The core tracks "a read is between the scheduler and the last captured word" from `rd_issue_valid_o` and `rd_ret_busy_i` (`ab:1712-1719`), but gates the refresh grant on it only when `REF_WAIT_RD_RETURN` is 1 (`ab:1735`). The core's default is 0 (`ab:213`) and the plane does not pass the parameter.

## The streak cap: `g_streak_cap`

### Figure SP.7: The streak cap

![The streak cap](../assets/graphviz/sched_streak_cap.png)

**Source:** [sched_streak_cap.dot](../assets/graphviz/sched_streak_cap.dot)

Built with `HAS_STREAK_CAP` (pumice, scoria, andesite). It bounds how long a row-hit stream can pass waiting requests of other AXI ids (memory-controllers MC-037). It is on when `fair_en_i` is 1 and `fair_cap_i` is not 0 (`sp:1319`).

- **Id per slot (`sp:1214-1241`).** The plane keeps the AXI id beside each store slot, loaded the cycle the slot becomes visible from the push id of the cycle before.
- **Streak (`sp:1429-1459`).** Each column handed to the store is compared with the streaming (bank, row). Under `REC_LOCK` the plane counts a registered copy of the fire, one cycle late (`sp:1253-1291`), and `r_streak` counts serviced records (a fire that was its record's last burst) while `r_cstreak` counts columns. Without `REC_LOCK` `r_streak` counts columns.
- **Waiting set (`sp:1320-1338`).** A live slot of another id that is not on the streaming (bank, row). Under `REC_LOCK` a read record must also have `COLOK`: a same-id-gated read cannot issue, so it is no batch member.
- **Trigger (`sp:1368-1373`).** No batch active, a streaming row known, a waiter exists, and either the streak reached `fair_cap_i` (under `REC_LOCK` only once a waiter is flagged old by the store, the age gate) or the column backstop `STREAK_COL_N` was reached.
- **Batch (`sp:1408-1428`).** At the trigger the waiting set is snapshotted. While the batch is active every live slot outside it is blocked: the stream, whatever ids it spans, and every later arrival (`sp:1344-1363`).
- **End and escape (`sp:1389-1392`).** The batch ends when every member has issued (under `REC_LOCK` a member firing its last column counts as gone that cycle), when the cap is switched off, or when `r_esc` reaches 10'h3FF: 1,023 cycles after the trigger. The escape guarantees a batch never holds the stream longer than that.

What leaves the block: the blocked-slot masks and "a batch is active" (`sp:1469-1471`); `sch_blk_chg_o` with the banks a change touches, so an exact store resyncs those banks' head records (`sp:1483`, `sp:1510-1511`); the masked per-slot vectors `c_*_sch_valid` and `c_*_sch_pend` (`sp:1464-1467`); the record lock break, registered under `REC_LOCK` (`sp:1524-1533`); and the drain hold `r_blk_live_bank | ins_hold_i`, which keeps a column from carrying a close-on-drain auto-precharge on a bank that holds a blocked record or a record still being inserted (`sp:1513`, `ab:2213`).

pumice, scoria and andesite drive both from `SCHED_FAIR_CFG`; scoria passes `fair_en_i && !fair_bc4_otf_i`. andesite's two inputs come through `andesite_core` ports whose defaults are `CFG_HAS_STREAK_CAP` and `CFG_FAIR_CAP`, 32 (`andesite_core.sv:191-192`, `andesite_scheduler_plane.sv:680-681`); until 2026-12-29 andesite left `fair_en_i` unconnected and tied the cap.

## The policy knob latch: `g_knob_latch`

### Figure SP.8: The policy knob latch

![The policy knob latch](../assets/graphviz/sched_knob_latch.png)

**Source:** [sched_knob_latch.dot](../assets/graphviz/sched_knob_latch.dot)

Built with `RUNTIME_POLICY_KNOBS`: the research class (pumice, scoria and andesite, `CFG_RUNTIME_POLICY_KNOBS` 1). granite, gabbro and diorite do not build it. Before MC-063 only scoria built it.

The policy knobs arrive as `knobs_i` (`mc_sched_knobs_t`, `pkg:285-310`) with the read-priority enable, starve and burst values (`sched_rd_prio_en_i`, `sched_wr_starve_i`, `sched_wr_burst_i`). They are copied into the plane's registers only at a quiet point, and no command picked under one setting fires under the other.

**The rule (memory-controllers BUG-023).** A cycle is busy when a slot is valid or pending in either direction, when the pick core offers a command that is not periodic maintenance, or when the row lane fires (`w_busy`, `sp:1167-1168`). The quiet counter `r_quiet` counts cycles that are not busy up to `KNOB_QUIET` = 512 and any busy cycle restarts it (`sp:1133`, `sp:1180-1181`). Periodic maintenance is a REF, a REFPB or a ZQCS offered by the core (`w_maint`, `sp:1165-1166`). It does not restart the count and does not stop it. Instead the take waits it out: a hold-off counter, `r_maint_hold`, is loaded when the command is accepted with the command's own window, `t_rfc_i` behind a REF or a REFPB and `t_zqcs_i` behind a ZQCS, and counts down one per cycle (`sp:1183-1186`). These are the inputs the pick core loads its own tRFC and tZQCS counters from, in the same cycle and in the same unit, controller cycles (`ab:835-849`, `ab:877-882`). The values are copied (`w_take`, `sp:1169-1170`) in a cycle that is not busy, in which no maintenance command is offered, with the quiet count full and the hold-off at 0.

Counting through a refresh is safe for two reasons. A full count says there has been no demand for 512 cycles, so the refresh is the only thing in the pick pipe and every row-close window an 8-bit timer register can program (at most 510 cycles) has run out. And the take is outside the refresh's own window, so the core's tRFC and tZQCS counters are 0 at the take and so is every hold that reads them. The per-entry core's `REF_EARLY` check is one of those (`mc_cmd_arb_frfcfs.sv:661-672`, `:724`); the BANK_PICK core does not read that knob.

So a write to a knob register, or to the read-priority fields, takes effect at the first cycle outside a refresh or ZQCS window after 512 demand-free cycles, at any refresh interval. Before BUG-023 a refresh restarted the count too, and with a refresh every 512 controller cycles or less the latch never took: the register read back the new value and the scheduler ran on the old one. `test_mc_sched_knob_latch` holds the rule on pumice, scoria and andesite at refresh intervals of 300 and 390 cycles.

**Reset.** Until the first quiet point the registers hold their reset values, and every reset value is a parameter: the knobs reset to the plane's own policy parameters (`KNOB_RST`, `sp:1135-1155`), and the read-priority registers `r_rp_en`, `r_rp_starve` and `r_rp_burst` reset to `RD_PRIO_EN`, `WR_STARVE` and `WR_BURST` (`sp:1175-1178`). Before MC-063 those three reset to the literals 0, 512 and 128, so read priority was off from reset to the first quiet point on a controller whose register resets it on. With the settings bound, a controller at its register resets runs from the first cycle as it does after the first quiet point.

**Who feeds it.** pumice, scoria and andesite feed it from `SCHED_KNOBS`, `SCHED_FR_DIR`, `SCHED_POLICY.dir_mode` and `SCHED_DIR_RP`. On andesite the fields arrive as ports of `andesite_core`, which packs `knobs_i` (`andesite_core.sv:797-820`) and hands it to the wrapper (`andesite_scheduler_plane.sv:102`, `:700`). Until 2026-12-29 andesite had no register map and the wrapper built `knobs_i` from the settings, so the latch reloaded its reset values at every quiet point.

Of the latched knobs the BANK_PICK core reads `close_on_drain`, `ap_drain_armed`, `ap_sibling_hold`, `row_fire_stale`, `dir_owns_rows` and `dir_hold_idle` (`ab:597-603`, `ab:1327-1329`). Without the option the parameters apply, the three read-priority inputs pass straight through, and the three reset parameters are not read (`sp:1199-1204`).

## The bank timers: `mc_bank_timers`, `mc_bank_timer`

### Figure SP.9: The bank timers

![The bank timers](../assets/graphviz/sched_bank_timers.png)

**Source:** [sched_bank_timers.dot](../assets/graphviz/sched_bank_timers.dot)

`mc_bank_timers` builds one `mc_bank_timer` per rank and bank and routes each fire strobe to the addressed bank (`bts:179-232`). A bank timer has no state machine: five countdown counters and a row-open register (`bt:7-34`).

| Counter | Window | Loaded by | Gates |
|---|---|---|---|
| `rcd` | tRCD | ACT | column ready |
| `ras` | tRAS | ACT | PRE ready |
| `rc` | tRC | ACT | ACT ready |
| `rp` | tRP | PRE, or the auto-precharge self-close | ACT ready |
| `preblk` | tRTP after a read, tWR after a write | column | PRE ready |

: Table SP.7: Counters of one `mc_bank_timer`

The ready outputs are combinational from the counters (`bt:330-335`): ACT ready = row closed and `rp`, `rc` at zero; column ready = row open, `rcd` at zero, no auto-precharge pending; PRE ready = row open, `ras` and `preblk` at zero, no auto-precharge pending. Each has a lookahead twin "ready within `LA` cycles" (`bt:424-427`). A programmed N is enforced as N cycles (`bts:128-138`).

**Auto-precharge.** A column with AP sets one bit, `r_ap_pending`. When its recovery and tRAS have passed, the row closes inside the timer and `rp` loads a tRP of its own per path, `t_rp_ap_rd_i` or `t_rp_ap_wr_i`; a controller without those CSR fields ties both to `t_rp_i` (`bt:27-30`, `bt:89-104`).

**Registered event (`EVT_REG`).** With `BANK_EVT_REG` 1 the counters load one register after the strobe at a value one lower, and the readiness stays exact; the row image stays on the live strobe (`bt:48-63`). Every controller builds it (the default with BANK_PICK, `sp:139`).

**Width and the out-of-range guard.** The CSRs are 8 bits; `BANK_TW` sets the counter width. granite and gabbro build 5. With a width below 8, a CSR value above 2^TW - 1 arms `g_ovf_guard`: after every command one shared counter of 2 x the largest CSR value holds every bank not ready, so no window is enforced shorter than programmed; the cost is throughput (`bts:235-330`). In range the guard never loads.

The second event set `evt2_*` is the row lane; it is rank 0 and always another bank than `evt_*` in the same cycle (`bts:82-88`, `bts:184`).

## The global timers: `mc_global_timers`

`mc_global_timers` holds the windows that span banks: tFAW (a four-slot sliding window per rank), tRRD per rank, and tWTR, tRTW and tCCD on the shared data bus (`gt:6-33`). A programmed N is enforced as exactly N cycles (`gt:13-27`). The counters and the readiness flops are loaded from one next-state function, so the gate closes in the cycle of the command that closes it (`gt:112-140`). With `HAS_LS_PAIRS` (the plane sets it when `NUM_BG` > 1, andesite) the DDR4 long / short tCCD and tRRD windows per bank group are built; otherwise those outputs are constant 1 (`gt:347-399`). The block diagram is the controller books' shared figure, drawn for one rank, 8 banks and no bank groups:

### Figure SP.10: The global timers, `mc_global_timers` (drawn for granite, gabbro and pumice)

![The global timers: tFAW, tRRD, tWTR, tRTW and tCCD](../assets/graphviz/sched_global_timers.png)

**Source:** [sched_global_timers.dot](../assets/graphviz/sched_global_timers.dot)

**The bank-group stand-in (`g_bg_standin`).** The BANK_PICK core enforces one tCCD and one tRRD and has no bank-group view (kept by ruling, memory-controllers ISSUE-030); it carries 0 as the column's bank group (`a_cmd_bg = '0`, `sp:1725`). For a BANK_PICK build with `NUM_BG` > 1 (`BP_BG_STANDIN`, `sp:1029`) the plane therefore does two things itself:

- tCCD and tRRD become the larger of the plain value and the same-group value: `w_t_ccd` = max(`t_ccd_i`, `t_ccd_l_i`), `w_t_rrd` = max(`t_rrd_i`, `t_rrd_l_i`) (`sp:1030-1032`). The global timers, the pick core and the release line all read `w_t_ccd` and `w_t_rrd`.
- `cmd_bg_o` is the upper `BGW_EFF` bits of `cmd_bank_o`, not the field of the command word (`sp:2006-2014`). That is the same slice the per-entry core's `pick_group_o` takes.

Every column pair and every ACT pair then keeps the same-group spacing, which is JEDEC-legal for any pair. The shorter different-group spacing (tCCD_S, tRRD_S) is not used: that is the cost of the stand-in, accepted by the ruling of 2026-12-31 (ISSUE-030). With `NUM_BG` 1, or with the per-entry core, `w_t_ccd` and `w_t_rrd` are `t_ccd_i` and `t_rrd_i` and `cmd_bg_o` is the word's field. andesite and diorite build the stand-in, both with `NUM_BANKS` 16 and `NUM_BG` 4, so the slice is `cmd_bank_o[3:2]`; with andesite's earlier 8 banks the slice was `bank[2:1]`, which is not a bank group (BUG-026, fixed 2026-12-29). Until MC-063 this logic was in `andesite_scheduler_plane`; the wrapper now passes `t_ccd_i` and `t_rrd_i` straight through and takes `cmd_bg_o` from the plane.

## The command release line: `mc_cmd_release`

### Figure SP.11: The command release line

![The command release line](../assets/graphviz/sched_cmd_release.png)

**Source:** [sched_cmd_release.dot](../assets/graphviz/sched_cmd_release.dot)

The plane packs the fired command and the row lane into one word (`sp:1925-1950`) and pushes it into `u_cmd_release`.

- **FIFO.** `gaxi_fifo_sync`, `CMD_FIFO_DEPTH` words, in order (`cr:72-82`).
- **Fixed delay.** Every push puts one token into a `CMD_DELAY`-bit shift register; a word may leave when a matured token is counted or one matures this cycle (`cr:108-126`, `cr:327-333`). A uniform delay keeps the fire-time spacing exactly; it exists so a write's data reaches the DFI ahead of its command (`cr:84-88`). The two maturity sources are counted separately; an earlier OR lost a token (pumice BUG-033, `cr:116-126`).
- **Fast release (`FAST_RD_RELEASE`, `cr:128-201`).** While `r_fast` is set a pushed command's token matures on the push. A write push clears `r_fast` and takes the full delay. `r_fast` sets only after the line has been empty for the largest timing CSR plus `CMD_DELAY` cycles; the largest CSR is found by a serial scan of 16 CSRs, one per cycle. `fast_rd_en_i` low forces it clear.
- **Span re-arm (`FAST_REARM_SPAN` with `fast_rearm_span_i`, `cr:236-304`).** Instead of the idle run, each popped word starts a countdown of the longest spacing that word can impose on a later non-write command (per op: ACT, RD, RDA, WR, WRA, PRE, REF, ZQCS, and the lane's ACT / PRE). The release re-arms when the countdown is zero and the line holds nothing. Every controller builds it (`CFG_FAST_REARM_SPAN` 1) and selects it out of reset; scoria built the fast release without it until the settings alignment of 2026-12-28 (commit 28a9e041e), which built it and tied its select to the setting; before MC-063 scoria, granite and gabbro had no register bit for it.
- **Hold.** `hold_i` (the plane wires `maint_hold_i`) and the `CMD_DELAY` cycles after it block the re-arm (`cr:169-181`).

`busy_o` and `cmd_accept_o` are derived beside the release (`sp:2020-2024`).

## The page policy: `mc_page_policy`

### Figure SP.12: The page policy

![The page policy](../assets/graphviz/sched_page_policy.png)

**Source:** [sched_page_policy.dot](../assets/graphviz/sched_page_policy.dot)

Built with `HAS_PAGE_POLICY` (every controller). It watches the commands as they fire (both lanes, `sp:903-912`) and the registered row image, and gives the pick core its auto-precharge inputs. It never drives the command bus.

| `policy_mode_i` | Name | `ap_mode_en_o` | Close mechanism |
|---|---|---|---|
| 0 | legacy | 0 | The core's own rule: `page_policy_i` = CLOSE, or close-on-drain |
| 1 | static open | 1 | None |
| 2 | static close | 1 | Auto-precharge on every column (`ap_close_o` all ones) |
| 3 | fixed open | 1 | Idle timeout; close-on-drain only where the predictor arms it |
| 4 | hybrid | 0 | The core's close-on-drain, limited to a known conflict or an armed bank (`ap_conflict_only_o`), plus the idle timeout |
| 5 to 7 | retired | 0 | As mode 0 |

: Table SP.8: Page policy modes (`pp:196-199`, `pp:236`, `pp:272-297`)

- **Predictor (`pp:433-552`).** Per bank it keeps the last row, the columns the row served, and flags. `drain_close_ok_o` (registered) is set for a bank that is armed (its rows are short-lived and followed by a different row, at most `DRAIN_ARM_MAX_COLS` columns each) and not marked keep-open (a close that the next ACT undid by reopening the same row). It runs in the timeout modes, and in mode 0 when `PP_OPEN_DRAIN_ARM` is set (`pp:284`).
- **Idle timeout (`HAS_TIMEOUT_CLOSE`, `pp:554-622`).** A per-bank countdown from `tr_init_i`, re-armed by any command to the bank or a queued hit on the open row. At zero the bank is named in `timeout_pre_req_o` (registered) unless it is keep-open. `tr_init_i` 0 disables it. The pick core issues that PRE as its lowest priority and re-checks the bank live (`ab:2075-2080`).
- **Command register (`PRED_CMD_REG`, `pp:312-371`).** The plane sets it for BANK_PICK (`sp:889`): the predictor and telemetry see the fired command one cycle late; the idle timers keep the live stream.
- **Telemetry (`HAS_TELEMETRY`, `pp:637-710`).** Page hit, miss and empty counts and ACT, PRE, REF counts. granite and gabbro build without it.

With `HAS_PAGE_POLICY` 0 the plane uses the pass-through inputs instead (`sp:932-948`).

## The refresh controller: `mc_xddr2_refresh_ctrl`

### Figure SP.13: The refresh controller

![The refresh controller](../assets/graphviz/sched_refresh_ctrl.png)

**Source:** [sched_refresh_ctrl.dot](../assets/graphviz/sched_refresh_ctrl.dot)

Built with `HAS_REFRESH_CTRL`: granite and pumice. gabbro, scoria, andesite and diorite pass 0 and drive `refresh_req_i`, `refresh_drain_i`, `refresh_kind_i` and `refresh_bank_i` from their own refresh source (see [the init plane chapter](../ch_init_plane/01_init_plane.md) for the DDR3 one, and [the DDR4 init and refresh chapter](../ch_xddr4_init_refresh/01_xddr4_init_mode.md) for `mc_xddr4_refresh_ctrl`, which andesite and diorite build). It is enabled by init done (`sp:823-874`).

- **Interval (`rc:128-149`, `rc:197-203`).** A 16-bit countdown reloads interval - 1, so a CSR value N gives a tick every N cycles. In per-bank mode the interval is `trefi_pb_i`, or tREFI / 8 when that is 0. `refi_reload_i` reloads it at once.
- **Backlog and credit (`rc:205-224`).** A tick uses one pull-in credit if there is one, else adds one pending refresh, saturating at 8. A grant retires one pending refresh, else banks one credit (up to 8).
- **Request (`rc:321-361`).** While demand has been absent for 16 cycles (idle confirmed): request when anything is pending, or when the credit is below the pull-in limit. Otherwise: request only when the backlog exceeds the postpone limit. The limit is clamped to 6, so a backlog of 7 or 8 always requests: that is the forced refresh. `refresh_req_o` is a register.
- **Drain (`rc:240-263`).** A quota of min(`refresh_burst_i`, backlog) grants; `refresh_drain_active_o` tells the pick core to keep granting.
- **Per-bank rotor (`rc:284-305`).** Advances on each granted REFPB command (`grant_was_pb_i`, which the plane derives from the fired op, `sp:853`), and holds through all-bank mode.

Each feature has a build switch (`rc:58-63`); granite builds all four off, so its controller is the strict form: request whenever a refresh is pending. There is no signal named "panic" in the plane or its children; the forced refresh above and the override's priority over demand are the mechanism.

## The rules

**Timing windows.** The fire stage is the only place a command is released, and it checks live state (`ab:1983-2015`): per bank, the timer's ready bit for the class; for a column, the forward tCCD count and the turnaround (tWTR before a read after a write, tRTW before a write after a read, each with a one-cycle fire history, `ab:2004-2006`); for an ACT, tFAW and tRRD of the rank. The decode's lookahead is advisory. The release line then delays every command by the same amount, or releases at once only when no earlier delayed command can constrain it.

**Demand blocks.** No demand command to a bank under a refresh episode, a tRFC window, a tZQCS window or a maintenance claim (see the override section). With restart quiesce on, no demand command while init is not done.

**PRE courtesy.** A miss on an open row asks for a PRE only when the other direction's candidate is not a hit on that row, or one of three exceptions holds: `PRE_COURTESY_AGED` and the candidate is age-exceeded; `DIR_OWNS_ROWS` and the candidate is of the holding direction before the batch cap; the adaptive switch says the holder is blocked (`ab:951-955`). The fire re-checks that the candidate is still a miss on an open row (`ab:2011`).

**Auto-precharge on a column (`ab:2201-2221`).** Never on a record with a burst behind it, and never while the lane holds the pair. With the page policy in an AP mode: the policy's per-bank close (held back by `AP_SIBLING_HOLD` when a same-row sibling exists in either direction), or, with `AP_DRAIN_ARMED` and `CLOSE_ON_DRAIN`, a drain close on an armed bank with no same-row entry behind and no hit in the other direction. Otherwise: `page_policy_i` = CLOSE, or `CLOSE_ON_DRAIN` with no same-row entry behind the column, gated by the armed bit when `DRAIN_CLOSE_ARMED` and by the hybrid's conflict rule. Under `REC_LOCK` the drain hold vetoes both drain forms.

**Fairness cap and its escape.** A stream yields after `fair_cap_i` same-row records (CAM stores) to a snapshot of the waiting other-id requests, and resumes when the batch has issued or after 1,023 cycles. The column backstop triggers after `STREAK_COL_N` columns whatever the record length.

**Age gate.** Under `REC_LOCK` the record streak triggers the cap only when a waiter carries the store's "old" flag (`rd_sch_old_i`, `wr_sch_old_i`, `sp:1368-1371`); the threshold is the store's `FAIR_OLD_AGE` (`common-ip/rtl/macro/mc_store_cam.sv:66-68`). The ports default to all ones, which is no gate (`sp:421-422`).

**Age in the pick.** `age_exceed` in the head record makes a request "aged": it wins the tie-break inside its request set (`ab:1281`, `ab:1424-1426`), it stops the row-hit lane from overriding the head (`ab:659`), it ends a record lock elsewhere, and, by option, it lifts the PRE courtesy and orders the row lane.

**Direction.** One direction's columns go first until it runs dry, the batch cap, read-priority write starvation, or the adaptive switch turns the bus (see the direction section).

**Refresh, ZQ and maintenance.** They take the slot ahead of demand, close the rows they need closed through the normal PRE path at each bank's own PRE ready, and are granted only against live ACT ready of the banks concerned.

## The per-entry arbiter

`mc_cmd_arb_frfcfs` (`common-ip/rtl/fub/mc_cmd_arb_frfcfs.sv`, not archived) is still instantiated by the plane's `g_arbiter` branch when `SCHED_CORE` = `MC_SCHED_FRFCFS` (`sp:1738-1907`). No controller builds it. Every instance binds `SCHED_CORE` from `CFG_SCHED_CORE`, which is BANK_PICK in all six settings files; granite, gabbro, diorite, pumice and scoria also stop elaboration on any other value. The last path to it, `andesite_scheduler_plane` with `REC_STORE` 0, was removed by MC-063 together with the parameter. Until 2026-12-27 andesite ran on it (memory-controllers MC-060 moved andesite to the record CAM store).

Seventeen of the 57 settings (the 16 of the group "per-entry core only" in Table SP.2c, and `CFG_DEMAND_PIPE`) are parameters this branch reads. They are bound like every other policy parameter so that the binding has one form; on a BANK_PICK build their only effect is as reset values of knob latch fields the BANK_PICK core does not read.

## Registered and combinational outputs

| Output | Kind |
|---|---|
| `cmd_*_o`, `cmd2_*_o` | Registered: the release FIFO's output word (`sp:2004-2015`); `cmd_valid_o` is combinational from the FIFO's valid and the token count (`cr:327`) |
| `wr_commit_valid_o`, `wr_commit_slot_o`, `rd_issue_valid_o`, `rd_issue_slot_o` | Combinational from the fire stage |
| `refresh_grant_o`, `zq_grant_o`, `maint_grant_o` | Combinational from the fire stage (`ab:2261-2294`) |
| `pick_evt_o`, `cmd_accept_o` | Combinational from the fire stage (`sp:2023-2036`) |
| `bank_row_active_o`, `bank_open_row_o` | Registered in the bank timers |
| `rd_sch_blk_o`, `wr_sch_blk_o` | Registered under `REC_LOCK`, else combinational from `r_act` and the batch registers (`sp:1344-1363`) |
| `sch_blk_chg_o` | Combinational from the trigger (`sp:1483`) |

: Table SP.9: How the main outputs are driven

## References

- S. Rixner, W. J. Dally, U. J. Kapasi, P. Mattson, J. D. Owens, "Memory Access Scheduling", ISCA 2000: [MemoryAccessScheduling__Rixner2000.pdf](../../../references/MemoryAccessScheduling__Rixner2000.pdf). The first-ready, first-come-first-served policy the pick implements per bank.
- Tracker record: `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/task/active/MC-060.md` (the archive of the retired stores, and the port of scoria and andesite to the record CAM store on 2026-12-27).
- Tracker record: `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/task/active/MC-063.md` (one binding of the plane, one scheduler register block, one DV shape; specification in [the convergence chapter](02_convergence_proposed.md)).

## Open questions and stale comments

1. `sp:28` and `sp:123` point the module's documentation at `common-ip/docs/mc_scheduler_knobs.md` and `common-ip/docs/mc_scheduler_plane_v2.md`. Both files exist; neither was checked against today's RTL for this chapter. This chapter is the module's MAS chapter.
2. `rl:9` and `rl:42-50` describe the two users as "mc_cmd_arb_frfcfs, pumice" and "mc_cmd_arb_bank, granite". pumice builds `mc_cmd_arb_bank`. Stale comment.
3. `ab:287-290` (the `CAM_LOOKUP` parameter comment) says a lane column leaves the pair with no candidate for one cycle on a lagged store; the code re-takes the lane (`ab:668-671`). Stale comment. No controller builds a lagged store with lookups, so the re-take rule is described here from the RTL only.
4. `sp:496-498` and `ab:572-574` say the row lane's command may ride "instead of" the main command (`cmd_op_o` = NOP). The BANK_PICK lane fires only beside a main-lane column (`ab:86-97`, `ab:2099-2111`). The comment describes the per-entry arbiter's lane.
5. `REF_WAIT_RD_RETURN` defaults to 0 in the core (`ab:213`) and the plane does not pass it, so on every controller a refresh is granted without waiting for the read-return window, although the core still builds `r_rd_pipe_busy` (`ab:1712-1719`) and the plane still synchronises `rd_ret_busy_i` (`sp:1087-1096`). Not stated in the RTL whether the term is retired or still wanted for some PHY.
6. Two scoria settings differ from pumice with the reason "not yet aligned (MC-063)": `CFG_RUNTIME_PICK_MODES` and `CFG_FR_FAST_CLASSIFY`. Both are read by the per-entry core only. Not decided whether to set them to pumice's value or keep them.
7. Closed 2026-12-29: andesite now drives `fair_en_i` and `fair_cap_i` from `SCHED_FAIR_CFG` like pumice and scoria. There is still no setting for the enable itself other than `CFG_HAS_STREAK_CAP`, which is the reset of `SCHED_FAIR_CFG.streak_en` on all three.
8. andesite's wrapper has no elaboration check on `CFG_SCHED_CORE`, while the five cores (granite, gabbro, diorite, pumice, scoria) refuse the per-entry arbiter with an `$error`. With `REC_STORE` gone the only way to reach the per-entry branch is to edit the settings file, which `test_mc_sched_cfg_alignment` would report as undeclared drift.
9. `ab:2624-2634` records a speculation-chain case "left as it was there (filed, MC-051)". Not followed up in this chapter.
10. The plane's `w_wr_fire` ANDs `wr_commit_valid_o` with `wr_commit_ready_now_i` on a BANK_PICK build (`sp:1250-1252`), and the core's fire already requires `wr_commit_ready_now_i` for a write column (`ab:1993`). Redundant, not wrong.
11. Waveform SP.1 is a drawing from 2026-11-29 and was not re-simulated. The two simulation waveforms of the previous edition (the lane re-take on a lagged store, and the adaptive direction turn) were removed: the first shows a build no controller makes, the second was captured on 2026-12-07 on a lagged store, hand-edited afterwards, and predates the `r_rd_turn` and row-yield changes of 2026-12-16 and 2026-12-18.
12. The bank-group stand-in (`g_bg_standin`) spaces every column pair and ACT pair at the same-group value. memory-controllers ISSUE-030 (a bank-group view in the BANK_PICK core, so different-group pairs can use tCCD_S and tRRD_S) was ruled out on 2026-12-31: DDR3 and DDR4 follow the DDR2 usage.
13. The board results of the MC-063 builds are in the convergence chapter, "What was built and measured"; the tree they were built from is not committed. The measurement paragraph under Table SP.2c is the alignment of 2026-12-28 before MC-063.

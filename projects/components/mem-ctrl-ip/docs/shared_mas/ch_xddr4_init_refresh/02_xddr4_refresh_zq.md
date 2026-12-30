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

# The DDR4 refresh and ZQ blocks: `mc_xddr4_refresh_ctrl`, `mc_xddr4_zq_ctrl`, `mc_xddr4_zq_mpc_lpddr4`

This is the second half of the chapter that starts at [the DDR4 init and mode-register sections](01_xddr4_init_mode.md), which also carries the overview, the block diagram of the whole group (Figure XI.1) and the short forms used for citations (`ref`, `zq`, `mpc`, `diorite_core`, `asp`, `diorite_rdl`, `andesite_rdl`). Figure and table numbers continue from there.

## The refresh controller: `mc_xddr4_refresh_ctrl`

### Figure XI.4: `mc_xddr4_refresh_ctrl`

![mc_xddr4_refresh_ctrl: the tREFI countdown, the backlog and pull-in credit, the request rule and the drain burst](../assets/graphviz/xddr4_refresh_ctrl.png)

**Source:** [xddr4_refresh_ctrl.dot](../assets/graphviz/xddr4_refresh_ctrl.dot)

Read it top to bottom. The three port groups (interval and tRFC values, the demand flag, the credit limits) come in across the top. The left column is time: the reload value, shifted by the fine-granularity and derate factors, loads the tREFI countdown, whose expiry adds to the backlog. The centre column is policy: demand drives an idle and streak tracker, the tracker and the backlog feed the combinational request rule, and the rule drives the output flops. The right column is the drain burst. The tRFC select on the far left is the only output that is not flopped; it goes straight to the scheduler core with the flopped request.

### Behaviour

**The countdown** (`ref:108-168`). `r_refi_cnt` counts down from `t_refi_i` and expires at 0. While `enable_i` is low (it is `init_done`) or while `refi_reload_i` is pulsed, the counter holds the reload value; otherwise it reloads at expiry (`ref:241-248`). The reload value is the effective interval minus one, so a register value of N gives a refresh tick every N cycles, not N + 1 (`ref:156-161`, MC-023); a value of 0 expires every cycle rather than wrapping. The effective interval is `t_refi_i` shifted right by the fine-granularity shift and then by the temperature derate shift (`ref:149-154`):

- the FGR shift is `fgr_factor_i` (0 = 1x, 1 = 2x, 2 = 4x); an illegal 3 gives shift 0, which is 1x, deliberately not the clamp of the derate (`ref:151`);
- the derate shift is `trefi_derate_i` if `tcr_en_i` is set, 0 otherwise; 3 clamps to 2 (`ref:137-139`);
- both shifts act on the reload value only; a change mid-interval takes effect at the next reload (`ref:141-148`).

The REFpb interval (`trefi_pb_i`, `refpb_mode_i`) belongs to the LPDDR path and is dead here: both controllers hold `refpb_mode_i` at 0 for DDR4 (`diorite_core:914`; `asp:322` derives it from LPDDR3 only). The REFpb bank rotor (`ref:342-365`) is built and its `grant_was_pb_i` is 0.

**tRFC** (`ref:163-168`). `refresh_trfc_o` is a pure mux of `t_rfc_1x_i`, `t_rfc_2x_i`, `t_rfc_4x_i` by the same FGR shift, not registered. The three values are `TIMINGS_RFC_REFI.tRFC` @0x014 (reset 52 = 260 ns), `TIMINGS_RFC_FGR.tRFC_2x` (reset 32) and `tRFC_4x` (reset 22) @0x254; `fgr_factor` is `REF_FGR_CFG` @0x250 (`diorite_rdl:139`, `:988-995`). `tREFI` is `TIMINGS_RFC_REFI.tREFI` (reset 1560 = 7.8 us). MR3's fine-granularity field is a separate register and is not derived from `REF_FGR_CFG`: program both to the same mode.

**Backlog and credit** (`ref:258-300`). On a tick, a banked pull-in credit is consumed if there is one; otherwise `r_pending` increments, saturating at 8 (`MAX_PENDING`, `ref:119`; a tick at 8 is dropped, which the code comments call a retention hazard). A grant retires one pending refresh; with none pending it banks a pull-in credit up to 8. The two updates are evaluated together, so a tick and a grant in one cycle net out.

**Idle and demand tracking** (`ref:211-230`). `r_idle_cnt` counts cycles without `demand_i`, restarts at any demand, and "idle" is a count at or above `pullin_idle_streak_i` (when `elastic_en_i`) or 16 (otherwise). `demand_i` is store occupancy and blinks off for a few cycles between bursts, which is why a sustained gap is required. `r_demand_streak` counts consecutive demand cycles and saturates at 127 (`ref:250-257`).

**The request rule** (`ref:367-379`). The request `w_req` is:

| Condition | Request when |
|---|---|
| idle | `r_pending` > 0, or the pull-in credit is below the effective pull-in limit |
| not idle, `elastic_en_i` and the demand streak is below `postpone_demand_streak_i` (short demand) | `r_pending` > 0 (strict) |
| not idle, otherwise (sustained demand, or elastic off) | `r_pending` > the effective postpone limit |

: Table XI.10: The refresh request rule (`ref:374-379`)

With elastic off the rule reduces to the strict-or-postpone form. The effective postpone limit is `postpone_limit_i` clamped to at most 6 (`POSTPONE_MAX` = `MAX_PENDING` - 2, `ref:196-199`): at 6 the request asserts at a backlog of 7, one whole tREFI of lead time before the JEDEC ceiling of 8 postponed. The effective pull-in limit is clamped to 8 (`ref:200`). `enable_i` gates the whole request.

**The drain burst** (`ref:310-336`). When the quota counter `r_burst_remaining` is 0 and refreshes are pending, it loads `refresh_burst_i` limited to the backlog (at least 1); each accepted grant against a backlog decrements it. `refresh_drain_active_o` is high while the quota is non-zero, a refresh is pending **and** the registered request is high (`ref:320-322`), so a postponed backlog (request withheld) does not open the drain window and defeat the postpone credit.

**Outputs** (`ref:382-410`). Every output but `refresh_trfc_o` is a flop: the request is `w_req` one cycle later. The `obs_*` outputs are the live countdown, the drain remaining, the rotor, the grant total, the pull-in credit and the postpone and pull-in event counters (saturating at 0xFFFF). The postpone counter counts ticks that add backlog while sustained demand and the elastic rule are holding the request off (`ref:289-294`); the pull-in counter counts grants with no backlog (`ref:297-299`).

**Registers that drive it.** `REF_CTRL` @0x140: `postpone_limit` [7:4], `pullin_limit` [11:8], `elastic_en` [13], `tcr_en` [14], `trefi_derate` [16:15], `pullin_idle_streak` [24:17] (reset 16), `postpone_demand_streak` [31:25] (reset 1); `PHY_TIMING.refresh_burst` @0x064 [23:20] (reset 1) (`diorite_rdl:232`, `:546`; the same in `andesite_rdl:557`). Every credit field at 0 keeps strict refresh, the reset state. The refresh counters read back at `REF_STATS_REF` @0x15C, `REF_STATUS` @0x198, `REF_STATS_POSTPONE` @0x1D8 and `REF_STATS_PULLIN` @0x1DC.

**Wiring.** diorite: demand = any valid write or read candidate or head record (`diorite_core:897-903`), `enable_i` = `init_done_o`, `t_refi_i` and `t_rfc_1x_i` through `FIXED_TIMINGS` (`diorite_core:428-429`), the request, drain and tRFC go to `mc_scheduler_plane` built with `HAS_REFRESH_CTRL` 0 so the plane's own refresh block is off (`diorite_core:906-946`, `:991`). andesite: the same block inside `andesite_scheduler_plane` (`asp:479-517`).

| Parameter | Default | Meaning |
|---|---|---|
| `NUM_BANKS` | 8 | Rotor wrap, REFpb only; both controllers pass 16 (`NUM_BANKS` of the core) |
| `BA_W` | `$clog2(NUM_BANKS)` | Width of `refresh_bank_o` and the rotor |

: Table XI.11: `mc_xddr4_refresh_ctrl` parameters (`ref:31-32`)

| Port group | Ports | Width | Meaning |
|---|---|---|---|
| clock, reset | `mc_clk`, `mc_rst_n` | 1 | `aclk` and active-low reset |
| interval | `t_refi_i`, `trefi_pb_i`, `refresh_burst_i`, `refpb_mode_i`, `enable_i`, `refi_reload_i` | 16, 16, 4, 1, 1, 1 | Interval; REFpb interval (0 here); drain count; REFpb mode (0); init done; reload pulse (DV knob) |
| credits | `postpone_limit_i`, `pullin_limit_i`, `demand_i` | 4, 4, 1 | Limits and the demand flag |
| mode A, B | `elastic_en_i`, `pullin_idle_streak_i`, `postpone_demand_streak_i`, `tcr_en_i`, `trefi_derate_i` | 1, 8, 7, 1, 2 | Elastic refresh and the temperature derate |
| FGR | `fgr_factor_i`, `t_rfc_1x_i`, `t_rfc_2x_i`, `t_rfc_4x_i` | 2, 16 each | Fine-granularity factor and three tRFC values |
| request | `refresh_req_o`, `refresh_grant_i`, `grant_was_pb_i` | 1 | Request up, grant back, REFpb flag (0) |
| drain, tRFC | `refresh_drain_active_o`, `refresh_kind_o`, `refresh_bank_o`, `refresh_trfc_o`, `pending_refreshes_o` | 1, 1, `BA_W`, 16, 4 | Drain window, kind (REFab here), REFpb bank, tRFC, backlog |
| telemetry | `obs_refi_cnt_o`, `obs_drain_remaining_o`, `obs_bank_rotor_o`, `obs_grants_total_o`, `obs_pullin_credit_o`, `obs_postpone_events_o`, `obs_pullin_events_o` | 16, 4, `BA_W`, 16, 4, 16, 16 | Live state |

: Table XI.12: `mc_xddr4_refresh_ctrl` ports (`ref:33-106`)

## The ZQ controller: `mc_xddr4_zq_ctrl`

### Figure XI.5: `mc_xddr4_zq_ctrl`

![mc_xddr4_zq_ctrl: interval countdown, the DDR4 request and hold machine, the LPDDR4 MPC child, the memory-type select](../assets/graphviz/xddr4_zq_ctrl.png)

**Source:** [xddr4_zq_ctrl.dot](../assets/graphviz/xddr4_zq_ctrl.dot)

Read it top to bottom. The DDR4 ports enter the calibration state machine in the centre column, which owns the interval countdown, the defer and hold counters and the issued total. The right column is the LPDDR4 child, a second state machine that takes the interval expiry as its start and returns a done pulse that reloads the shared interval. Both end in the output flops and a combinational memory-type select, and the select drives the single request that goes to the scheduler core; the grant comes back to both machines.

**The DDR4 path** (`zq:77-229`). `r_state` has four states:

| State | Meaning | Leaves when |
|---|---|---|
| `ZQ_IDLE` | `r_interval` counts down from `t_zqcs_interval_i` | `r_interval` = 0: to `ZQ_DEFER` if `placement_i` = 1 and `demand_i`, else `ZQ_REQ` (`zq:163-174`) |
| `ZQ_DEFER` | the interval has expired and the request is held back; `obs_overdue_o` is high | demand drops, the placement changes, or `r_defer_cnt` reaches `overdue_max_i` (0 = no cap): to `ZQ_REQ` (`zq:209-224`) |
| `ZQ_REQ` | the request is up, waiting for the grant | `zq_grant_i`: `r_total` increments, `r_hold` loads `t_zqcs_i`, to `ZQ_HOLD` (`zq:184-198`); demand while waiting raises `r_overdue` |
| `ZQ_HOLD` | holds tZQCS after the grant | `r_hold` = 0: reload `r_interval`, to `ZQ_IDLE` (`zq:200-207`) |

: Table XI.13: The ZQ calibration state machine (`zq:77-229`)

The block is parked when it is not running (`w_run` = `enable_i` and a non-zero interval, `zq:96-97`): the state returns to idle and the interval is reloaded, so enabling it does not fire at once. `r_interval` is seeded from the input at reset rather than 0, because idle treats 0 as "fire now" (`zq:127-142`). The request rule never withdraws under load: `demand_i` is deliberately not a reason to drop `ZQ_REQ`, so a starved request shows as `obs_overdue_o` instead of disappearing (`zq:184-197`). The command the grant releases is ZQCS; the sequencer's ZQCL belongs to init. `ZQ_CFG.zq_enable` resets to 0, so periodic ZQCS is off until software enables it.

**Registers** (`diorite_rdl:396-418`, same offsets in `andesite_rdl`): `ZQ_CFG` @0x0C4 (`zq_enable` [0], `placement` [2:1], `overdue_max` [15:3], `t_zqcs` [31:16] reset 32 = 160 ns); `ZQ_INTERVAL` @0x0C8 (32 bits, 0 = disabled); `ZQ_STATUS` @0x0CC (`zqcs_total` [15:0], `zq_busy` [16], `zq_overdue` [17]); `ZQ_LP4_CFG` @0x25C (`t_zq` [15:0] reset 16, `zq_mpc_opcode` [21:16]). The interval needs 32 bits because about 128 ms at 100 MHz is about 12.8 million cycles (`zq:37-40`).

**Wiring.** The enable is `zq_enable` and init done and the memory type is DDR4 or LPDDR4 (`diorite_core:949-950`, `asp:326-327`); the request and grant go to the scheduler plane's ZQ port (`HAS_ZQ` 1, `diorite_core:988`). `mpc_issuing_o` and `mpc_op_o` are left open by both controllers (`diorite_core:966-967`, `asp:533-534`).

**Open item (ISSUE-038).** In the diorite top suite, with open-page (hybrid) paging and a ZQ interval of 150 controller cycles, 2 ZQCS were issued in 2,553 cycles of traffic where the interval asks for about 17. The cause is not diagnosed: the candidates are the ZQ client's demand deferral (`placement`), the maintenance request not forcing the rows closed on this plane, or the scheduler's page hold winning over the request. It is a calibration-drift risk, not a protocol violation, and no committed test holds a ZQCS rate. The block's own request logic above never withdraws a request, so the starvation, if it is one, is downstream of it.

| Port group | Ports | Width | Meaning |
|---|---|---|---|
| clock, reset | `mc_clk`, `mc_rst_n` | 1 | `aclk` and active-low reset |
| DDR4 | `enable_i`, `t_zqcs_interval_i`, `t_zqcs_i`, `placement_i`, `overdue_max_i`, `demand_i` | 1, 32, 16, 2, 13, 1 | See above |
| arbiter | `zq_req_o`, `zq_grant_i` | 1 | Request and grant |
| LPDDR4 | `memtype_i`, `t_zq_i`, `mpc_opcode_i`, `mpc_issuing_o`, `mpc_op_o` | `memtype_e`, 16, 6, 1, 6 | Memory-type select; latency; opcode image; protocol outputs (open) |
| telemetry | `obs_busy_o`, `obs_zqcs_total_o`, `obs_interval_cnt_o`, `obs_overdue_o` | 1, 16, 32, 1 | In the hold window; calibrations issued; live countdown; expired with no grant |

: Table XI.14: `mc_xddr4_zq_ctrl` ports (`zq:31-72`)

## The LPDDR4 MPC child: `mc_xddr4_zq_mpc_lpddr4`

### Figure XI.6: `mc_xddr4_zq_mpc_lpddr4`

![mc_xddr4_zq_mpc_lpddr4: one LPDDR4 calibration per interval expiry](../assets/graphviz/xddr4_zq_mpc_lpddr4.png)

**Source:** [xddr4_zq_mpc_lpddr4.dot](../assets/graphviz/xddr4_zq_mpc_lpddr4.dot)

Read it top to bottom. The three port groups (latency, control from the parent, opcode image) feed a small state machine with a wait counter beside it. The state machine drives three output flops (request, busy, done); the opcode path is combinational and goes around the machine.

LPDDR4 carries calibration on the MPC command, so a ZQ calibration is a request, a grant and a tZQ wait, with an opcode image presented while the request is issued (`mpc:16-19`). `r_state` has four states (`mpc:71-76`): `MPC_IDLE` (waits for `start_i`, which the parent drives when it is idle and its interval is 0, `zq:113`), `MPC_ISSUE` (`zq_req_o` high until `zq_grant_i`, which loads `r_wait` with `t_zq_i`), `MPC_WAIT` (`busy_o` high, counts `r_wait` to 0) and `MPC_DONE` (`done_o` for one cycle, which reloads the parent's interval and increments its total, `zq:156-162`). The block is parked unless `enable_i` (the run enable and LPDDR4) is set. `mpc_issuing_o` is the combinational decode of `MPC_ISSUE` and `mpc_op_o` is `mpc_opcode_i` passed through; the opcode encodings are not decoded or invented anywhere ("TBC JESD209-4", `mpc:44-47`).

**Not reached.** The child is only started when the memory type is LPDDR4, and the ZQ controller is only enabled after init done, which LPDDR4 never reaches. So the block is built, linted and clocked, and a unit test walks it through its parent, but no run of either controller exercises it, and the LPDDR4 calibration also needs the command formatter's LPDDR4 CA path (the formatter deselects non-DDR4 memory types, [the DFI 4.0 plane chapter](../ch_dfi_4p0_plane/01_dfi_4p0_plane.md)).

| Port | Dir | Width | Meaning |
|---|---|---|---|
| `mc_clk`, `mc_rst_n` | in | 1 | `aclk` and active-low reset |
| `enable_i`, `start_i` | in | 1 | Parent's run enable and LPDDR4 select; interval expired (level) |
| `t_zq_i`, `mpc_opcode_i` | in | 16, 6 | tZQ and the opcode image |
| `zq_req_o`, `zq_grant_i` | out / in | 1 | Request and grant, muxed by the parent |
| `mpc_issuing_o`, `mpc_op_o` | out | 1, 6 | Protocol-facing outputs, combinational |
| `busy_o`, `done_o` | out | 1 | In the calibration window; one-cycle done |

: Table XI.15: `mc_xddr4_zq_mpc_lpddr4` ports (`mpc:28-63`)

## Verification and what is not verified

Simulation, func level, from a clean build, 2026-12-29: the common-ip fub suite 350 passed, with the unit tests `test_mc_xddr4_init_sequencer.py`, `test_mc_xddr4_init_recovery.py`, `test_mc_xddr4_mode_register.py`, `test_mc_xddr4_refresh_ctrl.py` and `test_mc_xddr4_zq_ctrl.py` in `common-ip/dv/tests/fub/` (the MPC child has no test file of its own; `test_mc_xddr4_zq_ctrl.py` walks it through the parent in its cell `mpc_fsm_walks_the_fence`); the andesite macro suite 8 passed and top suite 13 passed, the diorite macro suite 5 passed and top suite 11 passed. The andesite fub suite is 142 passed and 15 failed: the 15 are standing failures (ISSUE-037) and this chapter does not rely on that suite.

Not run: the FULL level, formal, synthesis, timing and any board. There is no DDR4 board target, so every wait value above is a simulation design point at 200 MHz (DDR4-1600) and nothing here has been seen by a device.

## Open questions and doubts

- **LPDDR4 does not initialise.** The sequencer errors on any other memory type; the LPDDR4 image bank, the LPDDR4 MPC child and the LPDDR4 ZQ path are unreachable until it does.
- **andesite tINIT3 (BUG-032, closed 2026-12-30).** andesite fed tINIT3 from `INIT_TIMING1.t_rp_wait`, an 8-bit field of pumice's DDR2 map: the longest wait was 255 cycles and the reset 8, not 500 us. It now takes diorite's wiring, 2 x `INIT_TIMING0.t_init_wait` in 17-bit counters (reset 50000, so 100000 cycles, 500 us at 200 MHz); `INIT_TIMING1[15:8]` is a hole. Test: `tinit3_is_twice_t_init_wait`.
- **The wait resets are 200 MHz values.** They are not a board characterisation; no number in this chapter is measured on hardware.
- **The mode-register bit positions MR3 [2:1], MR5 [12:11] and the LPDDR4 image 11 are placeholders** in the RTL header (`mreg:92-97`) and the MR3 page position disagrees with the RDL's own description (A1:A0).
- **DBI is not supported (BUG-028 closed by making it impossible to switch on).** If DBI is wanted it is a feature to specify, not a defect.
- **Restart has no quiesce (MC-066).** A restart drops `RESET_n` at once; the array contents are not promised across it.
- **Unreached logic in both controllers:** gear-down, CA parity enable and the CA-parity recovery machine are tied off; `ca_train_start` is never asserted.
- **ISSUE-038 (open):** the diorite periodic ZQCS rate under open-page paging is far below the interval; not diagnosed.
- **Stale file headers.** The headers of the five files in `common-ip/rtl/fub/` still point their "Documentation" lines at andesite's in-tree MAS (`seq:13-16`, `mreg:13-17`, `ref:13-14`, `zq:13-14`, `mpc:13-14`), and the `mc_xddr4_dfi_cmd_formatter` header names the same tables; the block moved and its documentation did too, to this chapter.

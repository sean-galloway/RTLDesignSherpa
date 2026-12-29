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
# Refresh Control, `u_refresh` (`mc_xddr3_refresh_ctrl`)

scoria's refresh controller is `u_refresh`, a `mc_xddr3_refresh_ctrl`, in
`scoria_core`
(`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv:1069-1102`). It
counts the refresh interval, keeps the number of refreshes owed, decides
when to ask for one, and hands the request to the scheduler plane. It
issues no command itself. The scheduler plane is built without its own
refresh block (`HAS_REFRESH_CTRL` 0, `scoria_core.sv:1127`) and takes the
request on its external refresh port.

## Block diagram

### Figure 12.1: scoria elastic refresh u_refresh (mc_xddr3_refresh_ctrl) on aclk: interval, backlog and credit, the request to the scheduler plane

![scoria elastic refresh u_refresh (mc_xddr3_refresh_ctrl) on aclk: interval, backlog and credit, the request to the scheduler plane](../assets/graphviz/63_scoria_refresh_ctrl.png)

**Source:** [63_scoria_refresh_ctrl.dot](../assets/graphviz/63_scoria_refresh_ctrl.dot)

Figure 12.1 reads top to bottom. The centre column is the request path:
the interval value, the interval counter, the backlog and credit, the
request decision, and the output flops. The right column is the demand
history that the decision uses, and the per-bank rotor with the
observation counters. The grant returns from the scheduler plane on the
dashed line at the left. The block has no state machine and no memory;
every output is a flop on `aclk`.

## How to read the citations in this chapter

| Tag | File (relative to `projects/components/mem-ctrl-ip/`) |
|---|---|
| SC | `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv` |
| ST | `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top.sv` |
| RDL | `research-ip/scoria-ddr3-lpddr3/rtl/macro/scoria_csr.rdl` |
| RC | `common-ip/rtl/fub/mc_xddr3_refresh_ctrl.sv` |
| SP | `common-ip/rtl/macro/mc_scheduler_plane.sv` |
| AB | `common-ip/rtl/fub/mc_cmd_arb_bank.sv` |
| PP | `common-ip/rtl/fub/mc_page_policy.sv` |

: Table 12.1: Citation tags used in this chapter

## Instance and parameters

| Parameter | Value in scoria | Source |
|---|---|---|
| `NUM_BANKS` | the core's `NUM_BANKS`, default 8 | SC:1070 |
| `BA_W` | derived, `$clog2(NUM_BANKS)` | RC:65 |

: Table 12.2: Parameters of `u_refresh`

Three constants inside the module set the limits: the backlog saturates at
8 (`MAX_PENDING`, RC:136), the postpone limit is clamped to 6
(`POSTPONE_MAX`, RC:192-195), and the pull-in limit is clamped to 8
(RC:196).

## Ports as scoria connects them

| Port | Connection | Source |
|---|---|---|
| `mc_clk`, `mc_rst_n` | `aclk`, `aresetn` | SC:1072-1073 |
| `t_refi_i` | `TIMINGS_RFC_REFI.tREFI` | SC:1074; ST:614 |
| `trefi_pb_i` | `REF_TIMING_PB.trefi_pb` | SC:1075; ST:621 |
| `refresh_burst_i` | `PHY_TIMING.refresh_burst` | SC:1076; ST:617 |
| `refpb_mode_i` | `w_refpb_en` = (`REF_CTRL.mode` == 2) and memory type LPDDR3 | SC:1077, SC:671 |
| `refi_reload_i` | the test input `refi_reload_i` of the top | SC:1078; ST:123, ST:615 |
| `enable_i` | `init_done_o` | SC:1079 |
| `postpone_limit_i`, `pullin_limit_i` | `REF_CTRL.postpone_limit`, `.pullin_limit` | SC:1080-1081; ST:618-619 |
| `demand_i` | `w_demand` = any valid slot in the write CAM or the read CAM | SC:1082, SC:1061 |
| `elastic_en_i`, `pullin_idle_streak_i`, `postpone_demand_streak_i` | `REF_CTRL.elastic_en`, `.pullin_idle_streak`, `.postpone_demand_streak` | SC:1083-1085; ST:623-625 |
| `tcr_en_i`, `trefi_derate_i` | `REF_CTRL.tcr_en`, `.trefi_derate` | SC:1086-1087; ST:626-627 |
| `refresh_req_o` | `w_ref_req`, to the scheduler plane's `refresh_req_i` | SC:1088, SC:1273 |
| `refresh_grant_i` | `w_ref_grant`, from the scheduler plane's `refresh_grant_o` | SC:1089, SC:1277 |
| `grant_was_pb_i` | `w_grant_was_pb` = the operation the scheduler plane accepted this cycle is `OP_REFPB` | SC:1090, SC:1067, SC:1387 |
| `pending_refreshes_o` | `w_ref_pending`: the core output `ref_pending_o` and the Ocelus backlog event | SC:1091, SC:669, SC:1645 |
| `refresh_drain_active_o` | `w_ref_drain`, to `refresh_drain_i` | SC:1092, SC:1274 |
| `refresh_kind_o` | `w_ref_kind`, to `refresh_kind_i` | SC:1093, SC:1275 |
| `refresh_bank_o` | `w_ref_bank`, to `refresh_bank_i` | SC:1094, SC:1276 |
| `obs_refi_cnt_o`, `obs_drain_remaining_o`, `obs_pullin_credit_o` | core outputs; `REF_STATUS` | SC:1095-1096, SC:1099; ST:352-355 |
| `obs_postpone_events_o`, `obs_pullin_events_o` | core outputs; `REF_STATS_POSTPONE`, `REF_STATS_PULLIN` | SC:1100-1101; ST:350-351 |
| `obs_grants_total_o` | core output, left open in `scoria_top` | SC:1098; ST:631 |
| `obs_bank_rotor_o` | open | SC:1097 |

: Table 12.3: Ports of `u_refresh`

### The three signals `scoria_core` builds

- **`w_demand`** is the OR of every slot-valid bit of both record CAMs
  (SC:1061), the same per-slot vectors the scheduler plane reads
  (SC:846, SC:855).
- **`w_refpb_en`** selects per-bank refresh. It needs both
  `REF_CTRL.mode` = 2 and the LPDDR3 memory type (SC:671). On DDR3 the
  mode field has no effect: every refresh is an all-bank refresh.
  `REF_CTRL.perbank_supported` reads 1 only on LPDDR3 (ST:357).
- **`w_grant_was_pb`** tells the block whether the granted command is a
  per-bank refresh. It is taken from the operation the scheduler plane
  reports as accepted (`cmd_accept_op_o`, SC:1387) in the cycle of the
  grant, not from the mode field (SC:1062-1067).

## Behaviour

### The interval counter

`r_refi_cnt` counts down every cycle. At 0 it produces a tick and reloads
(RC:139, RC:240-244). It also reloads, without a tick being counted, in
every cycle that `enable_i` is low or `refi_reload_i` is high (RC:238-239,
RC:262). So the interval starts when init finishes.

The reload value is built in three steps (RC:144-164):

1. the interval: `t_refi_i` in all-bank mode; in per-bank mode
   `trefi_pb_i`, or `t_refi_i` / 8 when `trefi_pb_i` is 0;
2. the derate: shifted right by `trefi_derate_i` (0, 1 or 2; 3 is treated
   as 2) when `tcr_en_i` is 1, so the interval is 1, 1/2 or 1/4 of the
   programmed value;
3. minus 1, so that a value of N gives one tick every N cycles. A value of
   0 stays 0 and ticks every cycle.

A new CSR value is used at the next reload; the running count is not
changed. The test input `refi_reload_i` forces a reload at once
(RC:75-83).

### The backlog and the credit

Two 4-bit counters hold the refresh account (RC:130, RC:199):

- the backlog `r_pending`: refreshes owed, 0 to 8;
- the credit `r_pullin`: refreshes done ahead of time, 0 to 8.

| Event | Effect | Source |
|---|---|---|
| tick, credit above 0 | credit - 1 | RC:263-264 |
| tick, credit 0, backlog below 8 | backlog + 1 | RC:265-267 |
| tick, credit 0, backlog 8 | nothing: the tick is dropped | RC:265-269 |
| grant, backlog above 0 | backlog - 1 | RC:272 |
| grant, backlog 0, credit below 8 | credit + 1 | RC:273 |

: Table 12.4: Updates of the backlog and the credit

A tick and a grant in the same cycle are both applied, the tick first
(RC:259-276).

### The demand history

Two counters turn the raw `demand_i` into two steadier facts:

- **Idle.** `r_idle_cnt` clears on any cycle with demand and counts up
  otherwise. The block is idle when the count has reached
  `pullin_idle_streak_i` (with `elastic_en_i` 1) or 16 (with `elastic_en_i`
  0) (RC:214-226).
- **Demand streak.** `r_demand_streak` counts consecutive cycles with
  demand, saturates at 127 and clears on any cycle without demand
  (RC:248-252).

### The request

The request is evaluated every cycle and registered (RC:370-375, RC:393).
It is 0 while `enable_i` is low.

| Condition | Request is raised when | Source |
|---|---|---|
| idle | the backlog is above 0, or the credit is below the pull-in limit | RC:372 |
| not idle, `elastic_en_i` 1, demand streak below `postpone_demand_streak_i` | the backlog is above 0 | RC:373-374 |
| not idle, otherwise | the backlog is above the postpone limit (clamped to 6) | RC:375 |

: Table 12.5: The refresh request by condition

With the reset values (`postpone_limit` 0, `pullin_limit` 0, `elastic_en`
0) the request is simply "the backlog is above 0": a refresh is requested
as soon as one is owed and none is done early.

With a pull-in limit above 0, an idle controller requests refreshes ahead
of the interval until the credit reaches the limit; each later tick uses
up one credit instead of adding to the backlog. With a postpone limit
above 0, a busy controller lets the backlog grow to the limit before it
asks.

### The drain quota

`r_burst_remaining` is loaded with the smaller of `refresh_burst_i` and
the backlog, and at least 1, when it is 0 and the backlog is above 0. It
counts down by one on each grant against the backlog (RC:306-332).
`refresh_drain_active_o` is 1 when the quota is above 0, the backlog is
above 0 and the registered request is high (RC:316-318, RC:395).

### The per-bank rotor

`r_bank_rotor` advances by one, wrapping at `NUM_BANKS` - 1, on each grant
for which `grant_was_pb_i` is 1. It holds its value through all-bank
refreshes (RC:338-361). `refresh_bank_o` is the rotor and
`refresh_kind_o` is `refpb_mode_i`, both registered (RC:396-397). On DDR3
the kind is always 0 and the rotor never moves.

## What the scheduler plane does with the request

This section stops at the interface. The pick core's internals are in the
scheduler plane chapter.

The scheduler plane takes five signals (SC:1273-1277; SP:371-376). With
`HAS_REFRESH_CTRL` 0 it passes them to the pick core unchanged
(SP:865-868). scoria builds the BANK_PICK pick core, `mc_cmd_arb_bank`
(`u_bank_pick`, SP:1536-1564). In that core:

- While the request or the drain is high, demand is blocked on every bank
  for an all-bank refresh, or on the named bank for a per-bank refresh
  (AB:816-820).
- The refresh is an override command. For an all-bank refresh the core
  first closes each open bank with a PRE, then issues REF when it is safe.
  For a per-bank refresh it closes the named bank if it is open, then
  issues REFpb (AB:1784-1806).
- `refresh_grant_o` pulses in the cycle the REF or REFpb fires
  (AB:2278-2279).
- After a grant the core holds off for the refresh recovery time: `t_rfc_i`
  for REF, and `t_rfc_pb_i` for REFpb when that field is not 0
  (AB:834-847).

Every use of `refresh_drain_i` in the pick core is ORed with
`refresh_req_i` (AB:818, AB:1784, AB:1866, AB:1900, AB:2284, AB:2614,
AB:2821).

### The plane's own copies of the refresh CSRs

`scoria_core` also drives the scheduler plane's refresh configuration
ports (SC:1240-1250):

| Plane port | Driven with | Used by the plane | Source |
|---|---|---|---|
| `t_rfc_i` | `TIMINGS_RFC_REFI.tRFC` | yes: the recovery after REF | SC:1244; SP:1621 |
| `ref_trfc_pb_i` | `REF_TIMING_PB.trfc_pb` | yes: the recovery after REFpb | SC:1250; SP:1622 |
| `t_refi_i`, `refi_reload_i`, `refresh_burst_i`, `ref_mode_i` | the same CSR values as `u_refresh` | no: sunk in the `g_no_refresh` branch | SC:1242-1243, SC:1245, SC:1248; SP:870-872 |
| `ref_postpone_i`, `ref_pullin_i` | 0 | no | SC:1246-1247 |
| `ref_trefi_pb_i` | 0 | no | SC:1249 |

: Table 12.6: Refresh configuration ports of the scheduler plane in scoria

The plane's `dbg_ref_pending_o` is 0 in this mode and is left open
(SP:869; SC:1393). The backlog that Ocelus sees comes from `u_refresh`
(SC:1645).

## Observation

| Register.field | Width | Source in the RTL | Source |
|---|---|---|---|
| `REF_STATUS.ref_pending` | 4 | the backlog `r_pending`, registered | RC:394; ST:352 |
| `REF_STATUS.drain_remaining` | 4 | the drain quota | RC:399; ST:353 |
| `REF_STATUS.pullin_credit` | 4 | the credit `r_pullin` | RC:402; ST:354 |
| `REF_STATUS.refi_cnt` | 16 | the interval count | RC:398; ST:355 |
| `REF_STATS_POSTPONE.VAL` | 32, upper 16 always 0 | ticks that added to the backlog while the sustained-demand postpone was holding the request; saturates at `0xFFFF` | RC:285-290; ST:350 |
| `REF_STATS_PULLIN.VAL` | 32, upper 16 always 0 | grants taken with no backlog; saturates at `0xFFFF` | RC:293-295; ST:351 |
| `REF_STATS_REF.VAL` | 32 | refresh commands counted in the scheduler plane's page-policy block, not in `u_refresh` | PP:378, PP:691-692; SP:927; ST:347 |
| `REF_STATS_REF_BUSY.VAL` | 32 | of those, the ones issued while the store had demand | PP:693-695; SP:930; ST:348 |
| `REF_CTRL.perbank_supported` | 1 | 1 when the memory type is LPDDR3 | ST:357 |

: Table 12.7: Refresh observation registers

`obs_grants_total_o`, the block's own 16-bit grant count (RC:346), is not
connected to a register (ST:631).

## CSR fields that reach it

| Register.field | Reset | Meaning | Source |
|---|---|---|---|
| `TIMINGS_RFC_REFI.tREFI` | 624 | refresh interval, `aclk` cycles | RDL:199 |
| `TIMINGS_RFC_REFI.tRFC` | 27 | recovery after REF; used by the scheduler plane only | RDL:198 |
| `PHY_TIMING.refresh_burst` | 1 | drain quota per request | RDL:305 |
| `REF_CTRL.mode` | 0 | 2 = per-bank refresh, LPDDR3 only; any other value = all-bank | RDL:765-768; SC:671 |
| `REF_CTRL.postpone_limit` | 0 | backlog allowed under sustained demand; clamped to 6 | RDL:772-775; RC:192-195 |
| `REF_CTRL.pullin_limit` | 0 | refreshes done ahead when idle; clamped to 8 | RDL:777-780; RC:196 |
| `REF_CTRL.elastic_en` | 0 | 1 = use the two streak fields below | RDL:787 |
| `REF_CTRL.tcr_en` | 0 | 1 = apply `trefi_derate` | RDL:788 |
| `REF_CTRL.trefi_derate` | 0 | interval shift: 0, 1 or 2 bits | RDL:789 |
| `REF_CTRL.pullin_idle_streak` | 16 | idle cycles before the block counts as idle | RDL:790 |
| `REF_CTRL.postpone_demand_streak` | 1 | demand cycles before the postpone limit applies | RDL:791 |
| `REF_TIMING_PB.trefi_pb` | 0 | per-bank interval; 0 = `tREFI` / 8 | RDL:799 |
| `REF_TIMING_PB.trfc_pb` | 0 | recovery after REFpb; 0 = use `tRFC` | RDL:800; AB:835-836 |

: Table 12.8: CSR fields of the refresh control

The register named `REFRESH_TUNING` (`0x048`) holds only the page-policy
override and reaches nothing in this chapter (RDL:413-427; ST:432).

## Open questions

1. **The drain quota appears to change little on the BANK_PICK core.**
   `refresh_drain_active_o` can be high only while the registered request
   is high (RC:316-318), and the pick core uses the drain only ORed with
   the request (see above). `PHY_TIMING.refresh_burst` therefore does not
   by itself make a postponed backlog drain as a burst: when the backlog
   falls to the postpone limit the request drops (RC:375) and the drain
   with it. Read from the RTL, not simulated.
2. **`REF_CTRL.postpone_limit` is described as 0..8; the RTL clamps it to
   6** (RDL:774; RC:192-195). The module header and the port comment still
   say 7 (RC:33-34, RC:86).
3. **A dropped tick is silent.** With the backlog at 8 a further tick is
   discarded (RC:265-269). There is no flag and no counter for it;
   software sees only `REF_STATUS.ref_pending` at 8.
4. **`pullin_idle_streak` 0 with `elastic_en` 1 makes the block always
   idle** (RC:216): the comparison is true in every cycle, including
   cycles with demand, so the postpone branch is never taken. Nothing
   clamps the field.
5. **Credit can pass the pull-in limit.** A grant with nothing owed adds
   credit up to 8 whatever the limit is (RC:273); the request stops at the
   limit (RC:372) but is registered, so it stays up one more cycle.
   Whether the pick core can grant a second early refresh in that cycle
   was not checked.
6. **What `w_demand` counts was not traced into the store.** It is the OR
   of the slot valids `wr_sch_valid_o` and `rd_sch_valid_o` (SC:1061). If a
   slot is valid before it can issue (for example a write record still
   waiting for its data), demand follows store occupancy rather than
   issuable work. `mc_store_cam` was not read for this chapter.
7. **Per-bank refresh on LPDDR3 is not confirmed in the integrated core.**
   The path exists (SC:671, SC:1067; AB:1785-1796). Whether any scoria
   test runs `REF_CTRL.mode` 2 with `PHY_TIMING.memtype` 1 was not checked
   for this chapter.
8. **`REF_CTRL.mode` 2 on DDR3 is ignored without any indication**
   (SC:671); the field reads back 2.
9. **Stale comments.** The module header describes the request as high
   "while the accumulator is non-zero" (RC:10-13), which is true only for
   the reset settings. The `REF_STATS_POSTPONE` and `REF_STATS_PULLIN`
   registers are 32 bits wide in the map; the counters behind them are 16
   bits and saturate (RC:132-133, RC:288, RC:293).

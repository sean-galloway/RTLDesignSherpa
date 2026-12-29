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

# Refresh Control, `u_refresh` (`mc_xddr3_refresh_ctrl`)

## Block diagram

### Figure 11.1: gabbro elastic refresh u_refresh on the Genesys2 board build: the interval, the backlog and the credit, and the request to the scheduler

![gabbro elastic refresh u_refresh on the Genesys2 board build: the interval, the backlog and the credit, and the request to the scheduler](../assets/graphviz/63_gabbro_refresh_ctrl.png)

**Source:** [63_gabbro_refresh_ctrl.dot](../assets/graphviz/63_gabbro_refresh_ctrl.dot)

The centre column is the path from the interval to the request. The interval value (tREFI, shortened by the temperature derate) reloads the 16-bit interval counter; each time the counter reaches 0 one refresh becomes owed. The backlog and the pull-in credit are one pair of registers: a tick spends a credit if there is one and otherwise adds to the backlog, and a grant from the scheduler takes one from the backlog or, when none is owed, adds a credit. The request decision is combinational and reads the backlog, the credit and the demand history; the output flops below it register the request, the drain flag and the backlog, so the request reaches the scheduler one cycle after the decision.

The right column is the demand history (the idle count and the demand streak) that tells the decision whether the controller is idle, briefly busy or busy for long, and the telemetry counters. The elastic-policy CSR fields enter dashed from the left. The REF grant comes back up dashed from the bar to the backlog and credit registers.

The block has no clock crossing and no DFI-side parameter, so the Genesys2 board build and the `gabbro_core` default build the same thing. It has no state machine, no storage and no pick: every double-bordered box is a counter or a flop.

## Scope and citations

This chapter covers `u_refresh`, the one `mc_xddr3_refresh_ctrl` that
`gabbro_core` instantiates. It decides when a refresh is owed and asks the
scheduler for it; the scheduler closes the banks, issues the REF command
and grants. granite keeps its refresh control inside the scheduler plane
(the plane's `HAS_REFRESH_CTRL` default of 1, SP:128); gabbro builds the
DDR3 elastic refresh control outside the plane and switches the plane's
own off.

Citations are `file:line`, with paths relative to
`projects/components/mem-ctrl-ip/`. Every line number is a line of the
documented tree, commit ae51a748f with the fixes of 2026-12-27 applied and the scheduler settings file and the scheduler convergence (memory-controllers MC-063) of 2026-12-28 added
([Document information](../ch00_front_matter/00_document_info.md)). Paths
that start `projects/` are repository-root paths.

Short path names used in this chapter:

- GC = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`
- GT = `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv`
- RDL = `perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl`
- RC = `common-ip/rtl/fub/mc_xddr3_refresh_ctrl.sv`
- SP = `common-ip/rtl/macro/mc_scheduler_plane.sv`
- AB = `common-ip/rtl/fub/mc_cmd_arb_bank.sv`

## Purpose in gabbro

DDR3 needs one all-bank refresh (REF) per tREFI on average, and JEDEC lets
a controller run up to eight refreshes late or early. `u_refresh` keeps
that account. It counts tREFI, keeps a backlog of refreshes owed and a
credit of refreshes done early, and raises a request to the scheduler
(RC:5-13, RC:31-39). It issues no command itself.

The scheduler plane is built with `HAS_REFRESH_CTRL` 0 (GC:990), so its
internal refresh control does not exist and the plane takes the request,
the drain flag, the refresh kind and the bank from its pass-through ports
(SP:864-868). The plane's own refresh CSR inputs are tied off or sunk in
that mode; only tRFC, the recovery time after a REF, is still used inside
it (GC:1105-1115; SP:870-872).

By default the block behaves as a strict refresh control: with the reset
values of `REF_CTRL` every tREFI tick is requested at once (see "The
request"). The elastic behaviour (postpone under demand, pull-in when idle)
and the temperature derate are runtime options.

The block runs in the controller clock: `mc_clk` is `aclk`, `mc_rst_n` is
`aresetn` (GC:939-940).

## Instance and parameters

The instance is `gabbro_core.u_refresh` (GC:936-973).

| Parameter | Value in gabbro | Source |
|---|---|---|
| `NUM_BANKS` | `NUM_BANKS` (8) | GC:937, GC:67 |
| `BA_W` | derived, `$clog2(NUM_BANKS)` = 3 | RC:65 |

: Table 11.1: Parameters of `u_refresh`

The module has no sub-instance. Two constants inside it set the JEDEC
window: `MAX_PENDING` = 8, the most refreshes that can be owed (RC:136),
and `POSTPONE_MAX` = `MAX_PENDING` - 2 = 6, the largest effective postpone
limit (RC:192).

## Ports as gabbro connects them

| Port | Direction | Connected to | Source |
|---|---|---|---|
| `mc_clk`, `mc_rst_n` | in | `aclk`, `aresetn` | GC:939-940 |
| `t_refi_i` | in | `w_t_refi`: `TIMINGS_RFC_REFI.tREFI`, or the constant `T_REFI` under `FIXED_TIMINGS` | GC:941, GC:428; GT:749 |
| `trefi_pb_i` | in | tied 0 (per-bank refresh interval, not DDR3) | GC:942 |
| `refresh_burst_i` | in | `PHY_TIMING.refresh_burst` | GC:943; GT:752 |
| `refpb_mode_i` | in | tied 0: all-bank refresh | GC:944 |
| `refi_reload_i` | in | core port, from the top's `refi_reload_i` test input | GC:945; GT:152, GT:750 |
| `enable_i` | in | `init_done_o` | GC:946 |
| `postpone_limit_i` | in | `REF_CTRL.postpone_limit` | GC:947; GT:753 |
| `pullin_limit_i` | in | `REF_CTRL.pullin_limit` | GC:948; GT:754 |
| `demand_i` | in | `w_demand` (see "The demand term") | GC:949 |
| `elastic_en_i` | in | `REF_CTRL.elastic_en` | GC:950; GT:755 |
| `pullin_idle_streak_i` | in | `REF_CTRL.pullin_idle_streak` | GC:951; GT:756 |
| `postpone_demand_streak_i` | in | `REF_CTRL.postpone_demand_streak` | GC:952; GT:757 |
| `tcr_en_i` | in | `REF_CTRL.tcr_en` | GC:953; GT:758 |
| `trefi_derate_i` | in | `REF_CTRL.trefi_derate` | GC:954; GT:759 |
| `refresh_req_o` | out | `w_ref_req`, to the scheduler plane's `refresh_req_i` | GC:955, GC:1138 |
| `refresh_grant_i` | in | `w_ref_grant`, from the scheduler plane's `refresh_grant_o` | GC:956, GC:1142 |
| `grant_was_pb_i` | in | tied 0 (no per-bank refresh command on DDR3) | GC:957-961 |
| `pending_refreshes_o` | out | `w_ref_pending`: core port `ref_pending_o` and then `REF_STATUS.ref_pending`, and the Ocelus plane's `ev_ref_pending_i` | GC:962, GC:542, GC:1571; GT:760, GT:534 |
| `refresh_drain_active_o` | out | `w_ref_drain`, to `refresh_drain_i` | GC:963, GC:1139 |
| `refresh_kind_o` | out | `w_ref_kind`, to `refresh_kind_i`; always 0 | GC:964, GC:1140 |
| `refresh_bank_o` | out | `w_ref_bank`, to `refresh_bank_i`; always 0 | GC:965, GC:1141 |
| `obs_refi_cnt_o` | out | core port, `REF_STATUS.refi_cnt` | GC:966; GT:761, GT:537 |
| `obs_drain_remaining_o` | out | core port, `REF_STATUS.drain_remaining` | GC:967; GT:762, GT:535 |
| `obs_bank_rotor_o` | out | open | GC:968 |
| `obs_grants_total_o` | out | core port, `REF_STATS_REF.VAL` | GC:969; GT:763, GT:538 |
| `obs_pullin_credit_o` | out | core port, `REF_STATUS.pullin_credit` | GC:970; GT:764, GT:536 |
| `obs_postpone_events_o` | out | core port, `REF_STATS_POSTPONE.VAL` | GC:971; GT:765, GT:539 |
| `obs_pullin_events_o` | out | core port, `REF_STATS_PULLIN.VAL` | GC:972; GT:766, GT:540 |

: Table 11.2: Ports of `u_refresh`

Every output is a register (RC:377-406), so each is one clock behind the
internal state it reports.

## Behaviour

### The interval counter

`r_refi_cnt` counts down. While `enable_i` is low, or in a cycle where
`refi_reload_i` is high, it is loaded with the reload value; otherwise it
reloads when it reaches 0 and counts down by one in every other cycle
(RC:129, RC:138-139, RC:237-244). So the counter does not run until init
is done, and the first interval starts when `init_done` rises.

The reload value is the interval minus one, so a CSR value of N gives one
tick every N cycles; an interval of 0 stays 0 and ticks every cycle
(RC:159-164).

The interval itself is `t_refi_i`, because `refpb_mode_i` is 0
(RC:144-147), shifted right by the derate (next section). A new
`TIMINGS_RFC_REFI.tREFI` value is used at the next reload, not in the
running interval (RC:75-83).

`refi_reload_i` exists so a test can restart the interval at once with the
current CSR value (RC:75-83). It is a port of `gabbro_top_geared`, marked
"tie 0 in a product" (GT:151-152). The Genesys2 characterization macro
drives it
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:706`).

### Temperature derate (Mode B)

With `REF_CTRL.tcr_en` 1 the reload interval is shifted right by
`REF_CTRL.trefi_derate`: 0 leaves it, 1 halves it, 2 quarters it, and 3 is
treated as 2 (RC:149-157). The refresh rate is therefore 1x, 2x or 4x. The
shift is applied to the reload value only; the running counter is not
rescaled (RC:149-151). With `tcr_en` 0 the shift is 0.

The block has no temperature input. Software decides the derate and writes
it.

### The backlog and the credit

Two 4-bit registers hold the account (RC:130, RC:199):

- `r_pending`: refreshes owed, 0 to 8.
- `r_pullin`: refreshes already done ahead of their tick, 0 to 8.

They are updated together once per clock (RC:254-276):

| Event | Effect | Source |
|---|---|---|
| tREFI tick, credit held | `r_pullin` - 1: the tick is paid from the credit | RC:262-264 |
| tREFI tick, no credit, `r_pending` below 8 | `r_pending` + 1 | RC:265-267 |
| tREFI tick, no credit, `r_pending` at 8 | nothing: the tick is dropped | RC:265-269 |
| Grant, `r_pending` above 0 (after this clock's tick) | `r_pending` - 1 | RC:271-272 |
| Grant, nothing owed, `r_pullin` below 8 | `r_pullin` + 1: an early refresh, banked as credit | RC:273 |

: Table 11.3: Updates of the backlog and the credit

A tick and a grant in the same clock are both applied, the tick first
(RC:259-275). A tick counts only while `enable_i` is high (RC:262).

A dropped tick at a backlog of 8 is a refresh that is never issued. The
block raises no flag for it. The request rules below are built so the
backlog is asked for before it reaches 8.

### The demand term

`demand_i` tells the block that the controller has host work waiting. In
gabbro it is `w_demand`, computed in the core: true when any bank's write
head or read head is valid, on either store backend (GC:924-934). On the
default per-bank FIFO store the N-wide valid vectors in the term are
constant 0 (GC:793, GC:800) and the head records alone decide.

Two filters turn the raw demand into "idle" and "sustained demand":

- **Idle confirmation.** `r_idle_cnt` is cleared in every cycle with
  demand and counts up otherwise until it reaches the threshold; `w_idle`
  is true at or above the threshold. The threshold is 16 cycles with
  `elastic_en` 0 and `REF_CTRL.pullin_idle_streak` with `elastic_en` 1
  (RC:207-226). Short gaps between bursts therefore do not count as idle.
- **Demand streak.** `r_demand_streak` counts consecutive cycles with
  demand, saturating at 127, and clears in any cycle without demand
  (RC:246-252). It is used only with `elastic_en` 1.

### The request

`refresh_req_o` is the registered value of (RC:363-375, RC:393):

- 0 while `enable_i` is low;
- when idle is confirmed: 1 if anything is owed, or if the credit held is
  below the effective pull-in limit;
- when not idle, with `elastic_en` 1 and the demand streak still below
  `REF_CTRL.postpone_demand_streak`: 1 if anything is owed (strict);
- otherwise: 1 only if the backlog is above the effective postpone limit.

The effective limits are the CSR values clamped: postpone to 6, pull-in to
8 (RC:192-196). The clamp at 6 means that under the longest postpone the
request rises when the backlog reaches 7, one tREFI before the backlog
would saturate at 8 and start dropping ticks (RC:166-192).

What this gives for each setting:

| Setting | Behaviour |
|---|---|
| `postpone_limit` 0, `pullin_limit` 0 (reset) | Strict: the request rises as soon as one refresh is owed, whatever the demand. `elastic_en` makes no difference. |
| `postpone_limit` P, `elastic_en` 0 | While the controller is not idle, refreshes are held back until more than P are owed. Once idle for 16 cycles, anything owed is requested. |
| `pullin_limit` L, `elastic_en` 0 | Once idle for 16 cycles and nothing is owed, refreshes are requested early until L are banked. Each later tick is paid from the bank. |
| `elastic_en` 1 | As above, but idle means `pullin_idle_streak` cycles without demand, and the postpone applies only after `postpone_demand_streak` consecutive cycles of demand; shorter demand is served strictly. |

: Table 11.4: Refresh request behaviour by setting

With `elastic_en` 1 and the reset values of the two streak fields (16 and
1, RDL:545-546) the idle threshold is the same 16 cycles and the postpone
engages after one cycle of demand. That is the `elastic_en` 0 behaviour
except while the streak is 0, which is every cycle without demand that is
not yet idle and the first cycle of demand after one: there the request is
strict (RC:373-375). A `postpone_demand_streak` of 0 with an idle streak of
16 gives the `elastic_en` 0 request exactly (RC:43-48, RC:216,
RC:373-375).

### The request and grant handshake with the scheduler

`w_ref_req` and `w_ref_drain` go to the scheduler plane and from there to
the BANK_PICK core unchanged (GC:1138-1139; SP:865-866). In the pick core,
once `init_done` is high, a refresh request or drain takes the override
slot ahead of ZQ and maintenance (AB:1778, AB:1801). With the refresh kind
0 (all-bank) the core first closes every open bank with PRE commands, and
when no bank is open and the REF is safe it issues `OP_REF`
(AB:1791-1800). Demand is held back on the banks the refresh needs while
the request or the drain is up (AB:812-814). Chapter 9 describes the pick
core.

`refresh_grant_o` is a one-cycle pulse in the cycle the REF fires
(AB:2272-2273). The plane passes it out (SP:590) and the core returns it
to `u_refresh` (GC:1142, GC:956), where it updates the account
(Table 11.3). Because `refresh_req_o` is a register, the request stays
high for one more clock after the grant that clears the last owed refresh.

The recovery after the REF (tRFC) is enforced inside the scheduler plane,
from `TIMINGS_RFC_REFI.tRFC` (GC:1109; GT:751).

### The drain quota

`r_burst_remaining` is a quota of refreshes to issue back to back
(RC:300-332):

- when the quota is 0 and something is owed, it is loaded with the smaller
  of `refresh_burst_i` and `r_pending`, and with 1 if that is 0
  (RC:308-311, RC:326-329);
- each grant against the backlog reduces it by one (RC:324-325).

`refresh_drain_active_o` is the registered value of "quota above 0, backlog
above 0, and `refresh_req_o` high" (RC:313-318, RC:395). The gate on the
request is deliberate: a backlog that is being postponed must not open the
drain window (RC:313-315).

The quota comes from `PHY_TIMING.refresh_burst`, reset 1 (RDL:263). See
open question 1 for what the quota changes in gabbro.

### Per-bank refresh paths, tied off

The module also carries the LPDDR per-bank refresh: a per-bank interval, a
bank rotor that follows the device's internal counter, and a kind output
(RC:18-28, RC:334-361). gabbro is DDR3 only and ties all of it off:
`refpb_mode_i` 0, `trefi_pb_i` 0, `grant_was_pb_i` 0 (GC:942, GC:944,
GC:961). With those values `refresh_kind_o` is always 0 (RC:396), the
rotor never advances (RC:353) so `refresh_bank_o` is always 0 (RC:397), and
`obs_bank_rotor_o` is left open (GC:968). The scheduler plane's own
per-bank inputs are tied 0 as well (GC:1113-1115).

## Observation

| Output | What it reports | CSR | Source |
|---|---|---|---|
| `pending_refreshes_o` | `r_pending`, refreshes owed | `REF_STATUS.ref_pending` | RC:394; GT:534; RDL:605 |
| `obs_drain_remaining_o` | `r_burst_remaining`, the drain quota left | `REF_STATUS.drain_remaining` | RC:399; GT:535; RDL:606 |
| `obs_pullin_credit_o` | `r_pullin`, the credit held | `REF_STATUS.pullin_credit` | RC:402; GT:536; RDL:607 |
| `obs_refi_cnt_o` | `r_refi_cnt`, the interval countdown | `REF_STATUS.refi_cnt` | RC:398; GT:537; RDL:609 |
| `obs_grants_total_o` | grants counted, 16 bits, wraps | `REF_STATS_REF.VAL` | RC:339, RC:345-346, RC:401; GT:538; RDL:550-556 |
| `obs_postpone_events_o` | ticks withheld by the sustained-demand postpone, 16 bits, saturates at `0xFFFF` | `REF_STATS_POSTPONE.VAL`, a 32-bit field since 2026-12-28 (scoria's layout), the 16-bit count zero-extended | RC:278-290, RC:403; GT:539; RDL:558-566 |
| `obs_pullin_events_o` | early grants, 16 bits, saturates at `0xFFFF` | `REF_STATS_PULLIN.VAL`, 32 bits in the same way | RC:292-295, RC:404; GT:540; RDL:568-576 |

: Table 11.5: Refresh observation outputs and their registers

The grant counter counts a grant against the backlog and an early grant
(RC:201-205, RC:345-346). The postpone counter counts only with
`elastic_en` 1 (RC:285); the pull-in counter counts in either mode
(RC:293).

`pending_refreshes_o` also feeds the Ocelus plane as the refresh-backlog
event input (GC:1571; Chapter 15).

`REF_STATUS` is at `0x198`, where scoria's map has the same register and
the two DDR2 maps have nothing (RDL:600-610). `REF_STATS_POSTPONE` and
`REF_STATS_PULLIN` moved with memory-controllers MC-063 from `0x184` and
`0x188`, offsets the DDR2 maps use for other registers, to `0x1D8` and
`0x1DC`; `REF_STATS_REF` stays at `0x15C` (RDL:10-21; Chapter 16,
Table 16.36).

## CSR fields that reach it

| Register.field | Address, bits | Reset | Reaches | Source |
|---|---|---|---|---|
| `TIMINGS_RFC_REFI.tREFI` | `0x014` [31:16] | 624 | `t_refi_i` | RDL:144; GT:749 |
| `PHY_TIMING.refresh_burst` | `0x064` [23:20] | 1 | `refresh_burst_i` | RDL:263; GT:752 |
| `REF_CTRL.postpone_limit` | `0x140` [7:4] | 0 | `postpone_limit_i` | RDL:539; GT:753 |
| `REF_CTRL.pullin_limit` | `0x140` [11:8] | 0 | `pullin_limit_i` | RDL:540; GT:754 |
| `REF_CTRL.elastic_en` | `0x140` [13] | 0 | `elastic_en_i` | RDL:542; GT:755 |
| `REF_CTRL.tcr_en` | `0x140` [14] | 0 | `tcr_en_i` | RDL:543; GT:758 |
| `REF_CTRL.trefi_derate` | `0x140` [16:15] | 0 | `trefi_derate_i` | RDL:544; GT:759 |
| `REF_CTRL.pullin_idle_streak` | `0x140` [24:17] | 16 | `pullin_idle_streak_i` | RDL:545; GT:756 |
| `REF_CTRL.postpone_demand_streak` | `0x140` [31:25] | 1 | `postpone_demand_streak_i` | RDL:546; GT:757 |

: Table 11.6: CSR fields of the refresh control

`TIMINGS_RFC_REFI.tRFC` (`0x014` [15:0], reset 27) does not reach
`u_refresh`; it goes to the scheduler plane (RDL:143; GT:751; GC:1109).

The tREFI reset of 624 is the 7.8 us interval counted at the 80 MHz build's
clock. At 100 MHz it gives a refresh every 6.24 us; the RDL says a host
that derives its timings from the build clock writes 780 (RDL:37-40,
RDL:144). The same value is the core's `T_REFI` default, used when
`FIXED_TIMINGS` is 1 (GC:148-149, GC:159, GC:428).

The Genesys2 host accepts postpone and pull-in limits and rejects a
refresh mode other than 0, because the map has no mode field
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/host/gabbro_char.py:514-522`).

## Not measured

Nothing in this chapter is a measurement. No file under
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/results/` was found
that reports the effect of the postpone, pull-in, elastic or derate
settings on gabbro; their effect on gabbro has not been measured.

## Open questions and stale comments

1. **The drain quota appears to change nothing on the BANK_PICK core.**
   `refresh_drain_active_o` can be high only while `refresh_req_o` is high
   (RC:316-318), both are registered one clock later (RC:393, RC:395), and
   the pick core uses the drain only ORed with the request (AB:812,
   AB:1778, AB:1860, AB:1894, AB:2278, AB:2608, AB:2815: every use of
   `refresh_drain_i` in AB). So the drain can
   extend the request by at most one clock, and `PHY_TIMING.refresh_burst`
   (described as "REFs drained per request (1..8)", RDL:263) does not make
   a postponed backlog drain as a burst: once the backlog falls to the
   postpone limit the request drops (RC:375) and the drain with it. This
   is read from the RTL, not simulated.
2. **`REF_CTRL.postpone_limit` is documented as 0..8; the RTL clamps it to
   6** (RDL:539; RC:192-195). The module header and the port comment still
   say the clamp is 7 (RC:33-34, RC:86), which the body's own comment
   explains was changed (RC:166-192).
3. **Closed 2026-12-28: `REF_STATS_POSTPONE` and `REF_STATS_PULLIN` were
   documented as wrapping; the RTL saturates them at `0xFFFF`**
   (RC:288-289, RC:293-294). The register descriptions now say so
   (RDL:560-564, RDL:570-574), and the fields are 32 bits wide, scoria's
   layout, over the same 16-bit counters. `REF_STATS_REF` does wrap
   (RC:346), as documented, and is still a 16-bit field on gabbro where
   pumice, scoria and granite have 32.
4. **A dropped tREFI tick is silent.** When the backlog is 8 a further tick
   is discarded (RC:265-269). There is no sticky flag and no counter for
   it; software can only see `REF_STATUS.ref_pending` at 8.
5. **`pullin_idle_streak` 0 with `elastic_en` 1 makes the block always
   idle.** `w_idle` is `r_idle_cnt >= threshold` (RC:216); with a
   threshold of 0 it is true in every cycle, including cycles with demand.
   The postpone branch is then never taken and pull-in requests are raised
   while the host has work. Nothing clamps the field (RDL:545).
6. **Credit can be banked above the pull-in limit.** A grant with nothing
   owed adds credit up to 8 whatever `pullin_limit` is (RC:273), while the
   request stops at the limit (RC:372). Since `refresh_req_o` is a
   register, the request stays up one clock after the credit reaches the
   limit; whether the scheduler can grant a second early refresh in that
   window has not been checked.
7. **An early grant at a full credit is not counted.** `w_grant_early`
   needs `r_pullin` below 8 (RC:204-205), so a grant with nothing owed and
   the credit at 8 would change no register and not appear in
   `REF_STATS_REF`. It requires a grant without a request and has not been
   shown reachable.
8. **The RTL comment on the `u_refresh` instance and the core header
   describe the wiring by reference to another controller's core**
   (GC:20-21, GC:921-922) rather than stating it; the RDL does the same
   for `REF_CTRL` (RDL:532-536).
9. **`REFRESH_TUNING` (`0x048`) is not a refresh register.** Its only field
   is the page-policy override (RDL:324-335). The name is kept from
   granite's map with the address; it reaches nothing in this chapter.
10. **The module header says `enable_i` is driven by the init sequencer and
    that the accumulator is "8-deep" with the request high "while the
    accumulator is non-zero"** (RC:10-16). The first is true in gabbro
    (GC:946); the second describes only the strict setting.

# ISSUE-003: basalt misses 75 MHz on the Nexys A7 (Artix-7 -1) by 2.2 ns: the lookup verdict and the LRU update in one cycle, the response table's ordering in one

**Priority:** P1
**Status:** closed 2026-12-03 (fixed by the RTL in d9fbb3cb5; formal suite in)
**Owner:** TBD

Filed 2026-12-03 from basalt TASK-001 step 7 (rig (b)). PRD criterion 6
requires WNS at 75 MHz on the Nexys A7 under the house 0.2 ns uncertainty
budget, and rig (b) cannot produce criterion 5's numbers from a bitstream
that misses timing.

## What was measured

The first rig (b) build is granite's 75 MHz board build with basalt between
its engines and its controller. It is the old-layout build at
`NexysA7/cache-ip/basalt-granite`, whose client RTL differs from the
committed one only in its register block. basalt is at the PRD default
(128 KiB / 8 ways / MSHR 8 / victim 2) with `USE_MONITOR 0`.

Area and routed timing:

| Measure | Value |
|---|---|
| LUTs | 45,240 (71%) |
| BRAM tiles | 70 |
| WNS | -2.185 ns under the 0.2 ns budget |
| Failing endpoints | 1,955 |
| Clock | `w_sys_i` only (no cross-clock paths) |

: Rig (b) first build, place and route

Bucketed with `bin/vivado_timing_failures.py`:

| Source | Failing endpoints | Worst cone (report_timing on the routed dcp) |
|---|---|---|
| `u_l2/u_ctrl` (the lookup) | 939 | `r_lk_line` to the LRU rank RAM: 17 levels, 15.1 ns (3.5 logic, 11.6 route) |
| `u_l2/u_rtab` (the response table) | 609 | `r_addr` / `r_kout` / `r_burst` to `r_kout`, `r_vld` and the R skid: 17-20 levels with CARRY4s, 15.5 ns |
| `u_l2/u_tags` | 342 | the tag RAM output to the LRU rank RAM: 14 levels, 14.0 ns |
| granite (`u_bank_pick` to the DFI formatter) | 6 | -0.200 ns |

: Failing endpoints by source

## The cones

The lookup cone is the whole verdict and its replacement update in one
cycle:

1. The lookup line reads the LRU rank (distributed RAM).
2. That picks the victim way (`r_m_way`).
3. The tags are compared (`u_tags`).
4. The victim buffer's state and the write slot's FSM (`r_ws_st`) are checked.
5. The hit way (`repl_hit_way`) gives the old rank.
6. The new rank is written back to the rank RAM.

The same verdict also loads the MSHR file (`r_m_line`, `r_m_set`, `r_m_way`,
`r_m_vi`) and the counters' enables. On the Genesys2 rig (Kintex-7 -2,
100 MHz) this closed by +0.141 to +0.201 ns. On the Artix-7 -1 at 75 MHz it
misses by about 2.2 ns, and every path is about 75% routing at 14-20 levels.

By [[timing-closure]] that is RTL structure, not placement. The fix is in the
RTL, never a multicycle or false path on functional logic.

## What would settle it

Shorten both cones structurally, and keep every proof and the parity count:

- **The lookup cone.** Register the verdict before the replacement update (the
  rank write a cycle later, with a same-set bypass for the next lookup), and
  take the MSHR load off the compare.
- **The response table's ordering cone.** Its ordering compare and its
  skid-load enable.

Then rerun everything:

- the FULL regression, from clean;
- formal (the affected properties, time-boxed, then the suite once);
- the parity test (criterion 2: the LRU update timing is what parity counts);
- rig (a)'s sweep, to show the cycles did not move except by the added
  hit latency;
- three placements of rig (b) under the budget.

Criterion 6's number is measured after that, on both rigs.

## Result (2026-12-03)

The fix is basalt TASK-001 step 7's "The RTL fix". It is three changes:

- **The lookup's compare cycle.** Stable values only; owners and free
  resources stay live in the verdict.
- **The LRU update.** Registered a cycle after the verdict.
- **The response table.** Its R pick and buffer read are now two stages.

The rerun list, against "What would settle it":

| Item | Result |
|---|---|
| FULL regression from clean | 199/199, 0 reruns (parity test included) |
| formal, the touched properties | p_memr and p_t5 PASS to depth 40; p_proto, p_t1 and p_t3 clean to at least the recorded suite's depths in a 90 min box |
| formal, the suite once (flat c0f33364, 3 h per task) | every task at or past the 2026-12-02 depths: init, p_park, p_memr, p_t5 (40), p_verr (52) PASS; the eight time-boxed tasks clean 1-4 steps deeper; cover 24/24; cover_cold 18/24, cp_vpend now past the cold depth (see `basalt_top.sby`) |
| three placements of rig (b) | +0.240, +0.340 and +0.102 ns under the 0.2 ns budget; 0 failing endpoints |
| rig (a)'s sweep (build l2c) | done: 21/21 steps rc 0, criterion 4 holds; SEL 6 WNS +0.542 ns at 100 MHz |

: ISSUE-003 rerun results

Before the R stage, the compare cycle and the LRU change alone gave +0.005 to
+0.052 ns, and one rebuild missed by 0.066 ns in the response table's read
cone (13-14 levels, 77% route). The R stage removed that cone. The worst path
is now the lookup's pick into the tag RAM address.

The cost on the board is one cycle per read hit for the R stage (11.0 cycles
against 10.0 on rig (b)), plus the compare cycle the first rig (b) board run
already included. Rig (a)'s re-sweep prices both on the onyx pair (TASK-001 step 7): L1-missing
single-core cells pay 7.4% at depth 1, falling to 1.9% at depth 16; the hot
set pays 4-5%; break-even moves from 2-4 to 5-7 cycles of memory latency.
## Resolution (2026-12-03)

The formal suite is in (recorded in `formal/basalt/basalt_top/basalt_top.sby`).
No property failed. Each time-boxed task got 1-4 steps deeper than the
2026-12-02 run on the old flat. The added stages make the deep covers 1-7 steps
deeper, which puts one more cover (cp_vpend, warm step 25) past cover_cold's
depth of 40. The warm cover task reaches all 24. Closed: PRD criterion 6 holds
on rig (b).


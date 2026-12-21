---
title: Timing closure triage
summary: The order to look when timing fails - and what each signature means.
---

# When timing fails, look in THIS order

1. Magnitude sanity. WNS worse than ~2x period is almost never real
   routing: it is either cross-clock analysis or a monster logic cone.
   Do not start floorplanning.
2. report_clock_interaction. Names the offending clock pair immediately.
   Unrelated clocks timed together -> missing set_clock_groups. BUT verify
   before assuming: the -120 ns Genesys case LOOKED like constraints and
   was actually intra-clock ([[priority-logic-depth]] in design/) - the
   report is what settles it, not the hunch.
3. report_timing -max_paths and COUNT LOGIC LEVELS. Hundreds of levels =
   RTL structure (serialized scan, unfactored compare tree); fix the RTL,
   never wallpaper with multicycle/false paths on functional logic.
4. Only when paths are short but slow: congestion/routing. Established fix
   on this repo's A7 builds: pblock floorplanning (stream_char_top.xdc
   precedent, monbus-compressor CAM history) - not pipelining first.
5. Bucketize before fixing: [[timing-triage-tool]] groups thousands of
   endpoint fails into a handful of root cones so you fix causes, not
   symptoms.
6. Before optimizing a lookup on the worst path, ask whether the answer is
   already in the key. A structure that recovers information the signal
   already carries can be deleted outright, and deleting it beats any
   pipelining or depth cut.

*Case (2026-10-18, bridge W12): every shared slave adapter looked each
returning BID/RID up in a per-ID CAM to find the master. Registering the
CAM's free, then halving its depth to 8, each bought under 1 ns (-2.686 to
-1.44 ns on `bridge_mix_e`). The fabric ID was `{master index, id}` all
along, so the master was the ID's top bits. Routing from those bits, with
one outstanding counter, closed `bridge_2x2_axi3_slaves` (+0.001 ns),
took `bridge_mix_e` to -0.669 ns, and saved about 2k LUTs on each.*

Clock targets are a band, not a number: 60-100 MHz acceptable on
characterization builds - take the clean closure (Micro Architect rule).

## Closure is margin beyond the placement spread, not a WNS near zero (2026-11-08)

Owner: "the config placement should not be a coin flip. We must be able to
predict the timing." The case: granite's 100 MHz profile landed at +0.003,
0.000, -0.023, -0.159 and -0.013 ns on five builds of near-identical logic,
and each was reported as "closes" or "fails" by the sign. That is reading
the tool's noise. The same netlist moves within a band across placer runs;
on the Nexys A7 DDR2 builds the band measured about 0.2 ns (pumice sys75
SKU +0.083 .. +0.230, granite sys100 as above).

Rules:
- The band is PAID FOR IN THE CONSTRAINT: `set_clock_uncertainty -setup
  0.200` on the system clock in both board XDCs. A report is closed only
  when WNS >= 0 under it. A design that then lands at zero has no margin
  and the next placement will flip it; the fix is structural (shorten the
  binding cone), never another build.
- The band is RE-MEASURED, not assumed: the flow takes `PLACE_DIRECTIVE`
  (AltSpreadLogic_high default, ExtraTimingOpt, Explore); three builds of
  the same netlist give the band, and the kept `reports_*_budget_*`
  directories are where it is written down. When the band grows past the
  budget, the budget follows it.
- Write "closes by X ns under the 0.2 ns budget", never "closes" alone.
- Without the budget in the constraint, a sweep cannot price the margin
  either: Vivado stops improving once the period is met, so the slack hugs
  zero whatever the period (kestrel, 2026-11-21: 81.8 MHz +0.007 .. +0.118
  over four placer directives, then 80 MHz +0.013 .. +0.048 -- 0.22 ns of
  period bought nothing). And a placement-time over-constraint hook must
  RESTORE the budget, not reset uncertainty to 0.000: kestrel's
  `overconstrain_off.tcl` did, and the budget would have been gone before
  routing even with it in the XDC. With both fixed, 80 MHz met at +0.000 ..
  +0.012 under the budget on four directives (common-rv32i ISSUE-001 row 7).

What this made of two of the night's results: pumice sys75 FPGA SKU at
+0.083 .. +0.230 is at the edge of the budget, not comfortably closed;
granite sys100 is not closed at all and its binding cone is the bank pick's
hold / select loop (MC-010 row 15). Both are tracked in MC-011.
(Later: the 2026-12-20 granite sys100 build, `sku100celltune`, routes at
+0.023 ns under the budget -- still zero margin by this rule, not closure.)

## Far from closure on a nearly full part (2026-12-02)

gyrfalcon's G22 sweep (riscv-ip/gyrfalcon-rv32ima TASK-004): an
out-of-order core at 87 to 92% of the Nexys A7's LUTs, 18 ns past a
13.333 ns target, ten routed OOC builds over three directive sets.

- **Whether it routes at all is the placer's draw.** The default core
  failed to route under Default directives (7,093 signals on congestion,
  87% LUTs) while the bigger cached top (92%) routed. AltSpreadLogic_high
  placement routed the same netlist. Above about 85% LUTs, report a build
  that does not route as "no route under directive X", and try the
  spreading placer before calling it unroutable.
- **Timing-driven directives make it worse.** ExtraTimingOpt placement
  with AggressiveExplore phys_opt and route cost 5 to 9 ns against
  Default where they routed, and failed to route one build Default
  routed. They trade congestion for slack the path cannot use when it is
  2x the period long.
- **So the directive spread can exceed every design difference.** Up to
  9 ns across directive sets, while gyrfalcon-A on against off is 534
  LUTs (0.9%) of logic off the worst path. A comparison between builds
  holds the directive set fixed and says which.
- **The same netlist and directives reproduce exactly** (the cached top
  matched its previous run to the picosecond). A rerun measures nothing;
  the band comes only from changing the directives, as above.
- **Re-measure every top a change lands in.** Stage 5 put a new worst path
  in the LSU, inside the core, but re-measured only the cached top; the
  core's earlier 38 MHz stood in two books for two stages until the sweep
  found it at 30 to 32 MHz.

## A wide BRAM fan-out is a floorplan problem, not a replication problem (2026-12-05)

The reference rig's 512 KB test memory (`u_mem`, 128 RAMB36 as 32K x 1
cascade pairs) was the Genesys2 rig's worst path in every placement: one
address register to `ADDR*` pins, 0 logic levels, 8.3 to 8.4 ns of route,
+0.050 .. +0.398 ns across four directives (build l2g), with Vivado's own
replicas (`_rep__2`, fo 22) still crossing the die. Every address bit, ENB
and WEA goes to all 128 BRAMs, so a BRAM anywhere inside the nets' bounding
box costs the placer nothing: it scattered them over BRAM columns X1..X6,
rows 0..44. Replication cannot fix that, because the replicas' loads are
just as scattered.

A hard pblock (`ref_genesys2_top.xdc`, BRAM columns X3..X6 rows 0..39, 148
sites for 128) fixed the span: address +3.6 .. +4.1, any BRAM pin +2.1 ..
+3.0, anything into `u_mem` +1.35 .. +3.0 ns across the same four
directives, with no RTL change and no added cycle.

- **Check that the pblock held.** The first box (133 usable sites for 128)
  came back `IS_SOFT=1` and the placer left 8 of the 128 outside it, with
  no warning in the log. Set `IS_SOFT FALSE`, leave sites to spare, and read
  `report_utilization -pblocks` and the RAMB LOCs after the build.
- **Then the box edge is the next path.** With the memory pinned, its worst
  input path became the upstream latency queue's compare into the AR skid
  (+1.35 ns), outside the box. Read the worst path INTO the block, not only
  the paths inside it.

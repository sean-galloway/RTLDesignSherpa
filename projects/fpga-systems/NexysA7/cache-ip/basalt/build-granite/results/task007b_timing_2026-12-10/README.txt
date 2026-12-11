basalt TASK-007 step 2, the early victim job (4f70828ce), on the Nexys A7 rig
(granite, sys 75 MHz). Build only, 2026-12-10. The Nexys A7 is not used for
cache-ip board runs, so no bitstream is kept.

Built from a clean worktree of 4f70828ce (SPEC_EN 1, the shipped default),
which sourced its own env_python. The directive is the flow default
(Explore). The clock uncertainty includes the user budget.

  setup WNS +0.085 ns, hold WHS +0.011 ns, 0 failing endpoints
  Slice LUTs 52,658, registers 46,778

TASK-006's victim-filter build, ca6ca172e at Explore
(../spec_timing_2026-12-10/), for comparison: +0.172 ns, 52,413 LUTs.
The basalt change itself is a handful of LUTs; see the Genesys2 build's
hierarchy, where basalt_top is 9,971 against 9,978.

reports/: timing_summary, timing_worst, utilization_impl, drc.

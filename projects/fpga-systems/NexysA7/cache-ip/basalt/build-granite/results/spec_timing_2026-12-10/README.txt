basalt TASK-006 step 3: the speculative memory AR on the Nexys A7 rig
(granite, sys 75 MHz), build only, 2026-12-09 / 2026-12-10.

The granite tcl takes no basalt define, so each SPEC_EN 1 worktree had
granite_ext_client's default BASALT_SPEC_EN edited to 1 (worktree only,
never committed). Clean worktrees; each sourced its own env_python; no
Vivado log names a main-tree source. Not board-run (the Nexys A7 is not
used for cache-ip board runs): no bitstream is kept.

reports_first_*: the first step 3 design, a8e436c84 / 724c41fa9 (adopt only
when the fill needs no victim job; the owner compares decode busy & ~sp &
~drop). reports_spec*: the restructure, 5144a61de (adopt always, skip and
reissue with a victim job; a registered owner vector r_m_own).

Setup / hold WNS, ns (0 failing endpoints unless setup is negative; the
clock uncertainty includes the user budget, UU), Slice LUTs / registers:

                                first design            5144a61de
  SPEC_EN 1 AltSpreadLogic_high  -0.221 / +0.006  52,559   +0.296 / +0.013  52,384 / 46,776
  SPEC_EN 1 Explore              -0.162 / +0.013  52,540   +0.053 / +0.051  52,404 / 46,787
  SPEC_EN 1 ExtraTimingOpt       -0.025 / +0.051  52,530   +0.230 / +0.029  52,389 / 46,776
  SPEC_EN 0 Explore              +0.028 / +0.014  52,147   +0.019 / +0.014  52,152 / 46,670

The first design failed on paths from r_m_drop / r_ws_st into r_m_ar
(the adoption test in the MSHR-free path). After the restructure the
worst SPEC_EN 1 paths are r_rs_st -> r_m_vh / r_m_ar and r_m_own -> r_ar_m
(Explore), victim r_way -> r_ar_m (AltSpreadLogic_high), at or above the
SPEC_EN 0 build's own worst path (r_m_way -> u_rtab r_wv enable, +0.019
Explore; r_wd -> u_rtab r_brdy in the first SPEC_EN 0 build). SPEC_EN 1 costs +252 LUT / +117 FF at
Explore.

reports_vfilt_spec1_*: the victim filter, ca6ca172e (5144a61de plus
mode 1's r_sp_vhist; SPEC_EN 0 is unchanged by it, so reports_spec0_Explore
stands as the reference):

  SPEC_EN 1 AltSpreadLogic_high  +0.290 / +0.023  52,402 / 46,781
  SPEC_EN 1 Explore              +0.172 / +0.050  52,413 / 46,814
  SPEC_EN 1 ExtraTimingOpt       +0.027 / +0.023  52,400 / 46,781

All three close 75 MHz. Worst paths: r_m_way -> r_m_ar
(AltSpreadLogic_high, ExtraTimingOpt), r_m_busy -> r_m_line CE (Explore).
SPEC_EN 1 costs +261 LUT / +144 FF at Explore.

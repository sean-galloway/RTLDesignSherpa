basalt TASK-005 timing check on the Nexys A7 rig (b), 2026-12-08. Build
only, no board run (the Nexys A7 board is not used by cache-ip).

Same RTL as the Genesys2 t5v8 build (../../../../../Genesys2/cache-ip/
basalt/build-gabbro/results/readmiss_2026-12-08/): basalt_ctrl.sv's fill
AR leaves the cycle after the verdict, which puts a new path from the tag
compare into the AR registers. Rig (b) runs basalt at 75 MHz with the
-0.286 ns uncertainty on basalt paths.

  placement            WNS      WHS     0 failing endpoints in all three
  AltSpreadLogic_high  +0.117   +0.013
  Explore              +0.142   +0.020
  ExtraTimingOpt       +0.123   +0.026

The worst paths are existing basalt paths (read-table r_brdy, tag
address), not the new one; the new r_ar_ptr path is +0.175
(ExtraTimingOpt). For reference, rig (b)'s 2026-12-04 builds of older RTL
were +0.548 / +0.073 / +0.503.

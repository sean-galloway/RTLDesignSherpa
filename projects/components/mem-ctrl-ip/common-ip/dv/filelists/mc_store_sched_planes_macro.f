# Filelist for the shared store + scheduler-plane macro bench (MC-063 Part 3;
# common-ip/dv/rtl/mc_store_sched_planes_tb_top.sv, run by every controller's
# dv/tests/macro/test_<rock>_store_sched_planes.py).
#
# Closure: both storage-planes (STORE_KIND selects one at elaboration) ->
# mc_scheduler_plane -> tb top. The controller is selected at compile time
# with +define+MC_BENCH_<ROCK>, which picks its <rock>_sched_cfg.svh from the
# include directories below.

+incdir+$REPO_ROOT/rtl/amba/includes
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/rtl/includes
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/rtl/includes
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/rtl/includes
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/includes

-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_store_cam.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_store_bank_fifo.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_scheduler_plane.f

$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/dv/rtl/mc_store_sched_planes_tb_top.sv

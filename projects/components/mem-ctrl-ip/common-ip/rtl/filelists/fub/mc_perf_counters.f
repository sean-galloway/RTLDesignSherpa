# Filelist for mc_perf_counters (common-ip): the family's snapshot performance
# counters (DRAM command mix, per-read row outcome at the pick, AR stall, read
# queue occupancy, Little's-law read latency). Leaf FUB.
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/includes/mc_common_pkg.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_perf_counters.sv

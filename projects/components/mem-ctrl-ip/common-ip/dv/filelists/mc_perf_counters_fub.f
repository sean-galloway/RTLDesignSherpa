# Filelist for the mc_perf_counters fub test
# (common-ip/dv/tests/fub/test_mc_perf_counters.py).
#
# Closure: the block's own filelist plus the GAXI-facing wrapper
# (dv/rtl/mc_perf_counters_tb_top.sv), which exposes each observed handshake
# as a valid / ready / payload set.

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_perf_counters.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/dv/rtl/mc_perf_counters_tb_top.sv

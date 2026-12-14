# Filelist for the aggregation CAM fub test (common-ip/dv/tests/fub/test_mc_agg.py,
# memory-controllers MC-044): both sides of the CAM under a bench top that models
# the record store's RLAST-per-member return contract.
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_agg_wr.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_agg_rd.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/dv/rtl/mc_agg_tb_top.sv

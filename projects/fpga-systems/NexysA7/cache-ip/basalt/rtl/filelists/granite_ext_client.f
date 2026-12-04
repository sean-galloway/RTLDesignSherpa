#==============================================================================
# granite_ext_client.f -- basalt TASK-001 rig (b): basalt, with a bypass,
# between granite's engines and its controller on the Nexys A7
#==============================================================================
# Env: REPO_ROOT, BASALT_ROOT, CACHE_COMMON_ROOT (the build Makefile and the
# sim wrapper set them).
#==============================================================================

+incdir+$REPO_ROOT/rtl/amba/includes
+incdir+$REPO_ROOT/projects/components/cache-ip/common-ip/rtl/includes

-f $REPO_ROOT/rtl/amba/filelists/reset_defs.f
-f $CACHE_COMMON_ROOT/rtl/filelists/l1_pkg.f
-f $BASALT_ROOT/rtl/filelists/basalt_pkg.f
-f $BASALT_ROOT/rtl/filelists/basalt_top.f
# basalt's MonBus observer -> group -> tally (the ref rig's chain)
-f $REPO_ROOT/rtl/amba/filelists/monitor_pkgs.f
-f $REPO_ROOT/rtl/amba/filelists/monbus_axil4_group_1wr.f
-f $REPO_ROOT/projects/components/utility-ip/misc/rtl/filelists/monbus_tally_axil.f
$REPO_ROOT/projects/fpga-systems/NexysA7/cache-ip/basalt/rtl/granite_ext_client.sv

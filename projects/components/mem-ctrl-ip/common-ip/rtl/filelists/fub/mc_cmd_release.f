# Filelist for mc_cmd_release (common-ip; memory-controllers BUG-009)
# The scheduler plane's command release line: command FIFO, CMD_DELAY tokens,
# the FAST_RD_RELEASE bypass and its re-arm.
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/includes/mc_common_pkg.f
-f $REPO_ROOT/rtl/amba/filelists/gaxi_fifo_sync.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_cmd_release.sv

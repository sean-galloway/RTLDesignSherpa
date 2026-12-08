# Filelist for mc_rd_return_ring_id (common-ip; pumice TASK-063 round 5)
# The read return buffer released in order per AXI id (mc_axi4_plane RD_PER_ID).
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/includes/mc_common_pkg.f
-f $REPO_ROOT/rtl/common/filelists/counter_bin.f
-f $REPO_ROOT/rtl/common/filelists/fifo_control.f
-f $REPO_ROOT/rtl/amba/filelists/gaxi_fifo_sync.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/fub/mc_rd_return_ring_id.sv

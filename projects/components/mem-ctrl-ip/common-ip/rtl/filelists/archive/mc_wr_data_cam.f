# ARCHIVED 2026-12-27 (Micro Architect): the old pooled CAM store. Compiled only by scoria and
# andesite and their proofs until they move to mc_store_cam (memory-controllers task).
# Filelist for mc_wr_data_cam (common-ip; extracted from pumice Phase 2 Task 2)
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/includes/mc_common_pkg.f
-f $REPO_ROOT/rtl/common/filelists/counter_bin.f
-f $REPO_ROOT/rtl/common/filelists/fifo_control.f
-f $REPO_ROOT/rtl/amba/filelists/gaxi_fifo_sync.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/fub/archive/mc_wr_data_cam.sv

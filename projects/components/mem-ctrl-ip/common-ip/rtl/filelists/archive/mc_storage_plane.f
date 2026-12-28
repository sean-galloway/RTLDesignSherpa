# ARCHIVED 2026-12-27 (Micro Architect): the old pooled CAM store. Compiled only by scoria and
# andesite and their proofs until they move to mc_store_cam (memory-controllers task).
# Filelist for mc_storage_plane (common-ip; extracted from mc_axi4_plane Phase 2 stack)
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/includes/mc_common_pkg.f
# CAMs owned by this plane
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/archive/mc_wr_data_cam.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/archive/mc_rd_cmd_cam.f
# per-bank head records (the storage -> scheduler contract), derived from the CAMs
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_bank_head_records.f
# wrapper
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/macro/archive/mc_storage_plane.sv

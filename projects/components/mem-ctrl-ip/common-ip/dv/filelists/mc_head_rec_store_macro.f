# Filelist for the head-record CAM store macro test (scoria TASK-013)
# (common-ip/dv/tests/macro/test_mc_head_rec_store.py).
#
# Closure: the storage plane (CAMs + head records, its own .f) -> tb top.

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/archive/mc_storage_plane.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/dv/rtl/mc_head_rec_store_tb_top.sv

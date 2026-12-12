# Filelist for the record store read-side fub test
# (common-ip/dv/tests/fub/test_mc_rec_rd_cam.py, memory-controllers MC-043).
#
# Closure: the record read CAM and the record read return (each its own
# filelist), plus the GAXI-facing wrapper dv/rtl/mc_rec_rd_tb_top.sv.

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_rd_cam.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_rd_return.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/dv/rtl/mc_rec_rd_tb_top.sv

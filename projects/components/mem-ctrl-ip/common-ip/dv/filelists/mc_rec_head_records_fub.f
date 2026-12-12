# Filelist for the record-store head-records fub test
# (common-ip/dv/tests/fub/test_mc_rec_head_records.py, memory-controllers
# MC-043 package 4).
#
# Closure: both record CAMs and the head records (each its own filelist),
# then the tb top.

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_rd_cam.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_wr_cam.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_bank_head_records.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/dv/rtl/mc_rec_head_records_tb_top.sv

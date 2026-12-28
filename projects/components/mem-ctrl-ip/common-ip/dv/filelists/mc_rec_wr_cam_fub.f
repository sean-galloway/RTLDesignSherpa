# Filelist for the mc_rec_wr_cam fub test
# (common-ip/dv/tests/fub/test_mc_rec_wr_cam.py).
#
# Closure: the block's own filelist, the exact head records it feeds (the
# test checks the events through them), and the tb top.

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_wr_cam.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_wr_pad.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_bank_head_records.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/dv/rtl/mc_rec_wr_cam_tb_top.sv

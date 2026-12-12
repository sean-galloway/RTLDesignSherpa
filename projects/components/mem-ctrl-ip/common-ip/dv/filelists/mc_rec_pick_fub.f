# Filelist for the record-lock test
# (common-ip/dv/tests/fub/test_mc_rec_pick_lock.py, memory-controllers MC-043
# package 4).
#
# Closure: the record CAMs, the head records, the BANK_PICK core and the bank
# and global timers (each its own filelist), then the tb top.

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_rd_cam.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_wr_cam.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_bank_head_records.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_cmd_arb_bank.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_bank_timers.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_global_timers.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/dv/rtl/mc_rec_pick_tb_top.sv

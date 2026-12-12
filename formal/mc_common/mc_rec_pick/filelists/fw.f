# The record-lock formal unit (memory-controllers MC-043 package 4): the read
# record CAM, the exact head records (RECORD), the BANK_PICK core (REC_LOCK),
# and the flat-port wrapper the harness reads (sv2v'd together).
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_rd_cam.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_bank_head_records.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_cmd_arb_bank.f
$REPO_ROOT/formal/mc_common/mc_rec_pick/rec_pick_fw.sv

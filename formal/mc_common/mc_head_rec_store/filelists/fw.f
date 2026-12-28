# The head-record CAM store formal unit (scoria TASK-013): the read CAM, the
# head records, and the flat-port wrapper the harness reads (sv2v'd together).
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/archive/mc_rd_cmd_cam.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_bank_head_records.f
$REPO_ROOT/formal/mc_common/mc_head_rec_store/head_rec_store_fw.sv

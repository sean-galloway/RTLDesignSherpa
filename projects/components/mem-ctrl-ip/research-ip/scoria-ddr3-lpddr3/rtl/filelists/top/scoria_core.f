# Filelist for scoria_core -- the research DDR3/LPDDR3 core on the common-ip
# plane stack (scoria TASK-010; the single axi4-plane + record CAM store,
# MC-060): pumice's composition, gabbro's DDR3 blocks.
#
#   mc_axi4_plane            - the single AXI4 plane (records, return) (as pumice)
#   mc_store_cam             - the record CAM storage-plane            (as pumice)
#   mc_xddr3_init_sequencer  - JESD79-3 power-up, RESET# + CKE         (as gabbro)
#   mc_xddr3_mode_register   - MR shadow                               (as gabbro)
#   mc_xddr3_refresh_ctrl    - elastic refresh, outside the scheduler  (as gabbro)
#   mc_scheduler_plane       - BANK_PICK + record lock, ZQ port        (pumice records)
#   mc_xddr3_training_plane  - ZQCS scheduling + write leveling        (as gabbro)
#   mc_dfi_3p1_plane         - DFI 3.1 pipelines + CDC                 (as gabbro)
#   mc_ocelus_plane          - Ocelus monitors (HAS_MON)
#
# Every closure is its owner's filelist; nothing here hand-lists a source.
-f $REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/rtl/filelists/includes/scoria_pkg.f
-f $REPO_ROOT/rtl/cdc/filelists/cdc_synchronizer.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_axi4_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_store_cam.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr3_init_sequencer.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr3_mode_register.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr3_refresh_ctrl.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_scheduler_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_xddr3_training_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_dfi_3p1_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_ocelus_plane.f
$REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv

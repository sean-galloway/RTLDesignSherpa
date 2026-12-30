# diorite.f - the product's plane selection (common-ip only)
#
# diorite is gabbro's composition (granite's, on the per-bank FIFO store) on
# the DDR4 blocks (mc_xddr4_*, mc_dfi_4p0_plane).
#
#   mc_axi4_plane            - the single axi4-plane, ring return     (as gabbro)
#   mc_store_bank_fifo       - per-bank FIFO storage-plane            (as gabbro)
#   mc_xddr4_init_sequencer  - JESD79-4 power-up, RESET# + CKE, MR chain, ZQCL
#   mc_xddr4_mode_register   - MR shadow + policy decode
#   mc_xddr4_refresh_ctrl    - elastic DDR4 refresh + FGR (outside the scheduler plane)
#   mc_xddr4_zq_ctrl         - periodic ZQCS -> the scheduler's ZQ port
#   mc_scheduler_plane       - BANK_PICK pick machinery, external init/refresh, ZQ port
#   mc_xddr4_training_plane  - write leveling (read leveling / CA training held off)
#   mc_dfi_4p0_plane         - DFI 4.0 command / write / read pipelines + CDC
#   mc_ocelus_plane          - Ocelus port monitors + internal events (HAS_MON)
#   (mc_store_cam, mc_ras_plane - ABSENT)

# the controller's own includes (<rock>_sched_cfg.svh)
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/includes
-f $REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/filelists/includes/diorite_pkg.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_axi4_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_store_bank_fifo.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_bank_head_records.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr4_init_sequencer.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr4_mode_register.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr4_refresh_ctrl.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr4_zq_ctrl.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_scheduler_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_xddr4_training_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_dfi_4p0_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_ocelus_plane.f
-f $REPO_ROOT/rtl/cdc/filelists/cdc_synchronizer.f
# generate-gated (DIORITE_PERF_CNT): listed unconditionally
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_perf_counters.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_age_perf_counters.f
# product top
$REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/diorite-ddr4-lpddr4/rtl/top/diorite_core.sv

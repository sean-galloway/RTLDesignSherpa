# granite.f - the product's plane selection (common-ip only)
#
# Per common_has ch5.2 a product is a configuration of the common stack,
# not a new RTL tree: this filelist IS the SKU's plane selection.
#
# Plane selection per config/product_config.md:
#   mc_axi4_plane        - the single axi4-plane (RD_RETURN_RING 1: mc_rd_return_ring)
#   mc_init_plane        - JEDEC init + MR shadow + PHY init handshake
#   mc_scheduler_plane   - pick machinery + common v2 children (external-init mode)
#   mc_training_plane    - shell composing the LPDDR2 clients
#   mc_dfi_2p1_plane     - command / write / read pipelines + CDC
#   mc_ocelus_plane      - Ocelus port monitors + internal events (HAS_MON)
#   mc_store_bank_fifo   - per-bank FIFO storage-plane (wraps mc_bank_fifo_store)
#   (mc_ras_plane        - ABSENT)

# the controller's own includes (<rock>_sched_cfg.svh)
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes
-f $REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/includes/granite_pkg.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_axi4_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_store_bank_fifo.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_bank_head_records.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_init_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_scheduler_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_training_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_dfi_2p1_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_ocelus_plane.f
# generate-gated (GRANITE_PERF_CNT): listed unconditionally
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_perf_counters.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_age_perf_counters.f
# product top
$REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv

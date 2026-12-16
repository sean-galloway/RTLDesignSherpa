# gabbro.f - the product's plane selection (common-ip only)
#
# Per common_has ch5.2 a product is a configuration of the common stack,
# not a new RTL tree: this filelist IS the SKU's plane selection. gabbro is
# granite's composition on the DDR3 blocks (mc_xddr3_*, mc_dfi_3p1_plane).
#
#   mc_axi4_narrow_pack      - narrow INCR at the host edge (NARROW_EN; per-id R)
#   mc_axi4_rec_plane        - the record store: AXI4 front end + record CAMs + head
#                              records + read return (memory-controllers MC-046, as
#                              granite MC-045; replaced mc_axi4_plane + mc_bank_fifo_store)
#   mc_xddr3_init_sequencer - JESD79-3 power-up, RESET# + CKE
#   mc_xddr3_mode_register   - MR shadow (CL/CWL/BL, tWR, write-leveling enable)
#   mc_xddr3_refresh_ctrl    - elastic DDR3 refresh (outside the scheduler plane)
#   mc_scheduler_plane       - BANK_PICK pick machinery, external init/refresh, ZQ port
#   mc_xddr3_training_plane  - ZQCS scheduling + write leveling
#   mc_dfi_3p1_plane         - DFI 3.1 command / write / read pipelines + CDC
#   mc_ocelus_plane          - Ocelus port monitors + internal events (HAS_MON)
#   (mc_storage_plane        - ABSENT)
#   (mc_ras_plane            - ABSENT)

-f $REPO_ROOT/projects/components/mem-ctrl-ip/product-ip/gabbro-ddr3-lpddr3/rtl/filelists/includes/gabbro_pkg.f
# generate-gated (NARROW_EN): listed unconditionally, see the filelists note
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_axi4_narrow_pack.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_axi4_rec_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr3_init_sequencer.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr3_mode_register.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr3_refresh_ctrl.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_scheduler_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_xddr3_training_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_dfi_3p1_plane.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_ocelus_plane.f
# generate-gated (GABBRO_PERF_CNT): listed unconditionally, see the filelists note
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_perf_counters.f
# product top
$REPO_ROOT/projects/components/mem-ctrl-ip/product-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv

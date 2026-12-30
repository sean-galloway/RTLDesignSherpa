# Filelist for andesite_top -- andesite_core + the PeakRDL andesite_csr block +
# the register block's reset_sync (andesite_core.f carries the core's own).
-f $REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/rtl/filelists/top/andesite_core.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/rtl/filelists/top/andesite_csr.f
-f $REPO_ROOT/rtl/cdc/filelists/reset_sync.f
$REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_top.sv

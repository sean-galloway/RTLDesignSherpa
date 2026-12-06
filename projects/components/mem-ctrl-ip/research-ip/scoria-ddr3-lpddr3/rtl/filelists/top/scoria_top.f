# Filelist for scoria_top -- scoria_core + the PeakRDL scoria_csr block +
# one reset_sync per clock domain.
-f $REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/rtl/filelists/top/scoria_core.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/rtl/filelists/top/scoria_csr.f
-f $REPO_ROOT/rtl/cdc/filelists/reset_sync.f
$REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top.sv

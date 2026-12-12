# ==============================================================================
# mc_rec_pkg - the record store's types (memory-controllers MC-043)
# ==============================================================================
# Usage: -f filelists/includes/mc_rec_pkg.f  (carries mc_common_pkg, which it imports)

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/includes/mc_common_pkg.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes/mc_rec_pkg.sv

# Filelist for mc_xddr4_training_plane
# DDR4 / LPDDR4 training plane (moved from andesite_training_plane, memory-controllers MC-066 step 1)
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/includes/mc_common_pkg.f
# common training shell (pulls in its own CDC primitives)
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_training_shell.f
# rock-side training FUBs
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr4_wrlvl_ifc.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr4_rdlvl_ifc.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_xddr4_ca_train_ifc.f
# this macro
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/macro/mc_xddr4_training_plane.sv

# Filelist for the mc_dfi_4p0_plane macro test (ODT window only)
# (common-ip/dv/tests/macro/test_mc_dfi_4p0_plane.py).
#
# Closure: the plane under test (+ children) -> tb top.

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/macro/mc_dfi_4p0_plane.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/dv/rtl/mc_dfi_4p0_plane_tb_top.sv

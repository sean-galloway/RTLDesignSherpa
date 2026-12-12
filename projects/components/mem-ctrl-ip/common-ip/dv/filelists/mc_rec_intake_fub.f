# Filelist for the record-intake fub tests (memory-controllers MC-043)
# (common-ip/dv/tests/fub/test_mc_rec_rd_intake.py, test_mc_rec_wr_intake.py).
#
# Closure: the narrow pack (ahead of the intakes, as in mc_axi4_plane), both
# record intakes, and the GAXI-facing wrapper dv/rtl/mc_rec_intake_tb_top.sv.

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_axi4_narrow_pack.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_rd_intake.f
-f $REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/filelists/fub/mc_rec_wr_intake.f
$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/dv/rtl/mc_rec_intake_tb_top.sv

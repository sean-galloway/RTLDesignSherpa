# granite's simulation top around aplite_top_geared. The simulator reads no
# +define from a filelist: the test passes APLITE itself.
+define+APLITE
-f $REPO_ROOT/projects/components/mem-ctrl-ip/budget-ip/aplite-ddr2-lpddr2/rtl/filelists/top/aplite_top_geared.f
$REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/granite-ddr2-lpddr2/dv/tb/granite_top_tb_top.sv

# aplite board build: granite's characterization harness and board top with
# aplite_top_geared as the controller (APLITE, read by granite_char_macro).
+define+APLITE
-f $REPO_ROOT/projects/components/mem-ctrl-ip/budget-ip/aplite-ddr2-lpddr2/rtl/filelists/top/aplite_top_geared.f
-f $REPO_ROOT/projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/filelists/granite_char_harness.f

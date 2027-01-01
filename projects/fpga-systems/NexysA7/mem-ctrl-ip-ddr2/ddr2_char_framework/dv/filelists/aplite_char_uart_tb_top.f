# The granite whole-harness simulation with aplite_top_geared as the controller.
# The simulator reads no +define from a filelist: the test passes APLITE itself.
+define+APLITE
-f $REPO_ROOT/projects/components/mem-ctrl-ip/budget-ip/aplite-ddr2-lpddr2/rtl/filelists/top/aplite_top_geared.f
-f $REPO_ROOT/projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/dv/filelists/granite_char_uart_tb_top.f

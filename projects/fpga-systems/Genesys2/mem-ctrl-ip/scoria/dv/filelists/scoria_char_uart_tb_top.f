# Filelist for scoria_char_uart_tb_top -- the cocotb board gate around the
# FULL scoria_char_harness (the same -f list the board build reads), with the
# DFI on phy_dfi_* nets for the framework DFISlavePHY. No PHY, no pads, no
# clocking top: those are the only pieces the sim does not run. (scoria
# TASK-010: gabbro's board gate, adapted.)
#
# The Xilinx primitive stubs are here because led_status_driver instantiates a
# BUFG; they never reach a synthesis list.
-f $REPO_ROOT/projects/components/utility-ip/misc/rtl/filelists/verilator_xilinx_stubs.f
-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/filelists/scoria_char_harness.f
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/dv/tb/scoria_char_uart_tb_top.sv

#==============================================================================
# basalt_gabbro_tb_top.f -- basalt TASK-002 sim: gabbro's harness (EXT_AXI on,
# 64-bit engines) + gabbro_ext_client, DFI to the cocotb k7ddrphy model
#==============================================================================

-f $REPO_ROOT/projects/components/utility-ip/misc/rtl/filelists/verilator_xilinx_stubs.f
-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/filelists/gabbro_char_harness.f
-f $REPO_ROOT/projects/fpga-systems/Genesys2/cache-ip/basalt/rtl/filelists/gabbro_ext_client.f
$REPO_ROOT/projects/fpga-systems/Genesys2/cache-ip/basalt/dv/tb/basalt_gabbro_tb_top.sv

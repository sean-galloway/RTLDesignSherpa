#==============================================================================
# basalt_granite_tb_top.f -- basalt TASK-001 rig (b) sim: granite's harness
# (EXT_AXI on) + granite_ext_client, DFI to the cocotb DRAM model
#==============================================================================

-f $REPO_ROOT/projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2_char_framework/dv/filelists/granite_char_uart_tb_top.f
-f $REPO_ROOT/projects/fpga-systems/NexysA7/cache-ip/basalt/rtl/filelists/granite_ext_client.f
$REPO_ROOT/projects/fpga-systems/NexysA7/cache-ip/basalt/dv/tb/basalt_granite_tb_top.sv

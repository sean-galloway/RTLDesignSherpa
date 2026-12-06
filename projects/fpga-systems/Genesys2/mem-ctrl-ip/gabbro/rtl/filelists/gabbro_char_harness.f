# Filelist for gabbro_char_harness -- everything between the Genesys 2 pins
# and the k7ddrphy DFI. Read by BOTH the board build (via
# build-gabbro/rtl/filelists/gabbro_char_board.f) and the cocotb sim gate
# (via dv/filelists/gabbro_char_uart_tb_top.f), so they compile one harness.
#
# ORDER: the macro closure first (mc_common_pkg / gabbro_pkg), then
# mem_char_pkg before harness_csr, which takes a mem_variant_e port.

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh

-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/filelists/gabbro_char_macro.f

# Shared harness instruments, listed directly because the framework ships no
# filelists for them (as scoria_char_harness.f and pumice's board list do).
$REPO_ROOT/projects/fpga-systems/rtl/mem_char_framework/rtl/mem_char_pkg.sv
$REPO_ROOT/projects/fpga-systems/rtl/mem_char_framework/rtl/harness_csr.sv
$REPO_ROOT/projects/fpga-systems/rtl/mem_char_framework/rtl/dfi_cmd_delay.sv
$REPO_ROOT/projects/fpga-systems/rtl/mem_char_framework/rtl/dfi_rddata_delay.sv
$REPO_ROOT/projects/fpga-systems/rtl/mem_char_framework/rtl/led_status_driver.sv

# Host transport: UART -> AXI4-Lite (shared converter).
-f $REPO_ROOT/projects/components/utility-ip/converters/rtl/filelists/uart_axil_bridge.f

# The 1x4 config bridge: gabbro's own generated one (scoria's three windows
# at scoria's bases + obs_apb at 0x90000; basalt TASK-002). Regenerate with
# bin/regen_bridges.sh, never by hand.
-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/bridges/filelists/bridge_gabbro_char_axil.f

$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_harness.sv

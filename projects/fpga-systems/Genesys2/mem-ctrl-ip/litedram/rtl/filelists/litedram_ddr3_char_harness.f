# Filelist for litedram_ddr3_char_harness -- gabbro_char_harness's host path,
# bridge, harness_csr, char engines and timer, WITHOUT a controller (LiteDRAM
# sits behind m_axi_*). Read by BOTH the board build
# (build-litedram-char/rtl/filelists/litedram_ddr3_char_board.f) and the cocotb
# sim gate (dv/filelists/litedram_ddr3_char_uart_tb_top.f), so they compile one
# harness. Every shared piece is referenced, none copied: gabbro's controller
# closure is NOT in this list.

+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh

# The DUT-agnostic engine (mem_char_framework); carries mem_char_pkg first.
-f $REPO_ROOT/projects/fpga-systems/rtl/mem_char_framework/rtl/filelists/char_engine_block.f

# Shared harness instruments (the framework ships no filelists for them).
$REPO_ROOT/projects/fpga-systems/rtl/mem_char_framework/rtl/harness_csr.sv
$REPO_ROOT/projects/fpga-systems/rtl/mem_char_framework/rtl/led_status_driver.sv

# Host transport: UART -> AXI4-Lite (shared converter).
-f $REPO_ROOT/projects/components/utility-ip/converters/rtl/filelists/uart_axil_bridge.f

# gabbro's generated 1x4 config bridge, by reference: the same address map as
# gabbro's harness (controller 0x0, harness_csr 0x10000, obs_apb 0x90000,
# chargen 0xA0000).
-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/bridges/filelists/bridge_gabbro_char_axil.f

$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/rtl/litedram_ddr3_char_harness.sv

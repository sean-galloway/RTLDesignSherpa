# Filelist for litedram_ddr3_char_uart_tb_top -- the cocotb sim gate: the FULL
# litedram_ddr3_char_harness (the list the board build reads) on LiteX's
# simulation core, generated from the same yml as the board core by
# build-litedram-char/regen.sh (gen/ is build output; the test skips when it
# is absent). The Xilinx stubs serve led_status_driver's BUFG.
-f $REPO_ROOT/projects/components/utility-ip/misc/rtl/filelists/verilator_xilinx_stubs.f
-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/rtl/filelists/litedram_ddr3_char_harness.f
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/build-litedram-char/gen/sim/gateware/litedram_genesys2_ddr3_sim.v
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/build-litedram-char/gen/sim/gateware/VexRiscv.v
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/dv/tb/litedram_ddr3_char_uart_tb_top.sv

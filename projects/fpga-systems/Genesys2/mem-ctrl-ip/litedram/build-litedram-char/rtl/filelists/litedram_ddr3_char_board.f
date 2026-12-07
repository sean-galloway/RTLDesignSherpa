# SYNTHESIS filelist for the LiteDRAM DDR3 yardstick on the Genesys 2.
# Vivado reads this list; it names the REAL generated core (Xilinx primitives),
# which Verilator cannot elaborate -- lint reads litedram_ddr3_char_board_lint.f.
# The core is build output of ./regen.sh (gen/, gitignored), from
# litedram_genesys2_ddr3_char.yml.

-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/rtl/filelists/litedram_ddr3_char_harness.f

# The generated core (k7ddrphy, CRG, BIOS CPU, controller, 256-bit AXI port)
# and its CPU, which regen.sh copies beside it.
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/build-litedram-char/gen/board/gateware/litedram_genesys2_ddr3.v
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/build-litedram-char/gen/board/gateware/VexRiscv.v

$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/build-litedram-char/rtl/litedram_ddr3_char_top.sv

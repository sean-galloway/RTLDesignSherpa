# LINT filelist for the LiteDRAM DDR3 yardstick: the synthesis list with the
# generated core swapped for its blackbox stub (derived FROM the core by
# regen.sh, so the checked interface is the real one) and the Xilinx primitive
# stubs (IBUFDS, BUFG). Neither may reach synthesis.
-f $REPO_ROOT/projects/components/utility-ip/misc/rtl/filelists/verilator_xilinx_stubs.f
-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/rtl/filelists/litedram_ddr3_char_harness.f
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/build-litedram-char/rtl/generated/litedram_genesys2_ddr3_bb.sv
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/litedram/build-litedram-char/rtl/litedram_ddr3_char_top.sv

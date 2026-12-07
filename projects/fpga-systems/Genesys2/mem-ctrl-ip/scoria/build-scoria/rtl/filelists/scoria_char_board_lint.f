# LINT filelist for the scoria DDR3 board build.
#
# The synthesis list with two Verilator substitutions: the generated PHY ->
# its blackbox stub (k7ddrphy_bb.sv, derived FROM the generated PHY by
# bin/gen_core_blackbox.py, so the checked interface is the real one), and the
# Xilinx primitives (MMCM / BUFG / IBUFDS / IDELAYCTRL) -> the shared
# verilator_xilinx_stubs. Neither may reach synthesis: a stubbed BUFG is a
# clock that is not buffered; a stubbed PHY is a DRAM that is not there.
-f $REPO_ROOT/projects/components/utility-ip/misc/rtl/filelists/verilator_xilinx_stubs.f
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/rtl/includes
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/filelists/scoria_char_harness.f
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/dfi_flat_to_k7ddrphy.sv
$SCORIA_PHY_DIR/k7ddrphy_bb.sv
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/build-scoria/rtl/scoria_char_top.sv

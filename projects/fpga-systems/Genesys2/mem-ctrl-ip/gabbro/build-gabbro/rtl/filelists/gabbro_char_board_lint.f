# LINT filelist for the gabbro DDR3 board build.
#
# The synthesis list with the two Verilator substitutions scoria's lint list
# makes: the generated PHY -> its blackbox stub (k7ddrphy_bb.sv, derived FROM
# the generated PHY by bin/gen_core_blackbox.py, so the checked interface is
# the real one), and the Xilinx primitives (MMCM / BUFG / IBUFDS / IDELAYCTRL)
# -> the shared verilator_xilinx_stubs. Neither may reach synthesis.
-f $REPO_ROOT/projects/components/utility-ip/misc/rtl/filelists/verilator_xilinx_stubs.f
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/filelists/gabbro_char_harness.f
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/dfi_flat_to_k7ddrphy.sv
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/build-scoria/rtl/generated/k7ddrphy_bb.sv
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/rtl/gabbro_char_top.sv

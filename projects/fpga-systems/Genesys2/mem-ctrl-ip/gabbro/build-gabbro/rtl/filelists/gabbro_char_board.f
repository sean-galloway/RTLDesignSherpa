# SYNTHESIS filelist for the gabbro DDR3 board build on the Genesys 2.
#
# Vivado reads this list. It names the REAL generated k7ddrphy, which
# Verilator cannot elaborate (OSERDESE2 / ISERDESE2 / IDELAYE2 / ODELAYE2):
# lint uses gabbro_char_board_lint.f, which swaps in the blackbox stub derived
# from the same PHY.
#
# THE PHY IS SCORIA'S GENERATED ONE, by reference. bin/gen_k7ddrphy.py emits a
# PHY that is a function of the board and the sys clock only, and both builds
# run the Genesys 2 at 80 MHz, so there is one PHY file, not two. It is build
# output (gitignored); `make phy` in build-gabbro produces it via scoria's
# build and checks that it was generated at 80 MHz.

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes

# The harness: controller, engines, host path, alignment stages.
-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/filelists/gabbro_char_harness.f

# Flat DFI -> per-phase DFI, shared with scoria (it belongs with the PHY).
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/dfi_flat_to_k7ddrphy.sv

# The generated PHY body (80 MHz Genesys 2 point).
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/build-scoria/rtl/generated/k7ddrphy.v

# The board top.
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/rtl/gabbro_char_top.sv

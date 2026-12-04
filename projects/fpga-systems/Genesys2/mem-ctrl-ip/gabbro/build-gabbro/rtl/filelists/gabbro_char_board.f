# SYNTHESIS filelist for the gabbro DDR3 board build on the Genesys 2.
#
# Vivado reads this list. It names the REAL generated k7ddrphy, which
# Verilator cannot elaborate (OSERDESE2 / ISERDESE2 / IDELAYE2 / ODELAYE2):
# lint uses gabbro_char_board_lint.f, which swaps in the blackbox stub derived
# from the same PHY.
#
# THE PHY IS GABBRO'S OWN GENERATED ONE, per clock. scoria's
# bin/gen_k7ddrphy.py emits a PHY that is a function of the board and the sys
# clock only; `make phy` in build-gabbro writes it to
# rtl/generated/k7ddrphy_<MHz>mhz/ (gitignored) and exports that directory as
# $GABBRO_PHY_DIR, so this list follows SYS_CLK_HZ (100 MHz board point,
# 80 MHz first-silicon point) and scoria's own PHY is never read.

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes

# The harness: controller, engines, host path, alignment stages.
-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/filelists/gabbro_char_harness.f

# Flat DFI -> per-phase DFI, shared with scoria (it belongs with the PHY).
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/dfi_flat_to_k7ddrphy.sv

# The generated PHY body, at the build's SYS_CLK_HZ.
$GABBRO_PHY_DIR/k7ddrphy.v

# The board top.
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/rtl/gabbro_char_top.sv

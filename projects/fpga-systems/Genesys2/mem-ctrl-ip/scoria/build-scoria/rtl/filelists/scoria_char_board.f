# SYNTHESIS filelist for the scoria DDR3 board build on the Genesys 2.
#
# Vivado reads this list. It names the REAL generated k7ddrphy, which
# Verilator cannot elaborate (OSERDESE2 / ISERDESE2 / IDELAYE2 / ODELAYE2):
# lint uses scoria_char_board_lint.f, which swaps in the blackbox stub derived
# from the same PHY.
#
# THE PHY IS GENERATED PER CLOCK (bin/gen_k7ddrphy.py, a function of the board
# and the sys clock only): `make phy` writes it to
# rtl/generated/k7ddrphy_<MHz>mhz/ (gitignored) and exports that directory as
# $SCORIA_PHY_DIR, so this list follows SYS_CLK_HZ (100 MHz board point,
# 80 MHz fallback). The 80 MHz PHY of the first build-scoria layout stays at
# rtl/generated/k7ddrphy*.{v,sv,txt}: gabbro's host leveling reads its CSR
# map by that path.

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/rtl/includes
+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes

# The harness: controller, engines, host path, alignment stages.
-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/filelists/scoria_char_harness.f

# Flat DFI -> per-phase DFI. Lives with the PHY it feeds, not with the harness.
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/dfi_flat_to_k7ddrphy.sv

# The generated PHY body, at the build's SYS_CLK_HZ.
$SCORIA_PHY_DIR/k7ddrphy.v

# The board top.
$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/build-scoria/rtl/scoria_char_top.sv

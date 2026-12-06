#==============================================================================
# basalt_gabbro.f -- basalt TASK-002 board build (build-gabbro): gabbro's own
# board top (gabbro_char_top, Genesys2, 100 MHz) with basalt at the harness's
# EXT_AXI insertion point. SYNTHESIS list (the real generated k7ddrphy).
#==============================================================================
# GABBRO_EXT_CLIENT builds gabbro_ext_client in gabbro_char_top. The width
# (AXI_DATA_WIDTH 64) and NARROW_EN 0 are generics, set by the build
# (fpga/tcl/create_project.tcl, LINT_GENERICS).
#==============================================================================

+define+GABBRO_EXT_CLIENT

-f $REPO_ROOT/projects/fpga-systems/Genesys2/cache-ip/basalt/rtl/filelists/gabbro_ext_client.f
-f $REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/rtl/filelists/gabbro_char_board.f

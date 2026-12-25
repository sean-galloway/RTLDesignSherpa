# Filelist for gabbro_char_macro -- the shared char engines bound to gabbro.
#
# scoria_char_macro.f's composition with the controller closure swapped: the
# SHARED char_engine_block.f and apb4_to_peakrdl.f, plus gabbro's own top list.
# Every closure is the owner's filelist; nothing here hand-lists another
# area's sources.
#
# ORDER: the controller closure first -- it carries mc_common_pkg and
# gabbro_pkg, which the macro imports.

+incdir+$REPO_ROOT/projects/components/mem-ctrl-ip/common-ip/rtl/includes
+incdir+$REPO_ROOT/rtl/amba/includes
$REPO_ROOT/rtl/amba/includes/reset_defs.svh

# The gabbro DDR3 product controller (gabbro_core + gabbro_csr + gearing).
-f $REPO_ROOT/projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/top/gabbro_top_geared.f

# The shared characterization engine.
-f $REPO_ROOT/projects/fpga-systems/rtl/mem_char_framework/rtl/filelists/char_engine_block.f

# APB -> PeakRDL cpuif (shared converter).
-f $REPO_ROOT/projects/components/utility-ip/converters/rtl/filelists/apb4_to_peakrdl.f

$REPO_ROOT/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv

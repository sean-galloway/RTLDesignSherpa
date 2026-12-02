# Filelist for basalt_top
# Location: projects/components/cache-ip/basalt-wb-l2/rtl/filelists/basalt_top.f
#
# basalt with its arrays, replacement and the memory-side skids. The
# common-ip blocks come through common-ip's own filelists.
-f $BASALT_ROOT/rtl/filelists/basalt_rtab.f
-f $BASALT_ROOT/rtl/filelists/basalt_ctrl.f
-f $BASALT_ROOT/rtl/filelists/basalt_tag_array.f
-f $BASALT_ROOT/rtl/filelists/basalt_victim.f
-f $BASALT_ROOT/rtl/filelists/basalt_counters.f
-f $BASALT_ROOT/rtl/filelists/basalt_monlite.f
-f $CACHE_COMMON_ROOT/rtl/filelists/l1_data_array.f
-f $CACHE_COMMON_ROOT/rtl/filelists/l1_repl.f
-f $REPO_ROOT/rtl/amba/filelists/axi4_master_rd.f
-f $REPO_ROOT/rtl/amba/filelists/axi4_master_wr.f
$BASALT_ROOT/rtl/top/basalt_top.sv

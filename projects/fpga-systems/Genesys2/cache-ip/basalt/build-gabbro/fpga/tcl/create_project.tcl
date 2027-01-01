#==============================================================================
# create_project.tcl -- Vivado project for the basalt TASK-002 board build
#==============================================================================
# gabbro's create_project.tcl, sourced unchanged, then three additions:
#   - the generics this build sets on gabbro_char_top: AXI_DATA_WIDTH 64
#     (basalt elaborates only at BUS_WIDTH 64; gabbro_top_geared gears 64 ->
#     256) and NARROW_EN 0 (see ../Makefile), beside gabbro's CLK_HZ;
#   - basalt's geometry as defines (BASALT_CACHE_KB / _WAYS / _MSHR_COUNT /
#     _VICTIM_DEPTH / _WR_SLOTS from the environment; unset = the client's
#     default);
#   - constraints/basalt_client.xdc, the client's configuration false paths,
#     kept out of gabbro's timing.xdc so a gabbro-only build is unchanged.
#
# build_all.tcl in this directory is a symlink to gabbro's. It sources
# "$script_dir/create_project.tcl" with script_dir from [file normalize
# [info script]], which leaves the last path component (the symlink) unresolved,
# so it finds THIS file. FPGA_PROJECT_ROOT (make/fpga_flow.mk) puts the
# project, reports and constraints under this build's fpga/.
#==============================================================================

if {![info exists ::env(REPO_ROOT)]} {
    puts stderr "ERROR: REPO_ROOT is not set. Run via the build Makefile."
    exit 1
}
source "$::env(REPO_ROOT)/projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/fpga/tcl/create_project.tcl"

foreach v {BASALT_AXI_DATA_WIDTH BASALT_NARROW_EN} {
    if {![info exists ::env($v)]} {
        puts stderr "ERROR: $v is not set. Run via the build Makefile."
        exit 1
    }
}
set _gen "AXI_DATA_WIDTH=$::env(BASALT_AXI_DATA_WIDTH) NARROW_EN=$::env(BASALT_NARROW_EN)"
if {[info exists ::env(SYS_CLK_HZ)]} { set _gen "CLK_HZ=$::env(SYS_CLK_HZ) $_gen" }
# gabbro's PERF_* counters (build Makefile GABBRO_PERF_CNT). gabbro's script
# set it in the generic list this set_property replaces, so it is set again.
if {[info exists ::env(GABBRO_PERF_CNT)]} { append _gen " GABBRO_PERF_CNT=$::env(GABBRO_PERF_CNT)" }
# likewise the built-in JEDEC timings, derived there for this clock
if {[info exists _fixed_t]} { append _gen " FIXED_TIMINGS=1'b1 FIXED_T=$_fixed_t" }
set_property generic $_gen [get_filesets sources_1]
puts "  generic $_gen"

# basalt's geometry (gabbro_ext_client's BASALT_* defines): appended to the
# defines gabbro's script set (GABBRO_EXT_CLIENT, ...), never replacing them.
# Unset = the PRD default the client falls back to.
set _defs [get_property verilog_define [get_filesets sources_1]]
foreach v {BASALT_CACHE_KB BASALT_WAYS BASALT_MSHR_COUNT BASALT_VICTIM_DEPTH BASALT_WR_SLOTS BASALT_SPEC_EN} {
    if {[info exists ::env($v)] && $::env($v) ne ""} { lappend _defs "$v=$::env($v)" }
}
set_property verilog_define $_defs [get_filesets sources_1]
puts "  verilog_define $_defs"

set _client_xdc "$project_root/constraints/basalt_client.xdc"
add_files -norecurse -fileset [get_filesets constrs_1] $_client_xdc
puts "basalt client constraints: $_client_xdc"

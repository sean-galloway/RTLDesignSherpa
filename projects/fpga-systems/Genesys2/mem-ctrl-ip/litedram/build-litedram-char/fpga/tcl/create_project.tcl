#==============================================================================
# create_project.tcl -- Vivado project for the LiteDRAM DDR3 yardstick
#==============================================================================
# Board:  Digilent Genesys 2 (xc7k325tffg900-2)
# Top:    litedram_ddr3_char_top
# Run via `make project|bitstream` (make/fpga_flow.mk exports FPGA_PROJECT_ROOT,
# FPGA_BUILD_ROOT, FPGA_FILELIST, FPGA_BITSTREAM and REPO_ROOT).
#==============================================================================

set project_name "litedram_ddr3_char"
set project_dir  "build/vivado_project"
set part_name    "xc7k325tffg900-2"
set top_name     "litedram_ddr3_char_top"

set script_dir   [file dirname [file normalize [info script]]]
set project_root [expr {[info exists ::env(FPGA_PROJECT_ROOT)] \
                        ? [file normalize $::env(FPGA_PROJECT_ROOT)] \
                        : [file normalize "$script_dir/.."]}]
set build_root   [expr {[info exists ::env(FPGA_BUILD_ROOT)] \
                        ? [file normalize $::env(FPGA_BUILD_ROOT)] \
                        : [file normalize "$script_dir/../.."]}]
if {![info exists ::env(REPO_ROOT)]} {
    puts stderr "ERROR: REPO_ROOT is not set. Run via the build Makefile."
    exit 1
}
set rds_root $::env(REPO_ROOT)
source "$rds_root/make/tcl/filelist_utils.tcl"

puts "========================================================================"
puts "LiteDRAM DDR3 yardstick on the Genesys 2 -- project root $project_root"
puts "========================================================================"

create_project $project_name "$project_root/$project_dir" -part $part_name -force
set_property target_language Verilog [current_project]

# ---- sources: the filelist the Makefile names --------------------------------
set top_filelist [expr {[info exists ::env(FPGA_FILELIST)] \
                        ? [file normalize $::env(FPGA_FILELIST)] \
                        : "$build_root/rtl/filelists/litedram_ddr3_char_board.f"}]
puts "Expanding filelist: $top_filelist"
lassign [filelist::flatten $top_filelist] sv_sources incdirs defines

# Verilator-only files never reach Vivado (a stubbed BUFG is an unbuffered
# clock; the core blackbox would shadow the real core).
set filtered {}
foreach src $sv_sources {
    if {[string match "*verilator_xilinx_stubs.sv" $src]}    { continue }
    if {[string match "*litedram_genesys2_ddr3_bb.sv" $src]} { continue }
    if {![file exists $src]} {
        puts stderr "ERROR: source not found: $src"
        puts stderr "  The generated core? run ./regen.sh (make regen)."
        exit 1
    }
    lappend filtered $src
}
puts "  [llength $filtered] source file(s)"
set src_fs [get_filesets sources_1]
add_files -norecurse -fileset $src_fs $filtered
foreach src [get_files -of_objects $src_fs -filter {FILE_TYPE == "Verilog"}] {
    if {[string match *.sv $src] || [string match *.svh $src]} {
        set_property FILE_TYPE SystemVerilog $src
    }
}
# The BIOS ROM / SRAM images the core $readmemh's by bare name: in the
# project, so synthesis finds them (an empty ROM = a core that never inits).
set gw "$build_root/gen/board/gateware"
foreach init {litedram_genesys2_ddr3_rom.init litedram_genesys2_ddr3_sram.init} {
    if {![file exists "$gw/$init"]} {
        puts stderr "ERROR: $gw/$init missing -- run ./regen.sh"
        exit 1
    }
    add_files -norecurse -fileset $src_fs "$gw/$init"
    set_property FILE_TYPE {Memory Initialization Files} [get_files "$gw/$init"]
}
if {[file size "$gw/litedram_genesys2_ddr3_rom.init"] == 0} {
    puts stderr "ERROR: the BIOS ROM is empty -- regenerate WITH the BIOS (./regen.sh)"
    exit 1
}
set_property include_dirs $incdirs $src_fs
if {[llength $defines] > 0} { set_property verilog_define $defines $src_fs }
set_property top $top_name $src_fs
update_compile_order -fileset sources_1

# ---- constraints --------------------------------------------------------------
# ddr3_pins.xdc is scoria's GENERATED one (bin/gen_genesys2_ddr3_xdc.py), read
# by reference as gabbro reads it. The core's own XDC (CDC false paths and the
# reset-sync max delay) comes from gen/.
set ddr3_xdc "$rds_root/projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/build-scoria/fpga/constraints/ddr3_pins.xdc"
set core_xdc "$gw/litedram_genesys2_ddr3.xdc"
set cf [get_filesets constrs_1]
add_files -norecurse -fileset $cf [list \
    $ddr3_xdc \
    "$project_root/constraints/board_pins.xdc" \
    $core_xdc \
    "$project_root/constraints/timing.xdc"]

set_property strategy "Vivado Synthesis Defaults" [get_runs synth_1]
puts "Project created: $project_root/$project_dir/${project_name}.xpr"

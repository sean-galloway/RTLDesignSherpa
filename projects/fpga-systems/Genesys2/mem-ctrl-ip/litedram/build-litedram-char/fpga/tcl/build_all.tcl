#==============================================================================
# build_all.tcl -- synth + impl + bitstream for the LiteDRAM DDR3 yardstick
#==============================================================================
# Run via `make bitstream`. PLACE_DIRECTIVE / ROUTE_DIRECTIVE override the
# directives (the timing-closure note's band re-measurement); the bitstream
# name comes from FPGA_BITSTREAM (the Makefile is the one authority).
#==============================================================================

set script_dir   [file dirname [file normalize [info script]]]
set project_root [expr {[info exists ::env(FPGA_PROJECT_ROOT)] \
                        ? [file normalize $::env(FPGA_PROJECT_ROOT)] \
                        : [file normalize "$script_dir/.."]}]
source "$script_dir/create_project.tcl"

puts "\n--- Synthesis ---"
reset_run synth_1
launch_runs synth_1 -jobs 8
wait_on_run synth_1
if {[get_property PROGRESS [get_runs synth_1]] != "100%"} {
    puts stderr "ERROR: synthesis failed."
    exit 1
}
set rpt_dir "$project_root/reports"
file mkdir $rpt_dir
open_run synth_1 -name synth_1
report_utilization -file "$rpt_dir/utilization_synth.txt"
report_timing_summary -file "$rpt_dir/timing_summary_synth.txt"
close_design

puts "\n--- Implementation ---"
set _place [expr {[info exists ::env(PLACE_DIRECTIVE)] ? $::env(PLACE_DIRECTIVE) : "AltSpreadLogic_high"}]
set _route [expr {[info exists ::env(ROUTE_DIRECTIVE)] ? $::env(ROUTE_DIRECTIVE) : "Explore"}]
puts "PLACE_DESIGN $_place, ROUTE_DESIGN $_route"
set_property STEPS.PLACE_DESIGN.DIRECTIVE   $_place [get_runs impl_1]
set_property STEPS.PHYS_OPT_DESIGN.IS_ENABLED true  [get_runs impl_1]
set_property STEPS.PHYS_OPT_DESIGN.DIRECTIVE  AggressiveExplore [get_runs impl_1]
set_property STEPS.ROUTE_DESIGN.DIRECTIVE   $_route [get_runs impl_1]
launch_runs impl_1 -to_step write_bitstream -jobs 8
wait_on_run impl_1
if {[get_property PROGRESS [get_runs impl_1]] != "100%"} {
    puts stderr "ERROR: implementation / bitstream failed."
    exit 1
}

puts "\n--- Reports ---"
open_run impl_1
report_utilization                       -file "$rpt_dir/utilization_impl.txt"
report_utilization -hierarchical -hierarchical_depth 6 \
                                         -file "$rpt_dir/utilization_hier.txt"
report_timing_summary -max_paths 10      -file "$rpt_dir/timing_summary.txt"
report_timing -sort_by group -max_paths 20 -path_type summary \
                                         -file "$rpt_dir/timing_worst.txt"
report_timing -max_paths 5 -nworst 1 -input_pins \
                                         -file "$rpt_dir/timing_worst_detail.txt"
report_clock_interaction                 -file "$rpt_dir/clock_interaction.txt"
report_clocks                            -file "$rpt_dir/clocks.txt"
report_drc                               -file "$rpt_dir/drc.txt"
report_methodology                       -file "$rpt_dir/methodology.txt"

set fh [open "$rpt_dir/timing_per_clock.txt" "w"]
foreach clk [get_clocks] {
    set p [get_timing_paths -setup -to [get_clocks $clk] -max_paths 1]
    set h [get_timing_paths -hold  -to [get_clocks $clk] -max_paths 1]
    set ws [expr {[llength $p] ? [get_property SLACK $p] : "n/a"}]
    set wh [expr {[llength $h] ? [get_property SLACK $h] : "n/a"}]
    puts $fh [format "%-40s setup %8s  hold %8s  uncertainty_setup %s" $clk $ws $wh \
        [get_property -quiet SETUP_UNCERTAINTY [get_clocks $clk]]]
}
close $fh

set wns [get_property SLACK [get_timing_paths -delay_type max]]
set whs [get_property SLACK [get_timing_paths -delay_type min]]
puts "========================================================================"
puts [format "  WNS = %.3f ns    WHS = %.3f ns  (0.200 ns setup uncertainty on sys)" $wns $whs]
puts "========================================================================"

set bit [expr {[info exists ::env(FPGA_BITSTREAM)] ? $::env(FPGA_BITSTREAM) \
               : "$project_root/bitstream/litedram_ddr3_char.bit"}]
file mkdir [file dirname $bit]
set produced [glob -nocomplain "$project_root/build/vivado_project/*.runs/impl_1/*.bit"]
if {[llength $produced] == 0} {
    puts stderr "ERROR: no .bit produced under impl_1"
    exit 1
}
file copy -force [lindex $produced 0] $bit
puts "Bitstream: $bit"

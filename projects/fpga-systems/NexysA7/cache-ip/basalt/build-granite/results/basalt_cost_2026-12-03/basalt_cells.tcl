# Reads a routed checkpoint (env DCP) and writes the hierarchical utilization
# and basalt_top's own cells and worst path through it to env OUT
# (basalt TASK-001 step 8). vivado -mode batch -source basalt_cells.tcl
open_checkpoint $::env(DCP)
report_utilization -hierarchical -hierarchical_depth 6 -file $::env(OUT)/utilization_hier.txt
set l2 [get_cells -hierarchical -filter {ORIG_REF_NAME == basalt_top || REF_NAME == basalt_top}]
puts "L2CELLS $l2"
foreach c $l2 {
  set p [get_property NAME $c]
  set prim [get_cells -hierarchical -filter "IS_PRIMITIVE && NAME =~ $p/*"]
  set fh [open $::env(OUT)/basalt_cells.txt w]
  puts $fh "inst $p"
  puts $fh "lut [llength [filter $prim {REF_NAME =~ LUT*}]]"
  puts $fh "ff [llength [filter $prim {REF_NAME =~ FD*}]]"
  puts $fh "ramb36 [llength [filter $prim {REF_NAME =~ RAMB36*}]]"
  puts $fh "ramb18 [llength [filter $prim {REF_NAME =~ RAMB18*}]]"
  puts $fh "lutram [llength [filter $prim {REF_NAME =~ RAM*M* || REF_NAME =~ RAM*S* || REF_NAME =~ RAM*D*}]]"
  set paths [get_timing_paths -max_paths 1 -nworst 1 -setup -through [get_pins -hierarchical -filter "NAME =~ $p/*"]]
  puts $fh "worst_slack_through [get_property SLACK $paths]"
  puts $fh "worst_start [get_property STARTPOINT_PIN $paths]"
  puts $fh "worst_end [get_property ENDPOINT_PIN $paths]"
  close $fh
}

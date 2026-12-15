#==============================================================================
# create_project.tcl — Vivado project for DDR2/LPDDR2 Characterization
#==============================================================================
# Board:  Digilent Nexys A7-100T (xc7a100tcsg324-1)
# Top:    ddr2_char_top
# Usage:  REPO_ROOT=... CONVERTERS_ROOT=... vivado -mode batch -source \
#         create_project.tcl
# The Makefile sets these env vars for you.
#==============================================================================

set project_name "ddr2_char"
set project_dir  "build/vivado_project"
set part_name    "xc7a100tcsg324-1"

set script_dir   [file dirname [file normalize [info script]]]
# Project root: the Makefile exports FPGA_PROJECT_ROOT so the layout is
# explicit rather than inferred from where this script happens to sit.
# Falls back to the old script-relative guess for direct invocation.
set project_root [expr {[info exists ::env(FPGA_PROJECT_ROOT)] \
                        ? [file normalize $::env(FPGA_PROJECT_ROOT)] \
                        : [file normalize "$script_dir/.."]}]
# Where the build's SOURCES live -- rtl/, rtl-vivado/. NOT project_root: that is
# the fpga/ directory Vivado writes into, and rtl/ is its sibling, not its child.
set build_root [expr {[info exists ::env(FPGA_BUILD_ROOT)] \
                      ? [file normalize $::env(FPGA_BUILD_ROOT)] \
                      : [file normalize "$script_dir/../.."]}]

# ----------------------------------------------------------------------------
# Env-var sanity check
# ----------------------------------------------------------------------------
foreach var {REPO_ROOT CONVERTERS_ROOT} {
    if {![info exists ::env($var)]} {
        puts stderr "ERROR: environment variable $var is not set."
        puts stderr "Run via the project Makefile (it sets them automatically),"
        puts stderr "or export them manually before invoking vivado."
        exit 1
    }
}

puts "========================================================================"
puts "RTL Design Sherpa — DDR2/LPDDR2 Characterization (Nexys A7-100T)"
puts "========================================================================"
puts "Project root:     $project_root"
puts "REPO_ROOT:        $::env(REPO_ROOT)"
puts "CONVERTERS_ROOT:  $::env(CONVERTERS_ROOT)"
puts "========================================================================"

create_project $project_name "$project_root/$project_dir" -part $part_name -force

set obj [current_project]
set_property -name "default_lib"        -value "xil_defaultlib" -objects $obj
set_property -name "target_language"    -value "Verilog"         -objects $obj
set_property -name "simulator_language" -value "Mixed"           -objects $obj

# Optional board-part association — only applied if the Digilent board files
# are installed. Not required for synthesis/impl since the part is already set
# and the XDC handles all pin mapping.
set board_part_str "digilentinc.com:nexys-a7-100t:part0:1.3"
if {[lsearch -exact [get_board_parts] $board_part_str] >= 0} {
    set_property board_part $board_part_str [current_project]
    puts "Board-part set: $board_part_str"
} else {
    puts "NOTE: board-part '$board_part_str' not available — skipping."
    puts "      (Install Digilent board files to enable; not required for build.)"
}

# ----------------------------------------------------------------------------
# Expand the top-level filelist into a flat list of Verilog sources.
# ----------------------------------------------------------------------------
# Shared filelist expander (tooling TASK-019): make/tcl/filelist_utils.tcl.
# REPO_ROOT comes from the Makefile; the git fallback lets the script run by hand.
set rds_root [expr {[info exists ::env(REPO_ROOT)] ? $::env(REPO_ROOT) : [string trim [exec git -C $script_dir rev-parse --show-toplevel]]}]
source "$rds_root/make/tcl/filelist_utils.tcl"

# The Makefile already names this build's filelist; take it from the
# environment so the two cannot drift, and fall back for direct invocation.
set top_filelist [expr {[info exists ::env(FPGA_FILELIST)] \
                        ? [file normalize $::env(FPGA_FILELIST)] \
                        : "$build_root/rtl/filelists/ddr2_char_harness.f"}]
puts "\nExpanding filelist: $top_filelist"
if {![file exists $top_filelist]} {
    puts stderr "ERROR: filelist not found: $top_filelist"
    puts stderr "Run via 'make project' / 'make bitstream' (it exports FPGA_FILELIST)."
    exit 1
}
lassign [filelist::flatten $top_filelist] sv_sources incdirs defines

puts "  [llength $sv_sources] source file(s)"
puts "  [llength $incdirs] include directory(ies)"
puts "  [llength $defines] macro define(s)"

# Filter out verilator-only stubs (BUFG pass-through etc). Vivado uses the
# real Xilinx primitives; the stub is guarded by `ifdef VERILATOR` but we
# also drop the file from the fileset so Vivado never sees the empty
# module declaration.
set filtered {}
foreach src $sv_sources {
    if {[string match "*verilator_xilinx_stubs.sv" $src]} { continue }
    # a7ddrphy_stub.sv is the sim-only black-box declaration. Vivado needs
    # the REAL LiteDRAM-generated body (OSERDESE2/ISERDESE2/IDELAYE2 stack).
    # Drop the stub and substitute a7ddrphy_generated.v below.
    if {[string match "*a7ddrphy_stub.sv" $src]} { continue }
    lappend filtered $src
}
# Real generated PHY (regenerate via bin/elaborate_a7ddrphy.py; see
# bin/README_a7ddrphy.md). Same module name `a7ddrphy` as the stub.
set a7ddrphy_gen "$build_root/rtl-vivado/a7ddrphy/a7ddrphy_generated.v"
if {![file exists $a7ddrphy_gen]} {
    puts stderr "ERROR: generated a7ddrphy not found: $a7ddrphy_gen"
    puts stderr "Generate it first (bin/README_a7ddrphy.md)."
    exit 1
}
lappend filtered $a7ddrphy_gen
set sv_sources $filtered

# ----------------------------------------------------------------------------
# Add sources / set top
# ----------------------------------------------------------------------------
set src_fs [get_filesets sources_1]
foreach src $sv_sources {
    if {![file exists $src]} {
        puts stderr "ERROR: source not found: $src"
        exit 1
    }
}
add_files -norecurse -fileset $src_fs $sv_sources

foreach src [get_files -of_objects $src_fs -filter {FILE_TYPE == "Verilog"}] {
    if {[string match *.sv $src] || [string match *.svh $src]} {
        set_property FILE_TYPE SystemVerilog $src
    }
}

set_property include_dirs $incdirs $src_fs
if {[llength $defines] > 0} {
    set_property verilog_define $defines $src_fs
}

# Use the async-reset variant of the reset macros — the harness has an
# async-reset synchroniser at the boundary and the internal flops all use
# FDCE/FDPE. Matches the +define+USE_ASYNC_RESET the verilator lint uses.
set current_defines [get_property verilog_define $src_fs]
lappend current_defines "USE_ASYNC_RESET"
# DDR2_CHAR_SYNTH selects the real MMCME2_BASE / BUFG / IDELAYCTRL clocking
# in ddr2_char_top (sim path aliases all clocks to CLK100MHZ instead).
lappend current_defines "DDR2_CHAR_SYNTH"
# Per-frequency profile: selects the MMCM + FPGA_CLK_HZ profile in
# ddr2_char_top.sv. 75 MHz / DDR2-300 is THE BOARD'S DESIGN POINT -- it is what
# board_ddr2_300 in dv/tbclasses/pumice_dram_configs.py carries, what the CSR
# reset-parity manifest declares, what every timing CSR reset is derived for,
# and what the whole characterization campaign runs at.
#
# IT NOW DEFAULTS ON. It used to default OFF, so a plain `make bitstream` built
# the 66.67 MHz profile: a board that comes up, passes init, passes write_read
# with mismatched=0, and is not the design point. On 2026-09-28 two bitstreams
# were built and programmed that way, board results were taken from them, and
# WNS was compared across frequencies and read as a design result (+0.392 ns
# against a 75 MHz baseline of +0.003 ns -- the difference was the slower clock).
# The only visible sign was one field of one log line, 200 lines into a board
# run. A board build defaulting to a frequency the board does not ship is a
# trap, not a preference (pumice ISSUE-017).
#
# The 66.67 MHz profile is still reachable, but you have to ask for it:
#     PUMICE_SYS_75=0 make bitstream
set _sys75 1
if {[info exists ::env(PUMICE_SYS_75)] && $::env(PUMICE_SYS_75) ne ""} {
    set _sys75 [expr {$::env(PUMICE_SYS_75) ne "0"}]
}
# PUMICE_SYS_100=1: the 100 MHz / DDR2-400 TIMING profile (recovery Phase 3).
# Not a board point (no calibration tuple, CSR derivation is for 75 MHz); it
# exists to measure the scheduler against the 100 MHz target. Wins over SYS_75.
set _sys100 0
if {[info exists ::env(PUMICE_SYS_100)] && $::env(PUMICE_SYS_100) ne ""} {
    set _sys100 [expr {$::env(PUMICE_SYS_100) ne "0"}]
}
# PUMICE_SYS_50=1: the 50 MHz / DDR2-200 bring-up profile (Micro Architect, 2026-10-25,
# while the 75 MHz route-dominated miss is cleaned up). DRAM CK 100 MHz is below
# the JEDEC DDR2 minimum; a bring-up point, not a design point. SYS_100 wins.
set _sys50 0
if {[info exists ::env(PUMICE_SYS_50)] && $::env(PUMICE_SYS_50) ne ""} {
    set _sys50 [expr {$::env(PUMICE_SYS_50) ne "0"}]
}
if {$_sys100} {
    lappend current_defines "PUMICE_SYS_100"
    set _freq_note "100.00 MHz (PUMICE_SYS_100 -- TIMING build, not a board point)"
} elseif {$_sys50} {
    lappend current_defines "PUMICE_SYS_50"
    set _freq_note "50.00 MHz (PUMICE_SYS_50 -- bring-up point, DDR2 CK 100 MHz below JEDEC min)"
} elseif {$_sys75} {
    lappend current_defines "PUMICE_SYS_75"
    set _freq_note "75.00 MHz (PUMICE_SYS_75 -- the board design point)"
} else {
    set _freq_note "66.67 MHz (PUMICE_SYS_75=0 -- NOT the board design point)"
}
# PUMICE_SCHED_CORE=0|1: pumice pick core for A/B timing builds. Unset, the
# top binds SCHED_CORE 1 = BANK_PICK on the head-record CAM store (lagged
# records; ddr2_char_top.sv; Micro Architect 2026-12-08); 0 = the per-entry
# FR-FCFS arbiter on the pooled CAM store (pumice's default 2026-10-22 .. 12-08).
if {[info exists ::env(PUMICE_SCHED_CORE)] && $::env(PUMICE_SCHED_CORE) ne ""} {
    lappend current_defines "PUMICE_SCHED_CORE=$::env(PUMICE_SCHED_CORE)"
    set _freq_note "$_freq_note, SCHED_CORE=$::env(PUMICE_SCHED_CORE)"
} else {
    set _freq_note "$_freq_note, SCHED_CORE=1 (BANK_PICK on the head-record CAM store, lagged: the top's default)"
}
# PUMICE_HEAD_REC=1: the head-record CAM store configuration (pumice TASK-063;
# pumice_core HEAD_REC_STORE: BANK_PICK forced, per-bank records, the CAM
# lookups, the SCHED_BANK_CNT_* CSRs). Since 2026-12-08 the store is the
# default (it follows SCHED_CORE, lagged records), so this only forces it.
# PUMICE_CAM_LOOKUP=<mask> overrides the lookup mask (0 = the store without
# lookups); PUMICE_BANK_CAM_DEPTH=<n> puts it on the per-bank CAM store
# (memory-controllers MC-034); PUMICE_HEAD_REC_EXACT=1 builds the exact records
# (the fire -> pop -> record cone; misses 75 MHz).
if {[info exists ::env(PUMICE_HEAD_REC)] && $::env(PUMICE_HEAD_REC) ne "" && $::env(PUMICE_HEAD_REC) ne "0"} {
    lappend current_defines "PUMICE_HEAD_REC"
    set _freq_note "$_freq_note, HEAD-RECORD CAM STORE (BANK_PICK)"
}
foreach knob {PUMICE_CAM_LOOKUP PUMICE_BANK_CAM_DEPTH PUMICE_HEAD_REC_EXACT PUMICE_RD_PER_ID} {
    if {[info exists ::env($knob)] && $::env($knob) ne ""} {
        lappend current_defines "$knob=$::env($knob)"
        set _freq_note "$_freq_note, $knob=$::env($knob)"
    }
}
# PUMICE_DUAL_ISSUE: pumice's scheduler row lane (TASK-047). BUILT BY DEFAULT
# since 2026-11-27 (the FPGA SKU; the host sets SCHED_POLICY.dual_issue and
# DFI_PHASE.row_phase 1 unless TEST_DUAL_ISSUE=0). PUMICE_DUAL_ISSUE=0 builds
# the lane out (bit-identical to the pre-TASK-047 arbiter) for a control build.
if {[info exists ::env(PUMICE_DUAL_ISSUE)] && $::env(PUMICE_DUAL_ISSUE) ne ""} {
    lappend current_defines "PUMICE_DUAL_ISSUE=$::env(PUMICE_DUAL_ISSUE)"
    if {$::env(PUMICE_DUAL_ISSUE) eq "0"} {
        set _freq_note "$_freq_note, DUAL_ISSUE row lane BUILT OUT (control build)"
    }
}
# PUMICE_FPGA_SKU=1: build the board without the write/read combiners, the
# snarf forward and the narrow pack (memory-controllers MC-006, ISSUE-001
# rows 3, 9, 12). Unset, the research configuration builds.
# THE FPGA SKU IS THE CONFIGURATION (Micro Architect, 2026-11-08). The RTL defaults are
# the SKU; PUMICE_RESEARCH_CFG=1 builds the research configuration (combiners,
# snarf, narrow pack, runtime pick modes on). PUMICE_FPGA_SKU is accepted for
# old scripts and does nothing.
if {[info exists ::env(PUMICE_RESEARCH_CFG)] && $::env(PUMICE_RESEARCH_CFG) ne "" && $::env(PUMICE_RESEARCH_CFG) ne "0"} {
    lappend current_defines "PUMICE_RESEARCH_CFG"
    puts "verilog_define: PUMICE_RESEARCH_CFG (research configuration; the default is the FPGA SKU)"
}
if {[info exists ::env(PUMICE_FPGA_SKU)] && $::env(PUMICE_FPGA_SKU) ne ""} {
    puts "PUMICE_FPGA_SKU is the default since 2026-11-08; the env knob does nothing"
}
# Say it loudly and unconditionally. "Which clock is this .bit" must never be
# inferred from a board log two hundred lines in.
puts "=============================================================="
puts "  FREQUENCY PROFILE: $_freq_note"
puts "=============================================================="
# Reader debug stream: env PUMICE_RD_DBG_FIFO=<depth> builds the per-beat
# actual/expected/mismatch stream out of read generator 0. Default (unset) = 0,
# not built, because it costs a FIFO plus two AXI-data-wide buses and nothing
# reads it on a production bitstream.
#
# It exists for the ILA build. rd_dbg_mismatch pulses on the exact beat whose
# data did not match, which is the only thing that can TRIGGER on the
# pumice BUG-014 (was PUMICE-037) corruption as it happens; a free-running capture would be a
# lottery and would not say WHICH address lost.
if {[info exists ::env(PUMICE_RD_DBG_FIFO)] && $::env(PUMICE_RD_DBG_FIFO) ne "" && $::env(PUMICE_RD_DBG_FIFO) ne "0"} {
    lappend current_defines "PUMICE_RD_DBG_FIFO=$::env(PUMICE_RD_DBG_FIFO)"
    puts "verilog_define: PUMICE_RD_DBG_FIFO=$::env(PUMICE_RD_DBG_FIFO) (reader debug stream built)"
}
# Scheduling tier: env PUMICE_ENHANCED=1 compiles the arbiter's ORDER_MODE
# overlays (in_order / age_threshold, SCHED_POLICY.order_mode). Default off:
# the overlays add the cross-CAM global-oldest compare to the pick cone, so
# they are a timing-gated opt-in (see pumice_cmd_arbiter.sv).
if {[info exists ::env(PUMICE_ENHANCED)] && $::env(PUMICE_ENHANCED) ne "" && $::env(PUMICE_ENHANCED) ne "0"} {
    lappend current_defines "PUMICE_ENHANCED"
    puts "verilog_define: PUMICE_ENHANCED (order-mode overlays built)"
}
# Scheduler tier: env PUMICE_BANK_SCHED=1 selects the two-stage bank-partitioned
# scheduler in place of the flat FR-FCFS arbiter (timing-gated opt-in).
if {[info exists ::env(PUMICE_BANK_SCHED)] && $::env(PUMICE_BANK_SCHED) ne "" && $::env(PUMICE_BANK_SCHED) ne "0"} {
    lappend current_defines "PUMICE_BANK_SCHED"
    puts "verilog_define: PUMICE_BANK_SCHED (two-stage bank scheduler)"
}
# Reads in flight: env PUMICE_RD_RET_DEPTH=<n> sizes pumice's read return (bursts in flight).
# The sustained read rate is bounded by depth / (issue -> R drain), so
# on this board's PHY read latency it is a direct bandwidth knob and worth
# sweeping. Value form, not a bare flag.
if {[info exists ::env(PUMICE_RD_RET_DEPTH)] && $::env(PUMICE_RD_RET_DEPTH) ne ""} {
    lappend current_defines "PUMICE_RD_RET_DEPTH=$::env(PUMICE_RD_RET_DEPTH)"
    puts "verilog_define: PUMICE_RD_RET_DEPTH=$::env(PUMICE_RD_RET_DEPTH) (reads in flight)"
}
# memory-controllers MC-044: env PUMICE_DRAM_BL=8 builds the BL8 gate geometry
# (one DRAM burst = 2 AXI beats; the SKU is BL4), and PUMICE_AGG_DEPTH=<n>
# builds the aggregation CAM with n entries per direction (0 / unset = not
# built, the SKU). Value forms. The host reads both back from the bitstream.
if {[info exists ::env(PUMICE_DRAM_BL)] && $::env(PUMICE_DRAM_BL) ne ""} {
    lappend current_defines "PUMICE_DRAM_BL=$::env(PUMICE_DRAM_BL)"
    puts "verilog_define: PUMICE_DRAM_BL=$::env(PUMICE_DRAM_BL) (DDR2 burst length)"
}
if {[info exists ::env(PUMICE_AGG_DEPTH)] && $::env(PUMICE_AGG_DEPTH) ne ""} {
    lappend current_defines "PUMICE_AGG_DEPTH=$::env(PUMICE_AGG_DEPTH)"
    puts "verilog_define: PUMICE_AGG_DEPTH=$::env(PUMICE_AGG_DEPTH) (aggregation CAM entries)"
}
# memory-controllers MC-048: env PUMICE_RD_ISS_PIPE=1 builds the registered read
# head-record lookup (unset / 0 = the c31 controller)
if {[info exists ::env(PUMICE_RD_ISS_PIPE)] && $::env(PUMICE_RD_ISS_PIPE) ne ""} {
    lappend current_defines "PUMICE_RD_ISS_PIPE=$::env(PUMICE_RD_ISS_PIPE)"
    puts "verilog_define: PUMICE_RD_ISS_PIPE=$::env(PUMICE_RD_ISS_PIPE) (registered read issue)"
}
# Injectors per direction: env CHAR_NUM_GEN=<n> (4 = the shipped build, 8 =
# the Micro Architect's load point; eight is 91 percent of the part and misses 75 MHz,
# pumice TASK-043 / TASK-049). Value form, not a bare flag.
if {[info exists ::env(CHAR_NUM_GEN)] && $::env(CHAR_NUM_GEN) ne ""} {
    lappend current_defines "CHAR_NUM_GEN=$::env(CHAR_NUM_GEN)"
    puts "verilog_define: CHAR_NUM_GEN=$::env(CHAR_NUM_GEN) (injectors per direction)"
}
# granite storage / timing knobs (report 5.10): GRANITE_FIXED_TIMINGS=1 builds
# the T_* constants in place of the TIMINGS CSRs; GRANITE_NUM_ENTRIES and
# GRANITE_BANK_FIFO_DEPTH size the FIFO store; GRANITE_HEAD2_EN=0 is the
# one-record-per-bank variant. Unset = the shipped build.
foreach knob {GRANITE_FIXED_TIMINGS GRANITE_STORE_BACKEND GRANITE_NUM_ENTRIES GRANITE_BANK_FIFO_DEPTH GRANITE_HEAD2_EN GRANITE_DFI_CDC_EN GRANITE_HAS_SNARF GRANITE_INTAKE_FIFO_DEPTH GRANITE_AXI_SKID_DEPTH GRANITE_SHARED_ADDR_MAP GRANITE_HAS_PAGE_POLICY GRANITE_DFI_CMD_FIFO_DEPTH GRANITE_DFI_WD_FIFO_DEPTH GRANITE_DFI_RD_FIFO_DEPTH GRANITE_BANK_TW GRANITE_BANK_CAP_MIXED GRANITE_HAS_AGE GRANITE_PP_TIMEOUT_CLOSE} {
    if {[info exists ::env($knob)] && $::env($knob) ne ""} {
        lappend current_defines "$knob=$::env($knob)"
        puts "verilog_define: $knob=$::env($knob)"
    }
}
set_property verilog_define $current_defines $src_fs

set top_name ddr2_char_top
puts "Setting top module: $top_name"
set_property top $top_name $src_fs
update_compile_order -fileset sources_1

# ----------------------------------------------------------------------------
# Constraints
# ----------------------------------------------------------------------------
set cf [get_filesets constrs_1]
add_files -norecurse -fileset $cf \
    "$project_root/constraints/ddr2_char_top.xdc"
# Pumice harness only: area-optimized synthesis of the non-controller harness
# blocks (MC-044). Synthesis-only; see the file's header. Other targets that
# share this script (granite) are not touched.
if {[file tail $top_filelist] eq "ddr2_char_harness.f"} {
    set _area_xdc "$project_root/constraints/ddr2_char_harness_area.xdc"
    add_files -norecurse -fileset $cf $_area_xdc
    set_property USED_IN_IMPLEMENTATION false [get_files $_area_xdc]
    puts "Harness area XDC: $_area_xdc (synthesis only)"
}

# ----------------------------------------------------------------------------
# Synthesis / implementation strategy
#
# Start with the same strategy stream_characterization ended up needing to
# close 100 MHz on the -1 speed grade. Cheap insurance: if we close with
# margin to spare on default, we can dial back later; if we need more
# headroom, we already have the levers pulled.
# ----------------------------------------------------------------------------
set synth_run [get_runs synth_1]
set_property strategy "Vivado Synthesis Defaults" $synth_run

set impl_run [get_runs impl_1]
set_property strategy "Performance_Explore" $impl_run
set_property steps.phys_opt_design.is_enabled true $impl_run

puts "\nProject created: $project_root/$project_dir/${project_name}.xpr"
puts "Next:  source $script_dir/build_all.tcl"

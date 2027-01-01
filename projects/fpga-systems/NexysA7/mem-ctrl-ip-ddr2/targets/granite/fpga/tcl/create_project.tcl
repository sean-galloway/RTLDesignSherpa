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
# GRANITE_DFI4=1 / GRANITE_DFI4_100=1 (env): the four-phase netlist
# (nphases=4, sys4x clocks) and the matching define; the harness then runs
# DFI 1:4 with BL8 (granite TASK-003 item 6).
set a7ddrphy_gen "$build_root/rtl-vivado/a7ddrphy/a7ddrphy_generated.v"
set _dfi4 ""
if {[info exists ::env(GRANITE_DFI4_100)] && $::env(GRANITE_DFI4_100) ne "" && $::env(GRANITE_DFI4_100) ne "0"} {
    set a7ddrphy_gen "$build_root/rtl-vivado/a7ddrphy/a7ddrphy_nph4_100_generated.v"
    set _dfi4 "GRANITE_DFI4_100"
} elseif {[info exists ::env(GRANITE_DFI4)] && $::env(GRANITE_DFI4) ne "" && $::env(GRANITE_DFI4) ne "0"} {
    set a7ddrphy_gen "$build_root/rtl-vivado/a7ddrphy/a7ddrphy_nph4_75_generated.v"
    set _dfi4 "GRANITE_DFI4"
}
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
# granite storage / timing knobs (mem-ctrl recovery Phase 3 report 5.10 / 5.11):
# GRANITE_FIXED_TIMINGS is handled after the clock profile below;
# GRANITE_NUM_ENTRIES and GRANITE_BANK_FIFO_DEPTH size the FIFO store; GRANITE_DIR_BATCH_MAX
# is the pick core's direction batch cap (memory-controllers MC-017; package 255);
# GRANITE_HEAD2_EN=0 is the one-record-per-bank variant. Unset =
# the shipped build. (The 2026-10-23 B/C builds set these in the environment
# before this block existed and came out byte-identical to the default.)
# THE FPGA SKU IS THE CONFIGURATION (Micro Architect, 2026-11-08). The RTL defaults are
# the SKU (store combiner and narrow pack off); GRANITE_RESEARCH_CFG=1 builds
# the research configuration with both on. GRANITE_FPGA_SKU is accepted for
# old scripts and does nothing.
if {[info exists ::env(GRANITE_RESEARCH_CFG)] && $::env(GRANITE_RESEARCH_CFG) ne "" && $::env(GRANITE_RESEARCH_CFG) ne "0"} {
    lappend current_defines "GRANITE_RESEARCH_CFG"
    puts "verilog_define: GRANITE_RESEARCH_CFG (research configuration; the default is the FPGA SKU)"
}
if {[info exists ::env(GRANITE_FPGA_SKU)] && $::env(GRANITE_FPGA_SKU) ne ""} {
    puts "GRANITE_FPGA_SKU is the default since 2026-11-08; the env knob does nothing"
}
foreach knob {GRANITE_STORE_BACKEND GRANITE_STORE_QUEUES GRANITE_NUM_ENTRIES GRANITE_DIR_BATCH_MAX GRANITE_BANK_FIFO_DEPTH GRANITE_HEAD2_EN GRANITE_DFI_CDC_EN GRANITE_HAS_SNARF GRANITE_INTAKE_FIFO_DEPTH GRANITE_AXI_SKID_DEPTH GRANITE_SHARED_ADDR_MAP GRANITE_HAS_PAGE_POLICY GRANITE_DFI_CMD_FIFO_DEPTH GRANITE_DFI_WD_FIFO_DEPTH GRANITE_DFI_RD_FIFO_DEPTH GRANITE_BANK_TW GRANITE_BANK_CAP_MIXED GRANITE_HAS_AGE GRANITE_PP_TIMEOUT_CLOSE GRANITE_STORE_MERGE_EN GRANITE_HAS_MON GRANITE_RD_RET_DEPTH} {
    if {[info exists ::env($knob)] && $::env($knob) ne ""} {
        lappend current_defines "$knob=$::env($knob)"
        puts "verilog_define: $knob=$::env($knob)"
    }
}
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
if {$_sys75} {
    lappend current_defines "PUMICE_SYS_75"
    set _freq_note "75.00 MHz (PUMICE_SYS_75 -- the board design point)"
} else {
    set _freq_note "66.67 MHz (PUMICE_SYS_75=0 -- NOT the board design point)"
}
# Granite 100 MHz profile: env GRANITE_SYS_100=1 builds the
# 100 MHz sys / 200 MHz sys2x (DDR2-400) MMCM profile in granite_char_top.sv. Default
# off -- 75 MHz is the characterization design point. The loud banner below
# prints which profile the .bit actually carries.
if {[info exists ::env(GRANITE_SYS_100)] && $::env(GRANITE_SYS_100) ne "" && $::env(GRANITE_SYS_100) ne "0"} {
    lappend current_defines "GRANITE_SYS_100"
    set _freq_note "100.00 MHz (GRANITE_SYS_100 -- granite timing-push profile)"
    puts "verilog_define: GRANITE_SYS_100 (100 MHz sys profile)"
}
# GRANITE_DUAL_ISSUE: the pick core's row lane (memory-controllers MC-014): a
# second, row-only command slot beside the column on the DFI word. The runtime
# enable is SCHED_POLICY.dual_issue with DFI_PHASE.row_phase off both column
# phases; the host sets both for granite by default (TEST_DUAL_ISSUE=0 opts
# out). BUILT BY DEFAULT since 2026-11-16 (THE FPGA SKU IS THE CONFIGURATION:
# the sys100 point with the lane and the 16-entry pool is the measured one,
# MC-014 / MC-015 / MC-017). GRANITE_DUAL_ISSUE=0 builds the lane out
# (bit-identical to the pre-MC-014 pick core) for a control build.
if {[info exists ::env(GRANITE_DUAL_ISSUE)] && $::env(GRANITE_DUAL_ISSUE) ne ""} {
    lappend current_defines "GRANITE_DUAL_ISSUE=$::env(GRANITE_DUAL_ISSUE)"
    if {$::env(GRANITE_DUAL_ISSUE) eq "0"} {
        set _freq_note "$_freq_note, DUAL_ISSUE row lane BUILT OUT (control build)"
    }
    puts "verilog_define: GRANITE_DUAL_ISSUE=$::env(GRANITE_DUAL_ISSUE) (0 = row lane built out; unset = built, the FPGA SKU)"
}
if {$_dfi4 ne ""} {
    lappend current_defines $_dfi4
    if {$_dfi4 eq "GRANITE_DFI4_100"} {
        set _freq_note "100.00 MHz, DFI 1:4, BL8, CK 400 MHz = DDR2-800 (GRANITE_DFI4_100)"
    } else {
        set _freq_note "75.00 MHz, DFI 1:4, BL8, CK 300 MHz = DDR2-600 (GRANITE_DFI4)"
    }
    puts "verilog_define: $_dfi4 (four-phase a7ddrphy: $a7ddrphy_gen)"
}
# PUMICE_SYS_75=0 means 66.67 MHz; granite_char_top selects it on its own define.
if {!$_sys75 && $_dfi4 eq "" && [lsearch -exact $current_defines "GRANITE_SYS_100"] < 0} {
    lappend current_defines "GRANITE_SYS_66"
}
# JEDEC timings are constants in the shipped build (Micro Architect, 2026-12-31;
# memory-controllers MC-051), derived for this clock by the host's own function.
# GRANITE_FIXED_TIMINGS=0 builds the runtime registers. The four-phase builds
# have no derived set, so they keep the registers.
set _fixed [expr {$_dfi4 eq ""}]
if {[info exists ::env(GRANITE_FIXED_TIMINGS)] && $::env(GRANITE_FIXED_TIMINGS) ne ""} {
    set _fixed [expr {$::env(GRANITE_FIXED_TIMINGS) ne "0"}]
}
if {$_fixed} {
    if {$_dfi4 ne ""} {
        puts stderr "ERROR: GRANITE_FIXED_TIMINGS=1 has no derived set for the DFI 1:4 builds"
        exit 1
    }
    set _clk_hz 66666667
    if {$_sys75} { set _clk_hz 75000000 }
    if {[lsearch -exact $current_defines "GRANITE_SYS_100"] >= 0} { set _clk_hz 100000000 }
    set _fixed_t [string trim [exec python3 "$::env(REPO_ROOT)/projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/build-perf/host/granite_fixed_timings.py" --clk-hz $_clk_hz]]
    lappend current_defines "GRANITE_FIXED_TIMINGS=1" "GRANITE_FIXED_T=$_fixed_t"
    puts "verilog_define: GRANITE_FIXED_TIMINGS=1 GRANITE_FIXED_T=$_fixed_t (derived for $_clk_hz Hz)"
} else {
    puts "GRANITE_FIXED_TIMINGS=0: runtime TIMINGS registers"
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
# Reads in flight: env PUMICE_RD_RET_DEPTH=<n> sizes pumice_rd_return_ring.
# The sustained read rate is bounded by depth / (ticket alloc -> R drain), so
# on this board's PHY read latency it is a direct bandwidth knob and worth
# sweeping. Value form, not a bare flag.
if {[info exists ::env(PUMICE_RD_RET_DEPTH)] && $::env(PUMICE_RD_RET_DEPTH) ne ""} {
    lappend current_defines "PUMICE_RD_RET_DEPTH=$::env(PUMICE_RD_RET_DEPTH)"
    puts "verilog_define: PUMICE_RD_RET_DEPTH=$::env(PUMICE_RD_RET_DEPTH) (reads in flight)"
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

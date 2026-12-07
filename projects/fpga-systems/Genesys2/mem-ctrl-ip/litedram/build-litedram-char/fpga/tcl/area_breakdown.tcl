#==============================================================================
# area_breakdown.tcl -- where the LiteDRAM core's LUT / FF / BRAM go
#==============================================================================
# litedram_gen emits ONE flat module (plus VexRiscv), so a hierarchical
# utilization report gives the core as one number. This buckets every leaf
# cell under u_litedram by its migen name prefix to separate the controller
# from the SoC around it (the method compare_three_way_2026-12-05.md used on
# the DDR2 core: litedram_core minus VexRiscv minus the PHY cells):
#   phy          main_k7ddrphy_* and the I/O / SERDES / IDELAY primitives
#   cpu          the VexRiscv subtree
#   axi          the AXI frontend (LiteDRAMAXI2Native and its buffers)
#   ctrl         the sdram core: bank machines, multiplexer, refresher, DFII
#   soc          BIOS ROM / SRAM, the CPU's L2 cache, UART, CRG, CSR bus, timer
#   unclassified anything the name rules miss (reported, never dropped)
# Usage: make tcl-area_breakdown (opens the routed checkpoint of impl_1).
#==============================================================================
set script_dir   [file dirname [file normalize [info script]]]
set project_root [expr {[info exists ::env(FPGA_PROJECT_ROOT)] \
                        ? [file normalize $::env(FPGA_PROJECT_ROOT)] \
                        : [file normalize "$script_dir/.."]}]
set dcp [lindex [glob "$project_root/build/vivado_project/*.runs/impl_1/*_routed.dcp"] 0]
open_checkpoint $dcp

# Bucket by the migen name a cell carries (its register or output net),
# memories by the generated array they implement (read off the core's .v).
proc bucket {name ref} {
    if {[string match "u_litedram/VexRiscv*" $name]} { return cpu }
    set n [string range $name [string length "u_litedram/"] end]
    regsub {^FSM_(sequential|onehot)_} $n {} n
    # PHY: I/O, SERDES, delay primitives and the LUTs migen names after them
    if {[regexp {^(ISERDESE2|OSERDESE2|IDELAYE2|ODELAYE2|IOBUF|OBUF|IBUF)} $ref]} { return phy }
    if {[regexp {^(ISERDESE2|OSERDESE2|IDELAYE2|ODELAYE2)} $n] || [regexp {k7ddrphy} $n]} { return phy }
    # AXI frontend: burst2beat, w/r buffers (storage_10 / 13), id / resp FIFOs
    # (11 / 12 / 14), the w/r arbiter
    if {[regexp {^(main_(write|read|aw|ar|w|r|b|wdata|rdata|cmd|user|grant)(_|$)|storage_1[0-4](_|$)|builder_roundrobin0_)} $n]} { return axi }
    # controller: the sdram core (bank machines + cmd buffers storage_2..9,
    # crossbar / bank arbiters, multiplexer, refresher, ZQCS, DFI injector)
    if {[regexp {^(main_litedramcore_sdram_|storage_[2-9](_|$)|builder_(bankmachine|multiplexer|refresher|new_master|roundrobin|litedramcore_sdram))} $n]} { return ctrl }
    if {[regexp {^(rom|sram|tag_mem|data_mem|main_uart|main_rx|main_tx|storage(_1)?(_|$)|main_crg|builder_(interface|csr|rs232|wishbone|count|litedramwishbone2native|grant|slave_sel)|main_litedramcore_)} $n]} { return soc }
    return unclassified
}

set buckets {phy cpu axi ctrl soc unclassified}
array set lut {}; array set ff {}; array set bram {}; array set lutram {}
foreach b $buckets { set lut($b) 0; set ff($b) 0; set bram($b) 0.0; set lutram($b) 0.0 }
foreach c [get_cells -hier -filter {IS_PRIMITIVE && NAME =~ u_litedram/*}] {
    set ref [get_property REF_NAME $c]
    set grp [get_property PRIMITIVE_GROUP $c]
    set b [bucket [get_property NAME $c] $ref]
    switch -- $grp {
        LUT        { incr lut($b) }
        FLOP_LATCH { incr ff($b) }
        DMEM       { set lutram($b) [expr {$lutram($b) + ([string match *32* $ref] ? 0.5 : 1.0)}] }
        BMEM       { set bram($b) [expr {$bram($b) + ([string match RAMB18* $ref] ? 0.5 : 1.0)}] }
    }
}
set out "$project_root/reports/area_breakdown.txt"
set fh [open $out w]
puts $fh "# LUT = LUT cells (a LUT6 site can hold two LUT5 cells, so the sum exceeds"
puts $fh "# report_utilization's site count); LUTRAM in LUT sites; FF exact; RAMB36 equivalents."
puts $fh [format "%-13s %8s %8s %8s %8s" bucket LUTcells LUTRAM FF RAMB36eq]
foreach b $buckets {
    puts $fh [format "%-13s %8d %8.1f %8d %8.1f" $b $lut($b) $lutram($b) $ff($b) $bram($b)]
}
close $fh
puts [exec cat $out]

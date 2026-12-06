##==============================================================================
## Genesys 2 Constraints — reference-cache rig bring-up harness (clone of the jet rig XDC)
##==============================================================================
## Board: Digilent Genesys 2 (Kintex-7 XC7K325T-2FFG900C)
## Top:   ref_genesys2_top  (MMCM: 200 MHz LVDS sysclk -> 60 MHz)
## Host:  single USB-UART link (115200 8N1 via the board's FT232R)
## Pins from the Digilent Genesys-2-Master.xdc (Rev H), matching the proven
## stream_genesys2_top.xdc. Timing exceptions ported from the same file.
##==============================================================================

##==============================================================================
## Primary Clock — 200 MHz LVDS system clock (AD12/AD11)
##==============================================================================
set_property -dict {PACKAGE_PIN AD12 IOSTANDARD LVDS} [get_ports sysclk_p]
set_property -dict {PACKAGE_PIN AD11 IOSTANDARD LVDS} [get_ports sysclk_n]
create_clock -period 5.000 -name sysclk_200 -waveform {0.000 2.500} [get_ports sysclk_p]

##==============================================================================
## Timing budget: the placement spread is paid for in the constraint, not in
## the reading of the report (Micro Architect, 2026-11-08: "the config placement should
## not be a coin flip. We must be able to predict the timing"). The DDR2 boards
## measured a 0.2 ns WNS band across placer runs of one netlist; this rig shows
## the same band (jet bins 10 -> 11, an unchanged write-address cone, landed at
## +0.517 and +0.152). A report is "closed" only when WNS >= 0 UNDER this
## uncertainty; a design that lands at zero here has no margin and the fix is
## structural, not another placement.
##==============================================================================
set_clock_uncertainty -setup 0.200 [get_clocks -of_objects [get_pins u_mmcm/CLKOUT0]]

##==============================================================================
## Shared test memory u_mem (sdpram_slave_axi4_axi4, 512 KB, 128 RAMB36 as
## 32K x 1 cascade pairs) held in one compact BRAM block.
##
## Every address bit, ENB (read_issue) and WEA fans out to all 128 RAMB36.
## Unconstrained, the placer scatters them: one net already spans the whole
## array's bounding box, so a BRAM anywhere inside it costs no wirelength.
## Measured 2026-12-04 (l2g): RAMB36 columns X1..X6, rows 0..44; the address
## nets were 0 logic levels and 8.3-8.4 ns of route, worst slack +0.050
## (Explore) to +0.398 (ExtraTimingOpt), with Vivado's own replicas
## (r_*_addr_reg[*]_rep__2, fo 22) still crossing the die. The ENB and WEA
## nets were the same shape at +0.86 / +1.42 ns.
##
## This box takes the four right-half BRAM columns X3..X6 (grid X 149..217;
## X6 exists only in rows 0..29, X5 has gaps), rows 0..39: 148 RAMB36 sites
## for 128, so the span the fan-out has to cross is fixed by the constraint
## rather than by the placer's seed. Zero RTL change, zero added latency,
## and the memory's other users (amber/jet/onyx pair-rig TBs, the ECC loop
## harnesses) are untouched. The slice range is the same columns so the
## core's address registers, queues and AXI skids sit inside the box beside
## their loads. Not EXCLUDE_PLACEMENT: other logic may still use the free
## slices and sites.
##
## IS_SOFT is set FALSE explicitly: rows 0..35 (133 usable sites) came back
## IS_SOFT=1 and the placer left 8 of the 128 outside the box (rows up to
## 44). Check `report_utilization -pblocks pblock_u_mem` after a build: 128
## RAMB36 Parent, none placed outside.
##==============================================================================
create_pblock pblock_u_mem
add_cells_to_pblock [get_pblocks pblock_u_mem] [get_cells -quiet u_harness/u_mem]
resize_pblock [get_pblocks pblock_u_mem] -add {RAMB36_X3Y0:RAMB36_X6Y39}
resize_pblock [get_pblocks pblock_u_mem] -add {RAMB18_X3Y0:RAMB18_X6Y79}
resize_pblock [get_pblocks pblock_u_mem] -add {SLICE_X100Y0:SLICE_X153Y199}
set_property IS_SOFT FALSE [get_pblocks pblock_u_mem]

##==============================================================================
## CPU reset button (R19, active-low) — asynchronous
##==============================================================================
set_property -dict {PACKAGE_PIN R19 IOSTANDARD LVCMOS33} [get_ports cpu_resetn]
set_false_path -from [get_ports cpu_resetn]

##==============================================================================
## USB-UART. Async at 115.2 kbaud — relaxed timing.
##==============================================================================
set_property -dict {PACKAGE_PIN Y20 IOSTANDARD LVCMOS33} [get_ports uart_tx_in]
set_property -dict {PACKAGE_PIN Y23 IOSTANDARD LVCMOS33} [get_ports uart_rx_out]
set_false_path -from [get_ports uart_tx_in]
set_false_path -to   [get_ports uart_rx_out]

##==============================================================================
## User LEDs (8)
##==============================================================================
set_property -dict {PACKAGE_PIN T28 IOSTANDARD LVCMOS33} [get_ports {led[0]}]
set_property -dict {PACKAGE_PIN V19 IOSTANDARD LVCMOS33} [get_ports {led[1]}]
set_property -dict {PACKAGE_PIN U30 IOSTANDARD LVCMOS33} [get_ports {led[2]}]
set_property -dict {PACKAGE_PIN U29 IOSTANDARD LVCMOS33} [get_ports {led[3]}]
set_property -dict {PACKAGE_PIN V20 IOSTANDARD LVCMOS33} [get_ports {led[4]}]
set_property -dict {PACKAGE_PIN V26 IOSTANDARD LVCMOS33} [get_ports {led[5]}]
set_property -dict {PACKAGE_PIN W24 IOSTANDARD LVCMOS33} [get_ports {led[6]}]
set_property -dict {PACKAGE_PIN W23 IOSTANDARD LVCMOS33} [get_ports {led[7]}]
set_false_path -to [get_ports {led[*]}]

##==============================================================================
## Reset-synchronizer CDC
##==============================================================================
set_false_path -from [get_ports cpu_resetn] \
               -to   [get_pins -hier -filter {NAME =~ r_rst_meta_reg/D}]
set_false_path -from [get_pins -hier -filter {NAME =~ r_rst_sync_reg/C}]

##==============================================================================
## Configuration / Bitstream
##==============================================================================
set_property CONFIG_VOLTAGE 3.3 [current_design]
set_property CFGBVS VCCO [current_design]
set_property BITSTREAM.GENERAL.COMPRESS TRUE [current_design]

## basalt's observer configuration (harness CSR L2_MON_CTRL / L2_MON_MASK,
## and the address window ONYX_MON_WIN_LOW / HIGH it shares with onyx),
## written by the host while the rig is idle: config registers are false
## paths, never registered around in RTL. L2_MON_* drive logic in SEL 6
## only (elsewhere the cells are trimmed and the -quiet query is empty).
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_harness_csr/r_l2_mon_ctrl_reg* || NAME =~ *u_harness_csr/r_l2_mon_mask_reg* || NAME =~ *u_harness_csr/r_onyx_mon_win_lo_reg* || NAME =~ *u_harness_csr/r_onyx_mon_win_hi_reg*}]

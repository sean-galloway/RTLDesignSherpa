##==============================================================================
## Nexys A7-100T Constraints -- DDR2/LPDDR2 Characterization Harness
##==============================================================================
## Board: Digilent Nexys A7-100T (xc7a100tcsg324-1)
## Top:   ddr2_char_top
## Pin table sources:
##   * Board pins (clock, UART, LEDs, 7-seg, buttons): Digilent Nexys A7
##     master XDC, mirrored from stream_characterization/flows-stream-bridge/
##     constraints/stream_char_top.xdc (which was cross-checked against the
##     Digilent master).
##   * DDR2 pins: sourced from LiteX-Boards' digilent_nexys_a7.py
##     (github.com/litex-hub/litex-boards/blob/master/litex_boards/
##      platforms/digilent_nexys_a7.py) which is in turn derived from the
##     Digilent Nexys A7 schematic. Cross-check against the schematic
##     before shipping a bitstream to the board.
##==============================================================================

##==============================================================================
## Primary Clock
##==============================================================================
## 100 MHz oscillator on E3
set_property -dict {PACKAGE_PIN E3 IOSTANDARD LVCMOS33} [get_ports CLK100MHZ]
create_clock -period 10.000 -name sys_clk_pin -waveform {0.000 5.000} -add [get_ports CLK100MHZ]

##==============================================================================
## Reset Button (BTNC / CPU_RESETN at C12)
##==============================================================================
set_property -dict {PACKAGE_PIN C12 IOSTANDARD LVCMOS33} [get_ports CPU_RESETN]

set_input_delay -clock [get_clocks sys_clk_pin] 0.000 [get_ports CPU_RESETN]
set_false_path -from [get_ports CPU_RESETN] -to [get_clocks sys_clk_pin]

##==============================================================================
## USB UART (FTDI FT2232HQ)
##==============================================================================
set_property -dict {PACKAGE_PIN C4 IOSTANDARD LVCMOS33} [get_ports UART_TXD_IN]
set_property -dict {PACKAGE_PIN D4 IOSTANDARD LVCMOS33} [get_ports UART_RXD_OUT]

## UART is async serial — no meaningful I/O timing. Clock-agnostic false_paths
## (the FFs now run on the MMCM-generated sys clock, not sys_clk_pin directly,
## so the old clock-keyed false_paths no longer matched → spurious violations).
set_false_path -from [get_ports UART_TXD_IN]
set_false_path -to   [get_ports UART_RXD_OUT]

##==============================================================================
## LEDs (16 user LEDs)
##==============================================================================
set_property -dict {PACKAGE_PIN H17 IOSTANDARD LVCMOS33} [get_ports {LED[0]}]
set_property -dict {PACKAGE_PIN K15 IOSTANDARD LVCMOS33} [get_ports {LED[1]}]
set_property -dict {PACKAGE_PIN J13 IOSTANDARD LVCMOS33} [get_ports {LED[2]}]
set_property -dict {PACKAGE_PIN N14 IOSTANDARD LVCMOS33} [get_ports {LED[3]}]
set_property -dict {PACKAGE_PIN R18 IOSTANDARD LVCMOS33} [get_ports {LED[4]}]
set_property -dict {PACKAGE_PIN V17 IOSTANDARD LVCMOS33} [get_ports {LED[5]}]
set_property -dict {PACKAGE_PIN U17 IOSTANDARD LVCMOS33} [get_ports {LED[6]}]
set_property -dict {PACKAGE_PIN U16 IOSTANDARD LVCMOS33} [get_ports {LED[7]}]
set_property -dict {PACKAGE_PIN V16 IOSTANDARD LVCMOS33} [get_ports {LED[8]}]
set_property -dict {PACKAGE_PIN T15 IOSTANDARD LVCMOS33} [get_ports {LED[9]}]
set_property -dict {PACKAGE_PIN U14 IOSTANDARD LVCMOS33} [get_ports {LED[10]}]
set_property -dict {PACKAGE_PIN T16 IOSTANDARD LVCMOS33} [get_ports {LED[11]}]
set_property -dict {PACKAGE_PIN V15 IOSTANDARD LVCMOS33} [get_ports {LED[12]}]
set_property -dict {PACKAGE_PIN V14 IOSTANDARD LVCMOS33} [get_ports {LED[13]}]
set_property -dict {PACKAGE_PIN V12 IOSTANDARD LVCMOS33} [get_ports {LED[14]}]
set_property -dict {PACKAGE_PIN V11 IOSTANDARD LVCMOS33} [get_ports {LED[15]}]

set_output_delay -clock [get_clocks sys_clk_pin] 0.000 [get_ports {LED[*]}]

##==============================================================================
## 7-segment displays (8 multiplexed digits; harness scans low 4)
##==============================================================================
set_property -dict {PACKAGE_PIN T10 IOSTANDARD LVCMOS33} [get_ports CA]
set_property -dict {PACKAGE_PIN R10 IOSTANDARD LVCMOS33} [get_ports CB]
set_property -dict {PACKAGE_PIN K16 IOSTANDARD LVCMOS33} [get_ports CC]
set_property -dict {PACKAGE_PIN K13 IOSTANDARD LVCMOS33} [get_ports CD]
set_property -dict {PACKAGE_PIN P15 IOSTANDARD LVCMOS33} [get_ports CE]
set_property -dict {PACKAGE_PIN T11 IOSTANDARD LVCMOS33} [get_ports CF]
set_property -dict {PACKAGE_PIN L18 IOSTANDARD LVCMOS33} [get_ports CG]
set_property -dict {PACKAGE_PIN H15 IOSTANDARD LVCMOS33} [get_ports DP]

set_property -dict {PACKAGE_PIN J17 IOSTANDARD LVCMOS33} [get_ports {AN[0]}]
set_property -dict {PACKAGE_PIN J18 IOSTANDARD LVCMOS33} [get_ports {AN[1]}]
set_property -dict {PACKAGE_PIN T9  IOSTANDARD LVCMOS33} [get_ports {AN[2]}]
set_property -dict {PACKAGE_PIN J14 IOSTANDARD LVCMOS33} [get_ports {AN[3]}]
set_property -dict {PACKAGE_PIN P14 IOSTANDARD LVCMOS33} [get_ports {AN[4]}]
set_property -dict {PACKAGE_PIN T14 IOSTANDARD LVCMOS33} [get_ports {AN[5]}]
set_property -dict {PACKAGE_PIN K2  IOSTANDARD LVCMOS33} [get_ports {AN[6]}]
set_property -dict {PACKAGE_PIN U13 IOSTANDARD LVCMOS33} [get_ports {AN[7]}]

set_false_path -to [get_ports {AN[*] CA CB CC CD CE CF CG DP}]

##==============================================================================
## Reset-synchroniser CDC
##==============================================================================
## Reset-sync flops are (* ASYNC_REG = "TRUE" *) in ddr2_char_top.sv:
##   r_rst_meta (1st stage), r_rst_sync (2nd stage). aresetn = r_rst_sync.
set_false_path -from [get_ports CPU_RESETN] \
               -to   [get_pins -hier -filter {NAME =~ r_rst_meta_reg/D}]
set_false_path -from [get_pins -hier -filter {NAME =~ r_rst_sync_reg/C}]

##==============================================================================
## LED status driver -- slow clock domain + CDC handshake
##==============================================================================
## Mirrors the constraint block from stream_char_top.xdc since the LED
## driver module (led_status_driver.sv) is reused verbatim.
create_generated_clock -name led_slow_clk \
    -source [get_pins -hier -filter \
             {NAME =~ *u_led_status_driver/r_div_count_reg[0]/C}] \
    -divide_by 1000000 \
    [get_pins -hier -filter {NAME =~ *u_led_status_driver/u_slow_bufg/O}]

set_clock_groups -asynchronous \
    -group [get_clocks sys_clk_pin] \
    -group [get_clocks led_slow_clk]

set led_hs_pre {NAME =~ *u_led_status_driver/u_hs/}
set_max_delay -datapath_only \
    -from [get_pins -hier -filter "${led_hs_pre}r_req_tog_reg/C"] \
    -to   [get_pins -hier -filter "${led_hs_pre}r_req_sync_reg[0]/D"] \
    5.000
set_max_delay -datapath_only \
    -from [get_pins -hier -filter "${led_hs_pre}r_ack_tog_reg/C"] \
    -to   [get_pins -hier -filter "${led_hs_pre}r_ack_sync_reg[0]/D"] \
    10.000
set_max_delay -datapath_only \
    -from [get_pins -hier -filter "${led_hs_pre}r_src_data_hold_reg[*]/C"] \
    -to   [get_pins -hier -filter "${led_hs_pre}r_dst_data_reg[*]/D"] \
    5.000

set_false_path -to [get_ports {LED[*]}]

##==============================================================================
## DDR2 SDRAM -- Micron MT47H64M16HR-25E (x16, single-rank, 800 Mbps, 128 MB)
##==============================================================================
## VERIFIED Nexys A7-100T (== Nexys4 DDR) DDR2 pinout, banks 34/35, copied 1:1
## from litex-boards litex_boards/platforms/digilent_nexys4ddr.py ("ddram",0)
## block. SSTL18_II single-ended / DIFF_SSTL18_II differential; dq/dqs
## IN_TERM=UNTUNED_SPLIT_50; SLEW=FAST applied to the whole ddram group below.
##
## HARDWARE-SAFETY: correct for the Nexys A7-100T (xc7a100tcsg324) ONLY. A
## different board/part needs its own pinout -- wrong DDR2 LOCs can short
## SSTL18_II drivers into 3.3 V bank rails. Confirm with `read_xdc` (no pin
## conflicts) BEFORE `make program`.

# Address a[0..12]
set_property -dict {PACKAGE_PIN M4 IOSTANDARD SSTL18_II} [get_ports {ddram_a[0]}]
set_property -dict {PACKAGE_PIN P4 IOSTANDARD SSTL18_II} [get_ports {ddram_a[1]}]
set_property -dict {PACKAGE_PIN M6 IOSTANDARD SSTL18_II} [get_ports {ddram_a[2]}]
set_property -dict {PACKAGE_PIN T1 IOSTANDARD SSTL18_II} [get_ports {ddram_a[3]}]
set_property -dict {PACKAGE_PIN L3 IOSTANDARD SSTL18_II} [get_ports {ddram_a[4]}]
set_property -dict {PACKAGE_PIN P5 IOSTANDARD SSTL18_II} [get_ports {ddram_a[5]}]
set_property -dict {PACKAGE_PIN M2 IOSTANDARD SSTL18_II} [get_ports {ddram_a[6]}]
set_property -dict {PACKAGE_PIN N1 IOSTANDARD SSTL18_II} [get_ports {ddram_a[7]}]
set_property -dict {PACKAGE_PIN L4 IOSTANDARD SSTL18_II} [get_ports {ddram_a[8]}]
set_property -dict {PACKAGE_PIN N5 IOSTANDARD SSTL18_II} [get_ports {ddram_a[9]}]
set_property -dict {PACKAGE_PIN R2 IOSTANDARD SSTL18_II} [get_ports {ddram_a[10]}]
set_property -dict {PACKAGE_PIN K5 IOSTANDARD SSTL18_II} [get_ports {ddram_a[11]}]
set_property -dict {PACKAGE_PIN N6 IOSTANDARD SSTL18_II} [get_ports {ddram_a[12]}]

# Bank ba[0..2]
set_property -dict {PACKAGE_PIN P2 IOSTANDARD SSTL18_II} [get_ports {ddram_ba[0]}]
set_property -dict {PACKAGE_PIN P3 IOSTANDARD SSTL18_II} [get_ports {ddram_ba[1]}]
set_property -dict {PACKAGE_PIN R1 IOSTANDARD SSTL18_II} [get_ports {ddram_ba[2]}]

# Command / control
set_property -dict {PACKAGE_PIN N4 IOSTANDARD SSTL18_II} [get_ports ddram_ras_n]
set_property -dict {PACKAGE_PIN L1 IOSTANDARD SSTL18_II} [get_ports ddram_cas_n]
set_property -dict {PACKAGE_PIN N2 IOSTANDARD SSTL18_II} [get_ports ddram_we_n]
set_property -dict {PACKAGE_PIN K6 IOSTANDARD SSTL18_II} [get_ports ddram_cs_n]
set_property -dict {PACKAGE_PIN M1 IOSTANDARD SSTL18_II} [get_ports ddram_cke]
set_property -dict {PACKAGE_PIN M3 IOSTANDARD SSTL18_II} [get_ports ddram_odt]

# Data mask dm[0..1]
set_property -dict {PACKAGE_PIN T6 IOSTANDARD SSTL18_II} [get_ports {ddram_dm[0]}]
set_property -dict {PACKAGE_PIN U1 IOSTANDARD SSTL18_II} [get_ports {ddram_dm[1]}]

# Data dq[0..15] (IN_TERM=UNTUNED_SPLIT_50)
set_property -dict {PACKAGE_PIN R7 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[0]}]
set_property -dict {PACKAGE_PIN V6 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[1]}]
set_property -dict {PACKAGE_PIN R8 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[2]}]
set_property -dict {PACKAGE_PIN U7 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[3]}]
set_property -dict {PACKAGE_PIN V7 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[4]}]
set_property -dict {PACKAGE_PIN R6 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[5]}]
set_property -dict {PACKAGE_PIN U6 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[6]}]
set_property -dict {PACKAGE_PIN R5 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[7]}]
set_property -dict {PACKAGE_PIN T5 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[8]}]
set_property -dict {PACKAGE_PIN U3 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[9]}]
set_property -dict {PACKAGE_PIN V5 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[10]}]
set_property -dict {PACKAGE_PIN U4 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[11]}]
set_property -dict {PACKAGE_PIN V4 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[12]}]
set_property -dict {PACKAGE_PIN T4 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[13]}]
set_property -dict {PACKAGE_PIN V1 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[14]}]
set_property -dict {PACKAGE_PIN T3 IOSTANDARD SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dq[15]}]

# Strobes dqs_p/dqs_n[0..1] (DIFF_SSTL18_II, IN_TERM=UNTUNED_SPLIT_50)
set_property -dict {PACKAGE_PIN U9 IOSTANDARD DIFF_SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dqs_p[0]}]
set_property -dict {PACKAGE_PIN V9 IOSTANDARD DIFF_SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dqs_n[0]}]
set_property -dict {PACKAGE_PIN U2 IOSTANDARD DIFF_SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dqs_p[1]}]
set_property -dict {PACKAGE_PIN V2 IOSTANDARD DIFF_SSTL18_II IN_TERM UNTUNED_SPLIT_50} [get_ports {ddram_dqs_n[1]}]

# DRAM clock clk_p/clk_n (DIFF_SSTL18_II)
set_property -dict {PACKAGE_PIN L6 IOSTANDARD DIFF_SSTL18_II} [get_ports ddram_clk_p]
set_property -dict {PACKAGE_PIN L5 IOSTANDARD DIFF_SSTL18_II} [get_ports ddram_clk_n]

# SLEW=FAST on the whole DDR2 group.
set_property SLEW FAST [get_ports {ddram_*}]

## Internal VREF for the SSTL18_II banks (Nexys A7 DDR2 uses internal VREF).
set_property INTERNAL_VREF 0.900 [get_iobanks 34]
set_property INTERNAL_VREF 0.900 [get_iobanks 35]

##==============================================================================
## Floorplan -- data_path collation (read + write), DFI_RATE=4
##==============================================================================
## At rate=4 both collation critical paths came out routing-dominated (~67%
## route) because the placer scattered u_data_path across the die (low overall
## utilization = no packing pressure): rd_cl_aligner's r_fifo->r_stage CE and
## wr_beat_sequencer's beat_pull->r_stage_data.
##
## SINGLE pblock on rd_cl_aligner only. Empirically on this part (grid X0/X1 x
## Y0..Y3), this minimal floorplan is the optimum:
##   WNS by config -> rd-only(X0,2rgn): -0.405 | merged data_path(3rgn): -0.966
##                    both same col: -0.809 | rd X0 + wr X1: -0.526
## Adding ANY wr_beat_sequencer pblock made things worse -- it places better
## FREE (next to the axi_intake wbuf it beat-pulls from), and constraining it
## perturbs rd_cl_aligner's placement too. So: pblock rd_cl_aligner (the module
## whose r_fifo->r_stage CE path benefits most from compaction), leave the rest
## of the datapath to the placer. Placement-only (routing free), like
## stream_char's pblock_compressor.
## REMOVED (2026-07-18): this pblock targeted u_data_path/u_rd_cl_aligner — a cell
## that does NOT exist in the rearchitected core (the read aligner is now
## u_core/u_core/u_dfi/u_rd), so it was a NO-OP that only threw a critical
## warning. Timing is now closed by the FREQ DROP (sys 75->66.67 MHz in
## ddr2_char_top.sv, WNS -0.445 -> +0.131) rather than by floorplanning the
## routing-dominated arbiter row-hit->r_bank cone, so no pblock is needed.

## NOTE: a pblock on u_sched+u_ifc (tried CLOCKREGION_X1Y1:X1Y3) made WNS WORSE
## (-30.5 -> -33.0): forcing u_ifc into one column pushed rd_intake and wr_cam
## apart and LENGTHENED the snarf route (rd_intake AR -> wr_cam snarf_q), which
## is the worst path. Left to the placer FREE (consistent with the rd_cl_aligner
## note above: constraining the pumice cone backfires here). The route wall on
## the snarf/scheduler cone needs a pipeline register, not floorplanning.

## CORE Pblock (BRAM-anchored, wr_cam+rd_cam+arbiter into CLOCKREGION_X0Y1:X0Y3)
## was tried 2026-09-04 after the data->BRAM change regressed the w_rd_head_wins
## cross-CAM compare to WNS -4.237. It moved WNS only +0.19 ns (-4.045), route
## still 78%, and split the r_rfc_cnt carry chain across the region -- i.e. the
## SAME result as the pre-BRAM u_ifc attempt below. Floorplanning this cone does
## not work; the 26-level global-age compare needs a PIPELINE REGISTER. Pblock
## removed. See w_rd_head_wins pipelining work.

## A u_arbiter-only compaction Pblock (CLOCKREGION_X1Y1:X1Y2) was tried
## 2026-09-04 to attack the route-dominated intra-arbiter miss (pipelined build
## WNS -0.175). It BACKFIRED: WNS -1.013 (worse), 133 failing endpoints. Even a
## single-module Pblock hurts here -- confining u_arbiter congested the region
## (its own route grew to 12.5ns) AND pushed the CAMs away (u_rd_cam -> 81
## failing endpoints on the lengthened CAM->arbiter feed). So NO floorplanning
## of the scheduler/CAM cone works, single-module included; the levers are
## frequency or further logic-depth reduction. Pblock removed.

## bank_lsb (address-map config CSR) is set once before init and is CONSTANT
## during DRAM traffic, so its combinational fan-out into the address mapper /
## CAMs never needs to meet a per-cycle deadline. Relax paths that START there.
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *field_storage_reg*bank_lsb*}]

## The JEDEC timing CSRs (TIMINGS_*: tRCD, tRP, tRAS, tRC, tWR, tRTP, tRTW, tCCD,
## tFAW, tRRD, tWTR, tREFI, tRFC, CL/CWL) are the same class: the host writes them
## in set_jedec_timings / ControllerConfig.apply with the controller idle, before
## a run, and never during DRAM traffic. Their fan-out into the bank timers, the
## page-policy timer and the pick need not meet a per-cycle deadline. Added
## 2026-10-30 for the 100 MHz merge-default build (granite TASK-003), where
## TIMINGS_RTP_RTW.tRTP -> the bank timers was 9 of the last 24 failing paths.
## Accepted by the Micro Architect 2026-10-31. The contract it relies on: a TIMINGS_*
## write lands only with the controller idle (no queued or in-flight DRAM
## command); a host that retunes timings mid-traffic is outside it.
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *field_storage_reg*TIMINGS_*}]

## The bank timers register the TIMINGS_* derivatives once for every bank
## (mc_bank_timers: r_ld_*, r_*_le1, r_*_la, r_*_w1, r_t_rp_ap_*; MC-007 row 6)
## -- the same static class, one flop downstream of field_storage_reg, under the
## same idle-write contract. Every register directly in u_bank_timers is one of
## them (the per-bank counters live below it in g_bank[*].u_bt and stay timed).
## Added 2026-11-22 (memory-controllers MC-020 decision 2): u_bank_timers/
## r_wr_le1 -> the DFI command FIFO's write enable was the second failing class
## of the ExtraTimingOpt placement (24 of 25 endpoints, 10 levels, 77 % route).
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_sched_plane/u_bank_timers/r_*_reg*}]

## The client hook's configuration (GRANITE_EXT_CLIENT builds only: basalt
## TASK-001 rig (b), projects/fpga-systems/NexysA7/cache-ip/basalt). Its CTRL
## fields l2_en (basalt or the bypass) and cache_ovr_en / cache_ovr (the
## AxCACHE basalt sees) steer the whole engine <-> controller path, and the host
## changes them only with the engines idle and basalt flushed -- the same idle-
## write contract as the registers above. -quiet: no such cells on any other
## granite build. The counter select and the counters stay timed.
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_l2_en_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_cache_ovr_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_cache_ovr_en_reg*}]

## basalt's MonBus observer configuration on the same client (basalt_top
## mon_cfg_*: enables, perf / packet / error masks, the address window). Static
## between runs: the host sets them before a pass starts. The tally's
## clear / freeze and its count / config ports stay timed.
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_enable_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_perf_enable_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_error_enable_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_win_enable_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_perf_mask_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_pkt_mask_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_error_mask_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_win_lo_reg*}]
set_false_path -from [get_cells -quiet -hier -filter {NAME =~ *u_client/r_mon_win_hi_reg*}]

##==============================================================================
## Configuration / Bitstream
##==============================================================================
## ---------------------------------------------------------------------------
## Sys-clock design margin (2026-09-05). A build that just MEETS a constraint
## only proves the tool stopped optimising once slack went non-negative -- it
## does not place for margin. An over-constraint probe (2.5ns uncertainty)
## measured the TRUE worst path at ~12.0-12.15ns across two seeds => Fmax ~82-83
## MHz, i.e. ~+1.2ns of real slack at 75 MHz. To BANK that margin rather than
## ship a knife-edge, hold 1.0ns of setup uncertainty on the sys clock: the tool
## places to ~12.2ns and still reports MET at 75, so the bitstream carries real
## slack against the ~0.5ns placement swing and future harness growth.
# Left DISABLED by default: the un-instrumented design already carries ~+1.2ns raw
# slack at 75, and disabling lets the ILA/debug build (which adds a debug core)
# also close. Re-enable to BANK the extra 1.0ns margin on a shipping perf build.
# set_clock_uncertainty -setup 1.000 [get_clocks -of_objects [get_pins u_mmcm/CLKOUT0]]

set_property CONFIG_VOLTAGE 3.3 [current_design]
set_property CFGBVS VCCO [current_design]
set_property BITSTREAM.GENERAL.COMPRESS TRUE [current_design]
set_property BITSTREAM.CONFIG.CONFIGRATE 33 [current_design]
set_property BITSTREAM.CONFIG.SPI_BUSWIDTH 4 [current_design]


##==============================================================================
## Configuration CSRs are FALSE PATHS (Micro Architect, 2026-11-08: "all of the configs
## to the ddr2 logic are false paths").
##
## The host programs the controller's configuration registers -- JEDEC timings,
## DFI phase and PHY timing, scheduler and page-policy knobs, the address map,
## refresh and calibration intervals, the monitor's thresholds, routes and
## address windows -- before traffic and never during it. Timing their fan-out
## into the controller at the system clock buys nothing and has cost margin
## twice (the tCCD field into the arbiter's column pick, the tRTP field into
## the bank-timer fold at the head of granite's worst paths), and it tempts
## engineering around them in RTL. They are declared false from the PeakRDL
## field storage; the paths stay functionally what they are.
##
## NOT in the list, deliberately: CTRL (init start, soft reset: live pulses),
## CAL_CTRL (calibration kick), MON_CTRL (enables that also clear tables),
## MON_WATERMARK (flush pulses), and every status / statistics register.
## A field that software toggles while traffic runs must be timed.
##==============================================================================
set_false_path -from [get_cells -hierarchical -regexp \
    {.*u_csr/field_storage_reg\[(TIMINGS_[A-Z_0-9]+|DFI_PHASE|PHY_TIMING|SCHED_TUNING|REFRESH_TUNING|ADDR_MAP|INIT_TUNING|INIT_TIMING[01]|CAL_ZQ_INTERVAL|CAL_ZQ_TIMING|CAL_TRAIN_TIMING|SCHED_WR_WM|SCHED_DIR_RP|PAGE_POLICY_CFG|PAGE_TIMEOUT_CFG|PERF_QDEPTH_CFG|REF_CTRL|REF_TIMING_PB|MR[0-3]|LP_MR[123]_OP|MON_LATENCY_THRESH|MON_ROUTE|MON_CORE_EV|MON_BASE_ADDR|MON_LIMIT_ADDR|MON_ERR_BASE_ADDR|MON_ERR_LIMIT_ADDR)\].*}]

## SCHED_POLICY, by field (memory-controllers ISSUE-033). The two fast-release
## bits (fast_rd_release, fast_rearm_span) feed mc_cmd_release's arm term
## combinationally, and that term drives the token shift register, the token
## count and the fast flag in one cycle: an untimed change under traffic could
## let them disagree. They are TIMED, so a write is seen by all three in the
## same cycle.
set_false_path -from [get_cells -hierarchical -regexp \
    {.*u_csr/field_storage_reg\[SCHED_POLICY\]\[(access_pref|age_thresh|col_sel|dual_issue|order_mode|prio_sub|qos_en|row_sel|dir_mode)\].*}]

## The harness CSR's own configuration into the controller and the PHY: the
## controller cfg word (memory variant, PHY write latency, read-data enable,
## in-order reads), the capability masks, DFI tuning (cmd_delay and the PHY
## read window), the response-delay knobs, the timer's expected beat count and
## the histogram select. Written before a run; static during it. The PHY CSR
## write path (r_phy_csr_*) is a pulse-and-data handshake and stays timed, as
## do the clear / freeze / soft-reset pulses.
set_false_path -from [get_cells -hierarchical -regexp \
    {.*u_harness_csr/r_(ctrlr_cfg|ctrlr_cap|dfi_tuning|rd_resp_delay_cyc|wr_resp_delay_cyc|timer_expected_beats|obs_hist_sel)_reg.*}]


##==============================================================================
## Timing budget: the placement spread is paid for in the constraint, not in
## the reading of the report (Micro Architect, 2026-11-08: "the config placement should
## not be a coin flip. We must be able to predict the timing"). On this board
## the same netlist has landed within a 0.2 ns band of WNS across placer runs
## (granite sys100: +0.003 .. -0.159; pumice sys75 SKU: +0.083 .. +0.230). A
## report is "closed" only when WNS >= 0 UNDER this uncertainty, i.e. with the
## spread already subtracted; a design that lands at zero here has no margin
## and the fix is structural, not another placement. The directive sweep in
## the tracker (PLACE_DIRECTIVE) is how the band is re-measured.
##==============================================================================
set_clock_uncertainty -setup 0.200 [get_clocks -of_objects [get_pins u_mmcm/CLKOUT0]]

##==============================================================================
## End of ddr2_char_top.xdc
##==============================================================================

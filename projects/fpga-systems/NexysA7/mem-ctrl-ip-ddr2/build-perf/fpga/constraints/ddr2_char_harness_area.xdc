## ============================================================================
## Harness area: synthesize the NON-CONTROLLER harness blocks for area.
## Synthesis only (USED_IN_IMPLEMENTATION false); added by create_project.tcl
## for the pumice harness filelist (ddr2_char_harness.f) and no other target.
##
## MC-044 (Micro Architect, 2026-12-14): free harness area until the BL8 +
## aggregation SKU closes 75 MHz under the 0.2 ns uncertainty with margin.
## The rule is to change how the harness is BUILT, never what it does, and
## a block synthesis strategy is exactly that: same netlist function, fewer
## LUTs. Out-of-context on char_engine_block, AreaOptimized_high took
## 24,648 -> 23,007 LUT (-1,641, -7%), almost all of it in the generator unit.
##
## Only harness blocks are listed. The controller (u_dut/u_ctrl), its CSR shim
## (u_dut/u_csr_shim) and the DFI delay lines next to the PHY keep the default
## strategy: the controller is the design under measurement, and the DFI
## path is timing-critical by construction.
##
## NOT u_uart, and NOT u_bridge -- the board said so (2026-12-14). With
## u_uart listed, the board answered every read as "0X..." instead of
## "0x...": AREA_OPTIMIZED dropped r_response_buffer_reg[1][5] and [1][6],
## and bit 5 came out wrong, so the host's autodetect found no harness. The
## sim (RTL) was fine. uart_axil_bridge assigns its response buffer inside
## the async-reset always_ff but outside the reset branch, which Vivado flags
## as Synth 8-7137 ("both Set and reset with same priority. This may cause
## simulation mismatches") in every build; the default strategy happens to
## implement it as written, the area strategy did not. The bridge's
## axi4_to_apb4_convert carries the same warning (r_pslverr_reg and
## friends), so it is left out too. The rule this taught: a block-level
## synthesis strategy is "how it is built" only for logic with no
## Synth 8-7137 registers, and the board run, not the sim, is the proof.
## Inside the engines the one such register is dataint_crc's accumulator
## (async reset to the POLY_INIT port, an async load), so every dataint_crc
## under u_engines is put back on the default strategy below.
## ============================================================================
set _area_cells [get_cells -quiet {
    u_harness/u_dut/u_engines
    u_harness/u_harness_csr
    u_harness/u_debug_sram
    u_harness/u_dfi_mon_ram
}]
set_property BLOCK_SYNTH.STRATEGY {AREA_OPTIMIZED} $_area_cells
set _crc_cells [get_cells -quiet -hierarchical -filter {NAME =~ u_harness/u_dut/u_engines/* && REF_NAME =~ dataint_crc*}]
set_property BLOCK_SYNTH.STRATEGY {DEFAULT} $_crc_cells

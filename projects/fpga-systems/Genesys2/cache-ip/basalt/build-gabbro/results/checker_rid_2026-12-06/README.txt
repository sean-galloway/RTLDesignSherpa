rtl/amba BUG-043, Genesys2 basalt rebuilds, 2026-12-06 (Vivado 2025.1, build-gabbro `make bitstream`)
gabbro_char_top + GABBRO_EXT_CLIENT, CLK_HZ=100000000; axi4_master_rd_crc_check matching R to AR
by RID (outstanding-AR table, GEN_MAX_OUTSTANDING 32 slots per reader, RID_MATCH_WIDTH = IW - GSELW
= 6, NUM_GEN 4), with the review fixes (compare pipeline flushed on a start; strays kept out of the
LFSR / CRC / lane-split). Route directive Explore throughout. sys 100 MHz carries the 0.200 ns setup
budget in the XDC (timing-closure note).

Placement band (same netlist, three placer directives, one at a time under the build lock):

| PLACE_DIRECTIVE      | WNS    | TNS   | WHS    | THS   | worst setup path                                   |
|----------------------|--------|-------|--------|-------|----------------------------------------------------|
| AltSpreadLogic_high  | +0.735 | 0.000 | +0.010 | 0.000 | chargen cpuif r_cmd_pwdata -> RD_GEN[5] STRIDE_1 field (CSR write) |
| ExtraTimingOpt       | +0.735 | 0.000 | +0.010 | 0.000 | the same path (identical worst-20 list and utilization)            |
| Explore              | +0.804 | 0.000 | +0.050 | 0.000 | r_rst_sync -> u_led r_div_count CLR (reset recovery)               |

Closes by +0.735 .. +0.804 ns under the 0.2 ns budget. No checker path is in any placement's worst 20.
Kept bitstream: fpga/bitstream/basalt_gabbro.bit = the Explore placement (best margin). Not committed;
not run on a board. Reports: reports_sys100_budget_<directive>_2026-12-06/.

Area (Explore; the other two within 30 LUT) vs first_build_2026-12-05:
  LUT 60,526 (was 59,290, +1,236); FF 60,272 (was 57,296, +2,976); DSP 24 (was 32, -8: the R-side
  dma_address_gen is gone, 2 DSP per reader instead of 4).
  Per reader (4 instances): 2,066-2,078 LUT (was 1,758-1,768, about +305); 2,182 FF (was 1,447, +735).

Superseded: reports_sys100_prereview_AltSpreadLogic_high_2026-12-06/ is the build before the review
fixes (same directive): WNS +0.111, WHS +0.020, worst path reset recovery in the controller's read
width converter. The +0.111 vs +0.735 on the same directive one netlist revision apart is placement
spread, not a structural path.

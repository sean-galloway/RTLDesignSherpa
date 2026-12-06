basalt TASK-002 first build, 2026-12-05 (Vivado 2025.1, build-gabbro `make bitstream`)
gabbro_char_top + GABBRO_EXT_CLIENT, generics CLK_HZ=100000000 AXI_DATA_WIDTH=64 NARROW_EN=0
basalt_top defaults (128 KiB, 8 ways, MSHR 8, victim 2), USE_MONITOR 1
place AltSpreadLogic_high / route Explore (gabbro build_all.tcl defaults)
sys 100 MHz with 0.200 ns setup uncertainty: WNS +0.837 ns, TNS 0.000, WHS +0.048 ns, THS 0.000
LUT 59,290 (29.09%), FF 57,296 (14.06%), BRAM tiles 76 (17.08%), DSP 32 (3.81%)
u_client (gabbro_ext_client) 11,338 LUT / 9,319 FF / 64 RAMB36 + 8 RAMB18; basalt_top 8,732 LUT / 5,657 FF
Bitstream: fpga/bitstream/basalt_gabbro.bit (not committed; not run on a board)
Synthesis reported 52 undriven nets, all in char_engine_block (chargen fields of
generators 4-7, NUM_GEN 4); gabbro's own full builds report the same 52.

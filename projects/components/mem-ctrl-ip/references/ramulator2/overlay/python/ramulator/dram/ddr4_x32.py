"""DDR4 on a 32-bit channel (memory-controllers MC-066, the diorite model).

Upstream's DDR4 org presets are 64-bit channels (a DIMM rank), so a transaction is 64 B. Diorite's PHY is 32 bits wide
(diorite_pkg DIORITE_DRAM_DEVICE_WIDTH 32: four x8 devices), BL8, so one DRAM burst is 8 x 32 bit = 32 B: one beat of
the 256-bit AXI port, one DFI 1:4 word. This class is upstream's DDR4 -- the same commands, bank-group constraints
(tCCD_S/L, tRRD_S/L, tWTR_S/L) and JEDEC timing presets, nothing else moves -- with the channel width set to 32
in the org presets. tRRD / tFAW resolve from the device page (column x dq = 1 KB on x8), as for the x8 DIMM, because
the page of one device is what the constraint is written against. One class per module: codegen derives the module
name from the class name."""
from ramulator.dram.ddr4 import DDR4


class DDR4_X32(DDR4):
    name = "DDR4_X32"


DDR4_X32.org_presets = {
    # density is the per-device figure (tRFC resolves from it); four x8 devices make the 32-bit channel
    "DDR4_4Gb_x8_w32": {"density": 4096, "dq": 8, "channel_width": 32, "rank": 1, "bankgroup": 4, "bank": 4,
                        "row": 1 << 15, "column": 1 << 10},
    "DDR4_8Gb_x8_w32": {"density": 8192, "dq": 8, "channel_width": 32, "rank": 1, "bankgroup": 4, "bank": 4,
                        "row": 1 << 16, "column": 1 << 10},
}
DDR4_X32.timing_presets = dict(DDR4.timing_presets)

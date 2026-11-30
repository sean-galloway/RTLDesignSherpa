<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

# Address Map

## What a context sees

A context addresses its whole program/data bank at every address: the core puts the context number beside the address (`imem_ctx`, `dmem_ctx`), and the memory system uses it as the bank index. Inside the core there is no address map at all. With `gatling_mem_bram` a bank is `MEM_WORDS` words (4096, 16 KB, by default), indexed by address bits [13:2]; higher address bits are ignored, so an image linked at 0x8000_0000 (the riscv-tests base, and the board's `RESET_ADDR`) runs unchanged.

## The board map (gatling_mem_bram, over UART -> AXI4-Lite)

| Address | Name | Access |
|---|---|---|
| 0x0_0000 + 0x4000*c | Context c memory (16 KB; addr[16] aliases) | R any time; W only while context c is held (dropped otherwise, B still OKAY) |
| 0x2_0000 | CTRL | W: bits[NUM_HARTS-1:0] run per context (needs wstrb[0]). R: {halted, run}, NUM_HARTS bits each ({halted[7:4], run[3:0]} for four) |
| 0x2_0004 | BUILD_ID | R: "GATL" (0x4741_544C) |
| 0x2_0100 + 0x10*c | STATUS of context c | R: {cause[7:4], 2'b0, halted[1], run[0]} |
| 0x2_0104 + 0x10*c | CYCLES of context c | R: clocks since its run bit rose, frozen at its halt |
| 0x2_0108 + 0x10*c | INSTRET of context c | R: its retired instructions (RVFI beats, the halting beat included) |
| 0x2_010C + 0x10*c | GP of context c | R: the last value it wrote to x3 (the riscv-tests verdict) |

: Table 3.7: Board memory map (defaults: NUM_HARTS = 4, MEM_WORDS = 4096, AXIL_ADDR_WIDTH = 18)

In general the register space is the top address bit (`AXIL_ADDR_WIDTH - 1`), the bank field sits just above the word-in-bank field (bits [BANK_LSB +: $clog2(NUM_HARTS)], BANK_LSB = $clog2(MEM_WORDS) + 2), and the per-context block is 0x10 per context from 0x100 in register space. The register decode is partial. With addr[8] clear only addr[3:2] is decoded (CTRL at 0, BUILD_ID at 1, the rest read 0), so CTRL also answers at 0x2_0010, 0x2_0020 and so on. With addr[8] set only the context field addr[4 +: $clog2(NUM_HARTS)] and addr[3:2] are decoded, so the per-context block repeats every 0x10 * NUM_HARTS. Only CTRL is writable. Every response is OKAY.

STATUS, CYCLES, INSTRET and GP keep their values after a context stops (halts or is held) and clear when its run bit rises from 0.

### Figure 3.2: The board address map

![gatling_mem_bram address map over AXI4-Lite: four banks, the alias, CTRL, BUILD_ID and the per-context status block](../assets/graphviz/gatling_board_address_map.png)

A host loads a context by holding it, writing its bank and setting its run bit; the other contexts can keep running throughout. The host driver is `projects/fpga-systems/NexysA7/riscv-ip/gatling/bin/gatling_board.py`.

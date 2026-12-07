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

<!-- End Header -->

# Document Information

| Field | Value |
|-------|-------|
| Title | basalt on the Genesys 2 -- The FPGA System |
| Version | 0.1 |
| Date | 2026-12-06 |
| Owner | cache-ip (basalt-wb-l2), basalt TASK-002 |
| Scope | The Genesys 2 rig for basalt: board, clocks, the gabbro harness with the EXT_AXI client, the address map, the basalt build and how it differs from the gabbro build, the sim gate and the host flow |
| Not in scope | basalt's microarchitecture (basalt PRD / MAS), the gabbro controller (gabbro MAS), rig (b) on the Nexys A7 (`projects/fpga-systems/NexysA7/cache-ip/basalt/README.md`) |
| Status | Unreleased. Written against the tree of 2026-12-06 (the RID read checker, rtl/amba BUG-043) its three-placement bitstream reports, the first board run (smoke and 30 A/B rows), the evening perf pass (copy-start trim, victim 4, the geometry defines), and the third write slot |

: Document information

## How to read this book

Chapter 1 is the bench: the board, the two USB chips and the clock plan.
Chapter 2 is the bitstream around the client, block by block (Figure 2.1),
the client's own internals (Figure 2.2) and the address map every host tool
depends on (Figure 2.3). Chapter 3 is the one place the basalt build differs
from the gabbro build it is made from, with the bitstream's area and its
timing over three placements. Chapter 4 is the flow, from the sim gate to a row of the A/B.

Decisions recorded here were settled with the Micro Architect on 2026-12-05
(basalt TASK-002, `vault/tracking/projects/components/cache-ip/basalt-wb-l2/task/`).
Method -- how to build, lint, run a regression, write a sequence -- lives in
the handbook (`vault/handbook/fpga/`), not here.

## References

| Document | Location |
|---|---|
| basalt PRD and MAS | `projects/components/cache-ip/basalt-wb-l2/` |
| gabbro board rig | `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/README.md` |
| rig (b), basalt on the Nexys A7 with granite | `projects/fpga-systems/NexysA7/cache-ip/basalt/README.md` |
| basalt TASK-002 (this rig) | `vault/tracking/projects/components/cache-ip/basalt-wb-l2/task/active/TASK-002.md` |
| FPGA build flow, UART harness, host stack | `vault/handbook/fpga/` (build-flows, uart-harness, host-stack, sequences) |
| STREAM on the Genesys 2 (the book this one is modelled on) | `projects/fpga-systems/Genesys2/dma-ip/stream/docs/` |

: Related Documents

## Terminology

**Rig (b)**
basalt TASK-001's board rig on the Nexys A7: basalt in front of granite
(DDR2). Its client module and host libraries are used here by reference.

**EXT_AXI**
The insertion point in a char harness: with it set, the engines' AXI4 master
leaves the macro and the controller's slave is fed from outside, so a client
can sit between them.

**Client**
The module at the insertion point: `gabbro_ext_client`, which is rig (b)'s
`granite_ext_client` under the name gabbro's top instantiates.

**A side / B side**
The two halves of one A/B row: through basalt (`CTRL.l2_en` 1) and through
the bypass (`CTRL.l2_en` 0), in one bitstream.

**Flush**
A read pass with the AxCACHE basalt sees forced to Device (0000): every line
basalt holds is evicted and a dirty one drains to the controller.

## Abbreviations

| Abbreviation | Meaning |
|---|---|
| A/B | Two-sided comparison (through basalt, through the bypass) |
| APB | AMBA Advanced Peripheral Bus |
| AXI4 | AMBA Advanced eXtensible Interface 4 |
| AXIL | AXI4-Lite |
| BL8 | DRAM burst length 8 |
| BRAM | Block RAM |
| CAM | Content-addressable memory |
| CK | DRAM clock |
| CL / CWL | CAS latency / CAS write latency |
| CRC | Cyclic redundancy check |
| CSR | Control and status register |
| DDR3 | Double data rate 3 SDRAM |
| DFI | DDR PHY Interface |
| DQ / DQS | DRAM data / data strobe |
| FF | Flip-flop |
| FR-FCFS | First-ready, first-come first-served (scheduling) |
| ID | AXI transaction identifier |
| INCR | AXI incrementing burst type |
| JTAG | IEEE 1149.1 test access port |
| L2 | Level-2 cache |
| LED | Light-emitting diode |
| LFSR | Linear-feedback shift register |
| LUT | Look-up table |
| LVDS | Low-voltage differential signalling |
| MAS | Micro-architecture specification |
| MMCM | Mixed-mode clock manager |
| MonBus | The repo's monitor packet bus |
| MSHR | Miss status holding register |
| PHY | Physical layer (here the LiteDRAM k7ddrphy) |
| PRD | Product requirements document |
| RAM | Random-access memory |
| RID | AXI read-data ID (the ID on an R beat) |
| THS | Total hold slack |
| TNS | Total negative slack |
| UART | Universal asynchronous receiver-transmitter |
| USB | Universal Serial Bus |
| WHS | Worst hold slack |
| WNS | Worst negative (setup) slack |
| XDC | Xilinx design constraints |

: Abbreviations

## Revision History

| Version | Date | Change |
|---------|------|--------|
| 0.1 | 2026-12-06 | First edition: the rig as built for basalt TASK-002 (EXT_AXI in gabbro's rig, gabbro's own 1x4 bridge, the 64-bit basalt build), the sim gate and func passing on the RID read checker, the bitstream's three-placement reports, the first board run, and the perf pass with the tuned build, and the three-slot build (2026-12-06). |

: Revision history

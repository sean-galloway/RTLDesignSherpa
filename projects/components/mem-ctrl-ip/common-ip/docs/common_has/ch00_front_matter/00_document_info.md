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
|---|---|
| Document | mem-ctrl-ip Family — Overarching Hardware Architecture Specification |
| Version | 0.4 |
| Date | 2026-12-21 |
| Status | Review draft — the Micro Architect reads and comments before scoria/andesite books are moved to this stack |
| Owner | mem-ctrl-ip family (common-ip/docs/) |
| Audience | Anyone building, porting, or productizing a family memory controller |
| Binding force | Family level: controller books reference this; they never restate it |

## Revision history

| Version | Date | Change |
|---|---|---|
| 0.1 | 2026-10-10 | First edition. The Phase-2 common-IP campaign (2026-10-09 → 2026-10-10) extracted the shared package, eight planes, and seventeen FUBs into common-ip; this book records the architecture those blocks implement — the Micro Architect's plane-stack vision — as the family's binding contract. Doctrines added by the campaign are Chapter 4; the original five doctrines remain in [02_family_doctrine.md](../../02_family_doctrine.md) and are not restated. |
| 0.2 | 2026-10-20 | Block diagrams redrawn to the repo element key (v3): class fills, double-bordered registered blocks, green return paths and a generated key under each figure. No technical content changed. |
| 0.3 | 2026-10-20 | Section (h2) headings now open a new page, the pipeline default. No technical content changed. Updated 2026-12-05 at the same revision: the front matter gains a list of abbreviations, and the Micro Architect is named as such. Updated 2026-12-17 at the same revision: every chapter brought into line with the RTL at bf0cfbf27: the record store (`mc_axi4_rec_plane`) on pumice and granite, the per-bank FIFO store on gabbro, BANK_PICK as the family core, the three R contracts, the DDR3 blocks in common-ip, the current block inventory; Figure 2.1 redrawn from the record store. |
| 0.4 | 2026-12-20 | Brought to the RTL of 2026-12-20 after the Micro Architect reverted granite from the record store (MC-045, 2026-12-15) to `mc_axi4_plane` + the per-bank FIFO store (`mc_bank_fifo_store`) on 2026-12-18, and ruled on 2026-12-20 that gabbro stays on the FIFO store (MC-046 not taken). The record store is now pumice's alone. Every present-tense granite statement corrected: Ch 1 (the product line), Ch 2.1 (plane contract, R contracts, pick cores: granite's BANK_PICK with direction ownership, read priority and the close-page sibling hold of 2026-12-19; Figure 2.1 is pumice's composition, title and source comments updated), Ch 2.2 (seam table), Ch 4 doctrine 11 (the record store now has one customer, recorded as the exception), Ch 5.1 (block customers) and Ch 5.2 (products table, the testbed history, the record store's path). MC-045 is kept as dated history. Updated 2026-12-21 at the same revision: doctrine 11's record-store exception covers pumice and all future research controllers (Micro Architect ruling), with Ch 1, Ch 5.1 and Ch 5.2 to match. |

## Related documents

| Document | Relationship |
|---|---|
| [common_mas](../../common_mas/common_mas_index.md) | the per-block microarchitecture of every block this book names |
| [02_family_doctrine.md](../../02_family_doctrine.md) | the original five doctrines; Chapter 4 adds to them, never replaces them |
| [01_mem_ctrl_pkg.md](../../01_mem_ctrl_pkg.md) | the shared package design (memtype enum, shared types) |
| [03_dfi_boundary_lineage.md](../../03_dfi_boundary_lineage.md) | the DFI 2.1 → 3.1 → 4.0 boundary story this book's Chapter 3 summarizes |
| [mc_record_store.md](../../mc_record_store.md) | the record store design (MC-043; MC-048, MC-049) |
| [mc_agg_cam.md](../../mc_agg_cam.md) | the aggregation CAM design (MC-044) |
| Rock HAS/MAS books (pumice, scoria, andesite) | per-rock instantiations of this architecture; deltas recorded there, not here |
| Product configurations (`perf-efficient-ip/<product>/config/product_config.md`) | granite, gabbro, diorite: the chosen configuration of each product |

## Abbreviations

| Abbreviation | Meaning |
|------------------------|------------------------------------------------------------|
| A7 | Artix-7, the Xilinx FPGA family on the Nexys A7 board |
| APB | ARM AMBA Advanced Peripheral Bus |
| AR / AW | AXI read-address / write-address channel |
| AXI / AXI4 / AXI5 | ARM AMBA Advanced eXtensible Interface (version 4 / 5) |
| AxLEN | AXI burst length field (AWLEN / ARLEN): beats per burst minus one |
| B / R / W | AXI write-response / read-data / write-data channel |
| BL / BL4 / BL8 / BL16 | DRAM burst length (data beats per column command, set in MR0); not AxLEN |
| CA | Command/address bus (LPDDR2 and later, multiplexed) |
| CAM | Content-addressable memory: a store searched by key in one clock |
| CDC | Clock domain crossing |
| CL | CAS latency: read command to first data |
| CSR | Control and status register |
| CWL | CAS write latency: write command to first data |
| DBI | Data bus inversion |
| DDR / DDR2 / DDR3 / DDR4 / DDR5 | Double data rate SDRAM and its JEDEC generations |
| DFI | DDR PHY Interface: the controller-to-PHY protocol |
| DQ / DQS | DRAM data pins / data strobe |
| DRAM | Dynamic random-access memory |
| DV | Design verification |
| ECC | Error-correcting code |
| FGR | Fine-granularity refresh (DDR4) |
| FIFO | First-in, first-out queue |
| FPGA | Field-programmable gate array |
| FR-FCFS | First-ready, first-come-first-served: row hits first, then age |
| FUB | Functional unit block: one leaf module of the controller |
| HAS | Hardware Architecture Specification |
| ID | AXI transaction identifier |
| IO | Input/output |
| IP | A reusable design block (intellectual property) |
| JEDEC | The standards body that publishes the DRAM specifications |
| LPDDR / LPDDR2 / LPDDR3 / LPDDR4 | Low-power DDR SDRAM and its JEDEC generations |
| MAS | Micro-Architecture Specification |
| MC | Memory controller; also the memory-controllers tracker prefix (MC-nnn) |
| MHz | Megahertz |
| MPC | Multi-purpose command (LPDDR4) |
| MR / MRS | Mode register / Mode Register Set command |
| MRR | Mode register read |
| MRR / MRW | LPDDR mode register read / write |
| ODT | On-die termination |
| PHY | Physical layer: the I/O block that drives the DRAM pins |
| PRE | Precharge command: closes a bank's open row |
| QoS | AXI quality-of-service field (AWQOS / ARQOS) |
| RAM / ROM / SRAM | Random-access / read-only / static random-access memory |
| RAS | Reliability, availability and serviceability; also DRAM row address strobe |
| REF / REFab / REFpb / REFPB | Refresh command; all-bank / per-bank refresh |
| RID | AXI read-data ID: the ID an R beat carries, matching its ARID |
| RLAST | AXI read last: marks the final beat of a read burst |
| RTL | Register-transfer level: the synthesizable SystemVerilog |
| SKU | A named, shipped build configuration of a controller |
| ZQ / ZQCS / ZQCL | Output-driver impedance calibration; short / long calibration command |

: Abbreviations

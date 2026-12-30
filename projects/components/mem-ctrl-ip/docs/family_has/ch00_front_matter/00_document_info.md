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
| Document | mem-ctrl-ip Family Hardware Architecture Specification |
| Version | 0.1 |
| Date | 2026-12-30 |
| Status | Pre-release. The book stays at 0.1 until the Micro Architect releases it |
| Owner | mem-ctrl-ip family (`mem-ctrl-ip/docs/family_has/`) |
| Audience | Anyone building, porting or configuring a family memory controller |
| Binding force | Family level: controller books reference this book and do not restate it |

: Table 2.1: Document information

## Revision history

| Version | Date | Change |
|---|---|---|
| 0.1 | 2026-12-28 | First edition of the rebuilt book. It replaces the family HAS 0.4 of 2026-12-21 (PDF and DOCX archived at `common-ip/docs/Archived/`) and now lives in `mem-ctrl-ip/docs/family_has/` beside the common MAS and the controller books. Written to the RTL after the single axi4-plane of 2026-12-27 (memory-controllers MC-060, MC-062): one `mc_axi4_plane` for every controller, the two approved storage-planes `mc_store_cam` and `mc_store_bank_fifo`, the record interface between them, the read-return parameter, BANK_PICK in every controller. |

| 0.1 | 2026-12-30 | diorite (DDR4) has RTL and andesite has a top and a register block (2026-12-29, uncommitted, simulation only); the DDR4 technology blocks are common-ip's `mc_xddr4_*`. Line-up, plane-stack, DFI and doctrine rows corrected. The book stays at 0.1 |

: Table 2.2: Revision history

## Conventions

- An RTL citation is `file:line` with the path relative to
  `projects/components/mem-ctrl-ip/` on first use and a short tag after
  (`mc_axi4_plane.sv:26`). Line numbers are those of the tree on
  2026-12-28.
- A tracker citation names the item (memory-controllers MC-062). The items
  are under
  `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/`.
- "The axi4-plane" is `mc_axi4_plane`. "A storage-plane" is `mc_store_cam`
  or `mc_store_bank_fifo`. "The store" always carries its kind: the record
  CAM store, the per-bank FIFO store.
- Bare BL is the DRAM burst length (JEDEC). The AXI burst length is AxLEN.
- A register is named, never numbered by offset.
- History is kept to one dated paragraph where it is needed to read an
  older document. An archived module is never described in the present
  tense.

## Related documents

| Document | Relationship |
|---|---|
| [Common MAS](../../common_mas/common_mas_index.md) | The microarchitecture of every block this book names, one chapter per plane |
| [Research class HAS](../../research_has/research_has_index.md) | The research flavor: the record store, its scheduling and its read return |
| [Perf-efficient class HAS](../../perf_efficient_has/perf_efficient_has_index.md) | The perf-efficient flavor: the per-bank queues, the pool age, the read return ring |
| Controller MAS books: [granite](../../granite_mas/granite_mas_index.md), [gabbro](../../gabbro_mas/gabbro_mas_index.md), [pumice](../../pumice_mas/pumice_mas_index.md), [scoria](../../scoria_mas/scoria_mas_index.md), [andesite](../../andesite_mas/andesite_mas_index.md) | What each controller builds and sets on the common planes |
| [02_family_doctrine.md](../../../common-ip/docs/02_family_doctrine.md) | The original five doctrines; Chapter 7 adds to them |
| [01_mem_ctrl_pkg.md](../../../common-ip/docs/01_mem_ctrl_pkg.md) | The shared package design (memory-type code, shared types) |
| [03_dfi_boundary_lineage.md](../../../common-ip/docs/03_dfi_boundary_lineage.md) | The DFI 2.1, 3.1, 4.0 boundary that Chapter 6 summarizes |
| [04_jedec_generation_deltas.md](../../../common-ip/docs/04_jedec_generation_deltas.md) | What changes between JEDEC generations |
| [mc_record_store.md](../../../common-ip/docs/mc_record_store.md) | The record store design note (MC-043, MC-048, MC-049); written before the store was cut out of the former `mc_axi4_rec_plane` |
| [mc_agg_cam.md](../../../common-ip/docs/mc_agg_cam.md) | The aggregation CAM design note (MC-044) |
| [phy_cal_csr_contract.md](../../../common-ip/docs/phy_cal_csr_contract.md) | The training to PHY contract |

: Table 2.3: Related documents

## Abbreviations

| Abbreviation | Meaning |
|------------------------|------------------------------------------------------------|
| A7 | Artix-7, the Xilinx FPGA family on the Nexys A7 board |
| ACT | Activate command: opens a row in a bank |
| AP | Auto precharge: a column command that closes its row when done |
| APB | ARM AMBA Advanced Peripheral Bus |
| AR / AW | AXI read-address / write-address channel |
| AXI / AXI4 | ARM AMBA Advanced eXtensible Interface (version 4) |
| AxLEN | AXI burst length field (AWLEN / ARLEN): beats per burst minus one |
| B / R / W | AXI write-response / read-data / write-data channel |
| BANK_PICK | The family pick core, `mc_cmd_arb_bank`: picks among per-bank head records |
| BL | DRAM burst length (data beats per column command, set in MR0); not AxLEN |
| CA | Command/address bus (LPDDR2 and later, multiplexed) |
| CAM | Content-addressable memory: a store searched by key in one clock |
| CDC | Clock domain crossing |
| CL / CWL | CAS latency / CAS write latency |
| CSR | Control and status register |
| DBI | Data bus inversion |
| DDR / DDR2 / DDR3 / DDR4 / DDR5 | Double data rate SDRAM and its JEDEC generations |
| DFI | DDR PHY Interface: the controller-to-PHY protocol |
| DQ / DQS | DRAM data pins / data strobe |
| DRAM | Dynamic random-access memory |
| DV | Design verification |
| ECC | Error-correcting code |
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
| LUT | Look-up table: the FPGA logic cell |
| MAS | Micro-Architecture Specification |
| MC | Memory controller; also the memory-controllers tracker prefix (MC-nnn) |
| MHz | Megahertz |
| MR / MRS | Mode register / Mode Register Set command |
| MRR | Mode register read |
| ODT | On-die termination |
| PARE-MS | The PARE multi-stream scheduler flavor |
| PHY | Physical layer: the I/O block that drives the DRAM pins |
| PRE | Precharge command: closes a bank's open row |
| QoS | AXI quality-of-service field (AWQOS / ARQOS) |
| RAS | Reliability, availability and serviceability |
| REF | Refresh command |
| RLAST | AXI read last: marks the final beat of a read burst |
| RTL | Register-transfer level: the synthesizable SystemVerilog |
| SKU | A named, shipped build configuration of a controller |
| SLVERR | AXI slave error response |
| ZQ / ZQCS | Output-driver impedance calibration; the short calibration command |

: Table 2.4: Abbreviations

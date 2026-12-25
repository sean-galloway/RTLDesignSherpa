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
|------------|--------------------------------------------------------------------------------------------------|
| Title | scoria DDR3 / LPDDR3 Family Controller - Hardware Architecture Specification |
| Version | 0.13 |
| Date | 2026-12-05 |
| Status | Draft. Rebuilt on the structure of the pumice HAS 1.2 and reconciled to the scoria TASK-010 RTL: scoria on pumice's common-ip plane stack with the DDR3 blocks gabbro already uses. The four DDR3 modes are **Planned (MC-037 .. MC-040)** |
| Scope | Controller architecture from the AXI4 slave to the DFI v3.1 boundary, for DDR3 and LPDDR3 |
| Not in scope | The PHY; board bring-up; the DDR4 / LPDDR4 features DFI v3.1 also carries |
| Area | mem-ctrl-ip / research-ip / scoria-ddr3-lpddr3 |

: Document information

## What this edition is

scoria is becoming the DDR3 counterpart of pumice: the research controller
where scheduling and paging ideas are tried before a product (gabbro, on the
same board) takes them. Through 0.12 this book described a scoria with its own
scheduler plane, arbiter and page policy, written as a delta against an older
pumice. That design is being retired. Scoria TASK-010 rebuilds `scoria_core`
on the planes pumice uses today (`mc_axi4_plane`, `mc_storage_plane`,
`mc_scheduler_plane` with the FR-FCFS pick core by default, `mc_dfi_3p1_plane`,
`mc_ocelus_plane`) and the DDR3 blocks gabbro already wires
(`mc_xddr3_init_sequencer`, `mc_xddr3_mode_register`, `mc_xddr3_refresh_ctrl`,
`mc_xddr3_zq_ctrl`, `mc_xddr3_wrlvl_ifc`, `mc_xddr3_training_plane`).

That rebuild has landed in the working tree (2026-12-05, uncommitted and
awaiting the Micro Architect's review): `scoria_core` now instantiates the
planes directly, the scoria-only FUBs and `scoria_scheduler_plane` are gone,
and `scoria_csr` is regenerated. This book describes that RTL and is careful
about what exists:

- a block scoria wires is described as built, with file and line citations
  into the working-tree `scoria_core.sv`, `scoria_top.sv`,
  `scoria_top_geared.sv`, `scoria_pkg.sv` or `scoria_csr.rdl`, and into the
  common-ip block itself;
- a part of the TASK-010 scope that did not land (a quiescing init restart on
  the FR-FCFS core, the perf proxy comparison against gabbro, a scoria
  bitstream) is stated as not built where it applies, and collected in
  Chapter 6.5;
- the four DDR3 scheduling modes of Chapter 3.8 are marked **Planned
  (MC-037 .. MC-040)**. None has RTL.

## Related documents

| Document | Where | Relationship |
|--------------------------|--------------------------------------|-----------------------------------------------|
| scoria design requirements | `../design-requirements.md` | delta analysis against JESD79-3F, JESD209-3C and DFI v3.1; decisions D1-D3 |
| scoria MAS 0.4 | `../scoria_mas/` | this architecture one level down |
| pumice HAS 1.2 / MAS 0.11 | `../../../pumice-ddr2-lpddr2/docs/` | the structure this book follows; the DDR2 research controller |
| common-ip HAS / MAS | `../../../../common-ip/docs/` | owns the microarchitecture of every shared plane and FUB |
| gabbro core | `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv` | the reference wiring for every DDR3 block (not a book) |
| scoria TASK-010 / TASK-011 | `vault/tracking/.../scoria-ddr3-lpddr3/task/open/` | the RTL rebuild (progress section), and this book |
| memory-controllers MC-037 .. MC-040 | `vault/tracking/.../memory-controllers/task/open/` | the four DDR3 modes |
| JESD79-3F, JESD209-3C | outside the repo | DDR3 and LPDDR3 device standards |
| DFI v3.1 | `dfi-specs/` | the PHY boundary |

: Related documents

## Terminology

**Built**
Exists in RTL today and is wired in `scoria_core` (or, for a reference,
`pumice_core` or `gabbro_core`). Cited with file and line.

**Not built**
Part of the TASK-010 scope that did not land. Said plainly where it applies
and listed with its owner in Chapter 6.5.

**Planned (MC-0nn)**
A DDR3 mode that has no RTL anywhere. Its hook, its default and its CSRs are
specified; nothing is described as working.

**Pick core**
The many-to-one command selection inside `mc_scheduler_plane`.
`mc_cmd_arb_frfcfs` (FR-FCFS, on the CAM store's per-entry vectors) is the
research core and scoria's default; `mc_cmd_arb_bank` (BANK_PICK, on per-bank
head records) is the family core gabbro and granite use. `SCHED_CORE`
selects.

**The common-core rule**
Every DDR3 mode attaches at a scheduler-plane interface that both pick cores
already consume, defaults off, and leaves pumice and granite bit-identical
with it off (Chapter 3.8).

**Maintenance traffic**
Commands no host requested: refresh, ZQ calibration, and (planned) rowhammer
neighbour refresh. They compete with demand traffic for the command bus, so
they are a scheduling problem, not only a sequencing one.

**Prime DQ bit**
In write leveling, the DQ bit on which the DRAM returns the leveling result.

**The Micro Architect**
The person who owns the design decisions for this repository. Decisions
quoted in this book are attributed to the Micro Architect by date.

## Abbreviations

| Abbreviation | Meaning |
|------------------------|------------------------------------------------------------|
| A10 | DRAM address bit 10: selects auto precharge on RD/WR and all banks on PRE |
| A12 | DRAM address bit 12: on a DDR3 column command with MR0 OTF, 1 = BL8, 0 = BC4 |
| A7 | Artix-7, the Xilinx FPGA family on the Nexys A7 board |
| ACT | Activate command: opens a row in a bank |
| AL | Additive latency |
| AMBA | ARM Advanced Microcontroller Bus Architecture (AXI, AHB, APB) |
| APB | ARM AMBA Advanced Peripheral Bus |
| AR / AW | AXI read-address / write-address channel |
| AXI / AXI4 / AXI5 | ARM AMBA Advanced eXtensible Interface (version 4 / 5) |
| AxLEN | AXI burst length field, AWLEN / ARLEN (beats = AxLEN + 1); not the DRAM burst length |
| BA | Bank address |
| BC4 | DDR3 burst chop 4 |
| BFM | Bus functional model: a testbench driver or monitor for one protocol |
| BL / BL4 / BL8 / BL16 | DRAM burst length (data beats per column command, set in MR0); not AxLEN |
| BUG / ISSUE / TASK | Tracker item prefixes: a defect, an open question, a work item |
| CA | Command/address bus (LPDDR2 and later, multiplexed) |
| CAM | Content-addressable memory: a store searched by key in one clock |
| CAS | Column address strobe; also shorthand for a column command |
| tCCD | Column-to-column command delay |
| CDC | Clock domain crossing |
| CK | DRAM clock |
| CKE | Clock enable: gates power-down and self-refresh |
| CL | CAS latency: read command to first data |
| CRC | Cyclic redundancy check |
| CS | Chip select |
| CSR | Control and status register |
| CWL | CAS write latency: write command to first data |
| DDR / DDR2 / DDR3 / DDR4 / DDR5 | Double data rate SDRAM and its JEDEC generations |
| DFI | DDR PHY Interface: the controller-to-PHY protocol |
| DLL | Delay-locked loop |
| tDLLK | DLL lock time after DLL reset |
| DM | DRAM data mask |
| DPD | Deep power-down (LPDDR2) |
| DQ / DQS | DRAM data pins / data strobe |
| DRAM | Dynamic random-access memory |
| DUT | Device under test |
| DV | Design verification |
| ECC | Error-correcting code |
| tFAW | Four-activate window |
| FIFO | First-in, first-out queue |
| FPGA | Field-programmable gate array |
| FR-FCFS | First-ready, first-come first-served: ready row hits first, then oldest first |
| FSM | Finite state machine |
| FUB | Functional unit block: one leaf module of the controller |
| HAPPY | Hybrid Address-based Page Policy in DRAMs (retired predictor; see mc_page_policy) |
| HAS | Hardware Architecture Specification |
| ID | AXI transaction identifier |
| tINIT | Initialization wait time |
| ISCA | International Symposium on Computer Architecture |
| JEDEC | The standards body that publishes the DRAM specifications |
| JESD79 / JESD209 | JEDEC DDR (JESD79-x) and LPDDR (JESD209-x) standards |
| KB / MB | Kilobytes / megabytes |
| LFSR | Linear feedback shift register |
| LPDDR / LPDDR2 / LPDDR3 / LPDDR4 | Low-power DDR SDRAM and its JEDEC generations |
| LUT | FPGA lookup table |
| MAS | Micro-Architecture Specification |
| MC | Memory controller; also the memory-controllers tracker prefix (MC-nnn) |
| MHz | Megahertz |
| MPR | DDR3 multi-purpose register: a predefined read pattern used for read leveling (MR3) |
| MR / MRS | Mode register / Mode Register Set command |
| tMRD | Mode-register-set command cycle time |
| MRR / MRW | LPDDR mode register read / write |
| MT/s | Megatransfers per second |
| nCK | Number of DRAM clock cycles |
| NOP | No operation command |
| OCD | Off-chip driver impedance calibration (DDR2) |
| ODT | On-die termination |
| OTF | On the fly: MR0 BL = 01, each RD / WR picks BL8 or BC4 with A12 |
| PARA | Probabilistic adjacent row activation (rowhammer mitigation) |
| PASR | Partial array self-refresh (LPDDR2) |
| PHY | Physical layer: the I/O block that drives the DRAM pins |
| PRE / PREA | Precharge one bank / all banks |
| QoS | Quality of service |
| RAM / ROM / SRAM | Random-access / read-only / static random-access memory |
| RAS | Reliability, availability and serviceability; also DRAM row address strobe |
| tRAS | Activate-to-precharge minimum |
| tRC | Activate-to-activate, same bank |
| tRCD | Activate-to-column delay |
| RD / RDA | Read / read with auto precharge |
| RDL | SystemRDL, the register description language |
| REF / REFab / REFpb / REFPB | Refresh command; all-bank / per-bank refresh |
| tREFI | Average refresh interval |
| tREFW | Refresh window: every row refreshed once per window (64 ms) |
| tRFC | Refresh cycle time |
| RL / WL | Read / write latency |
| tRP | Precharge period (precharge to activate) |
| tRRD | Activate-to-activate, different banks |
| RTL | Register-transfer level: the synthesizable SystemVerilog |
| tRTP | Read-to-precharge delay |
| RTT / RTT_NOM / RTT_WR | DDR3 on-die termination value; nominal / dynamic write termination (MR1 / MR2) |
| tRTW | Read-to-write turnaround |
| SDRAM | Synchronous dynamic RAM |
| SKU | A named, shipped build configuration of a controller |
| SLVERR / DECERR | AXI slave-error / decode-error response |
| SR / SRE / SRX | Self-refresh; self-refresh entry / exit |
| TB | Testbench |
| TCR | Temperature-compensated refresh |
| WNS | Worst negative slack |
| tWR | Write recovery time |
| WR / WRA | Write / write with auto precharge |
| tWTR | Write-to-read turnaround |
| XOR | Exclusive OR |
| tXPR | Reset/CKE-high to first valid command |
| tXS | Self-refresh exit to a non-DLL command |
| ZQ / ZQCS / ZQCL | Output-driver impedance calibration; short / long calibration command |
| tZQCS | Short ZQ calibration time |
| tZQinit / tZQoper | Long ZQ calibration time at init / in operation |

: Abbreviations

## Revision History

| Version | Date | Change |
|--------------|--------------|----------------------------------------------------------------------------------|
| 0.1 | 2026-09-29 | First edition. Written from the delta analysis, with decisions D1-D3 settled. No RTL existed; every block was specified, not described. |
| 0.2 | 2026-09-29 | Q1-Q5 resolved or deferred with conditions. `refresh_ctrl` corrected from MODIFIED to INHERITED: pumice already implements `REFpb` and the device owns the sequence, so Q5 was malformed and is struck. |
| 0.3 | 2026-09-30 | Q2 and D2 re-answered from a generated DDR3 LiteDRAM core instead of by analogy. ZQCS confirmed as request/grant sharing the refresher FSM; write leveling confirmed as CSR-only with no state machine. |
| 0.4 | 2026-09-30 | Q1 and Q4 answered: s7ddrphy implements no DFI low-power interface and imposes no leveling timeout. Power-down is CKE and SRE/SRX. No open questions remain. |
| 0.5 | 2026-09-30 | Target design point named: Genesys 2, K7DDRPHY, 2 x MT41J256M16 on a 32-bit bus, DDR3-800, 3200 MB/s peak. |
| 0.6 | 2026-09-30 | `dfi_signal_pack` corrected to INHERITED during implementation. |
| 0.7 | 2026-09-30 | DDR3's init sequence needs no precharge-all, no double refresh, no OCD pair and no second MR0 load; the FSM drops seven of pumice's states and adds three. |
| 0.8 | 2026-10-03 | Reconciled with the landed RTL and the first board work (221 tests, 9 formal blocks; `dfi_reset_n` and the v3.1 data-phase chip selects recorded). |
| 0.9 | 2026-10-03 | TASK-001's bounded advanced modes specified from the landed RTL: elastic refresh and TCR, ZQCS placement. |
| 0.10 | 2026-10-10 | Design-point clock restated at 75 MHz by the Micro Architect ("100 MHz was never the target"); scoria BUG-003 closed. |
| 0.11 | 2026-10-20 | Block diagrams redrawn to the repo element key (v3). No technical content changed. |
| 0.12 | 2026-10-20 | Section (h2) headings open a new page. No technical content changed. |
| 0.13 | 2026-12-05 | **Rebuilt for scoria TASK-011 on the structure of the pumice HAS 1.2, and reconciled to the scoria TASK-010 RTL in the working tree.** Scoria is on pumice's common-ip plane stack (`mc_axi4_plane`, `mc_storage_plane`, `mc_scheduler_plane` with `SCHED_CORE` FR-FCFS by default and BANK_PICK selectable, `mc_dfi_3p1_plane`, `mc_ocelus_plane`) with the DDR3 blocks gabbro uses (`mc_xddr3_*` at core level, `mc_xddr3_training_plane`); every scoria citation is to the working-tree `scoria_core` / `scoria_top` / `scoria_top_geared` / `scoria_pkg` / `scoria_csr.rdl`. The INHERITED / MODIFIED / NEW marking against an older pumice is replaced by Built / Not built / Planned (MC-0nn). New: FUB breakdown (2.5), DDR3 / LPDDR3 protocol summary (2.6), AXI front end and storage (3.1), scheduler (3.2), bank timers (3.3), DFI command and data path including BL8 / BC4, static ODT and the `tphy_wrdata` offset (3.7), the four DDR3 modes MC-037 .. MC-040 (3.8), parameter table with simulation defaults and the `SCORIA_G2_*` board point (5.2), mode CSRs (5.3), clocks and reset (6.1), init programming (6.2), CSR map from the regenerated RDL with the Genesys 2 100 MHz resets (6.3), what TASK-010 delivered (6.4), open issues (6.5). Design-point clock is now 100 MHz, gabbro's. Retired: the "deltas" chapter; the scoria-only scheduler plane, arbiter, page policy, address mapper and the dormant power-down pair are deleted. Found while writing: `mc_xddr3_dfi_cmd_formatter` never drives A12, so MR0 on-the-fly burst mode would make every column command BC4 (Ch 3.7). `scoria_pkg` is a re-export of `mc_common_pkg` plus the board-point constants, which supersedes decision D3 (Ch 5.1). Not delivered by TASK-010 and stated as such: a quiescing init restart on FR-FCFS (BANK_PICK only), the perf proxy against gabbro, a bitstream. Corrected: ZQ placement 1 (defer under demand) is inert because the training plane ties the ZQ controller's demand input to 0 (Ch 3.5, memory-controllers BUG-008); the refresh postpone clamp is 6, not 7 (Ch 3.4); the `tWLMRD` timeout is `WRLVL_TIMING1.t_wlmrd_max`. Abbreviation list added; the Micro Architect named as such. |

: Revision history

## How to read this book

Chapter 1 fixes purpose, the marking and the vocabulary. Chapter 2 is the
shape: the block diagram, the hierarchy, the Genesys 2 design point, which
common-ip blocks scoria consumes, and the DDR3 / LPDDR3 facts the rest of the
book relies on. Chapter 3 walks the planes in flow order and ends with the
four DDR3 modes. Chapter 4 is the three interfaces, Chapter 5 the parameters
and mode CSRs, Chapter 6 integration: clocks, init programming, the CSR map,
verification and what is open.

**Cross-references.** "Chapter 3.8" means the eighth section of Chapter 3
as listed in the book's Document Organization (here, the four DDR3 modes).
The rendered table of contents numbers every section file as its own
top-level heading, so its numbers do not match these references; the section
titles do.

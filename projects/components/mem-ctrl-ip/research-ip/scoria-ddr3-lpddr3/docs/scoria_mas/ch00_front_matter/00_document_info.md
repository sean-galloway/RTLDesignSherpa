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

## scoria DDR3/LPDDR3 Family Controller Micro-Architecture Specification

| Property | Value |
|--------------------|------------------------------------------------------------|
| Document Title | scoria DDR3/LPDDR3 Family Controller Micro-Architecture Specification |
| Version | 0.4 |
| Date | December 5, 2026 |
| Status | Rebuilt on pumice's plane-stack structure and reconciled to the scoria TASK-010 RTL in the working tree (2026-12-05): pumice's common-ip planes (CAM store, FR-FCFS default, BANK_PICK selectable) with the DDR3 blocks gabbro runs on. What TASK-010 did not land is stated as such; the four DDR3 modes are marked **Planned (MC-037)** to **Planned (MC-040)**. Where this book and the RTL disagree, the RTL is the authority and this book is defective. |
| Area | mem-ctrl-ip / research-ip / scoria |
| Classification | Open Source - MIT License |

: Table 0.1: Document properties

## Revision History

| Version | Date | Author | Description |
|------------|----------------|--------------|------------------------------------------------------|
| 0.1 | 2026-10-07 | RTL Design Sherpa | First issue. The HAS (v0.9) taken one level down after the fact: every active block at signal level, the DFI v3.1 pin table and the signal-contract anchor map. |
| 0.2 | 2026-10-10 | RTL Design Sherpa | Design-point clock restated at 75 MHz per the Micro Architect (2026-10-10: "100 MHz was never the target", closing scoria BUG-003). PHY / DRAM side unchanged. |
| 0.3 | 2026-10-20 | RTL Design Sherpa | Section (h2) headings open a new page, the pipeline default. No technical content changed. |
| 0.4 | 2026-12-05 | RTL Design Sherpa | scoria TASK-011. Restructured on pumice MAS 0.11: overview (architecture, port list, clocks, what changes vs pumice and gabbro); plane chapters for `scoria_core`, `mc_axi4_plane`, `mc_storage_plane`, `mc_scheduler_plane`, `mc_xddr3_training_plane`, `mc_dfi_3p1_plane`, `mc_ocelus_plane`; DDR3 block pages renamed to the promoted `mc_xddr3_*` blocks with current line numbers; the generic common blocks reduced to summary pages pointing at common_mas; `scoria_cmd_arbiter` / `scoria_page_policy` pages replaced by the two pick cores and `mc_page_policy`; the dormant pair and the scoria-only FUBs recorded as retired by TASK-010. Reconciled the same day to the TASK-010 RTL in the working tree: every scoria citation re-pinned to the rebuilt `scoria_core` / `scoria_top` / `scoria_top_geared` / `scoria_pkg` / `scoria_csr.rdl`; the TASK-010 compositions described as built (planes at core level, BANK_PICK on the CAM store's head records, `dfi_cke_o`, static ODT, `tphy_wrdata`, Ocelus plane, regenerated CSR map with the Genesys2 100 MHz resets, read-only CL / CWL / BL decode, `tRFCpb` removed, `ID.module_id` 0xD2); board point restated at 100 MHz (gabbro's); `RD_EN_CYC` corrected to gabbro's derivation; what did not land recorded (runtime restart not quiesced on FR-FCFS, perf proxy against gabbro not run); open-items table and the inert CSR fields added. New chapter on the four DDR3 modes (MC-037 BC4 on the fly, under review; MC-038 elastic refresh with write drain; MC-039 row-close predictor, `policy_mode = 5` assigned; MC-040 rowhammer guard). New CSR chapter. Contracts re-anchored to common-ip and `formal/mc_common/` (per-bank timers now JEDEC-exact). Findings recorded: the formatter never drives A12, so MR0 on-the-fly BC4 must not be programmed; ZQ placement 1 is inert because `mc_xddr3_training_plane` ties `demand_i` to 0 (filed as memory-controllers BUG-008); the maintenance slot's all-banks-idle rule blocks a victim PRE (MC-040). Abbreviations list added; the Micro Architect named as such. |

: Table 0.2: Revision history

## Document Purpose

This Micro-Architecture Specification (MAS) is the implementation-level view of
the scoria controller, the HAS (`../scoria_has/`) taken one level down. It is
what an RTL maintainer reads before touching the SystemVerilog and what a
verification engineer reads before writing checkers.

scoria is the DDR3 / LPDDR3 research controller of the family, in the role
pumice plays for DDR2 / LPDDR2. Since the Phase-2 extraction almost every block
it uses is owned by common-ip, and the common blocks' microarchitecture is
owned by the family MAS (`common-ip/docs/common_mas/`). This book therefore
does three things:

- states how scoria composes and configures the common planes, and what
  differs from pumice and from gabbro;
- keeps the DDR3-specific block pages (init sequencer, mode register, refresh
  controller, ZQ controller, write-leveling interface, DFI 3.1 formatter) at
  signal level, because scoria is where those blocks were designed;
- specifies the four DDR3 modes at the depth an implementer needs.

## Marking

| Marking | Meaning |
|----------------|----------------------------------------------------------------|
| built | present in scoria's RTL in the working tree on 2026-12-05 (after TASK-010) or in the common-ip block scoria instantiates; cited by file and line |
| not landed | part of the TASK-010 scope that the RTL does not have; stated in plain words where it applies |
| **Planned (MC-0xx)** | one of the four DDR3 modes; exists in no RTL |

: Table 0.3: Status markings

## Intended Audience

- RTL maintainers reviewing the TASK-010 rebuild, and the implementers of
  MC-037 to MC-040
- Verification engineers building on the scoria suites in `dv/tests/`, the
  Genesys2 sim gate and the common formal suites in `formal/mc_common/`
- The gabbro lane, which is the second consumer of every DDR3 mode

## Related Documents

| Document | Location | Content |
|---------------|--------------------------------------------------------|---------|
| Hardware Architecture Specification | `../scoria_has/` | the architecture this book expands (HAS 0.13) |
| design-requirements.md | `../design-requirements.md` | the delta analysis against JESD79-3F / JESD209-3C / DFI 3.1 |
| PRD | `../../PRD.md` | product requirements |
| common MAS | `common-ip/docs/common_mas/` | owns every common plane and leaf block |
| pumice MAS | `research-ip/pumice-ddr2-lpddr2/docs/pumice_mas/` | the structure this book follows; the DDR2 research controller |
| gabbro product config | `perf-efficient-ip/gabbro-ddr3-lpddr3/config/product_config.md` | the DDR3 product on the same DDR3 blocks |
| CSR reference | `../../regs/generated/docs/scoria_csr.md` | generated register documentation |
| memory-controllers MC-037..MC-040 | `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/task/open/` | the four DDR3 mode tasks |

: Table 0.4: Related documents

## Naming

The person who sets this design's direction is the Micro Architect. The
`Area` field in the property table names the maintaining area, not a person.

## Abbreviations

| Abbreviation | Meaning |
|------------------------|------------------------------------------------------------|
| A10 | DRAM address bit 10: selects auto precharge on RD/WR and all banks on PRE |
| A12 | DRAM address bit 12: on a DDR3 column command with MR0 OTF, 1 = BL8, 0 = BC4 |
| ACT | Activate command: opens a row in a bank |
| AL | Additive latency |
| AMBA | ARM Advanced Microcontroller Bus Architecture (AXI, AHB, APB) |
| APB | ARM AMBA Advanced Peripheral Bus |
| AR / AW | AXI read-address / write-address channel |
| AXI / AXI4 / AXI5 | ARM AMBA Advanced eXtensible Interface (version 4 / 5) |
| AxLEN | AXI burst length field, AWLEN / ARLEN (beats = AxLEN + 1); not the DRAM burst length |
| BC4 | DDR3 burst chop 4 |
| BL / BL4 / BL8 / BL16 | DRAM burst length (data beats per column command, set in MR0); not AxLEN |
| BRAM | FPGA block RAM |
| BUG / ISSUE / TASK | Tracker item prefixes: a defect, an open question, a work item |
| CA | Command/address bus (LPDDR2 and later, multiplexed) |
| CAM | Content-addressable memory: a store searched by key in one clock |
| CAS | Column address strobe; also shorthand for a column command |
| tCCD | Column-to-column command delay |
| CDC | Clock domain crossing |
| CKE | Clock enable: gates power-down and self-refresh |
| CL | CAS latency: read command to first data |
| CS | Chip select |
| CSR | Control and status register |
| CWL | CAS write latency: write command to first data |
| DDR / DDR2 / DDR3 / DDR4 / DDR5 | Double data rate SDRAM and its JEDEC generations |
| DFI | DDR PHY Interface: the controller-to-PHY protocol |
| DLL | Delay-locked loop |
| DQ / DQS | DRAM data pins / data strobe |
| DRAM | Dynamic random-access memory |
| DV | Design verification |
| tFAW | Four-activate window |
| FIFO | First-in, first-out queue |
| FPGA | Field-programmable gate array |
| FR-FCFS | First-ready, first-come first-served: ready row hits first, then oldest first |
| FSM | Finite state machine |
| FUB | Functional unit block: one leaf module of the controller |
| HAPPY | Hybrid Address-based Page Policy in DRAMs (retired predictor; see mc_page_policy) |
| HAS | Hardware Architecture Specification |
| ID | AXI transaction identifier |
| ISCA | International Symposium on Computer Architecture |
| JEDEC | The standards body that publishes the DRAM specifications |
| JESD79 / JESD209 | JEDEC DDR (JESD79-x) and LPDDR (JESD209-x) standards |
| KB / MB | Kilobytes / megabytes |
| LFSR | Linear feedback shift register |
| LPDDR / LPDDR2 / LPDDR3 / LPDDR4 | Low-power DDR SDRAM and its JEDEC generations |
| MAS | Micro-Architecture Specification |
| MC | Memory controller; also the memory-controllers tracker prefix (MC-nnn) |
| MHz | Megahertz |
| MPR | DDR3 multi-purpose register: a predefined read pattern used for read leveling (MR3) |
| MR / MRS | Mode register / Mode Register Set command |
| MRR / MRW | LPDDR mode register read / write |
| nCK | Number of DRAM clock cycles |
| NOP | No operation command |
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
| RLAST / WLAST | AXI last-beat flag on the read / write data channel |
| tRP | Precharge period (precharge to activate) |
| tRRD | Activate-to-activate, different banks |
| RTL | Register-transfer level: the synthesizable SystemVerilog |
| tRTP | Read-to-precharge delay |
| RTT / RTT_NOM / RTT_WR | DDR3 on-die termination value; nominal / dynamic write termination (MR1 / MR2) |
| tRTW | Read-to-write turnaround |
| SDRAM | Synchronous dynamic RAM |
| TB | Testbench |
| TCR | Temperature-compensated refresh |
| tWR | Write recovery time |
| WR / WRA | Write / write with auto precharge |
| tWTR | Write-to-read turnaround |
| XOR | Exclusive OR |
| tXPR | Reset/CKE-high to first valid command |
| ZQ / ZQCS / ZQCL | Output-driver impedance calibration; short / long calibration command |
| tZQCS | Short ZQ calibration time |

: Table 0.5: Abbreviations

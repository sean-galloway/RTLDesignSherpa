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

# Definitions and Abbreviations

## Abbreviations

| Abbreviation | Meaning |
|------------------------|------------------------------------------------------------|
| A10 | DRAM address bit 10: selects auto precharge on RD/WR and all banks on PRE |
| A7 | Artix-7, the Xilinx FPGA family on the Nexys A7 board |
| ACT | Activate command: opens a row in a bank |
| AHB | ARM AMBA Advanced High-performance Bus |
| AL | Additive latency |
| AMBA | ARM Advanced Microcontroller Bus Architecture (AXI, AHB, APB) |
| AP | Auto precharge: a column command that closes its row when done |
| APB | ARM AMBA Advanced Peripheral Bus |
| APD | Active power-down |
| AR / AW | AXI read-address / write-address channel |
| AXI / AXI4 / AXI5 / AXI4-Lite | ARM AMBA Advanced eXtensible Interface (version 4 / 5; Lite = single-beat subset) |
| AGG | Aggregation CAM (MC-044): gathers same-ID sub-burst transactions into one DRAM burst |
| AxLEN | AXI burst length field, AWLEN / ARLEN (beats = AxLEN + 1); not the DRAM burst length |
| B | AXI write-response channel |
| BA | Bank address |
| BANK_PICK | The per-bank pick core, `mc_cmd_arb_bank` (`SCHED_CORE = 1`) |
| BFM | Bus functional model: a testbench driver or monitor for one protocol |
| BL / BL4 / BL8 / BL16 | DRAM burst length (data beats per column command, set in MR0); not AxLEN |
| BUG / ISSUE / TASK | Tracker item prefixes: a defect, an open question, a work item |
| CA | Command/address bus (LPDDR2 and later, multiplexed) |
| CAM | Content-addressable memory: a store searched by key in one clock |
| CAS | Column address strobe; also shorthand for a column command |
| CBT | Command bus training (LPDDR4) |
| CDC | Clock domain crossing |
| CKE | Clock enable: gates power-down and self-refresh |
| CL | CAS latency: read command to first data |
| CMD | Command |
| CRC | Cyclic redundancy check |
| CSR | Control and status register |
| CWL | CAS write latency: write command to first data |
| DBI | Data bus inversion |
| DDR / DDR2 / DDR3 / DDR4 / DDR5 | Double data rate SDRAM and its JEDEC generations |
| DFI | DDR PHY Interface: the controller-to-PHY protocol |
| DIMM | Dual in-line memory module |
| DLL | Delay-locked loop |
| DMA | Direct memory access |
| DPD | Deep power-down (LPDDR2) |
| DQ / DQS | DRAM data pins / data strobe |
| DRAM | Dynamic random-access memory |
| DUT | Device under test |
| DV | Design verification |
| ECC | Error-correcting code |
| EMR / EMRS | Extended mode register / Extended Mode Register Set command |
| FF | Flip-flop (FPGA utilisation figure) |
| FIFO | First-in, first-out queue |
| FPGA | Field-programmable gate array |
| FR-FCFS | First-ready, first-come first-served: ready row hits first, then oldest first |
| FSM | Finite state machine |
| FUB | Functional unit block: one leaf module of the controller |
| HAS | Hardware Architecture Specification |
| ID | AXI transaction identifier |
| INCR / FIXED / WRAP | AXI burst types: incrementing / fixed-address / wrapping |
| IO | Input/output |
| IP | A reusable design block (intellectual property) |
| JEDEC | The standards body that publishes the DRAM specifications |
| JESD79 / JESD209 | JEDEC DDR (JESD79-x) and LPDDR (JESD209-x) standards |
| KB / MB | Kilobytes / megabytes |
| LUT | Look-up table (FPGA utilisation figure) |
| LPDDR / LPDDR2 / LPDDR3 / LPDDR4 | Low-power DDR SDRAM and its JEDEC generations |
| LSB / MSB | Least / most significant bit |
| MAS | Micro-Architecture Specification |
| MC | Memory controller; also the memory-controllers tracker prefix (MC-nnn) |
| MHz | Megahertz |
| MPC | Multi-purpose command (LPDDR4) |
| MR / MRS | Mode register / Mode Register Set command |
| MRR / MRW | LPDDR mode register read / write |
| MON / Ocelus | The family's monitor-bus packet format and the plane that writes it (`mc_ocelus_plane`) |
| NOP | No operation command |
| OCD | Off-chip driver impedance calibration (DDR2) |
| ODT | On-die termination |
| OOO | Out of order |
| OP | Mode-register operand field |
| PASR | Partial array self-refresh (LPDDR2) |
| PDE | Power-down entry |
| PERF | The performance-counter block (`mc_perf_counters`) and its PERF_* CSRs |
| PHY | Physical layer: the I/O block that drives the DRAM pins |
| PRE / PREA | Precharge one bank / all banks |
| QoS | AXI quality-of-service field (AxQOS) |
| R | AXI read-data channel |
| RAM / ROM / SRAM | Random-access / read-only / static random-access memory |
| RAS | Reliability, availability and serviceability; also DRAM row address strobe |
| RD / RDA | Read / read with auto precharge |
| RDL | SystemRDL, the register description language |
| REC | Record: one CAM entry per page chunk of an AXI transaction (MC-043) |
| REF / REFab / REFpb / REFPB | Refresh command; all-bank / per-bank refresh |
| RID | AXI read-data ID: the ID an R beat carries, matching its ARID |
| RL / WL | Read / write latency |
| RLAST | AXI read last: marks the final beat of a read burst |
| RTL | Register-transfer level: the synthesizable SystemVerilog |
| SDRAM | Synchronous dynamic RAM |
| SECDED | Single-error-correct, double-error-detect ECC |
| SKU | Stock-keeping unit: here, a fixed build configuration |
| SLVERR / DECERR | AXI slave-error / decode-error response |
| SoC | System on chip |
| SR / SRE / SRX | Self-refresh; self-refresh entry / exit |
| TB | Testbench |
| tCCD | Column-to-column command delay |
| TCSR | Temperature-compensated self-refresh (LPDDR2) |
| tDLLK | DLL lock time after a DLL reset |
| tFAW | Four-activate window |
| tINIT | Initialization wait time |
| tMRD | Mode-register-set command cycle time |
| tMRW | LPDDR2 mode-register-write command period |
| tRAS | Activate-to-precharge minimum |
| tRC | Activate-to-activate, same bank |
| tRCD | Activate-to-column delay |
| tREFI | Average refresh interval |
| tRFC | Refresh cycle time |
| tRP | Precharge period (precharge to activate) |
| tRRD | Activate-to-activate, different banks |
| tRTP | Read-to-precharge delay |
| tRTW | Read-to-write turnaround |
| tWR | Write recovery time |
| tWTR | Write-to-read turnaround |
| tXSDLL / tXSNR / tXSR | Self-refresh exit to a DLL-locked / non-read / any command |
| tZQCS | Short ZQ calibration time |
| tZQINIT | Initial ZQ calibration time (LPDDR2) |
| W | AXI write-data channel |
| WNS / WHS | Worst negative slack / worst hold slack (timing closure) |
| WR / WRA | Write / write with auto precharge |
| XOR | Exclusive OR |
| ZQ / ZQCS / ZQCL | Output-driver impedance calibration; short / long calibration command |

: Abbreviations

---

## Defined Terms

**Bank Timer** — A per-bank JEDEC "safe" timing tracker (`mc_bank_timer`). It is *not* a finite state machine: it is a set of preset/decrement countdown timers (tRCD, tRAS, tRC, tRP, precharge-block) plus a small open-row register and a single auto-precharge bit. The per-command `safe_*` outputs are combinational off the timers (one register stage). `mc_bank_timers` stamps one instance per (rank, bank).

**Characterization Knob** — A build-time or runtime CSR field intentionally exposed for performance sweeping during system characterization. Page policy, refresh policy, and address map are the principal knobs in this controller.

**Command Formatter** — `mc_xddr2_cmd_formatter` (inside `mc_dfi_cmd_path`): the module that translates the controller's abstract command record into DFI wire signals. A single module with a memtype branch — DDR2 drives ras/cas/we; LPDDR2 packs the 10-bit CA bus (two edges) onto `dfi_address`. It drives the phase-packed DFI buses directly; there is no separate packing stage.

**Command Arbiter / Pick Core** — `mc_cmd_arb_bank` (BANK_PICK), inside `mc_scheduler_plane`: the single command-pick core. It decodes each bank's head records against the bank and global timers, picks one bank, and with the record lock streams that record's column commands. Close-on-drain and the page policy decide auto-precharge. It emits one abstract DRAM command per cycle, plus an optional row command on the row lane (`DUAL_ISSUE`). The per-entry FR-FCFS core, `mc_cmd_arb_frfcfs`, was pumice's default until 2026-12-08 and is retired on pumice (MC-043).

**FR-FCFS** — First-Ready, First-Come-First-Served. The baseline DRAM scheduling policy: ready commands beat unready, row-hits beat row-misses, older entries beat younger on ties. Established by Rixner et al. (ISCA 2000). BANK_PICK applies it per bank to the head records.

**Gearing (two senses)** — (1) The internal DFI-rate split: one AXI/DFI word is spread across `DFI_RATE` DRAM beats and packed to per-phase buses by the DFI plane (`mc_xddr2_cmd_formatter` for commands, `mc_dfi_wr_serializer` / `mc_dfi_rd_aligner` for data). (2) Host-width gearing: `pumice_top_geared` inserts formally-verified AXI data-width converters so the host AXI data width can differ from the core width.

**Init Sequencer** — `mc_xddr2_init_sequencer` (in `mc_init_plane`): the cold-boot engine that issues the memtype-specific JEDEC MR/init sequence, driving MR loads and commands and holding off traffic until init completes.

**Page Hit / Row Hit** — An access whose target row matches the currently open row in the target bank. Avoids the tRP + tRCD penalty.

**Page Conflict / Row Miss** — An access whose target row differs from the currently open row in the target bank. Pays tRP + tRCD before the access can begin.

**Page Policy** — The strategy for when to close an open row. Static OPEN / CLOSE via `REFRESH_TUNING.page_policy_or`; the runtime idle-timeout mode (`fixed_open`) via `PAGE_POLICY_CFG.policy_mode` in `mc_page_policy`. The per-command auto-precharge decision is made in the pick core (close-on-drain, armed per bank by `mc_page_policy`).

**Record / Record Store** — `mc_axi4_rec_plane` (MC-043): each AR or AW becomes one record per DRAM page chunk it touches, held in `mc_rec_rd_cam` or `mc_rec_wr_cam` (16 per direction by default). A record carries its bank, row, starting column and the count of DRAM bursts left; the scheduler issues the bursts one at a time. Write data sits in a pool of burst slots.

**Head Record** — The oldest (and next-oldest) record of one bank in one direction, presented to the pick core by `mc_bank_head_records`. Pumice builds them exact: the record shown is the bank's true oldest eligible record.

**Record Lock** — `REC_LOCK`: once the pick core starts a record, it keeps issuing that record's bursts until the record drains or the lock ends (batch cap, an aged record, refresh or maintenance, or the streak cap).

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

# System Overview

## Top-Level Description

kestrel is delivered as three synthesizable modules and a shared package. The package, and the decode, immediate-generator and ALU blocks inside the core, are `riscv-ip/common-rv32i`'s, shared with the other falcon-suite cores and specified in the common-rv32i MAS ([rv32i_pkg](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/01_rv32i_pkg.md)); the kestrel register file `kestrel_regfile` is inside the core:

| Deliverable | File | Role |
|-------------|------|------|
| `rv32i_pkg` | `common-rv32i/rtl/includes/rv32i_pkg.sv` | Shared enums and the halt-cause encodings (single source of truth) |
| `kestrel_core` | `rtl/top/kestrel_core.sv` | The RV32I core: fetch port, data port, halt outputs, RVFI retire port |
| `kestrel_mem_loader` | `rtl/fub/kestrel_mem_loader.sv` | Optional board glue: two 64 KB distributed-RAM memories behind an AXIL slave, with load-then-run control of the core |
| `kestrel_mem_bram` | `rtl/fub/kestrel_mem_bram.sv` | Optional block-RAM memory system: one 16 KB registered-read array behind the same AXIL map, holding the core with `mem_wait` for one cycle per load, plus status registers; the Nexys A7 build uses it |

: kestrel deliverables

The core has no memory inside it. Integration therefore always means: core + instruction memory + data memory, where both memories honor the memory contract of Chapter 4 (combinational reads, or registered reads that hold the core with `mem_wait`). The two memory systems exist for boards: each lets a host load a program over AXIL before releasing the core from reset.

---

## System Context

### Figure 2.1: kestrel in a minimal system and in a loader-based SoC

![kestrel system context: minimal integration and loader-based integration](../assets/graphviz/kestrel_system_context.png)

The top region shows the minimal integration: `kestrel_core` with two independently provided memories. The bottom region shows the loader integration: `kestrel_mem_loader` supplies both memories and a run-control register; a host agent on the SoC interconnect (a CPU, a DMA engine, or a debug port) drives the loader's AXIL slave to load the image and start the core.

### Figure 2.2: kestrel on the Nexys A7 (block-RAM memory system)

![kestrel on the board: the UART-to-AXI4-Lite bridge, kestrel_core, kestrel_mem_bram and the LEDs](../assets/graphviz/kestrel_board_context.png)

The board build (`projects/fpga-systems/NexysA7/riscv-ip/kestrel`) is the loader integration with `kestrel_mem_bram` in place of the distributed-RAM loader: the same AXI4-Lite address map, block RAM with registered reads, and the core held one cycle per load with `mem_wait`. The host program is the same one that drives the cocotb simulation.

### Minimal Integration (No Loader)

Provide:
- A 32-bit-wide instruction memory with combinational read (`imem_addr` in, `imem_rdata` out, same cycle)
- A 32-bit-wide data memory with combinational read and a per-byte write merge honoring `dmem_wstrb` (word write `dmem_wdata`)

Tie `mem_wait` low and leave `imem_addr_next` open. This is the integration used by the simulation testbench `dv/tb/kestrel_tb_top.sv` (with a unified 64 Ki-word array serving both ports so self-modifying code works with no coherence path — a testbench choice, not a core feature).

### Loader Integration (Boards)

Provide:
- One clock (`aclk`) and one active-low reset (`aresetn`)
- An AXIL master able to write the loader's address map (AW/W/B and AR/R channels)
- Optionally, observation of `core_rst_n` and the two `o_dbg_busy_*` taps

The loader holds the core in reset while `CTRL.run == 0`, takes the program image over AXIL, and releases the core when software writes `CTRL.run = 1`. See Chapter 4 for the address map and programming sequence.

---

## Key Features

| Feature | Value |
|---------|-------|
| ISA | RV32I base integer, all 37 instructions (unpriv §2.1) |
| Microarchitecture | Single-cycle; no pipeline, no FSM in the datapath |
| Memory interface | Harvard: separate 32-bit fetch and data ports; combinational reads, or registered reads via `mem_wait` and `imem_addr_next` |
| Misaligned data | Halts (cause `0x4` load, `0x5` store); aligned accesses take one cycle |
| Exceptions | None delivered; six halt causes on `halt`/`halt_cause` ports |
| Observability | First-class RVFI retire channel (17 signals) plus halt ports |
| Board support | Optional AXIL loader with 64 KB imem + 64 KB dmem and run control, or the block-RAM system (16 KB unified, status registers) |
| Configuration | One core parameter (`RESET_ADDR`); eight parameters on each memory system |

: Key features

---

**Last Updated:** 2026-11-29

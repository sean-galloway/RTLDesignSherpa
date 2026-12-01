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

# System Overview and Context

## The core in its system

gyrfalcon ships, like peregrine, as a core and a cached top:

- **`gyrfalcon_core`** (built, stage 1): the out-of-order core with an instruction port and a data port of the cacheless contract (Chapter 4), a global hold `mem_wait`, three level interrupt inputs and the RVFI retire channel. The DV top `gyrfalcon_tb_top` puts a unified behavioral word memory behind both ports, the same memory as `peregrine_tb_top`.
- **`gyrfalcon_top`** (built, stage 5): the core with the shared I\$ (`rv32_icache`, `FETCH_W = 2`), amber as the D\$, the uncached port, the CLINT and the AXI4 arbiter, behind one AXI4 master, with peregrine_top's interface so the same system glue serves both cores. Its stalls are per port: an I\$ refill stops fetch and a D\$ miss stops the LSU, while the rest of the machine runs. The DV top `gyrfalcon_sys_tb_top` puts peregrine's behavioral AXI4 memory behind it.

![gyrfalcon in context](../assets/graphviz/gyrfalcon_system_context.png)

**Source:** [gyrfalcon_system_context.dot](../assets/graphviz/gyrfalcon_system_context.dot)

## The machine at a glance

The canonical shape (S&L §4.3): an in-order front end, out-of-order execution, an in-order back end.

| Part | Order | What happens |
|------|-------|--------------|
| Fetch | in order | The PC addresses the instruction port, which returns the 8-byte-aligned pair holding it; one or two words land in a two-slot fetch buffer (stage 3). The predictor looks up both; a word predicted taken ends the pair and fetch continues at its target (stage 4) |
| Decode, rename, dispatch | in order | Two a cycle (stage 3), the second seeing the first's rename. Decode; read the speculative map for the sources; take a free physical register for rd; allocate the ROB entry; insert into a reservation station (and, for a store, a store-buffer entry) |
| Issue and execute | out of order | Each station selects its oldest ready entry; ALU0 and ALU1 execute in one cycle; the LSU computes the address, forwards from the store buffer or reads memory; results broadcast on CDB0 / CDB1 |
| Commit | in order | The ROB head retires, and the entry behind it with it when both are plain completed instructions (stage 3): a store's buffer entry becomes committed, the committed map takes rd, the old mapping returns to the free list. Traps, interrupts and recovery happen here. The serializing instructions execute here alone (a CSR op in the head CSR unit), and in gyrfalcon-A (stage 6) an LR, SC or AMO executes here in the head A unit, reading and writing memory once the committed stores have drained, while younger work runs behind it (a load behind it waits until it commits) |
| Store drain | in order | Committed stores leave the store buffer for memory, oldest first |

: The machine, front to back

## What is shared with the rest of the suite

gyrfalcon's ISA is peregrine's exactly in the baseline flavor, so every peregrine battery carries over unchanged (PRD §1). The blocks both cores use live in common-rv32i and are specified once, in the common-rv32i MAS:

| Block | gyrfalcon use | Stage | Specification |
|-------|---------------|-------|---------------|
| `rv32i_decode` | Decode, `ZICSR = 1`, `M_EXT` (stage 2), `A_EXT` (stage 6) | 1 | [rv32i_decode](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/02_rv32i_decode.md) |
| `rv32i_imm_gen` | Immediates | 1 | [rv32i_imm_gen](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/03_rv32i_imm_gen.md) |
| `rv32i_alu` | ALU0 and ALU1 | 1 | [rv32i_alu](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/04_rv32i_alu.md) |
| `rv32_csr` | The CSR file, read and written at the ROB head | 1 | [rv32_csr](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/06_rv32_csr.md) |
| `rv32_mdu` | The M unit behind ALU1's station | 2 | [rv32_mdu](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/07_rv32_mdu.md) |
| `rv32_bpred` | BTB + BHT, `FETCH_W = 2`, trained at commit | 4 | [rv32_bpred](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/08_rv32_bpred.md) |
| `rv32_icache` | I\$, `FETCH_W = 2` | 5 | [rv32_icache](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/09_rv32_icache.md) |
| `rv32_clint`, `rv32_uc_axi`, `rv32_axi4_arb` | Timer, uncached port, fabric | 5 | [rv32_clint](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/10_rv32_clint.md), [rv32_uc_axi](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/11_rv32_uc_axi.md), [rv32_axi4_arb](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/12_rv32_axi4_arb.md) |

: Shared blocks

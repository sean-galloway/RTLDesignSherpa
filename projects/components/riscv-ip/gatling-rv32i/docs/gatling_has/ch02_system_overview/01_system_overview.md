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

# System Overview

## gatling in a system

### Figure 2.1: gatling in a system

![gatling system context: minimal integration and the board build](../assets/graphviz/gatling_system_context.png)

The top region is the minimal integration: `gatling_core` with `XCELL_EN = 0` and two integrator-provided registered-read memories, addressed by context and address, and a trace consumer on the RVFI port. The bottom region is the board build: `gatling_mem_bram` supplies one 16 KB bank per context, the per-context run bits and the status registers, and a host (the UART-to-AXI4-Lite bridge on the Nexys A7, or any AXI4-Lite master) loads a held context's bank and releases it while the other contexts keep running.

## The tetrad

### Figure 2.2: gatling_tetrad

![gatling_tetrad: the core, the Xcell unit and one of NUM_HARTS cells](../assets/graphviz/gatling_tetrad.png)

`gatling_tetrad` is gatling with Xcell built. The core hands each Xcell instruction, in its X stage, to the Xcell unit, which answers in the same cycle whether it completes (`xc_ok`). The unit drives, per context, that context's cell: the input memory's read port, the result memory's write port and the alu-infer issue and retire handshakes. One cell is drawn; there is one per context. The program memory stays outside on the core's `imem_*` / `dmem_*` ports, as in every build. The bar is the tetrad's edge: the ports that stand in for the parts of the cell that are not built yet (Chapter 4, Table 4.8).

## Module hierarchy

```
gatling_tetrad
├── reset_sync         u_reset_sync   (synchronized reset for the Xcell unit and the cells)
├── gatling_core       u_core         (XCELL_EN = 1)
│   ├── reset_sync     u_reset_sync
│   ├── rv32i_decode   u_decode       common-rv32i
│   ├── rv32i_imm_gen  u_imm_gen      common-rv32i
│   ├── gatling_regfile u_regfile
│   └── rv32i_alu      u_alu          common-rv32i
├── gatling_xcell      u_xcell
└── g_cell[NUM_HARTS]
    ├── cell_mem_in    u_mem_in       compute-eng-ip cell
    ├── alu_infer_top  u_alu          compute-eng-ip alu-infer
    └── cell_mem_out   u_mem_out      compute-eng-ip cell

gatling_mem_bram                      (board memory system, beside the core)
├── axil4_slave_wr     u_axil_wr      rtl/amba
└── axil4_slave_rd     u_axil_rd      rtl/amba
```

The decode, immediate generator, ALU and ISA package (`rv32i_pkg`) are common-rv32i's, shared with kestrel and the other riscv-ip cores. gatling instantiates them unchanged; the GATLING MAS chapter 2 lists the parameters gatling sets and links to the common-rv32i MAS for their internals.

## Clock and reset

Every gatling block runs on one clock (`clk`; `aclk` on `gatling_mem_bram`). Reset is active-low and asynchronous on the pins. `gatling_core` synchronizes `rst_n` itself (`reset_sync`, three flops), and `gatling_tetrad` synchronizes a second copy for the Xcell unit and the cells. Until its synchronized reset releases, the core fetches nothing. `gatling_mem_bram` takes `aresetn` as it arrives; the board top synchronizes it.

## Contexts and the run bits

Each context has a run bit, `hart_run[c]`. While it is 0 the context is held: its PC reads `RESET_ADDR`, its halt state clears, and any of its instructions in flight is discarded. When it rises the context fetches `RESET_ADDR` in its next slot. On the board the run bits are `gatling_mem_bram`'s CTRL register, so a host can stop, reload and restart one context while the others keep running.

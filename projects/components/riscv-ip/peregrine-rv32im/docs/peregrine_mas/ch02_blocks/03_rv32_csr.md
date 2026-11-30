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

# rv32_csr in peregrine

**Module:** `rv32_csr.sv` (riscv-ip/common-rv32i), with its constants in `rv32_csr_pkg`

The machine-mode CSR file and the registered interrupt decision are a common-rv32i block since common-rv32i TASK-004. The register map, write masks, update priority and interrupt decision are documented in the common-rv32i MAS: [rv32_csr](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/06_rv32_csr.md), with the mcause codes and CSR addresses in [rv32_csr_pkg](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/05_rv32_csr_pkg.md). The programmer's view is in the HAS ("Programmer-Visible Machine State and Traps"). This section covers only how peregrine builds and wires it.

## Instance

`u_csr` in `peregrine_core`: read in EX by the CSR instruction there, written by the MEM-stage commit.

<!-- GEN:inst:peregrine_core:u_csr -->

| Parameter | Default in the block | Set by peregrine to |
|----------------|--------------|------------------------------|
| `M_EXT` | `1'b0` | `1'b1` |
| `A_EXT` | `1'b0` | the default |
| `BUSERR_EN` | `1'b0` | `CACHE_EN` |

: u_csr (rv32_csr) parameters in peregrine_core

| Port | Dir | Width | Connected to |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | `clk` |
| `rst_n` | input | `1` | `w_aresetn` |
| `raddr` | input | `[11:0]` | `ex_csr_addr` |
| `rdata` | output | `[31:0]` | `ex_csr_rdata` |
| `r_exists` | output | `1` | `ex_csr_exists` |
| `wen` | input | `1` | `mem_csr_wen` |
| `waddr` | input | `[11:0]` | `ex_mem_q.insn[31:20]` |
| `wdata` | input | `[31:0]` | `ex_mem_q.csr_wdata` |
| `trap_take` | input | `1` | `csr_trap_take` |
| `trap_cause` | input | `[31:0]` | `csr_trap_cause` |
| `trap_epc` | input | `[31:0]` | `csr_trap_epc` |
| `trap_tval` | input | `[31:0]` | `csr_trap_tval` |
| `mret_take` | input | `1` | `mem_mret` |
| `irq_block` | input | `1` | `w_irq_block` |
| `irq_software` | input | `1` | `irq_software` |
| `irq_timer` | input | `1` | `irq_timer` |
| `irq_external` | input | `1` | `irq_external` |
| `irq_buserr` | input | `1` | `irq_buserr` |
| `buserr_info` | input | `[31:0]` | `buserr_info` |
| `buserr_clear` | output | `1` | `buserr_clear` |
| `mtvec` | output | `[31:0]` | `csr_mtvec` |
| `mepc` | output | `[31:0]` | `csr_mepc` |
| `irq_pending` | output | `1` | `csr_irq_pending` |
| `irq_cause` | output | `[31:0]` | `csr_irq_cause` |

: u_csr (rv32_csr) connections in peregrine_core

<!-- /GEN -->

A value in the last column that is a parameter name is the enclosing module's own parameter of that name, passed through. The tables are generated from the instantiation by `gen_port_tables.py`.

## What peregrine Relies On

- **`M_EXT = 1`, `A_EXT` at its default 0:** `misa` reads `0x4000_1100` (RV32IM).
- **`BUSERR_EN = CACHE_EN`.** The cached build has interrupt 16 and `mbuserr` (0x7C0); the cacheless build has neither, and `peregrine_core` ignores `irq_buserr` and `buserr_info` there.
- **Read port in EX.** `raddr` is the CSR field of the instruction in EX (`ex_csr_addr`); `rdata` becomes `rd`'s result (it replaces the ALU result in `alu_y`) and `r_exists = 0` makes the instruction illegal (`ex_csr_ill`, with the read-only check on address bits 11:10).
- **One commit per cycle, from MEM.** `wen` is `mem_csr_wen`; `trap_take` is `wb_trap | mem_trap`, with the cause, `mepc` and `mtval` taken from WB on a bus fault and from MEM otherwise (`csr_trap_*`); `mret_take` is `mem_mret`. They never coincide.
- **`irq_block` is the mret progress rule** (`w_irq_block`, TASK-007): from an `mret`'s commit until the next instruction commits, the registered `irq_pending` stays low.
- **`irq_pending` and `irq_cause` are registered** in the block, so the commit point and the EX interrupt path read flops. They are sampled in MEM (`mem_irq_lv`) and in EX (`ex_m_irq`, which latches the cause into `r_ex_irq_cause`).
- **`mtvec` and `mepc`** drive the MEM redirect target (`mem_redirect_pc`) and the WB record's next PC.

---

**Last Updated:** 2026-11-29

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

# Shared Blocks

peregrine reuses these blocks unchanged. Their documentation is with their owners; this chapter records how peregrine builds and wires the ones the core instantiates. The common-rv32i blocks of chapter 2 (`rv32_bpred`, `rv32_csr`, `rv32_mdu`, `rv32_icache`, `rv32_clint`, `rv32_uc_axi`, `rv32_axi4_arb`) have their own sections above.

| Block | Owner | Used as | Documentation |
|-------|-------|---------|---------------|
| `rv32i_pkg` | riscv-ip/common-rv32i | ALU-op enum; the halt-cause encodings peregrine reuses as in-pipeline exception codes | [rv32i_pkg](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/01_rv32i_pkg.md) |
| `rv32_csr_pkg` | riscv-ip/common-rv32i | mcause codes and CSR addresses (out of `peregrine_pkg` since common-rv32i TASK-004) | [rv32_csr_pkg](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/05_rv32_csr_pkg.md) |
| `rv32i_decode` | riscv-ip/common-rv32i | ID decode, `u_decode` | [rv32i_decode](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/02_rv32i_decode.md) |
| `rv32i_imm_gen` | riscv-ip/common-rv32i | ID immediate, `u_imm_gen` | [rv32i_imm_gen](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/03_rv32i_imm_gen.md) |
| `rv32i_alu` | riscv-ip/common-rv32i | EX ALU, `u_alu` | [rv32i_alu](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/04_rv32i_alu.md) |
| `kestrel_regfile` | riscv-ip/kestrel-rv32i | `u_regfile`: 2 combinational reads, 1 write, no reset; x0 is kept zero by the core | kestrel MAS |
| `reset_sync` | rtl/cdc | `u_reset_sync` (core) and `u_rst_sync` (wrapper): three-stage reset synchronizer | rtl-cdc book |
| `arbiter_round_robin` | rtl/common | Inside `rv32_axi4_arb` | rtl-common book |
| `amber_top` | cache-ip/amber-mesi-l1 | The D\$ inside `peregrine_top` ("peregrine_top (D-side wrapper)") | amber MAS |

: Blocks peregrine reuses

## rv32i_decode

`M_EXT = 1` and `ZICSR = 1` (PRD P11): the `m_op`, `csr_op` and `mret` outputs are live, `halt_cause` carries trap causes (the core's `id_exc_cause`), and `wfi` decodes as a no-op. The core leaves `imm_sel`, `dmem_size` and `csr_stub` open: the immediate comes from `rv32i_imm_gen`, the access size from `funct3`, and the CSR instructions from `csr_op`. At the defaults (both 0) the new outputs are constant 0, so kestrel, merlin and gatling elaborate the logic they always had.

<!-- GEN:inst:peregrine_core:u_decode -->

| Parameter | Default in the block | Set by peregrine to |
|----------------|--------------|------------------------------|
| `M_EXT` | `1'b0` | `1'b1` |
| `ZICSR` | `1'b0` | `1'b1` |
| `A_EXT` | `1'b0` | the default |

: u_decode (rv32i_decode) parameters in peregrine_core

| Port | Dir | Width | Connected to |
|----------------------|----------|------------|----------------------------------|
| `insn` | input | `[31:0]` | `id_insn` |
| `alu_op` | output | `rv32i_pkg::alu_op_e` | `id_alu_op` |
| `imm_sel` | output | `rv32i_pkg::imm_sel_e` | open |
| `alu_src_a_pc` | output | `1` | `id_alu_src_a_pc` |
| `alu_src_b_imm` | output | `1` | `id_alu_src_b_imm` |
| `rd_wen` | output | `1` | `id_rd_wen` |
| `dmem_req` | output | `1` | `id_dmem_req` |
| `dmem_we` | output | `1` | `id_dmem_we` |
| `dmem_size` | output | `[1:0]` | open |
| `branch` | output | `1` | `id_branch` |
| `jump` | output | `1` | `id_jump` |
| `jalr` | output | `1` | `id_jalr` |
| `halt_cause` | output | `[3:0]` | `id_exc_cause` |
| `csr_stub` | output | `1` | open |
| `m_op` | output | `1` | `id_m_op` |
| `csr_op` | output | `1` | `id_csr_op` |
| `mret` | output | `1` | `id_mret` |
| `a_op` | output | `1` | open |

: u_decode (rv32i_decode) connections in peregrine_core

<!-- /GEN -->

## rv32i_imm_gen

<!-- GEN:inst:peregrine_core:u_imm_gen -->

| Port | Dir | Width | Connected to |
|----------------------|----------|------------|----------------------------------|
| `insn` | input | `[31:0]` | `id_insn` |
| `imm` | output | `[31:0]` | `id_imm` |

: u_imm_gen (rv32i_imm_gen) connections in peregrine_core

<!-- /GEN -->

## rv32i_alu

The compare flags are left open, as in kestrel and merlin: the core resolves branches on its own comparator (`cmp_eq`, `cmp_lt`) on the forwarded branch operands. `a` is the PC for AUIPC / JAL, 0 for LUI, otherwise the forwarded rs1; `b` is the immediate or the forwarded rs2.

<!-- GEN:inst:peregrine_core:u_alu -->

| Port | Dir | Width | Connected to |
|----------------------|----------|------------|----------------------------------|
| `op` | input | `rv32i_pkg::alu_op_e` | `id_ex_q.alu_op` |
| `a` | input | `[31:0]` | `alu_a` |
| `b` | input | `[31:0]` | `alu_b` |
| `y` | output | `[31:0]` | `alu_y_raw` |
| `eq` | output | `1` | open |
| `lt` | output | `1` | open |
| `ltu` | output | `1` | open |

: u_alu (rv32i_alu) connections in peregrine_core

<!-- /GEN -->

A value in the last column that is a parameter name is the enclosing module's own parameter of that name, passed through. The tables are generated from the instantiation by `gen_port_tables.py`.

---

**Last Updated:** 2026-11-29

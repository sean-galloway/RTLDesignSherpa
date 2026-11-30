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

# rv32i_decode (kestrel instance)

`rv32i_decode` is a `riscv-ip/common-rv32i` block (`common-rv32i/rtl/fub/rv32i_decode.sv`), shared by kestrel, merlin, gatling, peregrine and gyrfalcon. Its truth table, parameters, outputs and the reasoning behind its rows are specified in the common-rv32i MAS, [rv32i_decode](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/02_rv32i_decode.md). This section records only how kestrel instantiates it.

## Instance and Parameters

One instance, `u_decode` in `kestrel_core` (`rtl/top/kestrel_core.sv`). kestrel overrides neither parameter, so it builds the decoder at its defaults:

| Parameter | kestrel value | Effect in kestrel |
|-----------|---------------|-------------------|
| `M_EXT` | `1'b0` (default) | The M encodings (OP, funct7 `0000001`) halt as illegal, cause `0xF`; `m_op` is constant 0 |
| `ZICSR` | `1'b0` (default) | The six Zicsr forms raise `csr_stub` (zero writeback); MRET retires as a NOP with pc+4 fall-through; WFI and every other privileged imm12 halt as illegal; the rd/rs1-must-be-zero check on privileged encodings is off; `csr_op` and `mret` are constant 0 |

: rv32i_decode parameters as kestrel builds it

## Port Connections

| Port | Width | kestrel net | Use in kestrel |
|------|-------|-------------|----------------|
| `insn` | 32 | `insn` (= `imem_rdata`) | the fetched word |
| `alu_op` | `alu_op_e` | `alu_op` | `u_alu.op` |
| `imm_sel` | `imm_sel_e` | open | `rv32i_imm_gen` selects the format from the opcode itself |
| `alu_src_a_pc` | 1 | `alu_src_a_pc` | source-A mux: pc or `rs1_data` |
| `alu_src_b_imm` | 1 | `alu_src_b_imm` | source-B mux: `imm` or `rs2_data` |
| `rd_wen` | 1 | `rd_wen` | `rd_wen_eff`, `rd_wb` |
| `dmem_req` | 1 | `dec_dmem_req` | `dmem_req = dec_dmem_req & w_aresetn & ~halt_q` |
| `dmem_we` | 1 | `dmem_we` | internal only: `ls_load`/`ls_store`, the LALIGN/SALIGN select, the RVFI masks (no `dmem_we` port on the core) |
| `dmem_size` | 2 | open | the core takes the size from `funct3[1:0]` |
| `branch` | 1 | `branch` | `branch_taken = branch & branch_cond` |
| `jump` | 1 | `jump` | next-PC mux, link writeback, `misalign_link` |
| `jalr` | 1 | `jalr` | next-PC mux, link writeback, `misalign_link` |
| `halt_cause` | 4 | `dec_halt_cause` | ORed into `halt_cause_eff` |
| `csr_stub` | 1 | `csr_stub` | writeback zero row |
| `m_op` / `csr_op` / `mret` | 1 / 1 / 1 | open | constant 0 at `M_EXT = ZICSR = 0` |

: u_decode port connections (eleven of sixteen outputs connected)

## What kestrel Relies On

- Decode raises causes 1, 2 and `F` only; causes 3-5 are the core's (Ch. 4.2, 4.3).
- Decode sets `rd_wen` on none of its halt rows. `rd_wen_eff` depends on this to leave `branch_taken` and `dec_halt_cause` off the register-write enable (kestrel_core chapter).
- Every branch, JAL and AUIPC row sets `alu_src_a_pc`; JALR, loads and stores take `rs1`. The ALU's eq/lt/ltu flags are therefore not usable for branches, and the core does not connect them (rv32i_alu section).

---

**Last Updated:** 2026-11-29

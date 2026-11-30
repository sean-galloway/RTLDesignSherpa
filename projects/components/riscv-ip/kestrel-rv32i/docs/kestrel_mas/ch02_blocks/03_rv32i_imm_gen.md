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

# rv32i_imm_gen (kestrel instance)

`rv32i_imm_gen` is a `riscv-ip/common-rv32i` block (`common-rv32i/rtl/fub/rv32i_imm_gen.sv`). Its format table and opcode select are specified in the common-rv32i MAS, [rv32i_imm_gen](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/03_rv32i_imm_gen.md). This section records only how kestrel instantiates it.

## Instance and Connections

One instance, `u_imm_gen` in `kestrel_core`. The block has no parameters.

| Port | Width | kestrel net | Use in kestrel |
|------|-------|-------------|----------------|
| `insn` | 32 | `insn` (= `imem_rdata`) | the fetched word |
| `imm` | 32 | `imm` | source-B mux; LUI writeback row; next-PC targets (`pc + imm`, `rs1_data + imm`); the low bits `imm[1:0]` feed `ls_offset`, `tgt_lo_pc` and `tgt_lo_jalr` |

: u_imm_gen port connections

## What kestrel Relies On

The immediate is selected by the major opcode `insn[6:2]` alone, not by decode's `imm_sel` (which kestrel leaves open), so `imm` is ready alongside the register-file read rather than after the decode table (2026-10-20, the block-RAM critical path). kestrel uses `imm[1:0]` in three two-bit adds that keep the misalign tests and the byte-lane rotation off the 32-bit carry chain (Ch. 4.2, 4.3).

---

**Last Updated:** 2026-11-29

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

# Package Types and Top-Level Wiring

## rv32i_pkg

`rv32i_pkg` (`common-rv32i/rtl/includes/rv32i_pkg.sv`) is the shared type and encoding source, owned by `riscv-ip/common-rv32i`; its enums and constants are specified in the common-rv32i MAS, [rv32i_pkg](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/01_rv32i_pkg.md). kestrel pulls it in with `-f $RV32I_COMMON_ROOT/rtl/filelists/rv32i_pkg.f` and `kestrel_core` imports it (`import rv32i_pkg::*;`). What kestrel uses from it:

| Item | Where kestrel uses it |
|------|-----------------------|
| `alu_op_e` | the `alu_op` net between `u_decode` and `u_alu` |
| `imm_sel_e` | nowhere: decode's `imm_sel` output is left open |
| `HALT_NONE` `HALT_IALIGN` `HALT_LALIGN` `HALT_SALIGN` | `halt_cause_eff` in `kestrel_core` (causes 0, 3, 4, 5) |
| `HALT_ECALL` `HALT_EBREAK` `HALT_ILL` | raised inside `u_decode` (causes 1, 2, `F`); they reach the core on `dec_halt_cause` |

: rv32i_pkg items kestrel uses

The halt-cause ownership split: causes 1, 2 and `F` belong to decode; causes 3-5 belong to the core, because they need the resolved next PC and branch decision, or the access address, that decode cannot see.

## Top-Level Wiring (kestrel_core)

The instance map every maintainer should be able to redraw from memory:

| Net(s) | Driver → Load | Notes |
|--------|---------------|-------|
| `insn = imem_rdata` | fetch → decode, imm_gen, regfile addrs, RVFI | `opcode = insn[6:0]`, `funct3 = insn[14:12]` |
| Control bundle (11 of 16 outputs connected) | `u_decode` → muxes, regfile, L/S datapath, halt | keyed on `{opcode, funct3, funct7}`; `imm_sel`, `dmem_size`, `m_op`, `csr_op`, `mret` open (rv32i_decode section) |
| `imm` | `u_imm_gen` → `alu_src_b` mux, writeback (LUI), next-PC adders, two-bit offset adds | |
| `rs1_data` / `rs2_data` | `u_regfile` → source muxes, comparator, store-data rotators | read addrs from `insn[19:15]` / `insn[24:20]` |
| `alu_y` | `u_alu` → dmem address, writeback mux | ALU flags unconnected (ruling, rv32i_alu section); not a next-PC source |
| `cmp_eq`, `cmp_lt` → `branch_cond` → `branch_taken` | core comparator → next-PC mux, `misalign_branch` | one 33-bit signed compare, operands zero- or sign-extended by `funct3[1]`; funct3 selects the condition |
| `next_pc` | next-PC mux → `pc_d` → PC register and `imem_addr_next`; `rvfi_pc_wdata` | JAL/JALR, taken branch, pc+4, with its own adders |
| `w_aresetn` | `u_reset_sync` → every flop and reset gate in the core | `rst_n` synchronized, N = 3 |
| `rd_wdata` / `rf_wen` / `rf_waddr` | writeback mux + gates → `u_regfile` | `rf_wen` is `rd_wen_eff` or reset, `rf_waddr = w_aresetn ? insn[11:7] : 0`; x0 kept zero by writes: reset writes zero to entry 0, and an x0 write takes the mux's zero row |
| L/S nets (`ls_*`, `dmem_*`) | core rotators → dmem pins | offset from `rs1_data[1:0] + imm[1:0]`; `ls_misalign` joins the halt causes |
| Halt nets (`halt_*`, `misalign_target`, `ls_misalign`) | core → halt ports, `halt_q` | `halt_cause_eff` is the OR of `dec_halt_cause`, `HALT_IALIGN` when `misalign_target`, and `HALT_SALIGN`/`HALT_LALIGN` (by `dmem_we`) when `ls_misalign` (Ch. 4.3) |
| RVFI bundle (17) | core aggregation assigns → top ports | rules in Chapter 4 |

: kestrel_core internal wiring map

## Reset Discipline

All sequential logic uses the shared `reset_defs.svh` macros (`ALWAYS_FF_RST`, `RST_ASSERTED`) on the internal reset `w_aresetn`, which `u_reset_sync` (`reset_sync`, N = 3, `ASYNC_ASSERT = 1`) derives from the port `rst_n`: asynchronous assert, deassert synchronized over three flops. The register file has no reset (it is plain storage, mapped to distributed RAM; software initializes it); the PC clears to `RESET_ADDR`; `halt_q` and `retire_count` clear to zero. The loader applies the same macros with `aresetn`, and its `core_rst_n` output is the core's actual reset in loader integrations.

---

**Last Updated:** 2026-11-29

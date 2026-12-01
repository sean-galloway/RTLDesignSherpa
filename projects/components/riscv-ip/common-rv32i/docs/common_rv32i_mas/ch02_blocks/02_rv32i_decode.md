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

# rv32i_decode

**File:** `rtl/fub/rv32i_decode.sv` (filelist `rtl/filelists/fub/rv32i_decode.f`)

## Purpose

The RV32I decoder: one combinational truth table from `{opcode, funct3, funct7}` to the datapath control bundle every core consumes, plus the three halt causes decode can see (ecall, ebreak, illegal). Three parameters extend it in place rather than through a wrapper (peregrine PRD P11): `M_EXT` decodes the M extension, `ZICSR` turns the CSR class and `mret` into real operations, and `A_EXT` (gyrfalcon-A, riscv-ip/gyrfalcon-rv32ima TASK-001 stage 6) decodes LR / SC and the nine word AMOs. With all three at 0 the extension outputs are constant 0 and every other output is the decoder kestrel, merlin and gatling were built on.

## Parameters

<!-- GEN:params:rv32i_decode -->

| Parameter | Kind | Type | Default | Legal range | Description |
|----------------|----------|------------|--------------|--------------|------------------------------|
| `M_EXT` | parameter | `bit` | `1'b0` | 0 or 1 | 1: decode the M extension onto m_op; 0: those encodings are illegal |
| `ZICSR` | parameter | `bit` | `1'b0` | 0 or 1 | 1: CSR class as csr_op, mret as a trap return, WFI a no-op, priv rd/rs1 checked; 0: kestrel CSR stub |
| `A_EXT` | parameter | `bit` | `1'b0` | 0 or 1 | 1: decode LR / SC and the nine word AMOs onto a_op (gyrfalcon-A); 0: the AMO opcode is illegal |

: rv32i_decode parameters

<!-- /GEN -->

## Ports

<!-- GEN:ports:rv32i_decode -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `insn` | input | `[31:0]` | Instruction word (32 bits; RV32I has no compressed encodings here) |
| `alu_op` | output | `rv32i_pkg::alu_op_e` | ALU operation (rv32i_pkg::alu_op_e) |
| `imm_sel` | output | `rv32i_pkg::imm_sel_e` | Immediate format (rv32i_pkg::imm_sel_e); rv32i_imm_gen does not read it |
| `alu_src_a_pc` | output | `1` | ALU operand A is the PC (branches, JAL, AUIPC), else rs1 |
| `alu_src_b_imm` | output | `1` | ALU operand B is the immediate, else rs2 |
| `rd_wen` | output | `1` | The instruction writes rd |
| `dmem_req` | output | `1` | Load or store |
| `dmem_we` | output | `1` | Store |
| `dmem_size` | output | `[1:0]` | Access size: 00 byte, 01 half, 10 word |
| `branch` | output | `1` | Conditional branch (funct3 selects the compare) |
| `jump` | output | `1` | JAL |
| `jalr` | output | `1` | JALR |
| `halt_cause` | output | `[3:0]` | rv32i_pkg HALT_* code: NONE, ECALL, EBREAK or ILL |
| `csr_stub` | output | `1` | ZICSR=0: CSR-class instruction, retired with a zero writeback |
| `m_op` | output | `1` | M_EXT: funct3 selects the op |
| `csr_op` | output | `1` | ZICSR: funct3 selects the op |
| `mret` | output | `1` | ZICSR=1: mret (a trap return); 0 when ZICSR=0 |
| `a_op` | output | `1` | A_EXT: insn[31:27] selects the op |

: rv32i_decode ports

<!-- /GEN -->

## Behavior

### Figure 2.1: rv32i_decode truth table

![rv32i_decode truth table](../assets/graphviz/rv32i_decode.png)

The block is one `always_comb`: a default bundle (no operation: `alu_op = ADD`, `imm_sel = I`, every enable 0, `halt_cause = HALT_NONE`), then one `unique casez` on the 17-bit key `{insn[6:0], insn[14:12], insn[31:25]}`. Fields that carry immediate bits are wildcards (`F3_DC`, `F7_DC`). Anything not listed below takes the `default` arm: `halt_cause = HALT_ILL` with every other output at its default.

| Class | Key | Outputs set (beyond the default) |
|-------|-----|----------------------------------|
| R-type (10) | OP, funct3, funct7 = 0000000 (or 0100000 for SUB, SRA) | `alu_op`, `rd_wen` |
| M extension (8) | OP, any funct3, funct7 = 0000001 | `M_EXT=1`: `m_op`, `rd_wen`. `M_EXT=0`: `halt_cause = HALT_ILL` |
| A extension (11) | AMO (0101111), funct3 = 010; funct5 = `insn[31:27]` is LR (00010, rs2 = 0), SC (00011), or one of the nine AMOs (add, swap, xor, and, or, min, max, minu, maxu); any aq / rl | `A_EXT=1`: `a_op`, `rd_wen` (the core reads funct5). Otherwise, including `A_EXT=0`, an LR with rs2 != 0, any other funct5 (Zacas's 00101 among them) or width: `halt_cause = HALT_ILL` |
| I-type ALU (9) | OP-IMM, funct3; SLLI / SRLI / SRAI also funct7 | `alu_op`, `alu_src_b_imm`, `rd_wen` |
| Loads (5) | LOAD, funct3 in {000, 001, 010, 100, 101} | `alu_op = ADD`, `alu_src_b_imm`, `rd_wen`, `dmem_req`, `dmem_size` (00, 01, 10, 00, 01) |
| Stores (3) | STORE, funct3 in {000, 001, 010} | `alu_op = ADD`, `imm_sel = S`, `alu_src_b_imm`, `dmem_req`, `dmem_we`, `dmem_size` |
| Branches (6) | BRANCH, funct3 in {000, 001, 100, 101, 110, 111} | `imm_sel = B`, `alu_src_a_pc`, `alu_src_b_imm`, `branch` (the ALU adds PC + imm, the target) |
| JAL | JAL, any | `imm_sel = J`, `alu_src_a_pc`, `alu_src_b_imm`, `rd_wen`, `jump` |
| JALR | JALR, funct3 = 000 | `alu_src_b_imm`, `rd_wen`, `jalr` |
| LUI | LUI, any | `imm_sel = U`, `alu_src_b_imm`, `rd_wen` (`alu_src_a_pc = 0`: see the note below) |
| AUIPC | AUIPC, any | `imm_sel = U`, `alu_src_a_pc`, `alu_src_b_imm`, `rd_wen` |
| SYSTEM privileged | SYSTEM, funct3 = 000 | See below |
| CSR class (6) | SYSTEM, funct3 in {001, 010, 011, 101, 110, 111} | `rd_wen`; `csr_stub = ~ZICSR`, `csr_op = ZICSR` |
| FENCE, FENCE.I | MISC-MEM, funct3 in {000, 001} | Nothing: no operation |

: rv32i_decode truth table by class

Notes on the table:

- **No unsigned-load output.** LBU and LHU differ from LB and LH only in funct3[2]; the core reads funct3 itself for the extension. The same holds for the branch compare (funct3 selects it in the core) and the M operation (funct3 goes to `rv32_mdu`).
- **`imm_sel` is advisory.** `rv32i_imm_gen` selects its format from the major opcode alone (the rv32i_imm_gen chapter), and four of the five consumers leave `imm_sel` open.
- **LUI is not finished by decode.** It decodes as `ADD` with operand B the immediate and operand A *not* the PC, which selects rs1, and LUI's rs1 field holds immediate bits. Each core forms the LUI result itself: merlin forces operand A to zero (a forwarded `alu_y` would otherwise reach it), gatling writes the immediate straight to rd. A new core must do the same.
- **Reserved encodings fall to illegal.** SYSTEM funct3 100, MISC-MEM funct3 010-111, LOAD funct3 011, 110, 111, STORE funct3 011-111, BRANCH funct3 010 and 011, JALR funct3 other than 000, and any OP or OP-IMM shift with a funct7 other than the ones listed.

### SYSTEM, funct3 = 000

| `ZICSR` | `insn[19:7]` (rd, funct3, rs1) | `insn[31:20]` | Result |
|---------|-------------------------------|----------------|--------|
| 1 | nonzero | any | `halt_cause = HALT_ILL` |
| any (0, or 1 with zero fields) | - | 0x000 (`ecall`) | `halt_cause = HALT_ECALL` |
| any | - | 0x001 (`ebreak`) | `halt_cause = HALT_EBREAK` |
| any | - | 0x302 (`mret`) | `mret = ZICSR`; no halt (at `ZICSR=0` a no-op: the riscv-tests p-env points mepc at the next instruction) |
| 1 | zero | 0x105 (`wfi`) | No operation (a legal WFI: the hart may resume at any time) |
| 0 | - | 0x105 (`wfi`) | `halt_cause = HALT_ILL` |
| any | - | anything else | `halt_cause = HALT_ILL` |

: rv32i_decode SYSTEM privileged decode

At `ZICSR = 0` the rd and rs1 fields are not checked: an `ecall` with a nonzero rd still decodes as `ecall`. That is the decoder kestrel was built with; the check exists only for the cores that trap.

### What decode does not check

- **The CSR address.** At `ZICSR = 1` a CSR instruction is `csr_op` whatever its address; the CSR file's `r_exists` (the rv32_csr chapter) decides whether it exists, and the core turns a missing CSR into an illegal-instruction exception.
- **A write to a read-only CSR.** Neither decode nor `rv32_csr` checks it; the core must (peregrine and gyrfalcon do, from the address bits [11:10] and whether the instruction writes).
- **Alignment.** `HALT_IALIGN`, `HALT_LALIGN` and `HALT_SALIGN` need the resolved target or address and are raised by the core.

## Timing

Purely combinational: one `casez` over 17 key bits plus the 13-bit and 12-bit field compares of the SYSTEM row. It sits between the instruction register and the ID/EX (or rename) register in every pipelined consumer. The immediate generator is deliberately not behind it (the rv32i_imm_gen chapter).

## Consumers

| Core | `M_EXT` | `ZICSR` | Outputs left open (`A_EXT = 0` unless noted) |
|------|---------|---------|-------------------|
| kestrel | 0 | 0 | `imm_sel`, `dmem_size`, `m_op`, `csr_op`, `mret`, `a_op` |
| merlin | 0 | 0 | `imm_sel`, `dmem_size`, `m_op`, `csr_op`, `mret`, `a_op` |
| gatling | 0 | 0 | `imm_sel`, `dmem_size`, `m_op`, `csr_op`, `mret`, `a_op` |
| peregrine | 1 | 1 | `imm_sel`, `dmem_size`, `csr_stub`, `a_op` |
| gyrfalcon | core `M_EXT` (1 from stage 2) | 1 | `imm_sel`, `dmem_size`, `csr_stub`; `A_EXT` = core (stage 6) |

: rv32i_decode consumers

## Verification

- `common-rv32i/dv/tests/test_rv32i_decode.py`, `cocotb_test_rv32i_decode`: the 48-encoding truth table at the default parameters, the reserved encodings illegal; `cocotb_test_rv32i_decode_ext`: the `M_EXT=1`, `ZICSR=1` build (M operations, CSR class, `mret`, `wfi`, the privileged rd/rs1 check); `cocotb_test_rv32i_decode_a`: the `A_EXT=1` build, the AMO opcode swept over every funct5, funct3 and aq / rl (the default build checks every such word illegal). Testplan `dv/testplans/rv32i_decode_testplan.yaml`.
- In context: every core's riscv-formal suite (`formal/kestrel`, `formal/merlin`, `formal/gatling`, `formal/peregrine/riscv-formal`) and the rv32ui / riscv-arch-test batteries (the verification chapter).
- Decision tables in the contracts workbook: the SYSTEM privileged decode and the M-extension row.

---

**Last Updated:** 2026-11-29

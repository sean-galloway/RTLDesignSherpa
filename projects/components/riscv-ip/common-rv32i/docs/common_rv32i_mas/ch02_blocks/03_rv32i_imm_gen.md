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

# rv32i_imm_gen

**File:** `rtl/fub/rv32i_imm_gen.sv` (filelist `rtl/filelists/fub/rv32i_imm_gen.f`)

## Purpose

The RV32I immediate generator (unpriv §2.1, the I, S, B, U and J formats). All five immediates are built in parallel from the raw instruction bits and one is picked by the major opcode `insn[6:2]` alone. It does not wait for `rv32i_decode`: in RV32I the format is a function of the opcode only, and taking it from decode's `imm_sel` put decode, the select and the immediate in series ahead of operand B. That was the block-RAM critical path on 2026-10-20, and is why decode's `imm_sel` output is advisory.

## Parameters

<!-- GEN:params:rv32i_imm_gen -->

No parameters.

<!-- /GEN -->

## Ports

<!-- GEN:ports:rv32i_imm_gen -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `insn` | input | `[31:0]` | Instruction word |
| `imm` | output | `[31:0]` | Sign-extended immediate in the format the major opcode insn[6:2] implies |

: rv32i_imm_gen ports

<!-- /GEN -->

## Behavior

| Format | Value (verbatim RTL) | Selected when `insn[6:2]` is |
|--------|----------------------|------------------------------|
| I | `{{20{insn[31]}}, insn[31:20]}` | anything not listed below: OP-IMM, LOAD, JALR (and every encoding decode treats as illegal) |
| S | `{{20{insn[31]}}, insn[31:25], insn[11:7]}` | `01000` (STORE) |
| B | `{{20{insn[31]}}, insn[7], insn[30:25], insn[11:8], 1'b0}` | `11000` (BRANCH) |
| U | `{insn[31:12], 12'b0}` | `01101` (LUI), `00101` (AUIPC) |
| J | `{{12{insn[31]}}, insn[19:12], insn[20], insn[30:21], 1'b0}` | `11011` (JAL) |

: rv32i_imm_gen formats and selection

- The sign bit is `insn[31]` in every signed format.
- The value for an opcode that has no immediate (OP, SYSTEM, MISC-MEM) or that decode raises illegal is the I format and is unused. `insn[1:0]` is not read.
- For SYSTEM CSR-immediate instructions the 5-bit `uimm` is the rs1 field, which the core takes from the instruction directly, not from this block.

## Timing

Combinational: five concatenations and a 5-input selection. It is in parallel with decode and the register-file read.

## Consumers

One instance in each of kestrel, merlin, gatling, peregrine and gyrfalcon, with no parameters.

## Verification

`common-rv32i/dv/tests/test_rv32i_decode.py`, `cocotb_test_rv32i_imm_gen`: hand-picked vectors covering every format with both signs and the large U and J encodings, then a seeded sweep against a Python golden model. Testplan `dv/testplans/rv32i_imm_gen_testplan.yaml`. In context: every core's riscv-formal suite.

---

**Last Updated:** 2026-11-29

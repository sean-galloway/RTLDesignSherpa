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

# rv32i_alu

**File:** `rtl/fub/rv32i_alu.sv` (filelist `rtl/filelists/fub/rv32i_alu.f`)

## Purpose

The RV32I ALU: the ten `alu_op_e` operations, built for fabric with one 33-bit adder, one right shifter and an OR-combined result with no final multiplexer. It also drives three compare flags (`eq`, `lt`, `ltu`), which no core reads.

## Parameters

<!-- GEN:params:rv32i_alu -->

No parameters.

<!-- /GEN -->

## Ports

<!-- GEN:ports:rv32i_alu -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `op` | input | `rv32i_pkg::alu_op_e` | Operation (rv32i_pkg::alu_op_e); an undefined value yields 0 |
| `a` | input | `[31:0]` | Operand A |
| `b` | input | `[31:0]` | Operand B (b[4:0] is the shift amount) |
| `y` | output | `[31:0]` | Result |
| `eq` | output | `1` | a == b |
| `lt` | output | `1` | a < b, signed |
| `ltu` | output | `1` | a < b, unsigned |

: rv32i_alu ports

<!-- /GEN -->

## Structure

### Figure 2.2: rv32i_alu rows

![rv32i_alu rows](../assets/graphviz/rv32i_alu.png)

**One adder serves ADD, SUB, SLT and SLTU** (common-rv32i ISSUE-001 row 1, 2026-11-19). The operands are extended to 33 bits, with the sign bit for SLT and a zero otherwise; subtract adds the inverted operand plus a carry-in:

    a_ext = {slt_signed & a[31], a}
    b_ext = {slt_signed & b[31], b}
    w_sum = a_ext + (b_ext ^ {33{is_sub}}) + is_sub        // is_sub = SUB | SLT | SLTU

The low 32 bits are the ADD or SUB result, and bit 32 of the extended difference is `a < b`: signed for SLT, unsigned for SLTU.

**One right shifter serves SRL, SRA and SLL.** SLL bit-reverses the operand on the way in and the result on the way out, so a left shift is a logical right shift of the reversed word. The shifter is `$signed({sh_fill, sh_in}) >>> b[4:0]`, with `sh_fill = (op == SRA) & a[31]`; only `b[4:0]` is read as the shift amount.

**The result is OR-combined.** Each row is zero unless its select is set, and the rows are ORed:

| Select | Ops | Row |
|--------|-----|-----|
| `sel_addsub` | ADD, SUB | `w_sum[31:0]` |
| `sel_and` | AND | `a & b` |
| `sel_or` | OR | `a \| b` |
| `sel_xor` | XOR | `a ^ b` |
| `sel_sr` | SRL, SRA | `sh_out` |
| `is_sll` | SLL | `sh_out_rev` (the reversed shifter output) |
| `is_slt` | SLT, SLTU | `{31'b0, w_sum[32]}` |

: rv32i_alu result rows

The selects are one-hot for every defined operation, so the OR is the selected row. An undefined operation (`op` 10-15) selects no row and yields 0, as the multiplexer's default arm did before.

**Flags.** `eq = (a == b)`, `lt = ($signed(a) < $signed(b))`, `ltu = (a < b)`, each its own compare, independent of `op`. Every consumer leaves the three open and branches on its own comparator, so synthesis removes them.

## History

- 2026-10-20: the result multiplexer became the OR of zero-gated rows (an idea from the BRISKI barrel core).
- 2026-11-19: SLT and SLTU stopped using a second 33-bit compare chain, and the three barrel shifters became one (ISSUE-001 row 1): 205 to 306 LUT less per core, routed on the Nexys A7.
- A DSP48E1 variant (seven rows in one slice) was built, verified, measured and removed: it saved no LUTs and cost slices and slack (kestrel MAS, the ALU chapter).

## Timing

Combinational. The longest path is the 33-bit add into the `is_slt` row, or the reversed shift; there is no output multiplexer behind either.

## Consumers

One instance in each of kestrel, merlin, gatling and peregrine; two in gyrfalcon (`g_alu[0]` and `g_alu[1]`, one per ALU station). No parameters.

## Verification

`common-rv32i/dv/tests/test_rv32i_decode.py`, `cocotb_test_rv32i_alu`: every defined operation over the cross product of an edge-value set (0, 1, all ones, the two sign boundaries, alternating bit patterns) plus eight seeded random values, against a Python golden model, checking `y` and all three flags. Testplan `dv/testplans/rv32i_alu_testplan.yaml`. In context: every core's riscv-formal suite. The contracts workbook carries the result-select table.

---

**Last Updated:** 2026-11-29

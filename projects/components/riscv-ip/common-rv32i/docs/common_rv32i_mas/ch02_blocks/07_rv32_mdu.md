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

# rv32_mdu

**File:** `rtl/fub/rv32_mdu.sv` (filelist `rtl/filelists/fub/rv32_mdu.f`)

## Purpose

One iterative multiply / divide unit for all eight M-extension operations (unpriv §4.5; peregrine PRD §4.4, P3, P8). The consumer starts it with the instruction's operands and holds that instruction until `done`; in peregrine the M instruction stays in EX and the front end stalls behind it (hold-in-EX), so the result writes back in program order. Sequencing is three control registers, not a state-encoded FSM.

## Parameters

<!-- GEN:params:rv32_mdu -->

| Parameter | Kind | Type | Default | Legal range | Description |
|----------------|----------|------------|--------------|--------------|------------------------------|
| `MUL_DSP` | parameter | `bit` | `1'b0` | 0 or 1 | 0: multiply iteratively, 32 steps; 1: one registered 32x32 product |

: rv32_mdu parameters

<!-- /GEN -->

Divide is iterative at either value of `MUL_DSP`. `MUL_DSP = 1` exists as the measured contrast of peregrine PRD P8: one registered 32x32 product, a DSP on the FPGA (`(* use_dsp = "yes" *)` under `XILINX`).

## Ports

<!-- GEN:ports:rv32_mdu -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `rst_n` | input | `1` | Reset (busy, done, count) |
| `start` | input | `1` | capture: unit idle and an M instruction in EX |
| `cancel` | input | `1` | the M instruction in EX was killed |
| `consume` | input | `1` | EX advanced: the done result was taken |
| `funct3` | input | `[2:0]` | M-extension operation (000 mul ... 111 remu) |
| `a` | input | `[31:0]` | rs1 (forwarded) |
| `b` | input | `[31:0]` | rs2 (forwarded) |
| `idle` | output | `1` | Neither busy nor done |
| `done` | output | `1` | Result valid, held until consume |
| `result` | output | `[31:0]` | Result word, valid under done |

: rv32_mdu ports

<!-- /GEN -->

### Figure 2.4: rv32_mdu control and datapath

![rv32_mdu control and datapath](../assets/graphviz/rv32_mdu.png)

## Control: Three Registers

| Register | Reset | Meaning |
|----------|-------|---------|
| `r_busy` | 0 | Stepping |
| `r_done` | 0 | Result valid, held until `consume` |
| `r_count` | 0 | Step number, 0 to 31 |

: rv32_mdu control registers

`w_start = start & ~r_busy & ~r_done & ~cancel`, `w_early = w_div0 | w_ovf`, `w_last = (MUL_DSP & ~r_is_div) | (r_count == 31)`. The next state, in priority order:

| Condition | `r_busy` | `r_done` | `r_count` |
|-----------|----------|----------|-----------|
| `cancel` | 0 | 0 | 0 |
| `w_start` | `~w_early` | `w_early` | 0 |
| `r_busy` | `~w_last` | `w_last` | +1 |
| `r_done & consume` | - | 0 | - |
| otherwise | hold | hold | hold |

: rv32_mdu control next state

- **Start.** A divide by zero, or the signed overflow -2^31 / -1, writes its specification result into the accumulator at start and goes straight to `done` (the early-out). Everything else goes to `busy`.
- **Busy.** One radix-2 step per cycle. After step 31 (or after the one product cycle of a `MUL_DSP` multiply) go to `done`.
- **Done.** `result` is valid until `consume`. peregrine passes `consume = ~mem_wait`, so a result survives a D-side hold.
- **Cancel** (a redirect at the commit point killed the M instruction: a trap, an `mret`, or an interrupt taken on it, peregrine TASK-007) wins over everything and returns the unit to idle.
- **`start` while busy or done is ignored**; a second M instruction starts in the cycle after `consume`, when the unit is idle.

**Latency** in cycles from the start cycle to the first cycle `done` is high: 33 iterative (start plus 32 steps), 1 for an early-out, 2 for a `MUL_DSP` multiply. These are the stall counts the unit test measures.

## Datapath

### Operation decode at start

| funct3 | Op | rs1 signed | rs2 signed | Result word | Result sign |
|--------|----|-----------|-----------|-------------|-------------|
| 000 | `mul` | no | no | low | + |
| 001 | `mulh` | yes | yes | high | sa ^ sb |
| 010 | `mulhsu` | yes | no | high | sa ^ sb (sb = 0) |
| 011 | `mulhu` | no | no | high | + |
| 100 | `div` | yes | yes | low (quotient) | sa ^ sb |
| 101 | `divu` | no | no | low | + |
| 110 | `rem` | yes | yes | high (remainder) | sa (the dividend's) |
| 111 | `remu` | no | no | high | + |

: rv32_mdu operation decode

`sa` and `sb` are the operand sign bits where that operand is signed. The datapath works on magnitudes (`w_abs_a`, `w_abs_b`). `mul`, the low word, is the same for signed and unsigned operands, so it takes the unsigned path and never negates.

### Registers and steps

| Operation | `r_opnd` | `r_acc` at start | Step (per busy cycle) |
|-----------|----------|------------------|----------------------|
| Multiply, iterative | \|rs1\| | `{32'd0, \|rs2\|}` | Add `r_opnd` into the high word if `r_acc[0]`, shift `{sum, multiplier}` right one bit: `{hi, multiplier}` |
| Multiply, `MUL_DSP = 1` | \|rs1\| | `{32'd0, \|rs2\|}` | `r_acc <= r_opnd * r_acc[31:0]` (one cycle) |
| Divide (restoring) | \|rs2\| | `{32'd0, \|rs1\|}` | Shift the next dividend bit into the remainder; subtract the divisor if it fits; the fit bit becomes the next quotient bit: `{remainder, quotient}` |
| Divide by zero | - | `{rs1, 32'hFFFF_FFFF}` | None: quotient all ones, remainder = the dividend |
| Overflow (-2^31 / -1, signed) | - | `{32'd0, 32'h8000_0000}` | None: quotient -2^31, remainder 0 |

: rv32_mdu datapath per operation

An early-out also clears the sign (`r_neg = 0`), so the specification values pass through unchanged.

### Result

    w_word  = r_sel_hi ? r_acc[63:32] : r_acc[31:0]
    w_carry = (~r_is_div & r_sel_hi) ? (r_acc[31:0] == 0) : 1
    result  = r_neg ? (~w_word + w_carry) : w_word

Negating a 64-bit product and keeping the high word is `~hi + (lo == 0)`: the low word's +1 carries into the high word only when the low word is zero. Quotient and remainder are 32-bit values and negate with a plain +1.

### Payload

`r_is_div`, `r_sel_hi`, `r_neg`, `r_opnd` and `r_acc` have no reset and load on **every idle cycle** (`~r_busy & ~r_done`), not only on start (peregrine TASK-001 stage 7): the start condition waits for `mem_wait` and arrives late, while an idle unit's payload is never read. The start cycle loads exactly what it would have loaded. A consequence for a consumer: the operands must be valid in the cycle `start` is high, and need not be held after it.

### Formal build

Under `RISCV_FORMAL_ALTOPS` (defined only by `formal/peregrine/riscv-formal`) `result` is riscv-formal's stand-in for each operation, `(rs1 +/- rs2) ^ constant` with the constants of `vendor/riscv-formal/insns/insn_<op>.v`, latched on the same idle cycles. The control and its timing are unchanged, so the proofs see the real hold-in-EX behavior; the arithmetic is verified in simulation and by `formal/peregrine/mdu_ref`. The define is never set in a simulation or synthesis build.

## Consumers

peregrine only (`peregrine_core`, in EX): `MUL_DSP` = the core's parameter (default 0), `start = mdu_start`, `cancel = mem_redirect`, `consume = ~mem_wait`, operands the forwarded rs1 and rs2. gyrfalcon brings it in at its stage 2.

## Verification

- `peregrine-rv32im/dv/tests/test_rv32_mdu.py`: every operation against the reference model on the edge-operand cross product plus seeded random operands, the exact stall count of each operation, the result held until consumed, operands latched at start, and `cancel` at every step of a running operation; both `MUL_DSP` builds.
- `formal/peregrine/mdu_ref`: the unit against the M-extension reference function, one proof per operation and a cover that reaches `done` after the full step count.
- In context: peregrine's rv32um battery, riscv-arch-test `rv32i_m/M`, and riscv-formal (with the alternative operations).
- Contracts workbook: the control next-state and the operation-decode tables.

---

**Last Updated:** 2026-11-29

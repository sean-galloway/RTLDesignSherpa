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

# rv32_mdu in peregrine

**Module:** `rv32_mdu.sv` (riscv-ip/common-rv32i)

The iterative multiply/divide unit is a common-rv32i block since common-rv32i TASK-004. Its control registers, datapath, early-out and latencies are documented in the common-rv32i MAS: [rv32_mdu](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/07_rv32_mdu.md). This section covers only how peregrine builds and wires it; the hold it imposes on the pipeline is peregrine's own ("The M Unit and Hold-in-EX").

## Instance

`u_mdu` in `peregrine_core`, started from EX.

<!-- GEN:inst:peregrine_core:u_mdu -->

| Parameter | Default in the block | Set by peregrine to |
|----------------|--------------|------------------------------|
| `MUL_DSP` | `1'b0` | `MUL_DSP` |

: u_mdu (rv32_mdu) parameters in peregrine_core

| Port | Dir | Width | Connected to |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | `clk` |
| `rst_n` | input | `1` | `w_aresetn` |
| `start` | input | `1` | `mdu_start` |
| `cancel` | input | `1` | `mem_redirect` |
| `consume` | input | `1` | `~mem_wait` |
| `funct3` | input | `[2:0]` | `id_ex_q.funct3` |
| `a` | input | `[31:0]` | `ex_rs1_fwd` |
| `b` | input | `[31:0]` | `ex_rs2_fwd` |
| `idle` | output | `1` | `mdu_idle` |
| `done` | output | `1` | `mdu_done` |
| `result` | output | `[31:0]` | `mdu_result` |

: u_mdu (rv32_mdu) connections in peregrine_core

<!-- /GEN -->

A value in the last column that is a parameter name is the enclosing module's own parameter of that name, passed through. The tables are generated from the instantiation by `gen_port_tables.py`.

## What peregrine Relies On

- **`start` = `mdu_start`** `= ex_m_valid & mdu_idle & ~mem_wait & ~mem_redirect_nw`: the first EX cycle of an M instruction with the pipeline moving and no MEM redirect. The operands `a` and `b` are the forwarded EX operands, valid in that cycle; the core latches the same values (`ex_m_rs1`, `ex_m_rs2`) for RVFI.
- **`cancel` = `mem_redirect`**: a MEM-stage trap, `mret`, `fence.i` or WB bus fault kills the M instruction in EX, including one tagged `irq_take`.
- **`consume` = `~mem_wait`**: the done result survives a hold and is taken when EX moves.
- **`done` ends the hold.** `ex_m_stall = ex_m_valid & ~mdu_done`; `idle` and `done` also qualify the EX interrupt path (`ex_m_irq` needs the unit started and not done).
- **`MUL_DSP`** is `peregrine_core`'s parameter, passed through: 33 stall cycles iterative, 2 for a `MUL_DSP=1` multiply, 1 for an early-out divide (PRD P8).
- **`result`** is selected into `alu_y` for an M instruction and moves to EX/MEM as `rd`'s value.

---

**Last Updated:** 2026-11-29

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

# The M Unit (Stage 2)

**Built (stage 2).** PRD §4.4, G11 (amended 2026-11-29). `rtl/top/gyrfalcon_core.sv`, the "M unit" section; `rv32_mdu` is the shared divider (common-rv32i MAS: `projects/components/riscv-ip/common-rv32i/docs/common_rv32i_mas/ch02_blocks/07_rv32_mdu.md`).

## Decisions at review

The Micro Architect's direction for the open questions (2026-11-29): "follow the choices leading to the best performance."

- **Multiply in its own pipelined unit.** With `MUL_DSP = 1` (the default) a multiply does not occupy the divider: it goes to a two-cycle pipelined multiplier that accepts one multiply a cycle. A divide (or any M op at `MUL_DSP = 0`) uses `rv32_mdu`, non-pipelined, as planned.
- **M results on CDB0, not CDB1.** The plan put the M unit on CDB1 behind the LSU. As built it takes CDB0 ahead of ALU0, so loads and M results never compete for a bus: a load's writeback is never delayed by an M result, and an M result waits for nothing but another M result.

## Issue

- Decode with `M_EXT = 1`; `misa.M` reads 1; spike runs `rv32im`.
- M ops are steered to **ALU1's station** only. ALU1's station computes eligibility per entry (`w_elig`):
  - an ALU op: eligible unless the LSU claims CDB1 next cycle (`lsu_cdb1_claim`, the LSU-first rule);
  - a multiply at `MUL_DSP = 1`: always eligible;
  - a divider op: eligible only while `rv32_mdu` is free (`mdu_idle`, and no divider op in ALU1's execute register about to start it).
- A selected M op enters **ALU1's execute register** like an ALU op. ALU1's result, CDB1 write and completion are suppressed for it (`m_op` in the payload); next cycle ALU1 takes the next op.

## Execute

| Path | From ALU1's execute register | Then | CDB0 |
|---|---|---|---|
| Multiply (`MUL_DSP = 1`) | 33 x 33 signed product of the operands (sign bits per funct3) | product register `r_m2_*` (one a cycle) | next cycle: the low or high word |
| Divide, or any M op at `MUL_DSP = 0` | `rv32_mdu` `start`; tag, ROB index and operands latched in `r_md_*` | 32 steps (1 on a divide early-out), result held in `done` | when done and the multiplier is not using it (`mdu_take`) |

## CDB0 and completion port 0

In a cycle, CDB0 and completion port 0 carry, in priority order:

1. the head CSR unit's rd write (exclusive: a CSR op runs alone in the ROB);
2. the multiplier's product register;
3. the divider's held result (`consume` pulses when it is taken);
4. ALU0.

When an M result has the port, ALU0's execute register **holds** (`w_hold`) and ALU0's station selects nothing that cycle; the held op completes the next free cycle. The hold is computed from registers only (`r_x_valid`, `r_m2_valid`, `mdu_done`), so it adds no path from the CDB into the select logic. An M op with rd = x0 still completes on port 0; it drives no CDB write.

## Recovery and interrupts

- A flush (`FLUSH_RESTART`) cancels `rv32_mdu` and empties the product register and both execute registers, whether or not the M op is the one discarded: everything in flight is discarded. Stage 4 changes this to an age compare.
- An M op at the ROB head and not done is interrupted like any head instruction; the flush cancels the unit and the op re-executes after the handler. The mret progress rule (`r_mret_shadow`) makes it uninterruptible on its second run if it is the first instruction after the `mret`, which bounds the interrupt latency (measured worst case 38 cycles under a timer re-raised every 3-120 cycles) and removes the livelock peregrine found (peregrine TASK-007).

## Verification

`dv/tests/test_gyrfalcon_battery.py` (rv32um on both builds), `test_gyrfalcon_arch.py` (riscv-arch-test rv32i_m/M on both builds), `test_gyrfalcon_mext.py` (peregrine's generated M hazard programs and timer source, locked to spike, with interrupts and with `mem_wait`; plus counted events: younger instructions completing while the divider is busy, a flush while it is busy, back-to-back multiplies; and the interrupt-latency bound).

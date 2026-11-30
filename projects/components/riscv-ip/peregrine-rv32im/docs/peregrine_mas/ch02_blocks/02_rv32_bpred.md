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

# rv32_bpred in peregrine

**Module:** `rv32_bpred.sv` (riscv-ip/common-rv32i)

The branch predictor, a direct-mapped BTB and a BHT of 2-bit counters, is a common-rv32i block, shared with gyrfalcon since common-rv32i TASK-004. Its storage, lookup and update rule are documented in the common-rv32i MAS: [rv32_bpred](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/08_rv32_bpred.md). This section covers only how peregrine builds and wires it.

## Instance

`u_bpred` in `peregrine_core`. It is looked up by the PC register in IF and written by the instruction leaving EX.

<!-- GEN:inst:peregrine_core:u_bpred -->

| Parameter | Default in the block | Set by peregrine to |
|----------------|--------------|------------------------------|
| `FETCH_W` | `1` | the default |
| `BP_EN` | `1'b1` | `BP_EN` |
| `BTB_ENTRIES` | `32` | `BTB_ENTRIES` |
| `BHT_ENTRIES` | `256` | `BHT_ENTRIES` |

: u_bpred (rv32_bpred) parameters in peregrine_core

| Port | Dir | Width | Connected to |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | `clk` |
| `rst_n` | input | `1` | `w_aresetn` |
| `lookup_pc` | input | `[31:0]` | `pc` |
| `pred_taken` | output | `[FETCH_W-1:0]` | `if_pred_taken` |
| `pred_target` | output | `[FETCH_W-1:0][31:0]` | `if_pred_target` |
| `upd_valid` | input | `1` | `ex_leaves` |
| `upd_pc` | input | `[31:0]` | `id_ex_q.pc` |
| `upd_cond` | input | `1` | `id_ex_q.branch` |
| `upd_uncond` | input | `1` | `id_ex_q.jump \| id_ex_q.jalr` |
| `upd_taken` | input | `1` | `ex_taken` |
| `upd_target` | input | `[31:0]` | `ex_target` |
| `upd_pred_taken` | input | `1` | `id_ex_q.pred_taken` |

: u_bpred (rv32_bpred) connections in peregrine_core

<!-- /GEN -->

A value in the last column that is a parameter name is the enclosing module's own parameter of that name, passed through. The tables are generated from the instantiation by `gen_port_tables.py`.

## What peregrine Relies On

- **One slot.** peregrine leaves `FETCH_W` at 1, so `pred_taken` and `pred_target` are one bit and one word, the guess for the instruction at `pc`. They feed the next-PC mux (`if_pred_taken`, `if_pred_target`) and ride with the instruction through IF/ID and ID/EX.
- **The write enable is `ex_leaves`.** The core writes the predictor once per instruction, as it leaves EX: not under `mem_wait`, not while an M instruction holds (unless it is interrupted and leaves as a trap beat), and not when a MEM redirect kills it. The rule and its verification are in "Branch Prediction and Recovery".
- **The A/B build.** `BP_EN` is `peregrine_core`'s parameter, passed through; at 0 the block builds no storage and peregrine fetches like merlin.
- **Sizes.** `BTB_ENTRIES = 32` and `BHT_ENTRIES = 256` (PRD P5) are `peregrine_core`'s defaults and the sizes peregrine was gated and timed at.

---

**Last Updated:** 2026-11-29

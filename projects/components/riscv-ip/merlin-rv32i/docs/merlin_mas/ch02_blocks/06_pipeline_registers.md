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


# Pipeline Registers

## One Pattern, Four Instances

`merlin_if_id`, `merlin_id_ex`, `merlin_ex_mem` and `merlin_mem_wb` (`rtl/fub/`) are the same register with a different `merlin_pkg` struct. Each has the ports below and no parameters.

| Port | Dir | Type | Description |
|------|-----|------|-------------|
| `clk` | in | 1 | Clock |
| `rst_n` | in | 1 | Active-low asynchronous reset (merlin_core drives `w_aresetn`) |
| `stall` | in | 1 | Hold: neither payload nor control fields change |
| `flush` | in | 1 | Clear the control fields to the bubble value |
| `d_i` | in | struct | Next record |
| `q_o` | out | struct | Current record |

: Pipeline register ports

Inside, the record is split in two (`merlin_if_id.sv:52-74`, the others alike):

- **Payload**, a plain enable flop: `if (!stall) r_payload <= d_i`. No reset and no flush clear, so a bubble carries a stale payload.
- **Control fields**, under `ALWAYS_FF_RST`: reset to 0; on `flush` cleared to 0; otherwise loaded when not stalled. Flush wins over stall.

`q_o` is the payload with the control fields laid over it. Every consumer in `merlin_core` reads payload only under `valid` or under a control field that the flush cleared, so the stale payload is never acted on. Taking the reset and the flush off the payload removed about 680 reset flops and the LUT the synchronous flush folded in front of each (riscv-ip common-rv32i ISSUE-001 row 2; FDCE 811 -> 134 for the core, merlin TASK-003).

## The Four Instances

| Register | Struct | Control fields (reset and flush) | `stall` | `flush` |
|----------|--------|----------------------------------|---------|---------|
| `u_if_id` | `if_id_t` | `valid` | `stall_ifid | mem_wait` | `if_id_flush_eff` |
| `u_id_ex` | `id_ex_t` | `valid`, `rd_wen`, `dmem_req`, `dmem_we`, `branch`, `jump`, `jalr`, `halt_cause`, `csr_stub` | `mem_wait` | `id_ex_flush_eff` |
| `u_ex_mem` | `ex_mem_t` | `valid`, `rd_wen`, `dmem_req`, `dmem_we`, `ls_misalign`, `halt_cause`, `csr_stub` | `mem_wait` | `ex_mem_flush_eff` |
| `u_mem_wb` | `mem_wb_t` | `valid`, `rd_wen`, `halt_cause`, `csr_stub` | `mem_wait` | `1'b0` (never flushed) |

: Pipeline register instances (`merlin_core.sv:192-199`, `:312-319`, `:576-583`, `:631-638`)

ID/EX is never stalled by an interlock: when ID must wait, `stall_ifid` holds IF/ID and the PC, and flushes ID/EX so the consumer is not latched twice (`id_ex_flush_eff` includes `stall_ifid`, `merlin_core.sv:415-417`). The forwarding-select register `ex_fwd_a` / `ex_fwd_b` beside ID/EX follows the same rule: reset and flush to `FWD_IDEX`, hold on `mem_wait` (`:393-404`).

MEM/WB is never flushed. A halting instruction in WB flushes the three younger registers, but the instruction in MEM at that moment still moves into WB with `valid = 1` on the next edge; its writes are blocked by `halt`, which is where the halt-cause reload described in "Halt" comes from.

The struct fields are listed in "Package Types and Top-Level Wiring".

---

**Last Updated:** 2026-11-29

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

# gatling_tetrad Port Specification

**Module:** `rtl/top/gatling_tetrad.sv`

`gatling_tetrad` is gatling with Xcell built (`XCELL_EN = 1`) and, per context, the three cell blocks the Xcell instructions reach: `cell_mem_in`, `alu_infer_top` and `cell_mem_out` (compute-eng-ip). The rest of the cell is not built yet (compute-eng-ip cell TASK-001/002), so its seams are this module's ports. Per-cell ports are unpacked arrays `[NUM_HARTS]`; `LINE_W` is 32.

## Parameters

| Parameter | Type | Default | Description |
|---|---|---|---|
| `NUM_HARTS` | `int` | `4` | Contexts = cells. 4..32 (`gatling_xcell` checks it at elaboration; `gatling_core` checks >= 4) |
| `RESET_ADDR` | `logic [31:0]` | `32'h0000_0000` | Every context's reset PC |
| `IN_DEPTH` | `int` | `32` | Input-memory lines per cell, at least 2 |
| `OUT_DEPTH` | `int` | `32` | Result-memory lines per cell, at least 2 |
| `ALU_EN_INT8`, `ALU_EN_FP32`, `ALU_EN_FP8`, `ALU_EN_REDUCE`, `ALU_EN_PWL`, `ALU_EN_ACT`, `ALU_EN_CVT` | `bit` | `1'b1` | alu-infer's build-out switches, passed through; the bf16 base rows are always built |

: Table 4.7: gatling_tetrad parameters (HART_W, IN_AW, OUT_AW, IN_OCC_W, OUT_OCC_W are derived; do not override)

## Ports

| Group | Ports | Dir | Contract |
|---|---|---|---|
| Clock, reset, run | `clk`, `rst_n`, `hart_run[NUM_HARTS-1:0]` | in | As `gatling_core`; `rst_n` is synchronized twice (the core's own and one for the Xcell unit and the cells) |
| Program memory | `imem_ctx`, `imem_addr`, `imem_rdata`, `dmem_req`, `dmem_ctx`, `dmem_addr`, `dmem_rdata`, `dmem_wstrb`, `dmem_wdata` | out / in | As `gatling_core` (Table 4.3): registered read, one stage |
| Context status | `halted`, `halt_cause`, `done` | out | As `gatling_core` (Table 4.4) |
| Configuration | `cfg_func_sel` [8:0], `cfg_op_lines` [1:0], `cfg_threshold` [15:0], `cfg_credit_batch` [31:0] | in, per cell | The cell's cfg registers: the ALU function, its operand-line count (2 = two lines, any other value one), the compare threshold, the credit batch. POP x0 samples the function and threshold when it completes; CFG reads `func_sel[8:7]` and the credit batch |
| Input fill | `min_wr_valid`, `min_wr_ready`, `min_wr_addr` [IN_AW-1:0], `min_wr_data` [31:0], `min_occupancy` [IN_OCC_W-1:0] | in / out, per cell | The rx demux's seam: it writes lines at its own tail while `min_wr_ready` (not full); the Xcell unit reads from the head |
| Consumed lines | `line_consumed` | out, per cell | One pulse per line read from the input memory, for the credit block |
| Result drain | `mout_rd_valid`, `mout_rd_addr` [OUT_AW-1:0], `mout_rd_data` [31:0], `mout_occupancy` [OUT_OCC_W-1:0] | in / out, per cell | The packetizer's seam: it reads in order from its own head; registered read |
| Drain command | `flush_valid`, `flush_ready`, `flush_dest` [14:0], `flush_tag` [3:0] | out / in, per cell | One FLUSH command, held (valid/ready) until taken |
| Events and status | `kick_valid`, `kick_value` [31:0], `event_flags` [NUM_HARTS-1:0], `ctx_stalled` [NUM_HARTS-1:0], `ctx_stall_op` [2:0], `alu_err_opcode` | out | For the tetrad MonBus: a one-cycle pulse per KICK with its value; the raised event bits; whether each context's last X slot stalled and on which instruction (funct3); alu-infer's illegal-function flag |
| Retire | `rvfi_*`, `rvfi_ctx` | out | As `gatling_core` (Table 4.6) |

: Table 4.8: gatling_tetrad ports

## Seam obligations

- **Fill.** The input memory is a ring the filler and the Xcell unit share: the filler owns the write address and must write in ring order; the unit's head wraps at `IN_DEPTH`. Occupancy counts every write and read and is the only shared state; POP waits on it.
- **Drain.** The result memory is the mirror image: the unit writes at its tail (wrapping at `OUT_DEPTH`), the drainer reads from its own head. PUSH waits while the memory is full.
- **FLUSH.** `flush_valid` stays high with `flush_dest` / `flush_tag` stable until `flush_ready`. A context's next FLUSH waits until the previous one is taken.
- **Configuration** must be stable while a program uses it; nothing in the tetrad latches it except at POP x0 and CFG.

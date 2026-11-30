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

# gatling_core Port Specification

**Module:** `rtl/top/gatling_core.sv`

`gatling_core` is the barrel: every build instantiates it. All ports are synchronous to `clk`. `HART_W` below is `$clog2(NUM_HARTS)`.

## Parameters

| Parameter | Type | Default | Description |
|---|---|---|---|
| `NUM_HARTS` | `int` | `4` | Contexts. At least the pipeline depth, 4 (elaboration `$error` otherwise); need not be a power of two |
| `RESET_ADDR` | `logic [31:0]` | `32'h0000_0000` | Every context's first fetch address, and its PC while held. The board and the rv32ui battery use 0x8000_0000 |
| `XCELL_EN` | `bit` | `1'b0` | 1: decode the Xcell custom-0 instructions and drive the `xc_*` port. 0: custom-0 is illegal and `xc_ok` / `xc_rdata` are ignored |

: Table 4.1: gatling_core parameters

## Ports

| Port | Dir | Width | Description |
|---|---|---|---|
| `clk` | input | 1 | Core clock |
| `rst_n` | input | 1 | Asynchronous active-low reset, synchronized inside (`reset_sync`, three flops) |
| `hart_run` | input | `NUM_HARTS` | Per context: 1 run, 0 hold at `RESET_ADDR` (kills the context's instruction in flight) |

: Table 4.2: gatling_core ports: clock, reset and run

| Port | Dir | Width | Description |
|---|---|---|---|
| `imem_ctx` | output | `HART_W` | Context in F (the rotation counter) |
| `imem_addr` | output | 32 | Its PC |
| `imem_rdata` | input | 32 | The word at {`imem_ctx`, `imem_addr`}, one clock after the request (registered read) |
| `dmem_req` | output | 1 | A load or store of the context in X |
| `dmem_ctx` | output | `HART_W` | That context |
| `dmem_addr` | output | 32 | Word address (bits [1:0] are 0) |
| `dmem_wstrb` | output | 4 | Byte strobes; 0 for a load and for a misaligned store |
| `dmem_wdata` | output | 32 | Store data, rotated onto its byte lanes |
| `dmem_rdata` | input | 32 | The word for the request one clock earlier (registered read) |

: Table 4.3: gatling_core ports: memory

| Port | Dir | Width | Description |
|---|---|---|---|
| `halted` | output | `NUM_HARTS` | Per context: halted (exception or ECTX) |
| `halt_cause` | output | `NUM_HARTS` x 4 | Per context: the cause (Table 3.4); packed `[NUM_HARTS-1:0][3:0]` |
| `done` | output | `NUM_HARTS` | Per context: halted by ECTX (cause 8) |

: Table 4.4: gatling_core ports: context status

| Port | Dir | Width | Description |
|---|---|---|---|
| `xc_req` | output | 1 | A live Xcell instruction is in X |
| `xc_ctx` | output | `HART_W` | Its context |
| `xc_funct3` | output | 3 | Which instruction: 000 POP .. 101 WAIT, 110 CFG |
| `xc_reg0` | output | 1 | Its register field (insn[11:7]) is x0 |
| `xc_rs1` | output | 32 | The value of register insn[11:7] |
| `xc_imm` | output | 12 | insn[31:20] |
| `xc_ok` | input | 1 | Same cycle: 1 = completes now, 0 = stall (retry in the context's next slot) |
| `xc_rdata` | input | 32 | One clock after `xc_ok`: the value POP rd / CFG rd writes |

: Table 4.5: gatling_core ports: Xcell (XCELL_EN = 1; tie xc_ok and xc_rdata to 0 otherwise)

| Port | Dir | Width | Description |
|---|---|---|---|
| `rvfi_valid` | output | 1 | One instruction of context `rvfi_ctx` retires this cycle (W) |
| `rvfi_ctx` | output | `HART_W` | Its context |
| `rvfi_order` | output | 64 | That context's retire index, from 0 after each release |
| `rvfi_pc_rdata` / `rvfi_pc_wdata` | output | 32 | Its PC and its next PC |
| `rvfi_insn` | output | 32 | Instruction word |
| `rvfi_trap` | output | 1 | It halted with an exception (no register or memory write) |
| `rvfi_rs1_addr`, `rvfi_rs2_addr`, `rvfi_rs1_rdata`, `rvfi_rs2_rdata` | output | 5, 5, 32, 32 | Source fields and the values read |
| `rvfi_rd_addr`, `rvfi_rd_wdata` | output | 5, 32 | Register written; both 0 when none |
| `rvfi_mem_addr`, `rvfi_mem_rmask`, `rvfi_mem_wmask`, `rvfi_mem_rdata`, `rvfi_mem_wdata` | output | 32, 4, 4, 32, 32 | The access; all 0 for none and for a misaligned (halting) access |

: Table 4.6: gatling_core ports: RVFI retire

## Port notes

- **One stage of latency, no wait.** Both memories are registered-read: the instruction word is used in D, one clock after F asked, and the load word in W, one clock after X asked. Nothing in the core can wait for a memory (Chapter 4.4).
- **Requests are not qualified by a valid on the fetch port.** `imem_ctx` / `imem_addr` are driven every clock, for held and halted contexts too; the core discards the word. `dmem_req` is the data port's valid.
- **`dmem_req` with zero strobes.** A misaligned load or store still raises `dmem_req` for its cycle, with `dmem_wstrb = 0`; the instruction halts and nothing is written.
- **Xcell.** With `XCELL_EN = 1` the Xcell unit must answer `xc_ok` combinationally in the cycle `xc_req` is high and return `xc_rdata` the next clock. Funct3 111 never reaches the port (it halts the context as illegal in D's decode). With `XCELL_EN = 0`, `xc_req` is constant 0.
- **RVFI.** One beat per retired instruction, including the halting beat (`rvfi_trap = 1`) and ECTX (`rvfi_trap = 0`), in each context's program order; beats of different contexts interleave in rotation order. A stalled Xcell instruction produces no beat. For an ECTX beat `rvfi_pc_wdata` is PC + 4 although the context's PC stays on the ECTX. For POP and CFG `rvfi_rs1_addr` is insn[19:15] (0 by encoding) while `rvfi_rs1_rdata` carries the value of register insn[11:7]; riscv-formal does not check custom-0.

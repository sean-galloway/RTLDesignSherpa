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


# merlin_core (top)

## Responsibility

`merlin_core` (`rtl/top/merlin_core.sv`) is the whole core and the only module with ports at the system boundary. It holds the PC, instantiates the pipeline registers, the hazard unit, the shared ISA blocks and the register file, and contains the stage logic itself: the next-PC mux, the WB-to-ID bypass, the forwarding-select register and the operand muxes, the branch comparator, the misalign checks, the memory request, load alignment, the writeback select, the halt holding bit and the RVFI fields. There is no separate fetch, execute or writeback module.

## Hierarchy

```
merlin_core                      rtl/top/merlin_core.sv
├── u_reset_sync   reset_sync        rtl/cdc/reset_sync.sv (N=3)
├── u_if_id        merlin_if_id      rtl/fub/merlin_if_id.sv
├── u_decode       rv32i_decode      common-rv32i (M_EXT=0, ZICSR=0 by default)
├── u_imm_gen      rv32i_imm_gen     common-rv32i
├── u_regfile      kestrel_regfile   kestrel-rv32i
├── u_id_ex        merlin_id_ex      rtl/fub/merlin_id_ex.sv
├── u_hazard       merlin_hazard     rtl/fub/merlin_hazard.sv
├── u_alu          rv32i_alu         common-rv32i
├── u_ex_mem       merlin_ex_mem     rtl/fub/merlin_ex_mem.sv
└── u_mem_wb       merlin_mem_wb     rtl/fub/merlin_mem_wb.sv
```

## Parameters

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `RESET_ADDR` | `logic [31:0]` | `32'h0000_0000` | PC out of reset; also the value of `imem_addr_next` while reset is asserted (`merlin_core.sv:49`, `:159`) |

: merlin_core parameters

Internal constants (`merlin_core.sv:86-124`): `PC_INCR = 4`, `JALR_ALIGN_MASK = 32'hFFFF_FFFE`, the seven opcodes merlin tests directly, the six branch `funct3` codes, and the byte-lane masks `STRB_BYTE 0001`, `STRB_HALF 0011`, `STRB_WORD 1111`.

## Ports

### Clock, Reset and Hold

| Port | Dir | Width | Description |
|------|-----|-------|-------------|
| `clk` | in | 1 | The only clock |
| `rst_n` | in | 1 | Active-low reset, asynchronous assert; synchronized by `u_reset_sync` into `w_aresetn` |
| `mem_wait` | in | 1 | 1: the memories are not ready; no register in the core changes this cycle |

: Clock, reset and hold ports

### Instruction Port

| Port | Dir | Width | Description |
|------|-----|-------|-------------|
| `imem_addr` | out | 32 | The PC: address of the instruction IF/ID captures at the next edge |
| `imem_addr_next` | out | 32 | The PC after the next edge (`pc_d`); `RESET_ADDR` in reset. For a registered-read instruction memory |
| `imem_rdata` | in | 32 | The instruction word at `imem_addr`, valid in the same cycle |

: Instruction port

### Data Port

| Port | Dir | Width | Description |
|------|-----|-------|-------------|
| `dmem_req` | out | 1 | A load or store is issued this cycle (MEM stage) |
| `dmem_addr` | out | 32 | Word address `{alu_y[31:2], 2'b00}` |
| `dmem_wstrb` | out | 4 | Store byte strobes; 0 for a load. Not gated by `mem_wait` |
| `dmem_wdata` | out | 32 | Store data shifted onto its byte lanes |
| `dmem_rdata` | in | 32 | Registered read data: the word of the last `dmem_req` cycle, from the next cycle on |

: Data port

### Halt

| Port | Dir | Width | Description |
|------|-----|-------|-------------|
| `halt` | out | 1 | `halt_q | halt_now`: high from the trap beat on, until reset |
| `halt_cause` | out | 4 | `HALT_*` code (`rv32i_pkg`): 1 ECALL, 2 EBREAK, 3 IALIGN, 4 LALIGN, 5 SALIGN, F ILL |

: Halt ports

### RVFI

| Port | Dir | Width | Description |
|------|-----|-------|-------------|
| `rvfi_valid` | out | 1 | One instruction retires this cycle |
| `rvfi_order` | out | 64 | Retire index |
| `rvfi_pc_rdata` | out | 32 | PC of the retiring instruction |
| `rvfi_pc_wdata` | out | 32 | Its next PC (`ex_next_pc`) |
| `rvfi_insn` | out | 32 | Instruction word |
| `rvfi_trap` | out | 1 | The retiring instruction halts the core |
| `rvfi_rs1_addr`, `rvfi_rs2_addr` | out | 5 | Source register if the format reads it, else 0 |
| `rvfi_rs1_rdata`, `rvfi_rs2_rdata` | out | 32 | The forwarded operand value if read, else 0 |
| `rvfi_rd_addr` | out | 5 | Destination written, else 0 |
| `rvfi_rd_wdata` | out | 32 | Value written, else 0 |
| `rvfi_mem_addr` | out | 32 | Word address of an aligned load or store, else 0 |
| `rvfi_mem_rmask`, `rvfi_mem_wmask` | out | 4 | Byte lanes read / written |
| `rvfi_mem_rdata`, `rvfi_mem_wdata` | out | 32 | Lane-positioned load word / store data |

: RVFI ports

The field-by-field construction is in "RVFI Aggregation".

## Internal Control Signals

| Signal | Stage | Meaning | RTL |
|--------|-------|---------|-----|
| `pc`, `pc_d` | IF | PC register and its next value | `:144-181` |
| `w_aresetn` | - | Synchronized reset | `:128-139` |
| `stall_lu` | ID | Load-use stall from `u_hazard` | `:371` |
| `stall_ldbr` | ID | Load-to-branch stall | `:387-389` |
| `stall_ifid` | ID | `stall_lu | stall_ldbr` | `:390` |
| `id_fwd_a`, `id_fwd_b` | ID | Forwarding selects computed for the ID instruction | `:369-370` |
| `ex_fwd_a`, `ex_fwd_b` | EX | The same, registered beside ID/EX | `:393-404` |
| `ex_flush` | EX | Taken branch, JAL or JALR in EX (`ex_taken`) | `:508-509` |
| `if_id_flush_eff`, `id_ex_flush_eff`, `ex_mem_flush_eff` | - | Effective flushes | `:414-418` |
| `halt_now` | WB | A valid record with a halt cause is in WB, not held by `mem_wait`, and no halt is held yet | `:680-681` |
| `halt_q`, `halt_cause_q` | WB | The halt holding bit and cause | `:683-693` |
| `wb_rd_wdata`, `wb_rd_wen_eff`, `wb_rd_addr` | WB | Register write port (also the bypass and forward source) | `:670-703` |

: Internal control signals

---

**Last Updated:** 2026-11-29

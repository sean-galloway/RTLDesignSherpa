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


# merlin_core Port Specification

`merlin_core` (`rtl/top/merlin_core.sv:48-81`) is the integration unit. All ports are on `clk`. "Timing" says whether an output comes straight from a flop (registered) or through logic from flops and inputs in the same cycle (combinational).

## Parameter

| Parameter | Type | Default | Description |
|-----------|------|---------|-------------|
| `RESET_ADDR` | `logic [31:0]` | `32'h0000_0000` | First instruction address after reset |

: merlin_core parameter

## Clock, Reset and Hold

| Port | Dir | Width | Description |
|------|-----|-------|-------------|
| `clk` | in | 1 | Clock; every flop in the core is on its rising edge |
| `rst_n` | in | 1 | Active-low reset. Asserts asynchronously; its release is synchronized inside the core by a three-flop synchronizer, so it may be driven from any source |
| `mem_wait` | in | 1 | 1: a memory is not ready; the core changes no state this cycle. Combinational into the next-PC logic and both address outputs |

: Clock, reset and hold

## Instruction Port

| Port | Dir | Width | Timing | Description |
|------|-----|-------|--------|-------------|
| `imem_addr` | out | 32 | registered | Address of the instruction to be captured at the next edge (the PC) |
| `imem_addr_next` | out | 32 | combinational | The PC after the next edge; `RESET_ADDR` during reset. Use it to address a memory with a registered read |
| `imem_rdata` | in | 32 | sampled at the edge | The instruction word at `imem_addr` |

: Instruction port

## Data Port

| Port | Dir | Width | Timing | Description |
|------|-----|-------|--------|-------------|
| `dmem_req` | out | 1 | combinational (`mem_wait`, halt) | Access this cycle. Low during `mem_wait` |
| `dmem_addr` | out | 32 | registered | Word address (bits 1:0 are 0) |
| `dmem_wstrb` | out | 4 | combinational (halt) | Byte enables of a store; 0 for a load. Not gated by `mem_wait` |
| `dmem_wdata` | out | 32 | registered + shift | Store data on its byte lanes |
| `dmem_rdata` | in | 32 | used the cycle after `dmem_req` | Read data, registered by the memory and held while `dmem_req` is low |

: Data port

## Halt

| Port | Dir | Width | Timing | Description |
|------|-----|-------|--------|-------------|
| `halt` | out | 1 | combinational (rises), registered (holds) | The core has halted |
| `halt_cause` | out | 4 | as `halt` | Why (see Halt and Trap Behavior) |

: Halt outputs

## RVFI Retire Channel

All RVFI outputs are combinational from the WB pipeline register in the cycle of retirement and are meaningful only when `rvfi_valid` is 1 (riscv-formal `rvfi.md`).

| Port | Width | Description |
|------|-------|-------------|
| `rvfi_valid` | 1 | An instruction retires this cycle |
| `rvfi_order` | 64 | Its index in retirement order, from 0 |
| `rvfi_insn` | 32 | Instruction word |
| `rvfi_trap` | 1 | It is the halting instruction |
| `rvfi_pc_rdata`, `rvfi_pc_wdata` | 32 | Its PC and the PC of the next instruction in program order |
| `rvfi_rs1_addr`, `rvfi_rs2_addr` | 5 | Source registers it reads; 0 for a field the format does not read |
| `rvfi_rs1_rdata`, `rvfi_rs2_rdata` | 32 | Their values; 0 when the address is 0 |
| `rvfi_rd_addr`, `rvfi_rd_wdata` | 5, 32 | Destination and value written; 0 / 0 if none (or x0, or the trap beat) |
| `rvfi_mem_addr` | 32 | Word address of its load or store |
| `rvfi_mem_rmask`, `rvfi_mem_wmask` | 4 | Byte lanes read / written |
| `rvfi_mem_rdata`, `rvfi_mem_wdata` | 32 | Read word; store data in its lanes |

: RVFI outputs

The memory fields follow riscv-formal's `RISCV_FORMAL_ALIGNED_MEM` convention (word address, lane masks, lane-positioned data). A misaligned access reports no memory operation.

The signal contracts of every interface, with their invariants, are the `Clock Reset`, `Instruction Port`, `Data Port`, `Halt` and `RVFI` sheets of `docs/merlin_signal_contracts.xlsx`.

---

**Last Updated:** 2026-11-29

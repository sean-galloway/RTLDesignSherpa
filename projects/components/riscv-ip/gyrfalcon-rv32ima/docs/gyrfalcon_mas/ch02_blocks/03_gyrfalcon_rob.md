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

# gyrfalcon_rob

**Built (stage 1).** `rtl/fub/gyrfalcon_rob.sv`.

## Parameters

<!-- GEN:params:gyrfalcon_rob -->

| Parameter | Kind | Type | Default | Description |
|----------------|----------|------------|--------------|------------------------------|
| `ROB_ENTRIES` | parameter | `int` | `32` | ROB depth, a power of two (G4: 32) |
| `PW` | parameter | `int` | `6` | Physical register tag width (derived) |
| `RW` | localparam | `int` | `$clog2(ROB_ENTRIES)` | ROB index width (derived) |

: gyrfalcon_rob parameters

<!-- /GEN -->

## Ports

<!-- GEN:ports:gyrfalcon_rob -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `rst_n` | input | `1` | Reset (asynchronous, active low) |
| `adv` | input | `1` | 0: hold every register this cycle (the core's mem_wait) |
| `flush` | input | `1` | Recovery: empty the structure (a trap, mret, fence.i or a committed mispredict at the ROB head) |
| `alloc` | input | `1` | Dispatch allocates the tail entry |
| `alloc_pc` | input | `[31:0]` | PC |
| `alloc_insn` | input | `[31:0]` | Instruction word |
| `alloc_next_pc` | input | `[31:0]` | Fall-through PC, or the JAL target decode redirected to |
| `alloc_done` | input | `1` | completes at dispatch (decode exception, fence) |
| `alloc_exc` | input | `[3:0]` | Exception detected at decode (EXC_NONE if none) |
| `alloc_rd` | input | `[4:0]` | 0 when the instruction writes no register |
| `alloc_pd` | input | `[PW-1:0]` | Physical rd |
| `alloc_pd_old` | input | `[PW-1:0]` | Previous mapping of rd |
| `alloc_ps1` | input | `[PW-1:0]` | Physical rs1 (the head CSR unit reads it) |
| `alloc_is_load` | input | `1` | Load |
| `alloc_is_store` | input | `1` | Store |
| `alloc_fence` | input | `1` | fence |
| `alloc_ser` | input | `gyrfalcon_pkg::ser_e` | Serializing kind executed at the head (CSR, mret, fence.i) |
| `alloc_idx` | output | `[RW-1:0]` | Index the allocation takes (the tail) |
| `full` | output | `1` | No free entry |
| `empty` | output | `1` | No entry in flight |
| `head_idx` | output | `[RW-1:0]` | Index of the oldest entry |
| `cmp_valid` | input | `[2:0]` | Per completion port: an entry completes |
| `cmp_idx` | input | `[2:0][RW-1:0]` | Its index |
| `cmp_exc` | input | `[2:0][3:0]` | Exception found in execute (EXC_NONE if none) |
| `cmp_set_npc` | input | `[2:0]` | write next_pc / mispredict |
| `cmp_next_pc` | input | `[2:0][31:0]` | Resolved next PC |
| `cmp_mispredict` | input | `[2:0]` | Resolved next PC is not the fetched path |
| `cmp_mem_addr` | input | `[2:0][31:0]` | Byte address of a load or store |
| `cmp_mem_rdata` | input | `[2:0][31:0]` | Word a load read |
| `cmp_rs1` | input | `[2:0][31:0]` | rs1 value read (RVFI) |
| `cmp_rs2` | input | `[2:0][31:0]` | rs2 value read (RVFI) |
| `head_valid` | output | `1` | An entry is in flight |
| `head_done` | output | `1` | The head has completed |
| `head_pc` | output | `[31:0]` | Head PC |
| `head_insn` | output | `[31:0]` | Head instruction |
| `head_next_pc` | output | `[31:0]` | Head next PC |
| `head_mispredict` | output | `1` | Head is a mispredicted branch / JALR |
| `head_exc` | output | `[3:0]` | Head exception |
| `head_rd` | output | `[4:0]` | Head rd (0: none) |
| `head_pd` | output | `[PW-1:0]` | Head physical rd |
| `head_pd_old` | output | `[PW-1:0]` | Head previous mapping |
| `head_ps1` | output | `[PW-1:0]` | Head physical rs1 |
| `head_is_load` | output | `1` | Head is a load |
| `head_is_store` | output | `1` | Head is a store |
| `head_fence` | output | `1` | Head is a fence |
| `head_ser` | output | `gyrfalcon_pkg::ser_e` | Head serializing kind |
| `head_mem_addr` | output | `[31:0]` | Head access address |
| `head_mem_rdata` | output | `[31:0]` | Head load word |
| `head_rs1` | output | `[31:0]` | Head rs1 value |
| `head_rs2` | output | `[31:0]` | Head rs2 value |
| `retire` | input | `1` | the head leaves (commit or trap) |

: gyrfalcon_rob ports

<!-- /GEN -->

## Entry

| Field | Written at | Use |
|-------|------------|-----|
| `done` | allocation (`alloc_done`), any completion | commit |
| `pc`, `insn` | allocation | RVFI, trap `mepc` / `mtval` |
| `next_pc`, `mispredict` | allocation (fall-through or JAL target); ALU completion | redirect, RVFI |
| `exc` | allocation (decode); any completion with a cause | trap |
| `rd`, `pd`, `pd_old`, `ps1` | allocation | commit to rename; head CSR unit |
| `is_load`, `is_store`, `fence`, `ser` | allocation | commit rules, store commit |
| `mem_addr`, `mem_rdata`, `rs1`, `rs2` | completion | RVFI; `mtval` of a misaligned access |

: ROB entry

No result value is stored (G9): a retiring instruction's rd value is read from the PRF at commit, for RVFI only.

## Behavior

Head and tail pointers carry a wrap bit (`full` when the indices match and the wrap bits differ). Allocation writes the tail; completions set `done` and their fields; `retire` advances the head. Flush empties the buffer: head and tail both become head plus `retire`. The `done` bits reset to 0; payload fields have no reset (written at allocation before they are read).

**Planned (stage 3)**: two allocations and two retires a cycle. **Planned (stage 4)**: the age compare for `CKPT_RESTORE` invalidation (entries younger than a mispredicted branch), and the tail returning to the entry after the branch.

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
| `STW` | parameter | `int` | `16` | G19 stamp width |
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
| `flush` | input | `1` | Recovery: empty the structure (a trap, mret, fence.i, or under FLUSH_RESTART a committed mispredict, at the ROB head) |
| `alloc` | input | `[1:0]` | Per slot: dispatch allocates (slot 1 only with slot 0) |
| `alloc_pc` | input | `[1:0][31:0]` | PC |
| `alloc_insn` | input | `[1:0][31:0]` | Instruction word |
| `alloc_next_pc` | input | `[1:0][31:0]` | The next PC fetch followed: a JAL's target, a branch or JALR's guess, else the fall-through |
| `alloc_done` | input | `[1:0]` | completes at dispatch (decode exception, fence) |
| `alloc_exc` | input | `[1:0][3:0]` | Exception detected at decode (EXC_NONE if none) |
| `alloc_rd` | input | `[1:0][4:0]` | 0 when the instruction writes no register |
| `alloc_pd` | input | `[1:0][PW-1:0]` | Physical rd |
| `alloc_pd_old` | input | `[1:0][PW-1:0]` | Previous mapping of rd |
| `alloc_ps1` | input | `[1:0][PW-1:0]` | Physical rs1 (the head CSR unit reads it) |
| `alloc_is_load` | input | `[1:0]` | Load |
| `alloc_is_store` | input | `[1:0]` | Store |
| `alloc_fence` | input | `[1:0]` | fence |
| `alloc_ser` | input | `gyrfalcon_pkg::ser_e [1:0]` | Serializing kind executed at the head (CSR, mret, fence.i) |
| `alloc_stamp` | input | `[STW-1:0]` | this cycle (G19) |
| `alloc_pred_taken` | input | `[1:0]` | Per slot: fetch predicted it taken (stage 4) |
| `alloc_pred_npc` | input | `[1:0][31:0]` | Per slot: the next PC fetch followed (the guess target when taken) |
| `alloc_ckpt` | input | `[1:0]` | Per slot: it holds a checkpoint (CKPT_RESTORE) |
| `restore_valid` | input | `1` | A CKPT_RESTORE restore: the tail returns to restore_idx + 1 |
| `restore_idx` | input | `[RW-1:0]` | The mispredicted branch's index |
| `alloc_idx` | output | `[1:0][RW-1:0]` | Per slot: the index it takes (the tail, the tail + 1) |
| `free_cnt` | output | `[RW:0]` | Empty entries |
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
| `iss_valid` | input | `[2:0]` | Per issue port (ALU0, ALU1, LS): a station selected an entry |
| `iss_idx` | input | `[2:0][RW-1:0]` | Its ROB index |
| `iss_seq` | input | `[2:0][STW-1:0]` | Its issue sequence number (G19) |
| `head_valid` | output | `[1:0]` | Per head slot: an entry is there (slot 1: two in flight) |
| `head_done` | output | `[1:0]` | It has completed |
| `head_pc` | output | `[1:0][31:0]` | Head PC |
| `head_insn` | output | `[1:0][31:0]` | Head instruction |
| `head_next_pc` | output | `[1:0][31:0]` | Head next PC |
| `head_mispredict` | output | `[1:0]` | Head is a mispredicted branch / JALR |
| `head_exc` | output | `[1:0][3:0]` | Head exception |
| `head_rd` | output | `[1:0][4:0]` | Head rd (0: none) |
| `head_pd` | output | `[1:0][PW-1:0]` | Head physical rd |
| `head_pd_old` | output | `[1:0][PW-1:0]` | Head previous mapping |
| `head_ps1` | output | `[1:0][PW-1:0]` | Head physical rs1 |
| `head_is_load` | output | `[1:0]` | Head is a load |
| `head_is_store` | output | `[1:0]` | Head is a store |
| `head_fence` | output | `[1:0]` | Head is a fence |
| `head_ser` | output | `gyrfalcon_pkg::ser_e [1:0]` | Head serializing kind |
| `head_mem_addr` | output | `[1:0][31:0]` | Head access address |
| `head_mem_rdata` | output | `[1:0][31:0]` | Head load word |
| `head_rs1` | output | `[1:0][31:0]` | Head rs1 value |
| `head_rs2` | output | `[1:0][31:0]` | Head rs2 value |
| `head_stamp` | output | `[1:0][STW-1:0]` | Head dispatch cycle (G19) |
| `head_iss` | output | `[1:0][STW-1:0]` | Head issue sequence number (G19) |
| `head_pred_taken` | output | `[1:0]` | Per head slot: fetch's guess, taken |
| `head_pred_npc` | output | `[1:0][31:0]` | Per head slot: the next PC fetch followed |
| `head_ckpt` | output | `[1:0]` | Per head slot: holds a checkpoint (its commit frees the oldest) |
| `retire_cnt` | input | `[1:0]` | 0, 1 or 2 leave (commit or trap) |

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

**Built (stage 3)**: two allocations a cycle (`alloc_idx[1]` = tail + 1, slot 1 only with slot 0); two head views (slot 1 the entry behind the head, valid when two are in flight); `retire_cnt` 0..2. Per entry, the G19 stamps: the dispatch cycle and the last issue sequence number, written by three issue ports. **Built (stage 4)**: per entry, the guess fetch made (`pred_taken`, `pred_npc`, for commit-time training and RVFI) and the `ckpt` bit (its commit frees the oldest checkpoint); `next_pc` is written at allocation with the next PC fetch followed. `restore_valid` returns the tail to `restore_idx + 1`; completions of younger instructions in that cycle may still write their emptied entries, and the next allocation rewrites every field. The age compare that kills younger work lives in the stations, the LSU and the core.

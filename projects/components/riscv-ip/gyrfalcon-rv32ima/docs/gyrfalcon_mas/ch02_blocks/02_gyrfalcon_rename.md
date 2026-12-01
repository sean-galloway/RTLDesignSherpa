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

# gyrfalcon_rename

**Built (stage 1).** `rtl/fub/gyrfalcon_rename.sv`.

## Parameters

<!-- GEN:params:gyrfalcon_rename -->

| Parameter | Kind | Type | Default | Description |
|----------------|----------|------------|--------------|------------------------------|
| `NUM_PREGS` | parameter | `int` | `64` | Physical registers; must equal 32 + ROB_ENTRIES (sizing invariant) |
| `ROB_ENTRIES` | parameter | `int` | `32` | ROB depth, a power of two (G4: 32) |
| `CKPT_EN` | parameter | `bit` | `1'b0` | 1: build the checkpoints (the core's CKPT_RESTORE) |
| `NUM_CKPT` | parameter | `int` | `4` | Branch checkpoints, a power of two (G13: 4) |
| `PW` | localparam | `int` | `$clog2(NUM_PREGS)` | Physical register tag width (derived) |
| `FW` | localparam | `int` | `$clog2(ROB_ENTRIES)` | Free-list pointer width (derived) |
| `CKW` | localparam | `int` | `(NUM_CKPT > 1) ? $clog2(NUM_CKPT) : 1` | Checkpoint index width (derived) |

: gyrfalcon_rename parameters

<!-- /GEN -->

## Ports

<!-- GEN:ports:gyrfalcon_rename -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `rst_n` | input | `1` | Reset (asynchronous, active low) |
| `adv` | input | `1` | 0: hold all state (mem_wait) |
| `flush` | input | `1` | Recovery: empty the structure (a trap, mret, fence.i, or under FLUSH_RESTART a committed mispredict, at the ROB head) |
| `rs1` | input | `[1:0][4:0]` | Per slot: architectural source 1 |
| `rs2` | input | `[1:0][4:0]` | Per slot: architectural source 2 |
| `rd` | input | `[1:0][4:0]` | Per slot: architectural destination |
| `has_rd` | input | `[1:0]` | decode: rd != x0, no exception |
| `ps1` | output | `[1:0][PW-1:0]` | Per slot: physical source 1 (slot 1: slot 0's new register when rs1 is slot 0's rd) |
| `ps2` | output | `[1:0][PW-1:0]` | Per slot: physical source 2 (likewise) |
| `rdy1` | output | `[1:0]` | ps1 holds its value (not busy, or written on a CDB this cycle; never for an intra-pair source) |
| `rdy2` | output | `[1:0]` | ps2 holds its value (likewise) |
| `pd_new` | output | `[1:0][PW-1:0]` | the register an allocation takes |
| `pd_old` | output | `[1:0][PW-1:0]` | rd's mapping before it |
| `free_cnt` | output | `[FW:0]` | Free physical registers now |
| `alloc` | input | `[1:0]` | slot dispatches with has_rd |
| `cdb_valid` | input | `[1:0]` | Per CDB: a register is written this cycle |
| `cdb_tag` | input | `[1:0][PW-1:0]` | Per CDB: which register |
| `commit_alloc` | input | `[1:0]` | Per commit slot: commits an instruction that allocated |
| `commit_rd` | input | `[1:0][4:0]` | Its architectural rd |
| `commit_pd` | input | `[1:0][PW-1:0]` | Its physical rd (enters the committed map) |
| `commit_pd_old` | input | `[1:0][PW-1:0]` | Its previous mapping (returns to the free list) |
| `ckpt_save` | input | `1` | CKPT_EN: a branch or JALR dispatches; snapshot the map and r_head after its rename |
| `ckpt_slot` | input | `1` | 1: the checkpoint is after slot 1 |
| `ckpt_id` | input | `[CKW-1:0]` | The checkpoint written |
| `restore` | input | `1` | CKPT_EN: restore a checkpoint this cycle (a flush wins) |
| `restore_id` | input | `[CKW-1:0]` | The checkpoint restored |

: gyrfalcon_rename ports

<!-- /GEN -->

## State

| Register | Size | Reset |
|----------|------|-------|
| `r_spec_map[32]` | 6 bits each | identity (xi -> pi) |
| `r_com_map[32]` | 6 bits each | identity |
| `r_fl[ROB_ENTRIES]` | 6 bits each | p32 .. p63 |
| `r_head`, `r_chead`, `r_tail` | `FW + 1` bits | 0, 0, `ROB_ENTRIES` |
| `r_busy` | `NUM_PREGS` bits | 0 |

: Rename state

## Behavior

- **Lookup** is combinational from the speculative map: `ps1`, `ps2`, `pd_old`; `pd_new` is the free-list entry at `r_head`. A source is ready when its register is not busy or is on a CDB this cycle (`rdy1`, `rdy2`).
- **Allocate** (`alloc`, not under flush): `r_spec_map[rd] <= pd_new`, `r_head++`, `r_busy[pd_new] <= 1`.
- **CDB write**: `r_busy[tag] <= 0` per valid CDB. An allocation's set wins over a clear of the same register (never needed: an allocated register is not in flight).
- **Commit** (`commit_alloc`): `r_com_map[commit_rd] <= commit_pd`; `r_fl[r_tail] <= commit_pd_old`, `r_tail++`, `r_chead++`.
- **Flush**: `r_spec_map` takes `r_com_map` with this cycle's commit applied; `r_head <= r_chead` (after this cycle's commit).

The three-pointer free list is the reason a flush is one pointer copy: allocations and commits both happen in program order, so `[r_chead, r_head)` is exactly the set of registers held by in-flight instructions, in order, and returning them is moving `r_head` back. `[r_chead, r_tail)` always holds `ROB_ENTRIES` registers, so a commit's push at `r_tail` overwrites the slot `r_chead` leaves in the same cycle (the committing instruction's own allocation, now mapped).

**Built (stage 3)**: two renames a cycle. Slot 1 pops the entry after slot 0's when slot 0 allocates (`r_head + has_rd[0]`). The intra-pair bypass (`w_byp1`, `w_byp2`, `w_bypd`): a slot-1 source equal to slot 0's rd takes slot 0's new register, not ready; a slot-1 rd equal to slot 0's takes it as its old mapping. Both map writes land, slot 1 last. Two commits a cycle write the committed map in order and push at `r_tail` and `r_tail + commit_alloc[0]`. **Built (stage 4)**: with `CKPT_EN` (the core sets it under `CKPT_RESTORE`), `NUM_CKPT` checkpoints `r_ck_map` / `r_ck_head` of the speculative map and `r_head`, written by `ckpt_save` with the branch's own rename applied (`w_snap`: slot 0's allocation, and slot 1's when `ckpt_slot` names it). `restore` puts both back; a flush wins over a restore, and the busy bits are untouched (Chapter 4.9).

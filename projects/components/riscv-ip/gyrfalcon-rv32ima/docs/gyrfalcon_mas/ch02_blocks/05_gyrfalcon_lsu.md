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

# gyrfalcon_lsu

**Built (stage 1; the data port rebuilt in stage 5).** `rtl/fub/gyrfalcon_lsu.sv`. Behavior is in Chapter 4.4; the stage-5 data port, the A hold, the B wait and the uncached window are in Chapter 4.10.

## Parameters

<!-- GEN:params:gyrfalcon_lsu -->

| Parameter | Kind | Type | Default | Description |
|----------------|----------|------------|--------------|------------------------------|
| `SB_ENTRIES` | parameter | `int` | `8` | Store buffer entries, a power of two (G14: 8) |
| `RS_ENTRIES` | parameter | `int` | `6` | Depth of the LS station the replay wait bits shadow |
| `PW` | parameter | `int` | `6` | Physical register tag width (derived) |
| `RW` | parameter | `int` | `5` | ROB index width (derived) |
| `CACHE_EN` | parameter | `bit` | `1'b0` | 0: the cacheless build (stage 1); 1: the cached build inside gyrfalcon_top (stage 5) |
| `UC_BASE` | parameter | `logic [31:0]` | `32'h1000_0000` | Uncached window base: an address is uncached when (addr & UC_MASK) == UC_BASE (peregrine P7, TASK-005) |
| `UC_MASK` | parameter | `logic [31:0]` | `32'hF000_0000` | Uncached window mask (default 0x1000_0000 / 0xF000_0000: 0x1000_0000 - 0x1FFF_FFFF) |
| `SW` | localparam | `int` | `$clog2(SB_ENTRIES)` | Store-buffer pointer width (derived) |
| `EW` | localparam | `int` | `(RS_ENTRIES > 1) ? $clog2(RS_ENTRIES) : 1` | Station entry index width (derived) |

: gyrfalcon_lsu parameters

<!-- /GEN -->

## Ports

<!-- GEN:ports:gyrfalcon_lsu -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `rst_n` | input | `1` | Reset (asynchronous, active low) |
| `adv` | input | `1` | 0: hold every register this cycle (the core's mem_wait) |
| `flush` | input | `1` | Recovery: empty the structure (a trap, mret, fence.i, or under FLUSH_RESTART a committed mispredict, at the ROB head) |
| `kill_valid` | input | `1` | A CKPT_RESTORE restore this cycle: drop what is younger than kill_rob |
| `kill_rob` | input | `[RW-1:0]` | The restoring branch's ROB index |
| `kill_sq_tail` | input | `[SW:0]` | The restoring branch's store-buffer tail (its checkpoint) |
| `rob_head` | input | `[RW-1:0]` | ROB head index, the reference for age |
| `sq_alloc` | input | `1` | Dispatch of a store takes the tail entry |
| `sq_tail` | output | `[SW:0]` | Tail pointer (a store's own entry; a load's older-store boundary) |
| `sq_full` | output | `1` | No free entry |
| `sq_empty` | output | `1` | No entry |
| `sq_drained` | output | `1` | every committed store is in memory |
| `sq_commit` | input | `[1:0]` | Stores committing this cycle, 0..2 (the commit pointer advances by it) |
| `ls_ent_valid` | input | `[RS_ENTRIES-1:0]` | LS station entries: occupied |
| `ls_ent_store` | input | `[RS_ENTRIES-1:0]` | LS station entries: is a store |
| `ls_ent_sq` | input | `[RS_ENTRIES-1:0][SW:0]` | LS station entries: buffer tail seen at dispatch |
| `ls_elig` | output | `[RS_ENTRIES-1:0]` | LS station entries: eligible to issue |
| `rs_dealloc_valid` | output | `1` | The entry in A is finished |
| `rs_dealloc_idx` | output | `[EW-1:0]` | Which station entry |
| `rs_replay_valid` | output | `1` | The load in A replays (partial overlap, or an uncached load before it is the drained head) |
| `rs_replay_idx` | output | `[EW-1:0]` | Which station entry |
| `a_in_valid` | input | `1` | An entry issues into A |
| `a_in_rsidx` | input | `[EW-1:0]` | Its station entry |
| `a_in_base` | input | `[31:0]` | rs1 value |
| `a_in_rs2` | input | `[31:0]` | rs2 value (store data) |
| `a_in_imm` | input | `[31:0]` | Offset |
| `a_in_funct3` | input | `[2:0]` | Size and sign |
| `a_in_store` | input | `1` | Store |
| `a_in_sq` | input | `[SW:0]` | Buffer pointer |
| `a_in_pd` | input | `[PW-1:0]` | Physical rd |
| `a_in_has_rd` | input | `1` | Writes a register |
| `a_in_rob` | input | `[RW-1:0]` | ROB index |
| `cdb1_claim` | output | `1` | B drives CDB1 next cycle |
| `a_hold` | output | `1` | A keeps its load: no LS select |
| `uc_busy` | output | `1` | an uncached load in A or B |
| `port_idle` | output | `1` | nothing in flight or pending |
| `ca_valid` | output | `1` | Completion in A (a store, or a misaligned access) |
| `ca_rob` | output | `[RW-1:0]` | Its ROB index |
| `ca_exc` | output | `[3:0]` | Its exception |
| `ca_addr` | output | `[31:0]` | Byte address |
| `ca_rs1` | output | `[31:0]` | rs1 value |
| `ca_rs2` | output | `[31:0]` | rs2 value |
| `cb_valid` | output | `1` | Load writeback in B |
| `cb_wen` | output | `1` | ... with a register to write (not on an error) |
| `cb_exc` | output | `[3:0]` | EXC_LFAULT on an error response, else EXC_NONE |
| `cb_pd` | output | `[PW-1:0]` | Physical rd |
| `cb_data` | output | `[31:0]` | Aligned, extended load value |
| `cb_rob` | output | `[RW-1:0]` | ROB index |
| `cb_addr` | output | `[31:0]` | Byte address |
| `cb_word` | output | `[31:0]` | The word read (memory or forwarded) |
| `cb_rs1` | output | `[31:0]` | rs1 value |
| `dreq_valid` | output | `1` | A request presented: A's load, a drain, or the skid's request (never withdrawn) |
| `dreq_ready` | input | `1` | The port takes it (cacheless: always) |
| `dreq_addr` | output | `[31:0]` | Word address of the request |
| `dreq_wstrb` | output | `[3:0]` | Byte strobes; nonzero only on a drain |
| `dreq_wdata` | output | `[31:0]` | Lane-aligned store data |
| `drsp_valid` | input | `1` | The response to the access in flight (cacheless: the cycle after) |
| `drsp_rdata` | input | `[31:0]` | Its word |
| `drsp_err` | input | `1` | It is a bus error |

: gyrfalcon_lsu ports

<!-- /GEN -->

## State

| Register | What |
|----------|------|
| `r_sq_head`, `r_sq_cmt`, `r_sq_tail` | Store buffer pointers (with wrap bit): drained up to head, committed up to cmt, allocated up to tail |
| `r_sq_addr_v`, `r_sq_addr`, `r_sq_data`, `r_sq_strb` | Per entry: address known, word address, lane-aligned data, byte strobes |
| `r_wait` | Per LS-station entry: a replayed load waits for a drain |
| `r_ucw`, `r_ucw_rob` | Per LS-station entry: an uncached load waits to be the drained head, and its ROB index (stage 5) |
| `r_a_*` | Address stage A (one instruction) |
| `r_b_*` | Load writeback stage B (one load): `r_b_mine` its word is still to come from the port, `r_b_have` the word is held (forwarded or captured), `r_b_claim` CDB1 is B's this cycle (stage 5) |
| `r_out` | An accepted access awaits its response (stage 5) |
| `r_req_v`, `r_req_*` | The skid: a request the port did not take, presented again until it is (stage 5) |

: LSU state

**Built (stage 4)**: `kill_valid` / `kill_rob` / `rob_head` (a `CKPT_RESTORE` restore): the store-buffer tail takes `kill_sq_tail`, stages A and B drop an instruction younger than the branch, and every replay-wait bit clears.

**Built (stage 5)**: the data port is a valid / ready request with one response per accepted request: one access in flight and a skid, so a request is never withdrawn. A load that cannot move holds stage A (the LS station does not select); a late response waits in B, which claims CDB1 again; the uncached window executes only as the drained ROB head; an error response is a load access fault. The cacheless build ties ready high and answers the next cycle, which is stage 4's timing exactly. **Planned (stage 6)**: LR / SC / AMO as read-modify-writes at the head after the buffer drains, and the reservation register.

**Stage 6** leaves the LSU unchanged: an A op never enters it (no station entry, no store-buffer entry). The core muxes the head A unit's request onto the same port in front of `dreq_*` (Chapter 2.1), and only while `sq_drained` and `port_idle` hold; a younger load is held out of the LS select (`ls_a_blk`, ANDed onto `ls_elig` in the core) until the A op leaves, so the LSU presents nothing then and its `r_out` / B stage ignore the A unit's responses.

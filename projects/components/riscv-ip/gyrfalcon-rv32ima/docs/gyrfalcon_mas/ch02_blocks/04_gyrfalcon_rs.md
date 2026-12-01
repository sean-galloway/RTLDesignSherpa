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

# gyrfalcon_rs

**Built (stage 1).** `rtl/fub/gyrfalcon_rs.sv`. Three instances: ALU0 and ALU1 (`KEEP = 0`) and LS (`KEEP = 1`).

## Parameters

<!-- GEN:params:gyrfalcon_rs -->

| Parameter | Kind | Type | Default | Description |
|----------------|----------|------------|--------------|------------------------------|
| `ENTRIES` | parameter | `int` | `4` | Station depth |
| `PW` | parameter | `int` | `6` | Physical register tag width (derived) |
| `RW` | parameter | `int` | `5` | ROB index width (derived) |
| `PAY_W` | parameter | `int` | `8` | Payload width |
| `KEEP` | parameter | `bit` | `1'b0` | 0: an entry leaves when selected (ALU stations); 1: it stays until the unit deallocates or replays it (LS) |
| `EW` | localparam | `int` | `(ENTRIES > 1) ? $clog2(ENTRIES) : 1` | Station entry index width (derived) |

: gyrfalcon_rs parameters

<!-- /GEN -->

## Ports

<!-- GEN:ports:gyrfalcon_rs -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `rst_n` | input | `1` | Reset (asynchronous, active low) |
| `adv` | input | `1` | 0: hold every register this cycle (the core's mem_wait) |
| `flush` | input | `1` | Recovery: empty the structure (a trap, mret, fence.i, or under FLUSH_RESTART a committed mispredict, at the ROB head) |
| `kill_valid` | input | `1` | A CKPT_RESTORE restore this cycle: drop what is younger than kill_rob |
| `kill_rob` | input | `[RW-1:0]` | The restoring branch's ROB index |
| `ins_valid` | input | `[1:0]` | Per insert port: dispatch inserts (port 0 the lowest free entry, port 1 the next) |
| `ins_ps1` | input | `[1:0][PW-1:0]` | Physical source 1 |
| `ins_ps2` | input | `[1:0][PW-1:0]` | Physical source 2 |
| `ins_rdy1` | input | `[1:0]` | Source 1 ready at insert |
| `ins_rdy2` | input | `[1:0]` | Source 2 ready at insert |
| `ins_rob` | input | `[1:0][RW-1:0]` | ROB index (its age) |
| `ins_pay` | input | `[1:0][PAY_W-1:0]` | Unit payload (opaque to the station) |
| `full` | output | `1` | No free entry |
| `free_count` | output | `[EW:0]` | Free entries (dispatch steers to the emptier ALU station) |
| `cdb_valid` | input | `[1:0]` | Per CDB: a tag broadcast this cycle |
| `cdb_tag` | input | `[1:0][PW-1:0]` | Per CDB: the tag |
| `sel_en` | input | `1` | 0: select nothing this cycle (ALU1 while the LSU reserves CDB1) |
| `elig` | input | `[ENTRIES-1:0]` | Per entry: the unit can take it now (the LS store-address rule) |
| `rob_head` | input | `[RW-1:0]` | ROB head index, the reference for age |
| `sel_valid` | output | `1` | An entry issues this cycle |
| `sel_idx` | output | `[EW-1:0]` | Which entry |
| `sel_ps1` | output | `[PW-1:0]` | Its source 1 (PRF read address) |
| `sel_ps2` | output | `[PW-1:0]` | Its source 2 |
| `sel_byp1` | output | `[1:0]` | one-hot {cdb1, cdb0}; 0 = PRF |
| `sel_byp2` | output | `[1:0]` | Source 2 from a CDB this cycle |
| `sel_rob` | output | `[RW-1:0]` | Its ROB index |
| `sel_pay` | output | `[PAY_W-1:0]` | Its payload |
| `dealloc_valid` | input | `1` | KEEP: the unit is done with an issued entry |
| `dealloc_idx` | input | `[EW-1:0]` | Which entry |
| `replay_valid` | input | `1` | KEEP: an issued entry returns to waiting |
| `replay_idx` | input | `[EW-1:0]` | Which entry |
| `ent_valid` | output | `[ENTRIES-1:0]` | Per entry: occupied |
| `ent_pay` | output | `[ENTRIES-1:0][PAY_W-1:0]` | Per entry: payload (for the unit's eligibility) |

: gyrfalcon_rs ports

<!-- /GEN -->

## Behavior

- **Entry**: valid, issued (`KEEP` only), the two source tags and their ready bits, the ROB index and an opaque payload.
- **Wakeup**: a source not yet ready whose tag is on a CDB this cycle (`w_hit1`, `w_hit2`) becomes ready at the edge and is already usable this cycle.
- **Ready**: valid, not issued, `elig`, and both sources ready or on a CDB now.
- **Select**: among ready entries, the one with the smallest `rob - rob_head` (the oldest); `sel_en = 0` selects nothing. `sel_byp1` / `sel_byp2` tell the operand mux which CDB carries a source woken this cycle (else the PRF).
- **Insert**: the lowest free entry. `full` and `free_count` count free entries from the registered valid bits.
- **Leave**: `KEEP = 0`, the selected entry leaves at the edge. `KEEP = 1`, it is marked issued; the unit later deallocates it (done) or replays it (issued cleared: it waits and may be selected again).
- **Flush** clears every entry.

The tag compare uses the CDB tags, which come from registers (the execute stage and the LSU's B stage), so the select path starts early in the cycle; the CDB data is late and goes only to the operand mux.

**Built (stage 2)**: ALU1's station also holds M ops; `elig` is per entry: an ALU op while CDB1 is not claimed, a multiply always (`MUL_DSP = 1`), a divider op only while `rv32_mdu` is free. ALU0's station uses `sel_en` for the cycle an M result holds its execute register. **Built (stage 3)**: two insert ports. Port 0 takes the lowest free entry, port 1 the next free one (the lowest when port 0 is idle); dispatch never inserts more than `free_count`. The ALU stations use both, the LS station ties port 1 off. **Built (stage 4)**: `kill_valid` / `kill_rob` (a `CKPT_RESTORE` restore) clear the entries younger than the branch by ROB age from `rob_head`; older entries stay and may be selected in that cycle.

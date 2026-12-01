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

# gyrfalcon_core

**Built (stage 1).** `rtl/top/gyrfalcon_core.sv`. The top of the core: it owns fetch, the decode / rename / dispatch stage, the two ALU execute registers, the CDB and completion-port muxes, the head CSR unit, the head A unit (stage 6, `A_EXT = 1`), the commit decision and RVFI, and instantiates the other blocks.

## Parameters

<!-- GEN:params:gyrfalcon_core -->

| Parameter | Kind | Type | Default | Description |
|----------------|----------|------------|--------------|------------------------------|
| `RESET_ADDR` | parameter | `logic [31:0]` | `32'h0000_0000` | First fetch address |
| `DISPATCH_W` | parameter | `int` | `2` | Instructions renamed and dispatched per cycle: 2 (stage 3, G10); 1 builds the scalar A/B |
| `COMMIT_W` | parameter | `int` | `2` | Instructions committed per cycle, and RVFI NRET: 2 (stage 3, G10); 1 the scalar A/B |
| `NUM_PREGS` | parameter | `int` | `64` | Physical registers; must equal 32 + ROB_ENTRIES (sizing invariant) |
| `ROB_ENTRIES` | parameter | `int` | `32` | ROB depth, a power of two (G4: 32) |
| `RS_ALU_ENTRIES` | parameter | `int` | `4` | Entries per ALU station (G11: 4) |
| `RS_LS_ENTRIES` | parameter | `int` | `6` | LS station entries (G11: 6) |
| `SB_ENTRIES` | parameter | `int` | `8` | Store buffer entries, a power of two (G14: 8) |
| `RECOVERY_MODE` | parameter | `int` | `1` | 1 CKPT_RESTORE (default, stage 4); 0 FLUSH_RESTART (G8) |
| `NUM_CKPT` | parameter | `int` | `4` | Branch checkpoints, a power of two (G13: 4) |
| `RESTORE_REG` | parameter | `bit` | `1'b0` | 0: restore in the cycle the mispredict resolves (default, G22); 1: the variant that restores from the registered mispredict a cycle later |
| `M_EXT` | parameter | `bit` | `1'b1` | M extension: 1 (stage 2) builds the M unit; 0 leaves the M encodings illegal |
| `MUL_DSP` | parameter | `bit` | `1'b1` | 1: multiplies in the pipelined two-cycle multiplier (default, G11 amended); 0: iterative, in rv32_mdu |
| `BP_EN` | parameter | `bit` | `1'b1` | Branch prediction: 1 (stage 4, rv32_bpred with FETCH_W = 2); 0 predicts not taken |
| `BTB_ENTRIES` | parameter | `int` | `32` | Predictor BTB entries (P5: 32) |
| `BHT_ENTRIES` | parameter | `int` | `256` | Predictor BHT counters (P5: 256) |
| `CACHE_EN` | parameter | `bit` | `1'b0` | 0: the cacheless build (stage 1); 1: the cached build inside gyrfalcon_top (stage 5) |
| `A_EXT` | parameter | `bit` | `1'b0` | 1: gyrfalcon-A (stage 6): LR / SC and the nine word AMOs, executed at the ROB head by the head A unit, misa.A = 1; 0: the baseline, the AMO opcode illegal and none of it built |
| `UC_BASE` | parameter | `logic [31:0]` | `32'h1000_0000` | Uncached window base: an address is uncached when (addr & UC_MASK) == UC_BASE (peregrine P7, TASK-005) |
| `UC_MASK` | parameter | `logic [31:0]` | `32'hF000_0000` | Uncached window mask (default 0x1000_0000 / 0xF000_0000: 0x1000_0000 - 0x1FFF_FFFF) |

: gyrfalcon_core parameters

<!-- /GEN -->

## Ports

See the HAS, Chapter 4.1 (the same generated tables).

## Instances

| Instance | Module | Notes |
|----------|--------|-------|
| `u_reset_sync` | `reset_sync` | Three-stage reset synchronizer (`w_aresetn` drives every block) |
| `g_dec[s].u_decode` | `rv32i_decode` | One per dispatch slot; `ZICSR = 1`, `M_EXT` and `A_EXT` = the core's |
| `g_dec[s].u_imm_gen` | `rv32i_imm_gen` | One per dispatch slot |
| `u_bpred` | `rv32_bpred` | `FETCH_W = 2`, `BP_EN`, `BTB_ENTRIES`, `BHT_ENTRIES` (stage 4) |
| `u_rename` | `gyrfalcon_rename` | |
| `u_rob` | `gyrfalcon_rob` | |
| `g_alu[0].u_rs`, `g_alu[1].u_rs` | `gyrfalcon_rs` | `KEEP = 0`, `RS_ALU_ENTRIES` |
| `g_alu[0].u_alu`, `g_alu[1].u_alu` | `rv32i_alu` | One per ALU execute stage |
| `u_rs_ls` | `gyrfalcon_rs` | `KEEP = 1`, `RS_LS_ENTRIES` |
| `u_lsu` | `gyrfalcon_lsu` | |
| `u_prf` | `gyrfalcon_prf` | 9 read ports |
| `u_csr` | `rv32_csr` | `A_EXT` = the core's (`misa.A`), `BUSERR_EN = CACHE_EN` (stage 5: interrupt 16 and `mbuserr` in the cached build) |

: gyrfalcon_core instances

## Fetch

`r_pc` drives `imem_addr`; the 8-byte-aligned pair holding it arrives the same cycle (`imem_rdata[63:0]`): two instructions from offset 0, one from offset 4 (G12). The two-slot fetch buffer (`r_fb_v`, `r_fb_pc`, `r_fb_insn`; slot 0 older) keeps what dispatch did not take this cycle (`w_fb_rem`; when one remains it moves to slot 0) and fills the rest from the pair (`w_fb_take`), and the PC moves on past what was taken (`w_pc_seq`). From stage 4 the predictor `u_bpred` looks up both words of the pair; a word predicted taken (`w_fp0_t`, `w_fp1_t`) is the last one taken, and `w_pc_seq` is then its target, else the next sequential word. Each buffer slot carries its guess (`r_fb_pt`, `r_fb_npc`). The PC update priority is: commit redirect (`w_flush`, to `w_redirect_pc`) > checkpoint restore (`w_rs_v`, to `w_rs_tgt`) > decode redirect at dispatch (`w_dec_redirect`, to `w_dec_target`) > `w_pc_seq` > hold; the result `w_pc_d` is also `imem_addr_next`, the I\$'s read address. A redirect empties the buffer.

Stage 5 (`CACHE_EN`): `imem_rdata` is the I\$'s pair. While `imem_stall` is high fetch takes nothing (`w_f_avail = 0`) and the rest of the machine runs on what it holds; the PC still moves on a redirect. A fetch with `imem_fault` takes one word, zero, marked `r_fb_flt` and not followed by a prediction; dispatch completes it as `EXC_IFAULT`.

## Decode, rename and dispatch

One stage from the fetch buffer, two slots (`g_dec[s]`: an `rv32i_decode` and an `rv32i_imm_gen` each). Derived classes, per slot:

| Signal | Meaning |
|--------|---------|
| `d_exc` | decode raised a cause (illegal, ecall, ebreak) |
| `d_fence`, `d_fencei` | MISC-MEM funct3 000 / 001 |
| `d_ser`, `d_serial` | serializing kind (CSR, mret, fence.i), and serializing including ecall / ebreak |
| `d_a` | an A op: LR, SC or an AMO (`rv32i_decode`'s `a_op`, `A_EXT = 1` only): to the ROB alone, no station |
| `d_uses1`, `d_uses2` | the instruction reads rs1 / rs2 (an unused source renames to p0, ready, value 0); an A op reads both (an LR's rs2 field is x0) |
| `d_has_rd` | writes an rd other than x0 (never for a decode exception) |
| `d_to_alu` | goes to an ALU station (not an exception, serializing, memory, fence or A op) |
| `d_pnpc` | the next PC fetch followed: a JAL's target, a branch or JALR's guess, else the fall-through (stage 4) |
| `d_redir`, `d_redir_tgt` | decode redirect: a JAL fetch did not follow to its target, or a non-control instruction fetched on a stale taken guess (to its fall-through) |
| `d_ckpt` | a branch or JALR under `CKPT_RESTORE`: takes a checkpoint |

: Dispatch classes

Slot 0 stalls (`w_stall0`) on: no free ROB entry; an rd with no free register; an ALU op with no station room; a memory op with the LS station full; a store with the store buffer full; a serializing instruction with the ROB not empty; a branch or JALR with every checkpoint live (`ck_full`); an A op with another in flight (`am_inflight`, stage 6); or a serializing instruction already in flight (`r_ser_busy`). `w_fire0 = r_fb_v[0] && !w_stall0 && !w_flush && !w_rs_v` (dispatch holds in a restore cycle).

Slot 1 (`w_fire1`) needs `w_fire0`, `r_fb_v[1]`, `DISPATCH_W = 2` and none of `w_stall1`: fewer than two free ROB entries; too few free registers for both slots; no station room after slot 0's choice; a memory op beside another (one LS insert a cycle) or with the LS station full; a store with the buffer full; either slot serializing; slot 0 redirecting (`d_redir[0]`) or a misaligned JAL; both slots needing a checkpoint, or slot 1 needing one with all live; an A op in slot 1 beside another or with one in flight. A JAL the predictor followed dispatches with its target behind it.

Steering: slot 0's ALU op goes to ALU0 when ALU0 has a free entry and at least as many free entries as ALU1 (or ALU1 is full), otherwise to ALU1; M ops only to ALU1. Slot 1 applies the same rule to the free counts left after slot 0's choice (`w_f0`, `w_f1`), so both may go to one station (its second insert port). The LS insert takes the pair's one memory operation from either slot (`w_ls_slot`).

## ALU execute (`g_alu[u]`)

The execute register (`r_x_valid`, `r_x_pay`, `r_x_rob`, `r_x_rs1`, `r_x_rs2`) is written from the station's select with operands from the PRF or a CDB (`opnd`). Execute: operand a is the PC or rs1, b the immediate or rs2; `rv32i_alu` computes the result; the branch compare is on rs1 / rs2 directly; the target is PC + imm (JALR: (rs1 + imm) with bit 0 cleared); the next PC is the target when taken, else PC + 4; a taken target with bit 1 set is `EXC_IALIGN`. JAL and JALR write PC + 4. `o_mispredict` is "next PC differs from the one fetch followed" (`r_x_pay.pnpc`), except for JAL, which decode saw to. `o_resolve` is a mispredicted branch or JALR completing this cycle with an aligned target: the input to the restore (Chapter 4.9).

## CDBs and completion ports

| | Source |
|-|--------|
| CDB0 | the head CSR unit's rd write (`c_csr_wb`), else an M result (the product register, else the divider's held result), else ALU0 |
| CDB1 | ALU1, or the LSU's load writeback (`cb_wen`), or the head A unit's rd write in the cycle it claimed (`c_amo_wb`, stage 6) |
| Completion port 0 | an M result, else ALU0 |
| Completion port 1 | the LSU's load writeback when valid, else ALU1 |
| Completion port 2 | the LSU's address stage |

: Buses and ports

CDB1 never sees ALU1 and a load together: ALU1's station does not select an ALU op in a cycle the LSU claims CDB1 for next cycle (`lsu_cdb1_claim`: a load moving from the address stage to B, or B's load whose late response is in; per-entry eligibility, an M op may still select). CDB0 never sees ALU0 and the CSR unit together: a serializing instruction is the only instruction in flight. The head A unit is not alone (younger work runs around it), so it writes rd on CDB1 in a cycle it claimed the cycle before (`am_cdb1_claim`, ORed into ALU1's eligibility like `lsu_cdb1_claim`): ALU1 has no ALU op then, and the LSU has no load (older ones committed, younger ones held). ALU0 yields CDB0 to an M result: its execute register holds (`w_hold`) and its station selects nothing that cycle. The M unit itself is Section 4.7.

## Head CSR unit and commit

See Chapter 4.5.

## Head A unit (`g_amo`, stage 6)

Built only with `A_EXT = 1` (the `g_no_amo` branch ties every output to zero, so the baseline netlist has none of it; PRD §4.9, G20). An A op dispatches into the ROB only (no station, no store-buffer entry), one in flight at a time (`r_inflight`, from dispatch until it commits, a flush removes it, or a restore kills it; `r_arob` its ROB index), and reaches the head not done. Younger instructions dispatch and execute behind it, with one exception: a load dispatched behind it is not eligible to issue until it leaves. Each LS payload carries `a_blk` (dispatched with an A op in flight, or beside one in slot 0) and `a_gen`, the A op's generation (`r_gen`, toggled at each A dispatch and toggled back when a restore kills the A op in flight); `ls_a_blk` holds such a load while `am_inflight` and its generation is the current one. The generation is what keeps an older load from being held by a younger A op: it counts the A ops that survive dispatch, so a load held behind A op k can be held again only by A op k + 2, and A op k + 1 (younger than the load) commits only after the load does. Counting dispatches instead (no undo) deadlocked: a load waiting behind A1, A2 killed on a wrong path, A3 toggling the bit back (`ls_a_old` observes the protected case for the TB). `h_amo` names the A op at the head (the head's opcode is AMO and it is not done; an illegal A encoding is done with `EXC_ILL` at dispatch). Its rs2 tag is latched at dispatch (`r_ps2`); at the head PRF port 7 reads rs1 (as for a CSR op) and port 8 reads rs2 (commit slot 1's rd port, idle while the head is not done).

| State | Meaning | Leaves for |
|-------|---------|------------|
| `AM_IDLE` | not started | the start (`w_start`): the head is an A op, every committed store has drained (`sq_drained`), the data port is idle (`lsu_port_idle`) and no interrupt is taken this cycle |
| `AM_RD` | the read (LR, AMO): presented until taken (`w_take`), then `r_acc` until its response (`w_rsp`) | `AM_WR` (an AMO), `AM_DONE` (an LR, or an error) |
| `AM_WR` | the write (a successful SC, an AMO's new value): presented, then its response | `AM_DONE` |
| `AM_DONE` | claims CDB1 (`am_cdb1_claim`), then commits the next cycle (`c_amo_go`, rd on CDB1, `r_wbok`); a fault traps at once (`am_exc_v`) | `AM_IDLE` |

: Head A unit states

At the start the address is rs1 (`w_a`; an A op has no offset) and the checks run: misaligned (`w_a[1:0] != 0`) goes straight to `AM_DONE` with `EXC_LALIGN` (LR) or `EXC_SALIGN` (SC, AMO), touching nothing; an SC without the reservation (`w_sc_ok` false) goes to `AM_DONE` with rd = 1. A read's error response is `EXC_LFAULT` for an LR and `EXC_SFAULT` for an AMO (an AMO is a store for trap purposes, as spike reports it). The AMO's new value `w_new` is funct5's operation on the word read (`w_old`) and rs2, registered into `r_wd` with the response; rd is the old word. A write's response completes the op (`r_wrote`); its error is not read here: the wrapper records every store bus error (stage 5, interrupt 16).

The data port: `am_req_v` with `{r_addr[31:2], 00}`, strobes `1111` (write) or `0000` (read) and `r_wd`, muxed ahead of the LSU's request. The two never overlap: the unit starts only with the store buffer drained and the port idle, every older instruction has committed, a younger load is held and a younger store only writes its buffer entry. Cacheless, every request is taken and answered the next cycle (`w_rsp = r_acc`); cached, the wrapper's ready and `dmem_rvalid`.

The reservation (`r_resv_v`, `r_resv`, one word): a successful LR sets it; any SC clears it (at its start, whether it succeeds or not); any trap (`c_trap`, interrupts included) and `mret` clear it. Nothing else does (one hart, G20: a plain store or an AMO to the word leaves it). `am_busy` (the unit has started) keeps `c_irq` low: an AMO interrupted after its access and re-executed would apply twice. RVFI reports the op's memory fields from the unit (`am_read` / `am_wrote`: rmask and wmask `1111`, the word read and the word written).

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

# gyrfalcon_core Port Specification

**Built (stage 1).** The tables below are generated from the RTL header of `rtl/top/gyrfalcon_core.sv` by `docs/gyrfalcon_mas/gen_port_tables.py` (the PDF build fails if they drift).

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

Stage 5 accepts `DISPATCH_W` and `COMMIT_W` of 1 or 2, `RECOVERY_MODE` 0 or 1, `NUM_CKPT` a power of two of at least 2, and `CACHE_EN` either value (`CACHE_EN = 1` is the core inside `gyrfalcon_top`, Chapter 4.5; `M_EXT`, `MUL_DSP`, `BP_EN` and `RESTORE_REG` either value); any other value fails elaboration with an `$error`.

## Ports

<!-- GEN:ports:gyrfalcon_core -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `rst_n` | input | `1` | Reset (asynchronous, active low) |
| `mem_wait` | input | `1` | 1: memories not ready; every register in the core holds |

: gyrfalcon_core ports: Clock, reset and hold

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `imem_addr` | output | `[31:0]` | Fetch address (the PC register) |
| `imem_addr_next` | output | `[31:0]` | r_pc after this edge (the I\$ read address) |
| `imem_rdata` | input | `[63:0]` | the 8-byte-aligned pair holding imem_addr |
| `imem_stall` | input | `1` | CACHE_EN: the pair is not there yet |
| `imem_fault` | input | `1` | CACHE_EN: the pair's refill failed |

: gyrfalcon_core ports: Instruction fetch

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `dmem_req` | output | `1` | Data request presented (a load in the LSU's address stage, a store-buffer drain, or the request in the LSU's skid); gated by mem_wait. Cacheless it is taken at once; CACHE_EN: held, unchanged, until dmem_ready |
| `dmem_ready` | input | `1` | CACHE_EN: the request is taken this cycle (not read in the cacheless build) |
| `dmem_addr` | output | `[31:0]` | Word address of the request |
| `dmem_rdata` | input | `[31:0]` | Read data: the previous cycle's request (cacheless, registered read); with dmem_rvalid (CACHE_EN) |
| `dmem_rvalid` | input | `1` | CACHE_EN: the response to the access in flight (one per accepted request, any cycles later) |
| `dmem_rerr` | input | `1` | CACHE_EN: the response is a bus error (a load: EXC_LFAULT; a store: the wrapper's) |
| `dmem_wstrb` | output | `[3:0]` | Byte strobes; nonzero only on a drain (a committed store) |
| `dmem_wdata` | output | `[31:0]` | Lane-aligned store data |
| `fencei_req` | output | `1` | CACHE_EN: fence.i at the ROB head with every committed store in memory; clean the D\$, invalidate the I\$ |
| `fencei_done` | input | `1` | CACHE_EN: both are done (fence.i commits) |

: gyrfalcon_core ports: Data access

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `irq_software` | input | `1` | Machine software interrupt (level) |
| `irq_timer` | input | `1` | Machine timer interrupt (level) |
| `irq_external` | input | `1` | Machine external interrupt (level) |
| `irq_buserr` | input | `1` | CACHE_EN: platform interrupt 16, a bus error with no instruction to trap (amber's write-back, a store's drain) |
| `buserr_info` | input | `[31:0]` | CACHE_EN: mbuserr's value {addr[31:2], overflow, valid} |
| `buserr_clear` | output | `1` | CACHE_EN: a write to mbuserr (clears the report) |

: gyrfalcon_core ports: Interrupts and bus errors

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `rvfi_valid` | output | `[COMMIT_W-1:0]` | Per slot (NRET = COMMIT_W, slot 0 the older): an instruction leaves the ROB this cycle (commit or trap), not under mem_wait; slot 1 only with slot 0 |
| `rvfi_order` | output | `[COMMIT_W-1:0][63:0]` | Retire index, counting trap beats (slot 1 is slot 0's + 1) |
| `rvfi_pc_rdata` | output | `[COMMIT_W-1:0][31:0]` | PC of the retiring instruction |
| `rvfi_pc_wdata` | output | `[COMMIT_W-1:0][31:0]` | Its next PC: the redirect target on a flush (trap vector, mepc, fall-through of fence.i, resolved branch) |
| `rvfi_insn` | output | `[COMMIT_W-1:0][31:0]` | Instruction word |
| `rvfi_trap` | output | `[COMMIT_W-1:0]` | The instruction trapped (exception, or interrupted at the head) |
| `rvfi_rs1_addr` | output | `[COMMIT_W-1:0][4:0]` | rs1 field |
| `rvfi_rs2_addr` | output | `[COMMIT_W-1:0][4:0]` | rs2 field |
| `rvfi_rs1_rdata` | output | `[COMMIT_W-1:0][31:0]` | rs1 value the instruction read (0 for an unused source) |
| `rvfi_rs2_rdata` | output | `[COMMIT_W-1:0][31:0]` | rs2 value the instruction read (0 for an unused source) |
| `rvfi_rd_addr` | output | `[COMMIT_W-1:0][4:0]` | rd written (0 when none, or on a trap) |
| `rvfi_rd_wdata` | output | `[COMMIT_W-1:0][31:0]` | Value written to rd (read from the PRF at commit) |
| `rvfi_mem_addr` | output | `[COMMIT_W-1:0][31:0]` | Word address of a committed load or store |
| `rvfi_mem_rmask` | output | `[COMMIT_W-1:0][3:0]` | Load byte mask |
| `rvfi_mem_wmask` | output | `[COMMIT_W-1:0][3:0]` | Store byte mask |
| `rvfi_mem_rdata` | output | `[COMMIT_W-1:0][31:0]` | The word a load read (from memory or forwarded from the store buffer) |
| `rvfi_mem_wdata` | output | `[COMMIT_W-1:0][31:0]` | Store data, lane-aligned |

: gyrfalcon_core ports: RVFI retire

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `rvfi_trap_cause` | output | `[COMMIT_W-1:0][31:0]` | mcause of the trap taken with this beat (valid with rvfi_trap) |
| `rvfi_bp_pred_taken` | output | `[COMMIT_W-1:0]` | Fetch predicted this instruction taken (stage 4; 0 with BP_EN = 0) |
| `rvfi_bp_pred_target` | output | `[COMMIT_W-1:0][31:0]` | The guessed target when predicted taken, else 0 |
| `rvfi_bp_mispredict` | output | `[COMMIT_W-1:0]` | This branch / JALR resolved to a next PC other than the one fetch followed (repaired by the flush at commit or the restore at resolution) |
| `rvfi_rob_idx` | output | `[COMMIT_W-1:0][$clog2(ROB_ENTRIES)-1:0]` | ROB index of the retiring instruction (G19) |
| `rvfi_iss_seq` | output | `[COMMIT_W-1:0][15:0]` | Its issue sequence number: the order the stations selected in, ALU0 / ALU1 / LS within a cycle; a replayed load keeps its last (G19) |
| `rvfi_dsp_lat` | output | `[COMMIT_W-1:0][15:0]` | Its dispatch-to-commit latency in cycles, mod 2^16 (G19) |

: gyrfalcon_core ports: Trap, predictor and out-of-order observation

<!-- /GEN -->

## Port changes by stage

Stage 5 added the cached build's ports, not peregrine_core's (a held core's `dmem_req_pre` / `dmem_fault`) but a handshake for per-port stalls: `imem_addr_next`, `imem_stall` and `imem_fault` on the fetch side; `dmem_ready`, `dmem_rvalid` and `dmem_rerr` on the data side (one response per accepted request, any cycles later); `fencei_req` / `fencei_done`; and `irq_buserr`, `buserr_info`, `buserr_clear`. The cacheless build ties them off and keeps its contract (Chapter 4.2).

Stage 6 (gyrfalcon-A) adds no port. An A op's `aq` / `rl` bits reach RVFI in `rvfi_insn[26:25]` (G21: decoded and carried; nothing reads them), and its accesses in the existing `rvfi_mem_*` fields (Chapter 4.4). The A ops use the same data port as loads and stores.

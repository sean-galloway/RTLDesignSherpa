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
| `DISPATCH_W` | parameter | `int` | `1` | Instructions renamed and dispatched per cycle: 1 (stage 1); 2 arrives with stage 3 (G10) |
| `COMMIT_W` | parameter | `int` | `1` | Instructions committed per cycle: 1 (stage 1); 2 with stage 3 (G10) |
| `NUM_PREGS` | parameter | `int` | `64` | Physical registers; must equal 32 + ROB_ENTRIES (sizing invariant) |
| `ROB_ENTRIES` | parameter | `int` | `32` | ROB depth, a power of two (G4: 32) |
| `RS_ALU_ENTRIES` | parameter | `int` | `4` | Entries per ALU station (G11: 4) |
| `RS_LS_ENTRIES` | parameter | `int` | `6` | LS station entries (G11: 6) |
| `SB_ENTRIES` | parameter | `int` | `8` | Store buffer entries, a power of two (G14: 8) |
| `RECOVERY_MODE` | parameter | `int` | `0` | 0 FLUSH_RESTART (stage 1); 1 CKPT_RESTORE arrives with stage 4 (G8) |
| `M_EXT` | parameter | `bit` | `1'b1` | M extension: 1 (stage 2) builds the M unit; 0 leaves the M encodings illegal |
| `MUL_DSP` | parameter | `bit` | `1'b1` | 1: multiplies in the pipelined two-cycle multiplier (default, G11 amended); 0: iterative, in rv32_mdu |
| `BP_EN` | parameter | `bit` | `1'b0` | Branch prediction: 0 in stage 1 (predict not taken); 1 with stage 4 |
| `CACHE_EN` | parameter | `bit` | `1'b0` | 0: the cacheless build (stage 1); 1 with stage 5 |

: gyrfalcon_core parameters

<!-- /GEN -->

Stage 2 accepts only `DISPATCH_W = COMMIT_W = 1`, `RECOVERY_MODE = FLUSH_RESTART`, `BP_EN = CACHE_EN = 0` (`M_EXT` and `MUL_DSP` either value); any other value fails elaboration with an `$error` naming the stage that brings it.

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
| `imem_rdata` | input | `[31:0]` | Instruction word at imem_addr, same cycle (combinational read) |

: gyrfalcon_core ports: Instruction fetch

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `dmem_req` | output | `1` | Data request this cycle (a load in the LSU's address stage, or a store-buffer drain); gated by mem_wait |
| `dmem_addr` | output | `[31:0]` | Word address of the request |
| `dmem_rdata` | input | `[31:0]` | Read data for the previous cycle's request (registered read) |
| `dmem_wstrb` | output | `[3:0]` | Byte strobes; nonzero only on a drain (a committed store) |
| `dmem_wdata` | output | `[31:0]` | Lane-aligned store data |

: gyrfalcon_core ports: Data access

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `irq_software` | input | `1` | Machine software interrupt (level) |
| `irq_timer` | input | `1` | Machine timer interrupt (level) |
| `irq_external` | input | `1` | Machine external interrupt (level) |

: gyrfalcon_core ports: Interrupts

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `rvfi_valid` | output | `1` | One instruction leaves the ROB head this cycle (commit or trap), not under mem_wait |
| `rvfi_order` | output | `[63:0]` | Retire index, counting trap beats |
| `rvfi_pc_rdata` | output | `[31:0]` | PC of the retiring instruction |
| `rvfi_pc_wdata` | output | `[31:0]` | Its next PC: the redirect target on a flush (trap vector, mepc, fall-through of fence.i, resolved branch) |
| `rvfi_insn` | output | `[31:0]` | Instruction word |
| `rvfi_trap` | output | `1` | The instruction trapped (exception, or interrupted at the head) |
| `rvfi_rs1_addr` | output | `[4:0]` | rs1 field |
| `rvfi_rs2_addr` | output | `[4:0]` | rs2 field |
| `rvfi_rs1_rdata` | output | `[31:0]` | rs1 value the instruction read (0 for an unused source) |
| `rvfi_rs2_rdata` | output | `[31:0]` | rs2 value the instruction read (0 for an unused source) |
| `rvfi_rd_addr` | output | `[4:0]` | rd written (0 when none, or on a trap) |
| `rvfi_rd_wdata` | output | `[31:0]` | Value written to rd (read from the PRF at commit) |
| `rvfi_mem_addr` | output | `[31:0]` | Word address of a committed load or store |
| `rvfi_mem_rmask` | output | `[3:0]` | Load byte mask |
| `rvfi_mem_wmask` | output | `[3:0]` | Store byte mask |
| `rvfi_mem_rdata` | output | `[31:0]` | The word a load read (from memory or forwarded from the store buffer) |
| `rvfi_mem_wdata` | output | `[31:0]` | Store data, lane-aligned |

: gyrfalcon_core ports: RVFI retire

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `rvfi_trap_cause` | output | `[31:0]` | mcause of the trap taken with this beat (valid with rvfi_trap) |
| `rvfi_bp_pred_taken` | output | `1` | The fetch guess (always 0: predict not taken until stage 4) |
| `rvfi_bp_pred_target` | output | `[31:0]` | The guessed target (0 until stage 4) |
| `rvfi_bp_mispredict` | output | `1` | This committed branch / JALR redirected fetch (FLUSH_RESTART recovery) |
| `rvfi_rob_idx` | output | `[$clog2(ROB_ENTRIES)-1:0]` | ROB index of the retiring instruction (G19) |

: gyrfalcon_core ports: Trap, predictor and out-of-order observation

<!-- /GEN -->

## Planned changes to the port list

| Stage | Change |
|-------|--------|
| 3 | RVFI becomes `NRET = COMMIT_W = 2` wide (each `rvfi_*` gains a slot dimension); per-slot issue order and dispatch-to-commit latency are added (G19). The fetch port returns an 8-byte pair |
| 5 | peregrine_core's cached-build handshake and bus-error ports (`dmem_req_pre`, `fencei_req`, `imem_fault`, `dmem_fault`, `irq_buserr`, `buserr_info`, `buserr_clear`) and the pre-hold fetch address, for `gyrfalcon_top` |
| 6 | RVFI carries the `aq` / `rl` bits of A instructions (G21) |

: Planned port changes

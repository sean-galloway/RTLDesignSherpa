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


# gyrfalcon_top Port Specification

**Built (stage 5).** The cached build: `gyrfalcon_core` at `CACHE_EN = 1` with `rv32_icache` (`FETCH_W = 2`, `PC_FREE = 1`), amber as the D\$, the CLINT, the uncached port and `rv32_axi4_arb` onto one AXI4 master. The interface and the address map are peregrine_top's, so the system glue serves both cores. The tables below are generated from the RTL header of `rtl/top/gyrfalcon_top.sv` by `docs/gyrfalcon_mas/gen_port_tables.py`.

Address map (peregrine P7):

| Range | Target |
|-------|--------|
| `0x0200_0000` - `0x0200_FFFF` | CLINT (`msip`, `mtimecmp`, `mtime`) |
| `(addr & UC_MASK) == UC_BASE` (default `0x1000_0000` - `0x1FFF_FFFF`) | uncached I/O through `rv32_uc_axi` |
| everything else | RAM through amber (cacheable) |

: gyrfalcon_top address map

The CLINT decode wins over the window. The riscv-tests and arch-test images link at `0x8000_0000`, which is cacheable.

## Parameters

<!-- GEN:params:gyrfalcon_top -->

| Parameter | Kind | Type | Default | Description |
|----------------|----------|------------|--------------|------------------------------|
| `RESET_ADDR` | parameter | `logic [31:0]` | `32'h0000_0000` | First fetch address |
| `DISPATCH_W` | parameter | `int` | `2` | Instructions renamed and dispatched per cycle: 2 (stage 3, G10); 1 builds the scalar A/B |
| `COMMIT_W` | parameter | `int` | `2` | Instructions committed per cycle, and RVFI NRET: 2 (stage 3, G10); 1 the scalar A/B |
| `NUM_PREGS` | parameter | `int` | `64` | Physical registers; must equal 32 + ROB_ENTRIES (sizing invariant) |
| `ROB_ENTRIES` | parameter | `int` | `32` | ROB depth, a power of two (G4: 32) |
| `SB_ENTRIES` | parameter | `int` | `8` | Store buffer entries, a power of two (G14: 8) |
| `RECOVERY_MODE` | parameter | `int` | `1` | 1 CKPT_RESTORE (default, stage 4); 0 FLUSH_RESTART (G8) |
| `NUM_CKPT` | parameter | `int` | `4` | Branch checkpoints, a power of two (G13: 4) |
| `RESTORE_REG` | parameter | `bit` | `1'b0` | 0: restore in the cycle the mispredict resolves (default, G22); 1: the variant that restores from the registered mispredict a cycle later |
| `M_EXT` | parameter | `bit` | `1'b1` | M extension: 1 (stage 2) builds the M unit; 0 leaves the M encodings illegal |
| `A_EXT` | parameter | `bit` | `1'b0` | 1: gyrfalcon-A (stage 6): LR / SC and the nine word AMOs, executed at the ROB head by the head A unit, misa.A = 1; 0: the baseline, the AMO opcode illegal and none of it built |
| `MUL_DSP` | parameter | `bit` | `1'b1` | 1: multiplies in the pipelined two-cycle multiplier (default, G11 amended); 0: iterative, in rv32_mdu |
| `BP_EN` | parameter | `bit` | `1'b1` | Branch prediction: 1 (stage 4, rv32_bpred with FETCH_W = 2); 0 predicts not taken |
| `BTB_ENTRIES` | parameter | `int` | `32` | Predictor BTB entries (P5: 32) |
| `BHT_ENTRIES` | parameter | `int` | `256` | Predictor BHT counters (P5: 256) |
| `ICACHE_BYTES` | parameter | `int` | `4096` | I\$ capacity (peregrine P9: 4096) |
| `ICACHE_LINE` | parameter | `int` | `64` | I\$ line (P9: 64) |
| `AXI_DW` | parameter | `int` | `64` | Fabric data width and amber's beat: 64 (the I\$ fetch pair is one beat) |
| `AXI_IW` | parameter | `int` | `4` | Per-master AXI id width (the fabric id is AXI_IW + 2) |
| `MTIME_DIV` | parameter | `int` | `1` | CLINT clocks per mtime tick |
| `DC_SETS` | parameter | `int` | `128` | amber sets (128) |
| `DC_WAYS` | parameter | `int` | `4` | amber ways (4) |
| `DC_LINE` | parameter | `int` | `64` | amber line bytes (64): 32 KiB |
| `UC_BASE` | parameter | `logic [31:0]` | `32'h1000_0000` | Uncached window base: an address is uncached when (addr & UC_MASK) == UC_BASE (peregrine P7, TASK-005) |
| `UC_MASK` | parameter | `logic [31:0]` | `32'hF000_0000` | Uncached window mask (default 0x1000_0000 / 0xF000_0000: 0x1000_0000 - 0x1FFF_FFFF) |
| `FIW` | localparam | `int` | `AXI_IW + 2` | Fabric id width (derived) |
| `RW` | localparam | `int` | `$clog2(ROB_ENTRIES)` | ROB index width (derived) |

: gyrfalcon_top parameters

<!-- /GEN -->

`AXI_DW` must be 64 (the fetch pair is one I\$ beat); anything else fails elaboration with an `$error`.

## Ports

<!-- GEN:ports:gyrfalcon_top -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `rst_n` | input | `1` | Reset (asynchronous, active low) |
| `irq_external` | input | `1` | Machine external interrupt (level) |
| `tb_irq_software` | input | `1` | TB hook: ORed into the CLINT's software interrupt (tie 0) |
| `tb_irq_timer` | input | `1` | TB hook: ORed into the CLINT's timer interrupt (tie 0) |
| `dc_clean_req` | input | `1` | TB / debug hook: clean amber (hold high until done; tie 0) |
| `dc_clean_done` | output | `1` | The clean is done (until dc_clean_req drops) |

: gyrfalcon_top ports: Clock, reset, interrupts and TB hooks

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `m_axi_arid` | output | `[FIW-1:0]` | AR id (the arbiter's port number above the master's) |
| `m_axi_araddr` | output | `[31:0]` | AR address |
| `m_axi_arlen` | output | `[7:0]` | AR burst length - 1 |
| `m_axi_arsize` | output | `[2:0]` | AR beat size |
| `m_axi_arburst` | output | `[1:0]` | AR burst type (INCR) |
| `m_axi_arlock` | output | `1` | AR lock (0) |
| `m_axi_arcache` | output | `[3:0]` | AR cache attributes |
| `m_axi_arprot` | output | `[2:0]` | AR protection |
| `m_axi_arqos` | output | `[3:0]` | AR QoS |
| `m_axi_arregion` | output | `[3:0]` | AR region |
| `m_axi_arvalid` | output | `1` | AR valid |
| `m_axi_arready` | input | `1` | AR ready |
| `m_axi_rid` | input | `[FIW-1:0]` | R id |
| `m_axi_rdata` | input | `[AXI_DW-1:0]` | R data |
| `m_axi_rresp` | input | `[1:0]` | R response (SLVERR / DECERR: a bus error) |
| `m_axi_rlast` | input | `1` | R last beat |
| `m_axi_rvalid` | input | `1` | R valid |
| `m_axi_rready` | output | `1` | R ready |
| `m_axi_awid` | output | `[FIW-1:0]` | AW id |
| `m_axi_awaddr` | output | `[31:0]` | AW address |
| `m_axi_awlen` | output | `[7:0]` | AW burst length - 1 |
| `m_axi_awsize` | output | `[2:0]` | AW beat size |
| `m_axi_awburst` | output | `[1:0]` | AW burst type |
| `m_axi_awlock` | output | `1` | AW lock (0) |
| `m_axi_awcache` | output | `[3:0]` | AW cache attributes |
| `m_axi_awprot` | output | `[2:0]` | AW protection |
| `m_axi_awqos` | output | `[3:0]` | AW QoS |
| `m_axi_awregion` | output | `[3:0]` | AW region |
| `m_axi_awvalid` | output | `1` | AW valid |
| `m_axi_awready` | input | `1` | AW ready |
| `m_axi_wdata` | output | `[AXI_DW-1:0]` | W data |
| `m_axi_wstrb` | output | `[STRBW-1:0]` | W strobes |
| `m_axi_wlast` | output | `1` | W last beat |
| `m_axi_wvalid` | output | `1` | W valid |
| `m_axi_wready` | input | `1` | W ready |
| `m_axi_bid` | input | `[FIW-1:0]` | B id |
| `m_axi_bresp` | input | `[1:0]` | B response (SLVERR / DECERR: a bus error) |
| `m_axi_bvalid` | input | `1` | B valid |
| `m_axi_bready` | output | `1` | B ready |

: gyrfalcon_top ports: Fabric AXI4 master

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `dobs_valid` | output | `1` | TB observation: a D access is accepted this cycle |
| `dobs_addr` | output | `[31:0]` | Its word address |
| `dobs_wstrb` | output | `[3:0]` | Its strobes (0: a load) |
| `dobs_wdata` | output | `[31:0]` | Its data |

: gyrfalcon_top ports: D-side observation (TB)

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
| `rvfi_trap_cause` | output | `[COMMIT_W-1:0][31:0]` | mcause of the trap taken with this beat (valid with rvfi_trap) |
| `rvfi_bp_pred_taken` | output | `[COMMIT_W-1:0]` | Fetch predicted this instruction taken (stage 4; 0 with BP_EN = 0) |
| `rvfi_bp_pred_target` | output | `[COMMIT_W-1:0][31:0]` | The guessed target when predicted taken, else 0 |
| `rvfi_bp_mispredict` | output | `[COMMIT_W-1:0]` | This branch / JALR resolved to a next PC other than the one fetch followed (repaired by the flush at commit or the restore at resolution) |
| `rvfi_rob_idx` | output | `[COMMIT_W-1:0][RW-1:0]` | ROB index of the retiring instruction (G19) |
| `rvfi_iss_seq` | output | `[COMMIT_W-1:0][15:0]` | Its issue sequence number: the order the stations selected in, ALU0 / ALU1 / LS within a cycle; a replayed load keeps its last (G19) |
| `rvfi_dsp_lat` | output | `[COMMIT_W-1:0][15:0]` | Its dispatch-to-commit latency in cycles, mod 2^16 (G19) |

: gyrfalcon_top ports: RVFI and observation (gyrfalcon_core's)

<!-- /GEN -->

`tb_irq_software`, `tb_irq_timer` and `dc_clean_req` are test hooks a system ties to 0; `dobs_*` is a TB observation port.

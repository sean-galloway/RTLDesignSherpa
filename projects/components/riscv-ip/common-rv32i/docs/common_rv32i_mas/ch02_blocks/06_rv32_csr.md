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

# rv32_csr

**File:** `rtl/fub/rv32_csr.sv` (filelist `rtl/filelists/fub/rv32_csr.f`, which brings `rv32_csr_pkg.f` and `reset_defs.f`)

## Purpose

The machine-mode CSR file and trap state (peregrine PRD P6; shared with gyrfalcon since common-rv32i TASK-004). It has one combinational read port for the CSR instruction being executed, one write port, and the trap-entry and `mret` updates. The core drives all three from its commit point, at most one per cycle. It also makes the registered interrupt-pending decision the commit point samples. There are no counters (no Zicntr) and no privilege modes other than M.

## Parameters

<!-- GEN:params:rv32_csr -->

| Parameter | Kind | Type | Default | Legal range | Description |
|----------------|----------|------------|--------------|--------------|------------------------------|
| `M_EXT` | parameter | `bit` | `1'b0` | 0 or 1 | Sets misa.M |
| `A_EXT` | parameter | `bit` | `1'b0` | 0 or 1 | Sets misa.A |
| `BUSERR_EN` | parameter | `bit` | `1'b0` | 0 or 1 | 1: interrupt 16 (mip / mie bit 16) and the mbuserr CSR exist |

: rv32_csr parameters

<!-- /GEN -->

`A_EXT` changes nothing but `misa.A`: the A extension has no CSR state of its own (gyrfalcon PRD G16). `BUSERR_EN = 0` gives the cacheless CSR file of peregrine stage 1, with neither interrupt 16 nor `mbuserr`.

## Ports

<!-- GEN:ports:rv32_csr -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `rst_n` | input | `1` | Asynchronous active-low reset |

: rv32_csr ports: Clock and reset

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `raddr` | input | `[11:0]` | CSR address of the instruction reading (EX) |
| `rdata` | output | `[31:0]` | Its current value |
| `r_exists` | output | `1` | The address is implemented (0: the core raises illegal instruction) |

: rv32_csr ports: Read port

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `wen` | input | `1` | CSR write committed |
| `waddr` | input | `[11:0]` | Its address |
| `wdata` | input | `[31:0]` | Its value |
| `trap_take` | input | `1` | Trap entry committed |
| `trap_cause` | input | `[31:0]` | mcause to write |
| `trap_epc` | input | `[31:0]` | mepc to write (the trapping PC) |
| `trap_tval` | input | `[31:0]` | mtval to write |
| `mret_take` | input | `1` | mret committed |

: rv32_csr ports: Write port, trap entry and return

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `irq_block` | input | `1` | Hold irq_pending low next cycle (the core's progress rule after an mret) |
| `irq_software` | input | `1` | MSIP pin (level) |
| `irq_timer` | input | `1` | MTIP pin (level) |
| `irq_external` | input | `1` | MEIP pin (level) |

: rv32_csr ports: Interrupts

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `irq_buserr` | input | `1` | Write-back error status, mip.16 (level; read only when BUSERR_EN) |
| `buserr_info` | input | `[31:0]` | What mbuserr (0x7C0) reads: {line address[31:2], overflow, valid} |
| `buserr_clear` | output | `1` | A write to mbuserr committed (pulse; 0 when BUSERR_EN=0) |

: rv32_csr ports: Bus-error report (BUSERR_EN)

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `mtvec` | output | `[31:0]` | Trap vector (direct mode, bits 1:0 = 0) |
| `mepc` | output | `[31:0]` | Return PC for mret (bits 1:0 = 0) |
| `irq_pending` | output | `1` | Registered: an enabled interrupt was pending with mstatus.MIE set last cycle |
| `irq_cause` | output | `[31:0]` | Registered mcause of the highest-priority one (BUSERR > MEI > MSI > MTI) |

: rv32_csr ports: To the commit point and PC mux

<!-- /GEN -->

### Figure 2.3: rv32_csr datapath

![rv32_csr datapath](../assets/graphviz/rv32_csr.png)

## Register Map

| CSR | Address | Read value | Write effect | Reset |
|-----|---------|------------|--------------|-------|
| `mstatus` | 0x300 | MIE (bit 3), MPIE (bit 7), MPP = 11 (bits 12:11); every other bit 0 | MIE <= wdata[3], MPIE <= wdata[7]; the rest ignored | MIE = MPIE = 0 (reads 0x0000_1800) |
| `misa` | 0x301 | `0x4000_0000` (MXL = 1) \| I (bit 8) \| A (bit 0) if `A_EXT` \| M (bit 12) if `M_EXT` | Ignored (WARL) | Constant |
| `mie` | 0x304 | `r_mie` | `wdata & MIE_MASK`: bits 3, 7, 11, and 16 when `BUSERR_EN` | 0 |
| `mtvec` | 0x305 | `{r_mtvec, 2'b00}`: direct mode only | bits 31:2 kept, MODE dropped | 0 |
| `mstatush` | 0x310 | 0 | Ignored | - |
| `mscratch` | 0x340 | `r_mscratch` | 32 bits | 0 |
| `mepc` | 0x341 | `{r_mepc, 2'b00}` (IALIGN = 32) | bits 31:2 kept | 0 |
| `mcause` | 0x342 | `r_mcause` | 32 bits | 0 |
| `mtval` | 0x343 | `r_mtval` | 32 bits | 0 |
| `mip` | 0x344 | MSIP (3), MTIP (7), MEIP (11) from the pins; bit 16 = `irq_buserr` when `BUSERR_EN` | Ignored | - |
| `mbuserr` | 0x7C0 | `buserr_info` (`BUSERR_EN=1`); does not exist at 0 | Any write pulses `buserr_clear`; the value is ignored | - |
| `mvendorid`, `marchid`, `mimpid`, `mhartid`, `mconfigptr` | 0xF11-0xF15 | 0 | Not checked here (see below) | - |
| `pmpcfg0`-`pmpcfg15`, `pmpaddr0`-`pmpaddr63` | 0x3A0-0x3EF | 0 | Ignored: PMP with zero entries | - |

: rv32_csr register map

At `M_EXT=1`, `A_EXT=0` (peregrine) `misa` reads `0x4000_1100`. The PMP range exists because the privileged spec allows every PMP field to be read-only zero, and a core without PMP must still accept the accesses: the riscv-tests p-env writes `pmpaddr0` and `pmpcfg0` unconditionally.

## Behavior

### Read port

`rdata` and `r_exists` are a combinational `unique case` on `raddr`. `r_exists = 1` for every address in the register map (for `mbuserr`, only when `BUSERR_EN`) and 0 for any other address, which the core turns into an illegal-instruction exception. `rv32_csr` does not check writes to the read-only range (`raddr[11:10] = 11`); the consumer does, from the address and whether the instruction writes (peregrine `peregrine_core.sv` and gyrfalcon `hc_ill` both test `addr[11:10] == 2'b11`).

### State updates

One `ALWAYS_FF_RST` block, with this priority:

| Priority | Condition | Effect |
|----------|-----------|--------|
| 1 | `trap_take` | MPIE <= MIE, MIE <= 0, `mepc <= trap_epc[31:2]`, `mcause <= trap_cause`, `mtval <= trap_tval` |
| 2 | `mret_take` | MIE <= MPIE, MPIE <= 1 |
| 3 | `wen` | The write effect of `waddr` in the register map |

: rv32_csr update priority

The three never coincide in a correct consumer: each is the commit of the one instruction at the commit point. The priority only fixes what the RTL does if a consumer breaks that rule (a CSR write in the same cycle as a trap entry is lost). `mret` sets MPIE to 1 and leaves MPP at M, the only mode.

### Interrupt decision

    w_irq_en      = r_mie & w_mip & {32{mstatus.MIE}}
    r_irq_pending <= (|w_irq_en) & ~wen & ~trap_take & ~mret_take & ~irq_block
    r_irq_cause   <= BUSERR ? 0x8000_0010 : MEI ? 0x8000_000B : MSI ? 0x8000_0003 : 0x8000_0007

Both outputs are registered (peregrine TASK-006: `mie` through the decision into amber's request-accept cone was a 75 MHz critical path), so the commit point sees a decision one cycle after the pins and enables make it, and a pin that drops is still seen for one cycle.

- **Priority** when several are pending: bus error (16) > MEI > MSI > MTI. The privileged spec orders the standard three and lets the platform place codes of 16 and up; spike also takes those first.
- **The clears.** A cycle with a CSR write, a trap entry or an `mret` loads `irq_pending = 0`, so the cycle after a write that disables interrupts, a trap entry (which clears MIE) or an `mret` never takes an interrupt on the old enables.
- **`irq_block`** is the consumer's progress rule (peregrine TASK-007): it holds `irq_pending` low from an `mret` until the next instruction commits, so the instruction an `mret` returns to always makes progress.
- **`irq_cause` is not gated.** It is the priority encode of `w_irq_en` every cycle (with MTI's code when nothing is enabled) and is meaningful only with `irq_pending`.

### Bus-error report (`BUSERR_EN = 1`)

`mip.16` is `irq_buserr` (amber's sticky write-back error status), `mie.16` is writable, and it is the highest-priority interrupt. `mbuserr` reads `buserr_info`, which by the consumer's wiring is `{line address[31:2], overflow, valid}`. A committed write to it pulses `buserr_clear = BUSERR_EN & wen & (waddr == 0x7C0)` in the commit's own cycle, so the status drops at the next edge together with the write, and the `irq_pending` clear of that cycle keeps an interrupt from being taken on the old status. At `BUSERR_EN = 0`, `irq_buserr` and `buserr_info` are not read, `buserr_clear` is 0 and `mbuserr` reads as nonexistent.

## Timing

- Read port: combinational from `raddr` (a 12-bit compare tree into a 32-bit mux).
- Writes, trap entry and `mret`: take effect at the edge that ends the commit cycle; a read in the next cycle sees them.
- `mtvec` and `mepc` outputs are flops (no logic behind them), for the consumer's PC mux.
- `irq_pending`, `irq_cause`: one cycle behind the pins, `mie` and `mstatus`.

## Consumers

| Core | `M_EXT` | `A_EXT` | `BUSERR_EN` | Notes |
|------|---------|---------|-------------|-------|
| peregrine (`peregrine_core`) | 1 | 0 (default) | `CACHE_EN`: 0 in the cacheless core, 1 inside `peregrine_top` | Read in EX, written at the MEM commit |
| gyrfalcon (`gyrfalcon_core`) | core `M_EXT` (1 from stage 2) | core `A_EXT` (gyrfalcon-A, stage 6) | `CACHE_EN`: 0 in the cacheless core, 1 inside `gyrfalcon_top` (stage 5) | Read and written by the serialized CSR instruction at the ROB head |

: rv32_csr consumers

## Verification

No unit test: the CSR file is tested in its cores. peregrine's `test_peregrine_battery` (rv32mi), `test_peregrine_irq` (masking by `mstatus.MIE`, MEI > MSI > MTI priority, precise interrupts on loads, stores and taken branches), `test_peregrine_mext` (interrupt latency with an M instruction running in EX) and `test_peregrine_buserr` (interrupt 16 and `mbuserr`), and `formal/peregrine/core_props` (a committed CSR write is followed by the retire of a non-trapping CSR instruction naming that CSR; a trap entry by a trap beat from the same PC; interrupt lines free); gyrfalcon's battery and directed tests in spike lockstep. The contracts workbook carries the interrupt-pending and cause tables and the update priority.

---

**Last Updated:** 2026-11-29

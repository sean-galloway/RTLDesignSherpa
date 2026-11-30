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

# gyrfalcon_prf

**Built (stage 1).** `rtl/fub/gyrfalcon_prf.sv`.

## Parameters

<!-- GEN:params:gyrfalcon_prf -->

| Parameter | Kind | Type | Default | Description |
|----------------|----------|------------|--------------|------------------------------|
| `NUM_PREGS` | parameter | `int` | `64` | Physical registers; must equal 32 + ROB_ENTRIES (sizing invariant) |
| `NR` | parameter | `int` | `8` | Read ports |
| `PW` | localparam | `int` | `$clog2(NUM_PREGS)` | Physical register tag width (derived) |

: gyrfalcon_prf parameters

<!-- /GEN -->

## Ports

<!-- GEN:ports:gyrfalcon_prf -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `adv` | input | `1` | 0: hold every register this cycle (the core's mem_wait) |
| `wen` | input | `[1:0]` | Per CDB: write |
| `waddr` | input | `[1:0][PW-1:0]` | Per CDB: register |
| `wdata` | input | `[1:0][31:0]` | Per CDB: value |
| `raddr` | input | `[NR-1:0][PW-1:0]` | Read addresses |
| `rdata` | output | `[NR-1:0][31:0]` | Read values (p0 reads 0) |

: gyrfalcon_prf ports

<!-- /GEN -->

## Behavior

Two write ports (the CDBs) and `NR` combinational read ports. p0 is never written and reads zero. No reset: a register is read only after its producer wrote it (the busy bits guarantee it), except p0.

The core uses eight read ports: two per ALU station's select, two for the LS station's select, one for the head's rd (RVFI) and one for the head CSR op's rs1. Planned (stage 3): dual issue adds no read ports (still one select per station a cycle), but the second commit slot adds an RVFI read.

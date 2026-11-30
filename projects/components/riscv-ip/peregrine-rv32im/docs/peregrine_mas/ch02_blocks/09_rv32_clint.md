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

# rv32_clint in peregrine

**Module:** `rv32_clint.sv` (riscv-ip/common-rv32i)

The core-local interruptor (`msip`, `mtimecmp`, `mtime` in the SiFive layout) is a common-rv32i block since common-rv32i TASK-004. Its registers and port timing are documented in the common-rv32i MAS: [rv32_clint](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/10_rv32_clint.md); the register offsets as software sees them are in the HAS ("Address Map"). This section covers only how `peregrine_top` builds and wires it.

## Instance

`u_clint` in `peregrine_top`, a D-side target with no fabric port.

<!-- GEN:inst:peregrine_top:u_clint -->

| Parameter | Default in the block | Set by peregrine to |
|----------------|--------------|------------------------------|
| `MTIME_DIV` | `1` | `MTIME_DIV` |

: u_clint (rv32_clint) parameters in peregrine_top

| Port | Dir | Width | Connected to |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | `clk` |
| `rst_n` | input | `1` | `w_aresetn` |
| `req_valid` | input | `1` | `w_clint_req` |
| `req_addr` | input | `[15:0]` | `w_daddr[15:0]` |
| `req_we` | input | `1` | `\|w_dwstrb` |
| `req_wstrb` | input | `[3:0]` | `w_dwstrb` |
| `req_wdata` | input | `[31:0]` | `w_dwdata` |
| `rsp_valid` | output | `1` | `w_clint_rsp_valid` |
| `rsp_rdata` | output | `[31:0]` | `w_clint_rsp_rdata` |
| `irq_software` | output | `1` | `w_irq_software` |
| `irq_timer` | output | `1` | `w_irq_timer` |

: u_clint (rv32_clint) connections in peregrine_top

<!-- /GEN -->

A value in the last column that is a parameter name is the enclosing module's own parameter of that name, passed through. The tables are generated from the instantiation by `gen_port_tables.py`.

## What peregrine Relies On

- **Decode.** The wrapper sends an access to the CLINT when `w_daddr[31:16] == 0x0200` (`w_to_clint`); that decode wins over the uncached window. `req_valid` is the D-side handshake for that target (`w_dhs & (w_tgt == T_CLINT)`), and `req_addr` is the low 16 bits of the word address.
- **Always ready, next-cycle response.** The wrapper's ready for the CLINT target is constant 1, and the response arrives the cycle after the accept, the same shape as a D\$ hit, so the response capture treats it like amber. The CLINT never errs (`w_rsp_err = 0` for `T_CLINT`).
- **Interrupts.** `irq_software` and `irq_timer` go to the core ORed with the `tb_irq_software` / `tb_irq_timer` test hooks.
- **`MTIME_DIV`** is `peregrine_top`'s parameter, passed through.

---

**Last Updated:** 2026-11-29

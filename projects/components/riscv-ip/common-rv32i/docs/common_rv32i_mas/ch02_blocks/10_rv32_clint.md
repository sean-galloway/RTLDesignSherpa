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

# rv32_clint

**File:** `rtl/fub/rv32_clint.sv` (filelist `rtl/filelists/fub/rv32_clint.f`)

## Purpose

The core-local interruptor for one hart (peregrine PRD P7; priv §3.2 for `mtime` and `mtimecmp`), in the SiFive layout: a software-interrupt bit and the 64-bit timer and compare registers, behind a one-request-per-cycle register port with a fixed one-cycle response.

## Parameters

<!-- GEN:params:rv32_clint -->

| Parameter | Kind | Type | Default | Legal range | Description |
|----------------|----------|------------|--------------|--------------|------------------------------|
| `MTIME_DIV` | parameter | `int` | `1` | >= 1 (\$error) | Clocks per mtime increment (>= 1) |

: rv32_clint parameters

<!-- /GEN -->

## Ports

<!-- GEN:ports:rv32_clint -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `rst_n` | input | `1` | Reset |
| `req_valid` | input | `1` | Register access this cycle |
| `req_addr` | input | `[15:0]` | offset within the CLINT window |
| `req_we` | input | `1` | Write |
| `req_wstrb` | input | `[3:0]` | Byte strobes |
| `req_wdata` | input | `[31:0]` | Write data |
| `rsp_valid` | output | `1` | Response, the cycle after the request (reads and writes) |
| `rsp_rdata` | output | `[31:0]` | Read data (0 for a write or an unmapped offset) |
| `irq_software` | output | `1` | msip bit 0 |
| `irq_timer` | output | `1` | mtime >= mtimecmp (registered) |

: rv32_clint ports

<!-- /GEN -->

## Register Map

Offsets within the CLINT window; `req_addr[1:0]` is ignored (`w_off = {req_addr[15:2], 2'b00}`).

| Offset | Register | Read | Write | Reset |
|--------|----------|------|-------|-------|
| 0x0000 | `msip` | `{31'b0, msip}` | bit 0 <= `req_wdata[0]` when `req_wstrb[0]` | 0 |
| 0x4000 | `mtimecmp[31:0]` | value | byte-strobe merge | all ones |
| 0x4004 | `mtimecmp[63:32]` | value | byte-strobe merge | all ones |
| 0xBFF8 | `mtime[31:0]` | value | byte-strobe merge | 0 |
| 0xBFFC | `mtime[63:32]` | value | byte-strobe merge | 0 |
| any other | - | 0 | ignored | - |

: rv32_clint register map

`mtimecmp` resets to all ones, so no timer interrupt is pending out of reset. A write to one half of `mtime` or `mtimecmp` is not atomic with the other half; the privileged spec's RV32 update sequence handles that.

## Behavior

- **Port.** One request per cycle, always ready (there is no `req_ready`). `rsp_valid` is `req_valid` registered, for reads and writes alike, so the consumer's D side sees the same one-cycle shape as a D\$ hit. `rsp_rdata` is the register read at the request, before that cycle's write takes effect, and is 0 for a write, for an unmapped offset and in every cycle without a read.
- **`mtime`** increments once every `MTIME_DIV` clocks: `r_div` counts 0 to `MTIME_DIV - 1` and `w_tick` is its terminal count (`w_tick = 1` every cycle at `MTIME_DIV = 1`). The divider is free-running from reset and is not reset by a write to `mtime`.
- **Write versus tick.** A write to either half of `mtime` replaces the whole 64-bit increment for that cycle, not only the half it writes: the RTL is `if (write lo) ... else if (write hi) ... else if (w_tick) mtime <= mtime + 1`. So the untouched half does not advance, and `mtime` loses the tick that coincided with the write (every write at `MTIME_DIV = 1`). The source comment ("a write wins over the tick for the half it writes") overstates this. Software that writes `mtime` low, then high, sees the value it wrote, so the loss is one tick per write and does not break the RV32 sequence.
- **`irq_timer`** is registered: `irq_timer <= (mtime >= mtimecmp)`, one cycle behind both, and it follows a write to `mtimecmp` two edges after the request (the write edge, then the compare edge).
- **`irq_software`** is `msip`, a flop.

## Timing

All outputs are flops. The one wide path is the 64-bit `>=` compare between two flops into `irq_timer`, and the 64-bit increment.

## Consumers

peregrine only (`peregrine_top`): `MTIME_DIV` = the top's parameter (default 1); the request is the D-side access decoded to the CLINT window (address bits [31:16] equal to the CLINT page, 0x0200_0000), `req_addr = daddr[15:0]`, `req_we = |wstrb`. `irq_software` and `irq_timer` reach the core's interrupt pins (ORed with the TB hooks `tb_irq_*`).

## Verification

- `peregrine-rv32im/dv/tests/test_rv32_clint.py` against a cycle model, at `MTIME_DIV` 1 and 3: directed reset values, `mtime` counting, `msip` set and clear, `mtimecmp` crossing in both directions, byte strobes and an unmapped offset; then random reads and writes with the response and both interrupt outputs compared every cycle.
- In context: peregrine's system tests on `peregrine_sys_tb_top` (`test_peregrine_sys`), which include a CLINT program.
- Contracts workbook: the `mtime` write-versus-tick table and the `msip` write enable.

---

**Last Updated:** 2026-11-29

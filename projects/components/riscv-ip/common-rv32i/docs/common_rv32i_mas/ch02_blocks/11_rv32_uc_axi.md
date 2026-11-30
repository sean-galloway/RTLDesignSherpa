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

# rv32_uc_axi

**File:** `rtl/fub/rv32_uc_axi.sv` (filelist `rtl/filelists/fub/rv32_uc_axi.f`)

## Purpose

The uncached data port (peregrine PRD P7, §4.5): one 32-bit load or store at a time, as a single-beat AXI4 transaction on the fabric's data width. In peregrine it serves the uncached I/O window (the tohost mailbox, the board UART); the cacheable window goes to the D\$. Stores are not posted: a store's response waits for B, so a store that retires has reached the fabric.

## Parameters

<!-- GEN:params:rv32_uc_axi -->

| Parameter | Kind | Type | Default | Legal range | Description |
|----------------|----------|------------|--------------|--------------|------------------------------|
| `AXI_DW` | parameter | `int` | `64` | 32 or 64 (\$error) | Fabric data width, 32 or 64 |
| `AXI_IW` | parameter | `int` | `4` | >= 1 | AXI id width; the port always issues id 0 |
| `STRBW` | localparam | `int` | `AXI_DW / 8` | derived | Write-strobe width, AXI_DW/8 (derived) |

: rv32_uc_axi parameters

<!-- /GEN -->

## Ports

<!-- GEN:ports:rv32_uc_axi -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `rst_n` | input | `1` | Reset |

: rv32_uc_axi ports: Clock and reset

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `req_valid` | input | `1` | Load or store request |
| `req_ready` | output | `1` | Idle: one transaction at a time |
| `req_addr` | input | `[31:0]` | Byte address (bits 1:0 dropped) |
| `req_we` | input | `1` | Store |
| `req_wstrb` | input | `[3:0]` | Byte strobes of the 32-bit word |
| `req_wdata` | input | `[31:0]` | Store word |
| `rsp_valid` | output | `1` | One-cycle response (a store's after B) |
| `rsp_rdata` | output | `[31:0]` | Load word, 0 outside rsp_valid |
| `rsp_err` | output | `1` | RRESP[1] / BRESP[1] (SLVERR or DECERR), with rsp_valid |

: rv32_uc_axi ports: Request and response

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `m_axi_arid` | output | `[AXI_IW-1:0]` | Read address id |
| `m_axi_araddr` | output | `[31:0]` | Read address |
| `m_axi_arlen` | output | `[7:0]` | Burst length - 1 |
| `m_axi_arsize` | output | `[2:0]` | Beat size (log2 bytes) |
| `m_axi_arburst` | output | `[1:0]` | Burst type |
| `m_axi_arvalid` | output | `1` | Read address valid |
| `m_axi_arready` | input | `1` | Read address ready |
| `m_axi_rid` | input | `[AXI_IW-1:0]` | Read data id |
| `m_axi_rdata` | input | `[AXI_DW-1:0]` | Read data beat |
| `m_axi_rresp` | input | `[1:0]` | Read response |
| `m_axi_rlast` | input | `1` | Last read beat |
| `m_axi_rvalid` | input | `1` | Read data valid |
| `m_axi_rready` | output | `1` | Read data ready |

: rv32_uc_axi ports: AXI4 master: read

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `m_axi_awid` | output | `[AXI_IW-1:0]` | Write address id |
| `m_axi_awaddr` | output | `[31:0]` | Write address |
| `m_axi_awlen` | output | `[7:0]` | Burst length - 1 |
| `m_axi_awsize` | output | `[2:0]` | Beat size (log2 bytes) |
| `m_axi_awburst` | output | `[1:0]` | Burst type |
| `m_axi_awvalid` | output | `1` | Write address valid |
| `m_axi_awready` | input | `1` | Write address ready |
| `m_axi_wdata` | output | `[AXI_DW-1:0]` | Write data beat |
| `m_axi_wstrb` | output | `[STRBW-1:0]` | Write byte strobes |
| `m_axi_wlast` | output | `1` | Last write beat |
| `m_axi_wvalid` | output | `1` | Write data valid |
| `m_axi_wready` | input | `1` | Write data ready |
| `m_axi_bid` | input | `[AXI_IW-1:0]` | Write response id |
| `m_axi_bresp` | input | `[1:0]` | Write response |
| `m_axi_bvalid` | input | `1` | Write response valid |
| `m_axi_bready` | output | `1` | Write response ready |

: rv32_uc_axi ports: AXI4 master: write

<!-- /GEN -->

## Behavior

| State | Does | Leaves on | To |
|-------|------|-----------|----|
| `S_IDLE` | `req_ready = 1`; on a request latch `{req_addr[31:2], 2'b00}`, `req_wstrb`, `req_wdata`, clear the three channel-done flags | `req_valid` | `S_WR` if `req_we`, else `S_RD` |
| `S_RD` | `arvalid` until accepted (`r_ar_done`), `rready` throughout | An R beat (`rvalid`) | `S_IDLE`, with `rsp_valid` the next cycle |
| `S_WR` | `awvalid` and `wvalid` together, each until its own handshake (`r_aw_done`, `r_w_done`), in either order; `bready` throughout | A B response (`bvalid`) | `S_IDLE`, with `rsp_valid` the next cycle |

: rv32_uc_axi states

The FSM has three states (2-bit `state_e`); an unreachable encoding returns to `S_IDLE`.

**Request side.** `req_ready = (r_state == S_IDLE)`, so the port holds exactly one transaction and a request is accepted only in the cycle it is idle. A request in the cycle after a response is accepted (the FSM is back in `S_IDLE`).

**AXI side.**

| Field | Value |
|-------|-------|
| `ar/awid` | 0 |
| `ar/awaddr` | The latched word address |
| `ar/awlen` | 0 (one beat) |
| `ar/awsize` | 2 (4 bytes) |
| `ar/awburst` | INCR |
| `wlast` | 1 |
| `wdata` | The store word replicated on every 32-bit lane of the beat |
| `wstrb` | `req_wstrb` on the lane `addr[2]` selects (at `AXI_DW = 64`), 0 on the other |

: rv32_uc_axi AXI4 fields

`ARVALID` and `AWVALID` / `WVALID` rise in the cycle after the request is accepted (registered state). `RREADY` and `BREADY` are high for the whole of `S_RD` and `S_WR`, including before the address handshake; a compliant slave never responds before it.

**Response.** `rsp_valid` is a one-cycle pulse, the cycle after the R beat or B response. For a load `rsp_rdata` is the word on lane `addr[2]` of `rdata`; for a store it is 0. `rsp_rdata` is driven 0 outside the `rsp_valid` cycle: a consumer that read it late would be relying on this port and not on the contract a D\$ also meets, and driving 0 makes that bug fail in the suites (peregrine TASK-001 stage 4). `rsp_err`, valid with `rsp_valid`, is `rresp[1]` or `bresp[1]` (SLVERR or DECERR), the consumer's load or store access fault (peregrine TASK-005). `rresp[0]` and `bresp[0]` (EXOKAY versus OKAY, SLVERR versus DECERR) are not read: there are no exclusive accesses. `rid`, `bid` and `rlast` are not read.

## Timing

Every AXI output is a flop or a decode of the state and done flags. `rsp_valid`, `rsp_rdata` and `rsp_err` are flops. A load costs at least three cycles from request to response: accept, AR, then R (registered into `rsp_valid`), plus the fabric's latency.

## Consumers

peregrine only (`peregrine_top`): `AXI_DW` (64), `AXI_IW` (4); the request is the D-side access decoded to the uncached window (`(addr & UC_MASK) == UC_BASE`, default 0x1000_0000-0x1FFF_FFFF), `req_we = |wstrb`; the AXI master is `rv32_axi4_arb` port 2.

## Verification

No unit test of its own. It is verified in `peregrine_top`: the system tests on `peregrine_sys_tb_top` (every program's tohost write crosses it), `test_peregrine_buserr` (load and store access faults through the uncached window's error slaves), and `formal/peregrine/top_props`, whose D-side shadow-queue properties take the port's response word from its own output and hold every retired uncached access to it. The contracts workbook carries its next-state table.

---

**Last Updated:** 2026-11-29

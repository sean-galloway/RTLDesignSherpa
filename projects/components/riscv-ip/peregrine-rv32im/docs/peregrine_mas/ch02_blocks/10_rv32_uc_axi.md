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

# rv32_uc_axi in peregrine

**Module:** `rv32_uc_axi.sv` (riscv-ip/common-rv32i)

The uncached data port (one 32-bit load or store at a time, as a single-beat AXI4 transaction) is a common-rv32i block since common-rv32i TASK-004. Its states, response timing and error reporting are documented in the common-rv32i MAS: [rv32_uc_axi](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/11_rv32_uc_axi.md). This section covers only how `peregrine_top` builds and wires it.

## Instance

`u_uc` in `peregrine_top`, on arbiter port 2 (`M_UC`).

<!-- GEN:inst:peregrine_top:u_uc -->

| Parameter | Default in the block | Set by peregrine to |
|----------------|--------------|------------------------------|
| `AXI_DW` | `64` | `AXI_DW` |
| `AXI_IW` | `4` | `AXI_IW` |

: u_uc (rv32_uc_axi) parameters in peregrine_top

| Port | Dir | Width | Connected to |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | `clk` |
| `rst_n` | input | `1` | `w_aresetn` |
| `req_valid` | input | `1` | `w_uc_req_valid` |
| `req_ready` | output | `1` | `w_uc_req_ready` |
| `req_addr` | input | `[31:0]` | `w_daddr` |
| `req_we` | input | `1` | `\|w_dwstrb` |
| `req_wstrb` | input | `[3:0]` | `w_dwstrb` |
| `req_wdata` | input | `[31:0]` | `w_dwdata` |
| `rsp_valid` | output | `1` | `w_uc_rsp_valid` |
| `rsp_rdata` | output | `[31:0]` | `w_uc_rsp_rdata` |
| `rsp_err` | output | `1` | `w_uc_rsp_err` |
| `m_axi_arid` | output | `[AXI_IW-1:0]` | `s_arid[M_UC*AXI_IW +: AXI_IW]` |
| `m_axi_araddr` | output | `[31:0]` | `s_araddr[M_UC*32 +: 32]` |
| `m_axi_arlen` | output | `[7:0]` | `s_arlen[M_UC*8 +: 8]` |
| `m_axi_arsize` | output | `[2:0]` | `s_arsize[M_UC*3 +: 3]` |
| `m_axi_arburst` | output | `[1:0]` | `s_arburst[M_UC*2 +: 2]` |
| `m_axi_arvalid` | output | `1` | `s_arvalid[M_UC]` |
| `m_axi_arready` | input | `1` | `s_arready[M_UC]` |
| `m_axi_rid` | input | `[AXI_IW-1:0]` | `s_rid[M_UC*AXI_IW +: AXI_IW]` |
| `m_axi_rdata` | input | `[AXI_DW-1:0]` | `s_rdata[M_UC*AXI_DW +: AXI_DW]` |
| `m_axi_rresp` | input | `[1:0]` | `s_rresp[M_UC*2 +: 2]` |
| `m_axi_rlast` | input | `1` | `s_rlast[M_UC]` |
| `m_axi_rvalid` | input | `1` | `s_rvalid[M_UC]` |
| `m_axi_rready` | output | `1` | `s_rready[M_UC]` |
| `m_axi_awid` | output | `[AXI_IW-1:0]` | `s_awid[M_UC*AXI_IW +: AXI_IW]` |
| `m_axi_awaddr` | output | `[31:0]` | `s_awaddr[M_UC*32 +: 32]` |
| `m_axi_awlen` | output | `[7:0]` | `s_awlen[M_UC*8 +: 8]` |
| `m_axi_awsize` | output | `[2:0]` | `s_awsize[M_UC*3 +: 3]` |
| `m_axi_awburst` | output | `[1:0]` | `s_awburst[M_UC*2 +: 2]` |
| `m_axi_awvalid` | output | `1` | `s_awvalid[M_UC]` |
| `m_axi_awready` | input | `1` | `s_awready[M_UC]` |
| `m_axi_wdata` | output | `[AXI_DW-1:0]` | `s_wdata[M_UC*AXI_DW +: AXI_DW]` |
| `m_axi_wstrb` | output | `[STRBW-1:0]` | `s_wstrb[M_UC*STRBW +: STRBW]` |
| `m_axi_wlast` | output | `1` | `s_wlast[M_UC]` |
| `m_axi_wvalid` | output | `1` | `s_wvalid[M_UC]` |
| `m_axi_wready` | input | `1` | `s_wready[M_UC]` |
| `m_axi_bid` | input | `[AXI_IW-1:0]` | `s_bid[M_UC*AXI_IW +: AXI_IW]` |
| `m_axi_bresp` | input | `[1:0]` | `s_bresp[M_UC*2 +: 2]` |
| `m_axi_bvalid` | input | `1` | `s_bvalid[M_UC]` |
| `m_axi_bready` | output | `1` | `s_bready[M_UC]` |

: u_uc (rv32_uc_axi) connections in peregrine_top

<!-- /GEN -->

A value in the last column that is a parameter name is the enclosing module's own parameter of that name, passed through. The tables are generated from the instantiation by `gen_port_tables.py`.

## What peregrine Relies On

- **Decode.** An access goes to the port when `(w_daddr & UC_MASK) == UC_BASE` and the CLINT decode does not claim it (`w_tgt == T_UC`); the defaults give the I/O window 0x1000_0000-0x1FFF_FFFF (PRD P7).
- **`req_valid` is the wrapper's request valid for that target** (`w_dvalid & (w_tgt == T_UC)`), so it inherits the D side's rules: held until `req_ready`, one access in flight, not presented in the cycle of a WB bus fault.
- **Stores are not posted.** The response of a store waits for B, so a store that retires on RVFI has reached the fabric.
- **`rsp_err` is the access fault.** It becomes the wrapper's `w_rsp_err` for `T_UC`, which holds the core one more cycle and reaches the core as `dmem_fault` (TASK-005).
- **`rsp_rdata` reads 0 outside `rsp_valid`,** which keeps a wrapper that read the response late from passing by luck.

---

**Last Updated:** 2026-11-29

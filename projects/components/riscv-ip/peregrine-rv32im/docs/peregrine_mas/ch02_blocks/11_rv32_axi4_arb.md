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

# rv32_axi4_arb in peregrine

**Module:** `rv32_axi4_arb.sv` (riscv-ip/common-rv32i)

The house AXI4 arbiter (`NM` masters onto one fabric port, built on `arbiter_round_robin`) is a common-rv32i block since common-rv32i TASK-004. Its AR / AW arbitration, id prefixing, W ownership and tie-offs are documented in the common-rv32i MAS: [rv32_axi4_arb](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/12_rv32_axi4_arb.md). This section covers only how `peregrine_top` builds and wires it.

## Instance

`u_arb` in `peregrine_top`, between the three masters and the `m_axi_*` fabric port.

<!-- GEN:inst:peregrine_top:u_arb -->

| Parameter | Default in the block | Set by peregrine to |
|----------------|--------------|------------------------------|
| `NM` | `3` | `NM` |
| `AXI_DW` | `64` | `AXI_DW` |
| `AXI_IW` | `4` | `AXI_IW` |

: u_arb (rv32_axi4_arb) parameters in peregrine_top

| Port | Dir | Width | Connected to |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | `clk` |
| `rst_n` | input | `1` | `w_aresetn` |
| `s_axi_arid` | input | `[NM*AXI_IW-1:0]` | `s_arid` |
| `s_axi_araddr` | input | `[NM*32-1:0]` | `s_araddr` |
| `s_axi_arlen` | input | `[NM*8-1:0]` | `s_arlen` |
| `s_axi_arsize` | input | `[NM*3-1:0]` | `s_arsize` |
| `s_axi_arburst` | input | `[NM*2-1:0]` | `s_arburst` |
| `s_axi_arvalid` | input | `[NM-1:0]` | `s_arvalid` |
| `s_axi_arready` | output | `[NM-1:0]` | `s_arready` |
| `s_axi_rid` | output | `[NM*AXI_IW-1:0]` | `s_rid` |
| `s_axi_rdata` | output | `[NM*AXI_DW-1:0]` | `s_rdata` |
| `s_axi_rresp` | output | `[NM*2-1:0]` | `s_rresp` |
| `s_axi_rlast` | output | `[NM-1:0]` | `s_rlast` |
| `s_axi_rvalid` | output | `[NM-1:0]` | `s_rvalid` |
| `s_axi_rready` | input | `[NM-1:0]` | `s_rready` |
| `s_axi_awid` | input | `[NM*AXI_IW-1:0]` | `s_awid` |
| `s_axi_awaddr` | input | `[NM*32-1:0]` | `s_awaddr` |
| `s_axi_awlen` | input | `[NM*8-1:0]` | `s_awlen` |
| `s_axi_awsize` | input | `[NM*3-1:0]` | `s_awsize` |
| `s_axi_awburst` | input | `[NM*2-1:0]` | `s_awburst` |
| `s_axi_awvalid` | input | `[NM-1:0]` | `s_awvalid` |
| `s_axi_awready` | output | `[NM-1:0]` | `s_awready` |
| `s_axi_wdata` | input | `[NM*AXI_DW-1:0]` | `s_wdata` |
| `s_axi_wstrb` | input | `[NM*STRBW-1:0]` | `s_wstrb` |
| `s_axi_wlast` | input | `[NM-1:0]` | `s_wlast` |
| `s_axi_wvalid` | input | `[NM-1:0]` | `s_wvalid` |
| `s_axi_wready` | output | `[NM-1:0]` | `s_wready` |
| `s_axi_bid` | output | `[NM*AXI_IW-1:0]` | `s_bid` |
| `s_axi_bresp` | output | `[NM*2-1:0]` | `s_bresp` |
| `s_axi_bvalid` | output | `[NM-1:0]` | `s_bvalid` |
| `s_axi_bready` | input | `[NM-1:0]` | `s_bready` |
| `m_axi_arid` | output | `[FIW-1:0]` | `m_axi_arid` |
| `m_axi_araddr` | output | `[31:0]` | `m_axi_araddr` |
| `m_axi_arlen` | output | `[7:0]` | `m_axi_arlen` |
| `m_axi_arsize` | output | `[2:0]` | `m_axi_arsize` |
| `m_axi_arburst` | output | `[1:0]` | `m_axi_arburst` |
| `m_axi_arlock` | output | `1` | `m_axi_arlock` |
| `m_axi_arcache` | output | `[3:0]` | `m_axi_arcache` |
| `m_axi_arprot` | output | `[2:0]` | `m_axi_arprot` |
| `m_axi_arqos` | output | `[3:0]` | `m_axi_arqos` |
| `m_axi_arregion` | output | `[3:0]` | `m_axi_arregion` |
| `m_axi_arvalid` | output | `1` | `m_axi_arvalid` |
| `m_axi_arready` | input | `1` | `m_axi_arready` |
| `m_axi_rid` | input | `[FIW-1:0]` | `m_axi_rid` |
| `m_axi_rdata` | input | `[AXI_DW-1:0]` | `m_axi_rdata` |
| `m_axi_rresp` | input | `[1:0]` | `m_axi_rresp` |
| `m_axi_rlast` | input | `1` | `m_axi_rlast` |
| `m_axi_rvalid` | input | `1` | `m_axi_rvalid` |
| `m_axi_rready` | output | `1` | `m_axi_rready` |
| `m_axi_awid` | output | `[FIW-1:0]` | `m_axi_awid` |
| `m_axi_awaddr` | output | `[31:0]` | `m_axi_awaddr` |
| `m_axi_awlen` | output | `[7:0]` | `m_axi_awlen` |
| `m_axi_awsize` | output | `[2:0]` | `m_axi_awsize` |
| `m_axi_awburst` | output | `[1:0]` | `m_axi_awburst` |
| `m_axi_awlock` | output | `1` | `m_axi_awlock` |
| `m_axi_awcache` | output | `[3:0]` | `m_axi_awcache` |
| `m_axi_awprot` | output | `[2:0]` | `m_axi_awprot` |
| `m_axi_awqos` | output | `[3:0]` | `m_axi_awqos` |
| `m_axi_awregion` | output | `[3:0]` | `m_axi_awregion` |
| `m_axi_awvalid` | output | `1` | `m_axi_awvalid` |
| `m_axi_awready` | input | `1` | `m_axi_awready` |
| `m_axi_wdata` | output | `[AXI_DW-1:0]` | `m_axi_wdata` |
| `m_axi_wstrb` | output | `[STRBW-1:0]` | `m_axi_wstrb` |
| `m_axi_wlast` | output | `1` | `m_axi_wlast` |
| `m_axi_wvalid` | output | `1` | `m_axi_wvalid` |
| `m_axi_wready` | input | `1` | `m_axi_wready` |
| `m_axi_bid` | input | `[FIW-1:0]` | `m_axi_bid` |
| `m_axi_bresp` | input | `[1:0]` | `m_axi_bresp` |
| `m_axi_bvalid` | input | `1` | `m_axi_bvalid` |
| `m_axi_bready` | output | `1` | `m_axi_bready` |

: u_arb (rv32_axi4_arb) connections in peregrine_top

<!-- /GEN -->

A value in the last column that is a parameter name is the enclosing module's own parameter of that name, passed through. The tables are generated from the instantiation by `gen_port_tables.py`.

## What peregrine Relies On

- **Three masters, fixed indices.** `NM = 3`: port 0 is the I\$ refill (`M_IC`), 1 is amber (`M_DC`), 2 is the uncached port (`M_UC`). The fabric id is `{master index, master id}`, `AXI_IW + 2` bits, which is `peregrine_top`'s `FIW`.
- **Each master has at most one read outstanding** (the I\$ and amber are blocking, the uncached port holds one transaction), and writes come only from amber and the uncached port, so the arbiter's serialized W ownership costs nothing.
- **The fabric's `AxLOCK`, `AxCACHE`, `AxPROT`, `AxQOS` and `AxREGION` are the arbiter's constant 0s.** amber's own values of those fields are left unconnected in `peregrine_top`.

---

**Last Updated:** 2026-11-29

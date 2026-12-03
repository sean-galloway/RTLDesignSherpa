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

# rv32_icache in peregrine

**Module:** `rv32_icache.sv` (riscv-ip/common-rv32i)

The instruction cache is a common-rv32i block since common-rv32i TASK-004: direct-mapped, read-only, blocking, one AXI4 read master. Its geometry, hit test, read timing, refill sequencer, fault handling and invalidate are documented in the common-rv32i MAS: [rv32_icache](../../../../common-rv32i/docs/common_rv32i_mas/ch02_blocks/09_rv32_icache.md). This section covers only how `peregrine_top` builds and wires it.

## Instance

`u_icache` in `peregrine_top`, on arbiter port 0 (`M_IC`).

<!-- GEN:inst:peregrine_top:u_icache -->

| Parameter | Default in the block | Set by peregrine to |
|----------------|--------------|------------------------------|
| `FETCH_W` | `1` | the default |
| `SIZE_BYTES` | `4096` | `ICACHE_BYTES` |
| `LINE_BYTES` | `64` | `ICACHE_LINE` |
| `AXI_DW` | `64` | `AXI_DW` |
| `AXI_IW` | `4` | `AXI_IW` |
| `PC_FREE` | `1'b0` | the default |

: u_icache (rv32_icache) parameters in peregrine_top

| Port | Dir | Width | Connected to |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | `clk` |
| `rst_n` | input | `1` | `w_aresetn` |
| `fetch_addr` | input | `[31:0]` | `w_imem_addr` |
| `fetch_addr_next_nw` | input | `[31:0]` | `w_imem_addr_next_nw` |
| `hold` | input | `1` | `w_mem_wait` |
| `fetch_rdata` | output | `[FETCH_W-1:0][31:0]` | `w_imem_rdata` |
| `fetch_fault` | output | `1` | `w_ic_fault` |
| `stall` | output | `1` | `w_ic_stall` |
| `inv_req` | input | `1` | `w_ic_inv_req` |
| `inv_ack` | output | `1` | `w_ic_inv_ack` |
| `m_axi_arid` | output | `[AXI_IW-1:0]` | `s_arid[M_IC*AXI_IW +: AXI_IW]` |
| `m_axi_araddr` | output | `[31:0]` | `s_araddr[M_IC*32 +: 32]` |
| `m_axi_arlen` | output | `[7:0]` | `s_arlen[M_IC*8 +: 8]` |
| `m_axi_arsize` | output | `[2:0]` | `s_arsize[M_IC*3 +: 3]` |
| `m_axi_arburst` | output | `[1:0]` | `s_arburst[M_IC*2 +: 2]` |
| `m_axi_arvalid` | output | `1` | `s_arvalid[M_IC]` |
| `m_axi_arready` | input | `1` | `s_arready[M_IC]` |
| `m_axi_rid` | input | `[AXI_IW-1:0]` | `s_rid[M_IC*AXI_IW +: AXI_IW]` |
| `m_axi_rdata` | input | `[AXI_DW-1:0]` | `s_rdata[M_IC*AXI_DW +: AXI_DW]` |
| `m_axi_rresp` | input | `[1:0]` | `s_rresp[M_IC*2 +: 2]` |
| `m_axi_rlast` | input | `1` | `s_rlast[M_IC]` |
| `m_axi_rvalid` | input | `1` | `s_rvalid[M_IC]` |
| `m_axi_rready` | output | `1` | `s_rready[M_IC]` |

: u_icache (rv32_icache) connections in peregrine_top

<!-- /GEN -->

A value in the last column that is a parameter name is the enclosing module's own parameter of that name, passed through. The tables are generated from the instantiation by `gen_port_tables.py`.

## What peregrine Relies On

- **`FETCH_W` at its default 1:** `fetch_rdata` is the one word at `fetch_addr`, the core's `imem_rdata`.
- **Geometry.** `SIZE_BYTES = ICACHE_BYTES` (4096) and `LINE_BYTES = ICACHE_LINE` (64), PRD P9: 64 sets, 8 beats per line at `AXI_DW = 64`.
- **The registered-read fetch contract.** `fetch_addr` is the PC register (`imem_addr`); the read registers address themselves with `imem_addr_next_nw` and take `hold = mem_wait` as their enable, so `mem_wait` reaches the RAMs only as an enable (TASK-001 stage 7).
- **`stall` is part of the core's hold.** It is the first term of `w_other_hold`, so an I\$ miss holds the whole core through the refill and the replay cycle. It does not gate the D-side request ("The D Side").
- **`fetch_fault` is the core's `imem_fault`** (TASK-005): the fetch enters IF/ID with a zero word and the fault bit, and traps at MEM as an instruction access fault.
- **`inv_req` / `inv_ack`** are the second step of the `fence.i` sequence (`w_ic_inv_req = fencei_req & r_fi_clean_done & ~r_fi_done`; `inv_ack` sets `r_fi_done`).
- **The I\$ never writes.** Its AW, W and B ports on the arbiter are tied off in `peregrine_top` (valid 0, `bready = 1`).

---

**Last Updated:** 2026-11-29

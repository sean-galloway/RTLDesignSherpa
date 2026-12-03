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

# rv32_axi4_arb

**File:** `rtl/fub/rv32_axi4_arb.sv` (filelist `rtl/filelists/fub/rv32_axi4_arb.f`, which brings `rtl/common`'s `arbiter_round_robin.f` and `reset_defs.f`)

## Purpose

The house AXI4 arbiter (peregrine PRD P7): `NM` masters merged onto one fabric port. No N:1 AXI4 merge existed in `rtl/amba`, so this one is built on `arbiter_round_robin` from `rtl/common`. AR and AW are arbitrated independently; responses are routed back by id; a write's AW and W both belong to one AW grant, in either order.

## Parameters

<!-- GEN:params:rv32_axi4_arb -->

| Parameter | Kind | Type | Default | Legal range | Description |
|----------------|----------|------------|--------------|--------------|------------------------------|
| `NM` | parameter | `int` | `3` | >= 2 (\$error) | Number of masters (>= 2) |
| `AXI_DW` | parameter | `int` | `64` | multiple of 8 (32 or 64 for the blocks above) | Data width of every port |
| `AXI_IW` | parameter | `int` | `4` | >= 1 | Master-side id width |
| `MI_W` | localparam | `int` | `$clog2(NM)` | derived | Master index width (derived) |
| `FIW` | localparam | `int` | `AXI_IW + MI_W` | derived | Fabric id width, AXI_IW + MI_W (derived) |
| `STRBW` | localparam | `int` | `AXI_DW / 8` | derived | Write-strobe width, AXI_DW/8 (derived) |

: rv32_axi4_arb parameters

<!-- /GEN -->

The master index is the top `MI_W` bits of the fabric id. When `NM` is not a power of two (peregrine's 3), index values `NM` and up are never issued; a fabric that returned one would index past the master arrays (`s_axi_rready[w_r_mi]`), so the fabric must return the ids it was given.

## Ports

Every master-side signal is a flat concatenation, master `i` in bits `[i*W +: W]`.

<!-- GEN:ports:rv32_axi4_arb -->

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `clk` | input | `1` | Clock |
| `rst_n` | input | `1` | Reset |

: rv32_axi4_arb ports: Clock and reset

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `s_axi_arid` | input | `[NM*AXI_IW-1:0]` | Read address id (per master, flattened) |
| `s_axi_araddr` | input | `[NM*32-1:0]` | Read address (per master, flattened) |
| `s_axi_arlen` | input | `[NM*8-1:0]` | Burst length - 1 (per master, flattened) |
| `s_axi_arsize` | input | `[NM*3-1:0]` | Beat size (log2 bytes) (per master, flattened) |
| `s_axi_arburst` | input | `[NM*2-1:0]` | Burst type (per master, flattened) |
| `s_axi_arvalid` | input | `[NM-1:0]` | Read address valid (per master, flattened) |
| `s_axi_arready` | output | `[NM-1:0]` | Read address ready (per master, flattened) |
| `s_axi_rid` | output | `[NM*AXI_IW-1:0]` | Read data id (per master, flattened) |
| `s_axi_rdata` | output | `[NM*AXI_DW-1:0]` | Read data beat (per master, flattened) |
| `s_axi_rresp` | output | `[NM*2-1:0]` | Read response (per master, flattened) |
| `s_axi_rlast` | output | `[NM-1:0]` | Last read beat (per master, flattened) |
| `s_axi_rvalid` | output | `[NM-1:0]` | Read data valid (per master, flattened) |
| `s_axi_rready` | input | `[NM-1:0]` | Read data ready (per master, flattened) |

: rv32_axi4_arb ports: Master side: read (NM masters, flattened)

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `s_axi_awid` | input | `[NM*AXI_IW-1:0]` | Write address id (per master, flattened) |
| `s_axi_awaddr` | input | `[NM*32-1:0]` | Write address (per master, flattened) |
| `s_axi_awlen` | input | `[NM*8-1:0]` | Burst length - 1 (per master, flattened) |
| `s_axi_awsize` | input | `[NM*3-1:0]` | Beat size (log2 bytes) (per master, flattened) |
| `s_axi_awburst` | input | `[NM*2-1:0]` | Burst type (per master, flattened) |
| `s_axi_awvalid` | input | `[NM-1:0]` | Write address valid (per master, flattened) |
| `s_axi_awready` | output | `[NM-1:0]` | Write address ready (per master, flattened) |
| `s_axi_wdata` | input | `[NM*AXI_DW-1:0]` | Write data beat (per master, flattened) |
| `s_axi_wstrb` | input | `[NM*STRBW-1:0]` | Write byte strobes (per master, flattened) |
| `s_axi_wlast` | input | `[NM-1:0]` | Last write beat (per master, flattened) |
| `s_axi_wvalid` | input | `[NM-1:0]` | Write data valid (per master, flattened) |
| `s_axi_wready` | output | `[NM-1:0]` | Write data ready (per master, flattened) |
| `s_axi_bid` | output | `[NM*AXI_IW-1:0]` | Write response id (per master, flattened) |
| `s_axi_bresp` | output | `[NM*2-1:0]` | Write response (per master, flattened) |
| `s_axi_bvalid` | output | `[NM-1:0]` | Write response valid (per master, flattened) |
| `s_axi_bready` | input | `[NM-1:0]` | Write response ready (per master, flattened) |

: rv32_axi4_arb ports: Master side: write (NM masters, flattened)

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `m_axi_arid` | output | `[FIW-1:0]` | Read address id |
| `m_axi_araddr` | output | `[31:0]` | Read address |
| `m_axi_arlen` | output | `[7:0]` | Burst length - 1 |
| `m_axi_arsize` | output | `[2:0]` | Beat size (log2 bytes) |
| `m_axi_arburst` | output | `[1:0]` | Burst type |
| `m_axi_arlock` | output | `1` | Driven 0 |
| `m_axi_arcache` | output | `[3:0]` | Driven 0 |
| `m_axi_arprot` | output | `[2:0]` | Driven 0 |
| `m_axi_arqos` | output | `[3:0]` | Driven 0 |
| `m_axi_arregion` | output | `[3:0]` | Driven 0 |
| `m_axi_arvalid` | output | `1` | Read address valid |
| `m_axi_arready` | input | `1` | Read address ready |
| `m_axi_rid` | input | `[FIW-1:0]` | Read data id |
| `m_axi_rdata` | input | `[AXI_DW-1:0]` | Read data beat |
| `m_axi_rresp` | input | `[1:0]` | Read response |
| `m_axi_rlast` | input | `1` | Last read beat |
| `m_axi_rvalid` | input | `1` | Read data valid |
| `m_axi_rready` | output | `1` | Read data ready |

: rv32_axi4_arb ports: Fabric side: read

| Port | Dir | Width | Description |
|----------------------|----------|------------|----------------------------------|
| `m_axi_awid` | output | `[FIW-1:0]` | Write address id |
| `m_axi_awaddr` | output | `[31:0]` | Write address |
| `m_axi_awlen` | output | `[7:0]` | Burst length - 1 |
| `m_axi_awsize` | output | `[2:0]` | Beat size (log2 bytes) |
| `m_axi_awburst` | output | `[1:0]` | Burst type |
| `m_axi_awlock` | output | `1` | Driven 0 |
| `m_axi_awcache` | output | `[3:0]` | Driven 0 |
| `m_axi_awprot` | output | `[2:0]` | Driven 0 |
| `m_axi_awqos` | output | `[3:0]` | Driven 0 |
| `m_axi_awregion` | output | `[3:0]` | Driven 0 |
| `m_axi_awvalid` | output | `1` | Write address valid |
| `m_axi_awready` | input | `1` | Write address ready |
| `m_axi_wdata` | output | `[AXI_DW-1:0]` | Write data beat |
| `m_axi_wstrb` | output | `[STRBW-1:0]` | Write byte strobes |
| `m_axi_wlast` | output | `1` | Last write beat |
| `m_axi_wvalid` | output | `1` | Write data valid |
| `m_axi_wready` | input | `1` | Write data ready |
| `m_axi_bid` | input | `[FIW-1:0]` | Write response id |
| `m_axi_bresp` | input | `[1:0]` | Write response |
| `m_axi_bvalid` | input | `1` | Write response valid |
| `m_axi_bready` | output | `1` | Write response ready |

: rv32_axi4_arb ports: Fabric side: write

<!-- /GEN -->

### Figure 2.7: rv32_axi4_arb channels

![rv32_axi4_arb channels](../assets/graphviz/rv32_axi4_arb.png)

## Behavior

### AR

`u_ar_arb` (`arbiter_round_robin`, `CLIENTS = NM`, `WAIT_GNT_ACK = 1`, `block_arb = 0`) takes `s_axi_arvalid` as its requests. Its grant is registered and held until the ack, which is the granted master's AR handshake on the fabric (`w_ar_ack = (m_axi_arvalid & m_axi_arready) ? w_ar_grant : 0`), so the selected master's address is stable while it waits.

    m_axi_arvalid = w_ar_gvalid & s_axi_arvalid[w_ar_gid]
    m_axi_arid    = {w_ar_gid, s_axi_arid[w_ar_gid]}
    s_axi_arready = (w_ar_gvalid & m_axi_arready) ? w_ar_grant : 0

The other AR fields are the granted master's. `AxLOCK`, `AxCACHE`, `AxPROT`, `AxQOS` and `AxREGION` are not carried and are driven 0 on the fabric port.

**Grant latency.** A request raised in cycle t is granted at the edge, so the fabric sees `ARVALID` in cycle t+1: one cycle from a master's valid to the fabric valid. After the handshake the arbiter either moves the grant straight to the next requester (round-robin from the acked client) or, with no other requester, drops it for one cycle; a master issuing back-to-back ARs with no competitor therefore waits one idle cycle between them.

### R and B

The response is routed by the id's master field: `w_r_mi = m_axi_rid[FIW-1 -: MI_W]`. Every master sees the fabric's `rdata`, `rresp`, `rlast` and the low `AXI_IW` id bits; only master `w_r_mi` sees `rvalid`, and `m_axi_rready = s_axi_rready[w_r_mi]`. B is the same with `bid`. There is no response buffering, so a master that holds `rready` low stalls the fabric's R channel for everyone; reads from different masters may be in flight together, and may complete out of order and beat-interleaved, as far as the fabric allows.

### AW and W

`u_aw_arb` is a second `arbiter_round_robin` in ACK mode (`block_arb = 0`). One grant covers one whole write: the granted master owns both the AW and the W channel, and the ack that releases the grant is withheld until both halves are done. Two flags record them, `r_aw_done` (set by the AW handshake) and `r_w_done` (set by the W beat with `wlast`):

    m_axi_awvalid   = w_aw_gvalid & ~r_aw_done & s_axi_awvalid[w_aw_gid]
    m_axi_wvalid    = w_aw_gvalid & ~r_w_done  & s_axi_wvalid[w_aw_gid]
    s_axi_wready[i] = w_aw_gvalid & ~r_w_done & m_axi_wready & (w_aw_gid == i)
    w_wr_done       = w_aw_gvalid & (r_aw_done | w_aw_hs) & (r_w_done | w_w_last_hs)
    w_aw_ack        = w_wr_done ? w_aw_grant : 0

The ack fires in the cycle the later of the two handshakes lands, whichever it is, and clears both flags. The grant (and so the W owner) is registered and cannot move while the write is open, so W needs no reorder FIFO and writes are serialized: every master in peregrine and gyrfalcon has at most one write in flight (the D\$ write-back, the uncached store).

**W does not wait for AW.** `m_axi_wvalid` has no AW term: the granted master's W beats pass from the grant on, before, with or after its AW handshake. AXI4 (ARM IHI 0022, §A3.3.1, dependencies between channel handshakes) forbids a master from waiting for `AWREADY` before asserting `WVALID`, and lets a slave wait for `WVALID` before asserting `AWREADY`; such a slave is served as soon as the granted master raises `WVALID`. Until 2026-12-02 the arbiter held W until the cycle after the AW handshake, which deadlocked against that slave (common-rv32i BUG-001, reproduced by the unit test's `w_first` cells before the fix). A grant is still made only on `AWVALID`, so a master that raises `WVALID` without `AWVALID` waits until it raises both.

## Timing

- `m_axi_arvalid`, `m_axi_awvalid` and the forwarded address fields are combinational from the master's inputs through the registered grant id (a mux of `NM` inputs).
- `s_axi_arready` / `s_axi_awready` are combinational from the fabric's ready.
- R and B routing is combinational from the fabric's id: `rvalid` to the master, and `rready` back through an `NM`-way mux. A consumer that registers its fabric port must cut this path itself.

## Consumers

peregrine (`peregrine_top`) and gyrfalcon (`gyrfalcon_top`, which presents peregrine_top's system interface): `NM = 3` with port 0 the I\$ refill (read only; its write channels tied off), port 1 the D\$ (amber), port 2 the uncached port; `AXI_DW` (64), `AXI_IW` (4), so the fabric id is 6 bits. In both, port 1 is amber. Also `peregrine-rv32im/dv/tb/peregrine_axi4_arb_th.sv`, the unit-test harness (`NM = 3`).

## Verification

- `peregrine-rv32im/dv/tests/test_rv32_axi4_arb.py` (`AXI_DW = 64`, `AXI_IW = 4`, three masters): gate 40 random bursts per master on a zero-delay fabric; func 300 and full 1500 per master on a slow fabric with random ready and valid delays and out-of-order, beat-interleaved R across ids. Every level runs twice: against a fabric slave that accepts AW first, and against one that holds `AWREADY` until it sees `WVALID` (the AXI4 slave BFM's AW ready policy held at `stall` until then; the masters are then pipelined, so they raise `WVALID` without waiting for `AWREADY`). Every read burst is checked against the issuing master's model; a monitor checks R and B routing by id, that every fabric W beat comes from one master and a W burst never changes master, and pairs the k-th W burst with the k-th AW (same master, `AWLEN + 1` beats). A 500-cycle no-handshake watchdog turns a deadlock into a failure.
- In context: peregrine's and gyrfalcon's system tests, and `formal/peregrine/top_props`, whose fabric slave takes AW and W in either order with a free `AWREADY`.
- Contracts workbook: the AW / W gating table over the slave-waits-for-W axis (no row deadlocks), the done-flag and ack table, and the `w_wr_done` K-map.

---

**Last Updated:** 2026-12-02

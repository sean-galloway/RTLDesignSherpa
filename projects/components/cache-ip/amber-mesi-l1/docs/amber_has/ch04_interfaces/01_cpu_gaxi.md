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

# CPU-Side GAXI Slave

## Interface decision

The CPU-side port is a GAXI slave (amber D2). We chose GAXI over a plain valid/ready native port and over an AXI4 slave because the house BFM/monitor coverage and skid/FIFO plumbing already exist, and STREAM can attach later without an adapter.

## Channel structure

The CPU-side port is **two house-GAXI streams** (amber D2) —
`wr_valid`/`wr_ready`/`wr_data` in, `rd_valid`/`rd_ready`/`rd_data` out.
The house GAXI pattern and its plumbing (`gaxi_skid_buffer`,
`gaxi_fifo_sync`) are documented with the `rtl/amba/gaxi/` modules, not
restated here. `l1_cpu_frontend` is the slave: it receives the
request stream and drives the response stream.

Request stream (CPU → amber, slave input):

| Signal | Direction | Width | Payload |
|---|---|---|---|
| `cpu_req_wr_valid` | in | 1 | request valid |
| `cpu_req_wr_ready` | out | 1 | request accepted |
| `cpu_req_wr_data` | in | `CPU_REQ_W` | packed {`addr`, `we`, `be`, `wdata`} |

Response stream (amber → CPU, slave output):

| Signal | Direction | Width | Payload |
|---|---|---|---|
| `cpu_rsp_rd_valid` | out | 1 | response valid |
| `cpu_rsp_rd_ready` | in | 1 | response accepted |
| `cpu_rsp_rd_data` | out | `CPU_RSP_W` | packed {`rdata`} |

: Table 4.0: CPU-side GAXI slave channels

**Memory type (PRD D2, decided 2026-12-11 by the Micro Architect; amber-jet improvement plan A8).** The request carries no memory-type, cacheability or shareability attribute, and amber treats every request as **Normal, write-back cacheable** memory: its fills and write-backs carry `AxCACHE` `4'b1111` (`l1_pkg`, `l1_fill`, `l1_drain`), on the ACE rig (`amber_ace_top`) also `AxDOMAIN` Outer Shareable (`l1_ace_plane`), and nothing marks an address range uncacheable. A requester (a core's load/store unit, or a DMA engine such as STREAM) must therefore not send Device or non-cacheable accesses through amber, and owns their semantics (Chinnakonda §6.9, §9.10.6, §9.10.7):

- **Device:** typically non-speculative and in order (Armv8's relaxed Device types loosen order and allow Gathering); no over-read, only the bytes asked for (§6.9; §9.10.9 has the exception); a Device load is not sent until earlier Device writes have their end-point `BRESP`; several outstanding Device writes share one `AWID`, several Device reads one `ARID`.
- **Non-cacheable:** never served from a cache, even on a hit; no data forwarded between non-cacheable accesses from a fill buffer; a read-after-read dependency on one address kept. Otherwise they may execute speculatively and out of order.
- **Both:** they go out with the System domain, not a shareable one (§6.9.2).

If the interface ever gains a memory-type field, Device and non-cacheable requests go to the fabric without a lookup and with their own attributes (not `4'b1111` / Outer Shareable), and amber's fabric master is then one of the levels that must make the Device write-before-load check (§9.10.7: "This check has to be implemented at all levels of the caches"). jet inherits this contract.

Field packing follows the house field-width convention the AMBA wrappers use
(`CPU_REQ_W = ADDR_WIDTH + 1 + BUS_WIDTH/8 + BUS_WIDTH`, `CPU_RSP_W =
BUS_WIDTH`; the frontend's field config fixes the bit ranges). If the CPU
agent prefers named fields at the boundary, the flattened per-field view
(`fub_*`-style, the way the AMBA wrappers expose their FUB side) carries the
same payload — the packed GAXI streams are the contract; naming is RTL
bring-up detail.

The frontend latches the accepted request and holds it until `l1_control`
returns the response. Because the cache is blocking, the response stream is
naturally in-order and carries no ID tags. Write-allocate fills are
read-modify-write sequences inside `l1_control`; the GAXI slave itself
sees only single-beat reads and writes.

**Clean-all (amber TASK-004, for peregrine's `fence.i`).** Built with
`MAINT_EN = 1`, the request carries a `maint` bit above `addr`
(`{maint, addr, we, be, wdata}`, `CPU_REQ_W` one wider). `maint = 1`,
`we = 0` writes back every Modified line and leaves it valid and clean;
the single response comes after the last write-back's B. The MAS fixes
the encoding (ch03/01 Table 3.1.2) and the walk (ch02/01). `MAINT_EN = 0`
(the default) keeps the packing above.

## No register block

amber is a parameter-only IP. There is no APB CSR or register block. All visibility — configuration, event counting, and debug — comes through the MonBus observation fabric (`l1_monlite`). This is a deliberate decision, not an omission, and it keeps the CPU-side port the only software-visible surface.

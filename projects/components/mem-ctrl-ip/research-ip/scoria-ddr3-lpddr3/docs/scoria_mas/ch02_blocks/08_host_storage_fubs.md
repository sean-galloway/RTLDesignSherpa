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

# Host-Side and Storage FUBs (common-ip)

**Location:** `common-ip/rtl/fub/` / **Parents:** `mc_axi4_plane`, `mc_storage_plane` / **Status:** built (all instantiated by scoria)

> **Owned by common-ip.** Each block below is documented at signal level in
> `common-ip/docs/common_mas/ch02_axi4_plane/01_mc_axi4_plane.md` (host side)
> and `common-ip/docs/common_mas/ch03_storage_plane/01_mc_storage_plane.md`
> (CAMs). The 0.3 edition carried a full page per block from when scoria had
> its own copies; those copies no longer exist, and a second description is
> the copy nobody reconciles. This page keeps one paragraph per block: what it
> does and what in it matters to scoria.

None of these blocks knows the DRAM generation. DDR3 reaches them only through
geometry parameters (8 banks, row 15, column 10 at the board point) and the
burst size.

| Block | Parent | Function | What matters to scoria |
|------------------------|--------------------|-------------|----------------------|
| `mc_axi_burst_chopper` | `mc_axi4_plane` | FSM-free AR splitter at DRAM-burst boundaries | the first beat passes `axvalid` through; no hold state |
| `mc_wr_splitter` | `mc_axi4_plane` | AW chop and WLAST reframing, zero-strobe padding of partial bursts | a partial write becomes a full BL8 with masked bytes; MC-037 is the mode that would issue a BC4 instead |
| `mc_wr_intake` | `mc_axi4_plane` | skid buffers, address map, decoded CAM push, ragged-burst reject | outputs leave through `gaxi_fifo_sync` |
| `mc_rd_intake` | `mc_axi4_plane` | snarf probe, two-stage admit, AR-order merge back to R | snarf is unscheduled, same-id, same burst size only |
| `mc_addr_mapper` | each intake | byte offset to `{rank, bank, row, col}`, `bank_lsb` placement, optional bank XOR-hash | replaced `scoria_addr_mapper` (deleted in TASK-010) |
| `mc_rd_return_ring` | `mc_axi4_plane` | AR-order tickets over in-flight read data | `RD_RET_DEPTH = 32` reads in flight, decoupled from the CAM window |
| `mc_wr_data_cam` | `mc_storage_plane` | write scheduling window, data SRAM, snarf source, rate-matched commit drain | a slot is schedulable only once filled; at most `WR_DRAIN_AHEAD` bursts queue for the serializer |
| `mc_rd_cmd_cam` | `mc_storage_plane` | read scheduling window carrying the return-ring ticket | entry frees at issue; the ticket follows the command |

: Table 2.8.1: Host-side and storage FUBs

## Formal coverage

The common blocks carry their proofs in `formal/mc_common/`
(`mc_addr_mapper`, `mc_wr_data_cam`, `mc_rd_cmd_cam`, `mc_rd_return_ring`).
scoria has no proofs of its own left: TASK-010 deleted the tracked
`formal/scoria/addr_mapper` and `formal/scoria/cmd_arbiter` directories, and
`formal/scoria/` now tracks only its `Makefile`. The other subdirectories that
may sit there in a working copy are untracked SymbiYosys run output from the
pre-promotion copies.

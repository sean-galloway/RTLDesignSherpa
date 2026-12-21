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

> **Status (2026-12-17): NOT BUILT in pumice.** pumice has no write-to-read forwarding. The record store (memory-controllers MC-043) does not carry snarf, and `pumice_core` raises an elaboration `$error` when `HAS_SNARF = 1` (`g_bad_snarf`, `rtl/top/pumice_core.sv:613-615`). This page keeps the rationale and a short history.

# Write-to-Read Forward (not built)

**Status:** Not built in pumice. No forwarding block or port exists in
`mc_axi4_rec_plane`, `mc_rec_wr_cam` or `mc_rec_rd_intake`.

## Why pumice does not forward

- **AXI does not require it.** AXI4 orders nothing between the read and
  write channels; a host that needs to read its own write waits for the
  write's B. Forwarding is a latency optimisation, not a correctness
  mechanism.
- **The record store has no per-burst write match.** `mc_rec_wr_cam` holds
  one entry per page-chunk record and a pool of burst slots reclaimed out of
  order; it has no per-entry lookup port to probe
  (`common-ip/rtl/fub/mc_rec_wr_cam.sv:103-104`, "Not built: write merging,
  snarf, the per-entry lookup ports and oldest port"). The MC-043 design
  leaves snarf out (design note `mc_record_store.md` section 8, Q7).
- **It would break the R contract.** A forwarded read returns outside the
  issue-order return FIFO (`mc_rec_rd_return`, [ch02/18](18_rd_data_path.md)),
  which is how the record store keeps same-id reads in AR order.

## History

- The original standalone `wr2rd_forward` block (an AR-path comparator
  against a write-CAM snapshot bus) was never part of the rearchitected
  controller.
- From the AXI4 front-end rearchitecture to MC-043, forwarding was the
  **snarf mover** of `mc_wr_data_cam` in `mc_storage_plane`: an AR probed for
  the youngest fill-complete, unscheduled write of the same AXI id and the
  same burst length, and on a hit streamed that write's beats back to
  `mc_rd_intake`. It was a research configuration (`HAS_SNARF = 1`); with it
  the per-id read return was not built and R stayed in AR order. scoria
  keeps `mc_wr_data_cam` and its snarf port; granite and gabbro run the
  per-bank FIFO store, whose snarf port is tied off (see
  [common_mas mc_storage_plane](../../../../../common-ip/docs/common_mas/ch03_storage_plane/01_mc_storage_plane.md)).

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

# Storage Plane (`mc_storage_plane`, common-ip)

**Module:** `common-ip/rtl/macro/mc_storage_plane.sv` / **Instance:** `scoria_core.sv:699` (`u_store_plane`) / **Status:** built

> **Owned by common-ip.** Microarchitecture:
> `common-ip/docs/common_mas/ch03_storage_plane/01_mc_storage_plane.md`.

## What the plane does

The CAM store. `mc_wr_data_cam` holds write descriptors and their data (the
write scheduling window and the snarf source); `mc_rd_cmd_cam` holds read
descriptors with their return-ring tickets. Both present the per-entry
schedulable vectors (valid, bank, row, col, age matrix, age-exceed, QoS) that
`mc_cmd_arb_frfcfs` picks from, and accept commit / issue from it.

This is the store that makes scoria the research controller: every queued
request is visible to the pick core at once, so FR-FCFS can pick a row hit
anywhere in the window. gabbro's per-bank FIFO store shows the pick core only
the heads of each bank's queues.

## What scoria configures

The plane takes the window parameters of Table 2.2.1 and pumice's store knobs,
exposed on `scoria_core` (`scoria_core.sv:699-716`):

| Parameter | scoria default | Meaning |
|-------------------|-------------|----------------------------------|
| `WR_MERGE_EN` | 0 (`:138`) | write combining off; `ROW_HIT_HELD` is built only with it off |
| `RD_MERGE_EN` | 0 (`:139`) | read combining off |
| `WR_B_AW_ORDER` | 1 (`:140`) | B responses in AW order per id; FR-FCFS commits across banks (pumice BUG-034) |
| `HEAD_HIT_FIRST` | 0 (`:123`) | BANK_PICK head records: oldest entry per bank, not oldest row hit |
| `BANK_CAM_DEPTH` | 0 (`:124`) | 0 = the pooled CAM store; above 0 = the per-bank CAM store, BANK_PICK only (`:404-413`) |

: Table 2.3.1: Store knobs as scoria sets them

The merge counters behind the knobs are wired to `STORE_STATS_MERGE` and
`STORE_STATS_RD_MERGE` (`scoria_top.sv:329-330`); they read 0 while combining
is off.

**The AXI id rule applies to every merge:** a merge or combine matches the AXI
id as well as the address; two-id writes to the same address may land in either
order.

## Pairing with the pick cores

The store presents both views at once. FR-FCFS reads the per-entry vectors
(`wr_sch_*` / `rd_sch_*`, `scoria_core.sv:774-790`); BANK_PICK reads the
per-bank head records the plane derives from the same entries (`wr_head_o`,
`wr_head2_o`, `rd_head_o`, `rd_head2_o`, `:798-801`), and returns the
scheduler's open-row image to the store (`:796-797`). A scoria BANK_PICK build
therefore runs on the CAM store, pooled or per-bank, as pumice's does; it does
not use gabbro's per-bank FIFO store (`mc_bank_fifo_store`,
`gabbro_core.sv:687-945`). The FR-FCFS core never pairs with a FIFO store; the
plane ties its candidate outputs off on that core (`mc_scheduler_plane.sv:326`).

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

# Data path macro: the data path on the record store

**Modules:** `mc_rec_wr_cam` (write-data pool), `mc_rec_rd_return` (read return FIFO), both inside `mc_axi4_rec_plane`; `mc_dfi_cdc`, `mc_dfi_wr_serializer`, `mc_dfi_rd_aligner` inside `mc_dfi_2p1_plane`
**Category:** data path across Plane 1 (`u_rec_plane`) and the DFI plane (`u_dfi_plane`)
**Instances:** `u_rec_plane` (`rtl/top/pumice_core.sv:832-948`), `u_dfi_plane` (`rtl/top/pumice_core.sv:1344-1374`)

> **Status (2026-12-17): `mc_storage_plane` is not built by pumice.** Since memory-controllers MC-043 package 5 (2026-12-10) the write-data store and the read return are part of `mc_axi4_rec_plane` ([ch02_macros/01](01_axi_frontend_macro.md)); there is no separate storage plane and no storage seam. scoria keeps `mc_storage_plane` (see [common_mas mc_storage_plane](../../../../../common-ip/docs/common_mas/ch03_storage_plane/01_mc_storage_plane.md)); granite and gabbro run the per-bank FIFO store (`mc_bank_fifo_store` with `mc_xddr2_entry_store`) in its place. This page keeps its file name for link stability and now describes pumice's data path as a whole.

## Purpose

Move write data from the host W channel to the DFI write bus, and read data
from the DFI read bus to the host R channel, at one AXI beat (one DFI word)
per cycle in each direction, with the clock crossing in one place
(`mc_dfi_cdc`).

| Direction | aclk side | Crossing | dfi_clk side | Page |
|-----------|-----------|----------|--------------|------|
| Write | `mc_rec_wr_intake` W -> `mc_rec_wr_cam` pool (`N_SRAM_SLOTS` burst slots) -> two-deep prefetch skid -> `wr_cm_rd_*` | `mc_dfi_cdc` `u_wd_fifo` | `mc_dfi_wr_serializer` | [ch02/17](../ch02_blocks/17_wr_data_path.md), [ch02/05](../ch02_blocks/05_wr_cmd_cam.md) |
| Read | `rd_dfi_ret_*` -> `mc_rec_rd_return` (`u_data` block RAM, `u_skid`, beat window) -> `mc_rec_rd_intake` R skid | `mc_dfi_cdc` `u_rd_fifo` | `mc_dfi_rd_aligner` | [ch02/18](../ch02_blocks/18_rd_data_path.md) |

: Table M3.1: pumice data path on the record store

## Sizing bound in `pumice_core`

| Item | Value | Notes |
|------|-------|-------|
| Write-data pool | `N_SRAM_SLOTS` = `NUM_ENTRIES` = 16 bursts of `BURST_WORDS` words | `pumice_core.sv:80`; slots reclaimed out of order at their last fetch |
| Read return | `RD_RET_DEPTH` = 32 bursts | `pumice_core.sv:81`; one entry per DRAM burst from issue to R |
| Aligner outstanding reads | `RD_MAX_OUTSTANDING` = `RD_RET_DEPTH` | so the aligner never refuses a read the return can hold |
| Read CDC FIFO | `RD_FIFO_DEPTH` = `RD_RET_DEPTH * BURST_WORDS` words | covers every read in flight; the PHY return has no backpressure |
| Write CDC FIFO | `WD_FIFO_DEPTH` = 32 words | `pumice_core.sv:1366` |

: Table M3.2: data path sizing (`rtl/top/pumice_core.sv:1344-1374` for the DFI plane bindings)

## Pumice-specific integration notes

**Gearing.** Both halves work in whole DFI words: `AXI_BEATS_PER_BURST` is
bound to `BURST_WORDS`, so one DRAM burst is `BURST_WORDS` pool beats and
`BURST_WORDS` return beats. Runtime sub-DFI-word bursts are expanded in the
DFI plane.

**Write data leads the command.** A commit drains the slot into the write
CDC FIFO when the scheduler fires the column; the command is released
`CMD_DELAY_EFF` aclk cycles later so the data reaches the DFI first:

```systemverilog
localparam int CMD_DELAY_EFF = (CMD_DELAY == 0) ? (5 + 2 * BURST_WORDS) : CMD_DELAY;
```

(`pumice_core.sv:670`). The source comment records the measurement behind
it: BL8 / 4-word bursts held up to 6 cycles at `CMD_DELAY = 6 -> 13`; BL4 on
x16 (1 word) needs 7.

**tCCD clamp.** `w_t_ccd_eff = max(t_ccd_i, BURST_WORDS)`
(`pumice_core.sv:677`) is load-bearing: the DFI command path does not pace
columns, so the clamp is the only guard against a too-small tCCD CSR
issuing a column on top of the previous burst's data on the DQ bus.

## Not built

Write combining and read combining (`WR_MERGE_EN`, `RD_MERGE_EN`), snarf
(`HAS_SNARF`), the narrow pack (`NARROW_EN`), and the ticketed return rings
(`mc_rd_return_ring`, `mc_rd_return_ring_id`). `pumice_core` raises an
elaboration `$error` for each (`pumice_core.sv:603-622`). Same-page merging,
when wanted, is the aggregation CAM's job ([ch02/27](../ch02_blocks/27_agg_cam.md)).

## Tests

- `common-ip/dv/tests/fub/test_mc_rec_wr_cam.py`,
  `test_mc_rec_rd_intake.py`, `test_mc_rec_wr_intake.py`; formal
  `formal/mc_common/mc_rec_wr_cam`, `mc_rec_rd_return`, `mc_axi4_rec_plane`.
- `pumice_core` and `pumice_top` tests exercise the end-to-end write and
  read data path through the AXI4 BFMs; the board geometry
  (`TEST_DRAM_BEAT=32 TEST_DRAM_BL=4 TEST_DRAM_DEVICE_W=16`) is the one to
  check a board number against.

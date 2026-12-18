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

> **Status (2026-12-17): the write data path is on the record store.** Since memory-controllers MC-043 (2026-12-12) pumice stages write data in the write record CAM's pool (`mc_rec_wr_cam`, [ch02/05](05_wr_cmd_cam.md)) inside `mc_axi4_rec_plane`. `mc_wr_data_cam` and its snarf port are not built by pumice. The DFI half (`mc_dfi_cdc`, `mc_dfi_wr_serializer` in `mc_dfi_2p1_plane`) is unchanged by MC-043.

# Write Data Path (`mc_rec_wr_cam` pool + `mc_dfi_wr_serializer`)

**Modules:** `mc_rec_wr_cam.sv`, `mc_dfi_wr_serializer.sv` (with `mc_dfi_cdc.sv` between them)
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parents:** `mc_axi4_rec_plane` (`u_wr_cam`), `mc_dfi_2p1_plane` (`u_dfi_plane`, `rtl/top/pumice_core.sv:1344-1374`; serializer at `common-ip/rtl/macro/mc_dfi_2p1_plane.sv:340`)
**Status:** Implemented

---

## Purpose

The write data path holds each AW's write data from the W channel until the
scheduler commits its DRAM burst, then streams it onto the DFI write bus one
DFI word per cycle. It spans two clocks and two FUBs:

- **`mc_rec_wr_cam`** (aclk). The W beats fill a pool of `N_SRAM_SLOTS`
  burst slots in AW order; a commit drains one slot through a two-deep
  prefetch skid toward the DFI plane; a slot returns to the free list at its
  last fetch. The full microarchitecture is [ch02/05](05_wr_cmd_cam.md).
- **`mc_dfi_cdc`** (`mc_dfi_2p1_plane.sv:240`). The write-data async FIFO
  `u_wd_fifo` carries `{data, strb, last}` from aclk to dfi_clk.
- **`mc_dfi_wr_serializer`** (dfi_clk). On a WR command it waits
  `t_phy_wrlat` DFI cycles, then pops one DFI word per cycle onto
  `dfi_wrdata` / `dfi_wrdata_en` / `dfi_wrdata_mask` until the burst's last
  word.

No block on the path has a datapath state machine; sequence comes from
handshakes, stream positions and beat counters.

## Figure

### Figure 2.3: Write data path on the record store

![Write data path on the record store](../assets/graphviz/15_wr_data_path.png)

**Source:** [15_wr_data_path.dot](../assets/graphviz/15_wr_data_path.dot)

## Stages

| Stage | Where | What happens |
|-------|-------|--------------|
| Record insert | `mc_axi4_rec_plane` AW record register (two deep, `r_aw_rec` / `r_aw_rec1`) -> `mc_rec_wr_cam` | entry allocated; the record's beat window `{entry, left, skip, keep}` joins the fill queue `u_fill_q`; an AW's first record takes a B release-queue entry |
| Fill | `mc_rec_wr_cam` fill mover | host W beats (`wd_*`, AW order, unpadded) written into the slot reserved for the burst at `r_wfill`; leading `skip` beats of a record's first burst and beats after `keep` in its last burst are written zero-strobe |
| Eligibility | `mc_rec_wr_cam` | a record is schedulable when its next burst's position is below the registered `r_wfill`; a pending record becomes schedulable two cycles after its last W beat |
| Commit | `mc_scheduler_plane` -> `mc_rec_wr_cam` | the WR column fire commits the record's next burst; the burst joins the drain queue `u_drain_q` (depth 4, `WR_DRAIN_AHEAD = 2` ahead) |
| Drain | `mc_rec_wr_cam` prefetch skid | the slot's `AXI_BEATS_PER_BURST` beats leave on `cm_rd_*`, one per cycle; the slot frees at its fetch-last; the last beat of a record's last burst completes the record for B |
| CDC | `mc_dfi_cdc` `u_wd_fifo` | aclk to dfi_clk |
| Drive | `mc_dfi_wr_serializer` | the burst is driven when its WR command matures at `t_phy_wrlat` |

: Table 2.17.1: Write data path stages

The write data is pre-staged: a commit drains the slot into the CDC FIFO
when the command is scheduled, so the data is waiting when the WR command
reaches the PHY and the drive does not stall.

## `mc_dfi_wr_serializer`

Purely mechanical, in the DFI clock domain. Its datapath unit is the DFI word
(`DFI_DATA_WIDTH`), which already carries all `DFI_RATE` phases and goes to
`dfi_signal_pack` as-is, so there is no per-beat packing here.

**Stateless multi-burst drive** (`mc_dfi_wr_serializer.sv:64-100`). There is
no FSM. Each WR fire enters a shift register `r_age` (`PIPE` = 32 stages,
`MAX_WRLAT` = 31 DFI cycles). A fire **matures** when its age equals
`t_phy_wrlat` (`w_mature`; `t_phy_wrlat = 0` matures on the fire cycle
itself). `r_owed` (3 bits) counts matured bursts not yet finished. The
serializer drives whenever a burst is owed and the FIFO has a word
(`w_drive = (w_owed_now != 0) && wd_valid_i`) and pops as it drives
(`wd_ready_o = w_drive`). The owed count drops on the word marked `last`.

This handles every write cadence by construction: bursts `BL_WORDS` apart
mature back to back (contiguous drive); writes paced by tCCD longer than the
DQ occupancy (the x16 BL4 case) mature with the matching bubble; N in flight
means N owed. The earlier three-state FSM assumed the next burst was always
due the cycle after the last word, which dropped the tCCD bubble and drove
write data early (header comment, `mc_dfi_wr_serializer.sv:64-75`).

| Signal | Dir | Description |
|--------|-----|-------------|
| `t_phy_wrlat_i` | in | WR command to `wrdata_en` delay, DFI cycles |
| `wr_fire_i` | in | WR command strobe from `mc_dfi_cmd_path` |
| `wd_valid_i` / `wd_ready_o` / `wd_data_i` / `wd_strb_i` / `wd_last_i` | in/out | write-data FIFO, one DFI word per entry |
| `wd_dbi_i`, `db_wr_dbi_en_i` | in | `HAS_DBI` only |
| `dfi_wrdata_o` | out | `wd_data_i` (XOR the DBI expansion when DBI is on) |
| `dfi_wrdata_en_o` | out | all ones while driving, else 0 |
| `dfi_wrdata_mask_o` | out | `~wd_strb_i` while driving (AXI strobe 1 = write the byte; DFI mask 1 = mask it); the DBI bits when DBI is on |

: Table 2.17.2: `mc_dfi_wr_serializer` interface

| Parameter | Default | Effect |
|-----------|---------|--------|
| `DFI_DATA_WIDTH` | 128 | DFI word width (`DRAM_BEAT_WIDTH * DFI_RATE`) |
| `DFI_RATE` | 2 | phases per DFI word |
| `DFI_STRB_WIDTH` | `DFI_DATA_WIDTH / 8` | byte mask width |
| `DFI_EN_WIDTH` | `DFI_RATE` | `dfi_wrdata_en` width |
| `WRLAT_W` | 8 | width of `t_phy_wrlat_i` |
| `HAS_DBI` | 0 | DFI 4.0 data bus inversion; 0 leaves the module bit-identical to the DFI 2.1/3.1 form |

: Table 2.17.3: `mc_dfi_wr_serializer` parameters

## Not built in pumice

- **Snarf** (write-to-read forwarding from the write store): not built; see
  [ch02/21](21_wr2rd_forward.md).
- **Write combining** (`MERGE_EN`): not built. Same-page merging of short
  writes is the aggregation CAM's job when `AGG_DEPTH > 0`
  ([ch02/27](27_agg_cam.md)); it merges whole AWs before the record intake,
  so the write data path sees one AW.

## Verification

- `common-ip/dv/tests/fub/test_mc_rec_wr_cam.py`; formal
  `formal/mc_common/mc_rec_wr_cam` (pool, reclaim, B release).
- The serializer is exercised through the DFI plane and every pumice core
  and top test; the board-geometry write path through the char-framework
  sim and the board.

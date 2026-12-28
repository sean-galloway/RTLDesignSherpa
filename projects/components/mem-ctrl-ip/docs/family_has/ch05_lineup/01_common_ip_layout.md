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

# The common-ip Layout

## Overview

`common-ip/` holds every block no single controller owns. Its layout is
the plane stack of Chapter 4 as a directory tree. The books are in
`mem-ctrl-ip/docs/`; `common-ip/docs/` keeps the design notes.

```
mem-ctrl-ip/
├── common-ip/
│   ├── rtl/
│   │   ├── includes/mc_common_pkg.sv   memory-type code, shared types,
│   │   │                               head record, pick-core codes
│   │   ├── includes/mc_rec_pkg.sv      the record types of the seam
│   │   ├── macro/                      the planes (13 files)
│   │   │   └── archive/                planes no controller builds
│   │   ├── fub/                        the shared leaf blocks (53 files)
│   │   │   └── archive/                blocks no controller builds
│   │   └── filelists/                  one .f per block
│   ├── dv/                             shared verification collateral
│   └── docs/                           design notes, doctrine, lineage;
│                                       Archived/ holds superseded books
├── docs/                               this book, the common MAS, the class
│                                       HAS books, one MAS per controller
├── budget-ip/  pare-ms-ip/  perf-efficient-ip/  research-ip/
│                                       one folder per flavor (Chapter 9)
```

Chapter 4, Figure 4.1, is the block diagram of what the tree holds.

## The planes

| Plane (`common-ip/rtl/macro/`) | What it is | Built by |
|---|---|---|
| `mc_axi4_plane` | The one axi4-plane | pumice, scoria, andesite, granite, gabbro |
| `mc_store_cam` | Record CAM storage-plane | pumice, scoria, andesite |
| `mc_store_bank_fifo` | Per-bank FIFO storage-plane | granite, gabbro |
| `mc_scheduler_plane` | The scheduler plane | pumice, scoria, granite, gabbro; andesite through its wrapper |
| `mc_init_plane` | DDR2 / LPDDR2 init and mode-register shadow | pumice, granite |
| `mc_training_plane` | DDR2 / LPDDR2 training plane | pumice, granite |
| `mc_xddr3_training_plane` | DDR3 training plane | scoria, gabbro |
| `mc_training_shell` | The shell both training planes are built on | inside the two training planes |
| `mc_dfi_2p1_plane` | DFI 2.1 | pumice, granite |
| `mc_dfi_3p1_plane` | DFI 3.1 | scoria, gabbro |
| `mc_dfi_4p0_plane` | DFI 4.0 | andesite |
| `mc_ocelus_plane` | Observation | pumice, scoria, granite, gabbro |
| `mc_ras_plane` | Skeleton (doctrine 9) | none |

: Table 8.1: The planes in common-ip and who builds them (citations in Table 4.5)

## The shared leaf blocks, by owner

| Owner | Blocks |
|---|---|
| `mc_axi4_plane` | `mc_rec_wr_intake`, `mc_rec_rd_intake` (each with `mc_addr_mapper` and `mc_rec_page_split`), `mc_rec_wr_pad`, `mc_rd_return_ring`, `mc_rec_rd_return`; as options `mc_axi4_narrow_pack`, `mc_agg_wr` and `mc_agg_rd` with `mc_agg_cam` |
| `mc_store_cam` | `mc_rec_wr_cam`, `mc_rec_rd_cam`, `mc_bank_head_records` |
| `mc_store_bank_fifo` | `mc_bank_fifo_store` with `mc_bank_queue` |
| `mc_scheduler_plane` | `mc_cmd_arb_bank` with `mc_row_lane`, `mc_bank_timers` with `mc_bank_timer`, `mc_global_timers`, `mc_page_policy`, `mc_sched_blk_mask`, `mc_row_hit_track`, `mc_cmd_release`, `mc_xddr2_refresh_ctrl`, `mc_cmd_history_checker` (verification); `mc_cmd_arb_frfcfs` behind `SCHED_CORE`, selected by no controller |
| `mc_init_plane` | `mc_xddr2_init_sequencer`, `mc_xddr2_mode_register` |
| DDR3 cores (scoria, gabbro) | `mc_xddr3_init_sequencer`, `mc_xddr3_mode_register`, `mc_xddr3_refresh_ctrl` |
| training planes | `mc_lpddr2_zq_ctrl`, `mc_lpddr2_dq_cal` (`mc_training_plane`); `mc_xddr3_zq_ctrl`, `mc_xddr3_wrlvl_ifc` (`mc_xddr3_training_plane`) |
| DFI planes | `mc_dfi_cdc`, `mc_dfi_wr_serializer`, `mc_dfi_rd_aligner` (all three); `mc_dfi_cmd_path` with `mc_xddr2_cmd_formatter` (2.1); `mc_dfi_3p1_cmd_path` with `mc_xddr3_dfi_cmd_formatter` (3.1); `mc_dfi_4p0_cmd_path` (4.0) |
| observation | `mc_monlite` (inside `mc_ocelus_plane`); `mc_perf_counters` (pumice, granite, gabbro cores); `mc_age_perf_counters` (granite, gabbro cores) |

: Table 8.2: The shared leaf blocks and the block that instantiates each (read from the instantiations in `common-ip/rtl/macro/*.sv` and `common-ip/rtl/fub/*.sv` on 2026-12-28)

Each block is documented in its plane's chapter of the
[common MAS](../../common_mas/common_mas_index.md).

`mc_wr_intake`, `mc_rd_intake`, `mc_wr_splitter` and `mc_axi_burst_chopper`,
the blocks of the archived per-burst plane, were archived on 2026-12-28.
Open question: `mc_rd_return_ring_id` is reachable only through
`mc_rd_return_ring` with `PER_ID` 1, and the axi4-plane sets `PER_ID` 0
(`common-ip/rtl/macro/mc_axi4_plane.sv:623`). Whether it moves to
`fub/archive/` is not decided.

## What is archived

Under `common-ip/rtl/macro/archive/` and `common-ip/rtl/fub/archive/`, and
built by no controller (memory-controllers MC-062, MC-060):

| Archived | What it was |
|---|---|
| `mc_axi4_plane` (the per-burst version) | The former host plane of granite, gabbro, scoria and andesite |
| `mc_axi4_rec_plane` | The former record plane of pumice: its AXI4 half is now `mc_axi4_plane`, its store half `mc_store_cam` |
| `mc_storage_plane`, `mc_rd_cmd_cam`, `mc_wr_data_cam` | The pooled CAM store |
| `mc_xddr2_entry_store` | An earlier granite store |
| `mc_dir_fifo_store`, `mc_tagq_fifo_store`, `mc_rd_return_fifo` | Earlier budget-flavor stores; the budget form is now `mc_store_bank_fifo` with `NUM_QUEUES` above 0 |

: Table 8.3: The archived blocks

## The ownership rule

A design or a rule that no single controller owns lives at this level; a
controller's book references it and does not restate it. A block enters
common-ip by the two-customer rule (doctrine 11) and leaves by being
archived when no controller builds it.

## Documentation map

| Document | Owns |
|---|---|
| This book (`docs/family_has/`) | The plane stack, the record seam, the DFI naming, the doctrines, the line-up |
| [Common MAS](../../common_mas/common_mas_index.md) (`docs/common_mas/`, chapters in `docs/shared_mas/`) | The microarchitecture of every shared block |
| [Research class HAS](../../research_has/research_has_index.md), [perf-efficient class HAS](../../perf_efficient_has/perf_efficient_has_index.md) | The architecture of one flavor |
| Controller MAS books (`docs/<controller>_mas/`) | What one controller builds and sets |
| [01_mem_ctrl_pkg.md](../../../common-ip/docs/01_mem_ctrl_pkg.md) | The shared package design |
| [02_family_doctrine.md](../../../common-ip/docs/02_family_doctrine.md) | The original five doctrines |
| [03_dfi_boundary_lineage.md](../../../common-ip/docs/03_dfi_boundary_lineage.md) | The DFI clause-level lineage |
| [04_jedec_generation_deltas.md](../../../common-ip/docs/04_jedec_generation_deltas.md) | What changes between JEDEC generations |
| [mc_record_store.md](../../../common-ip/docs/mc_record_store.md), [mc_agg_cam.md](../../../common-ip/docs/mc_agg_cam.md) | Design notes for the record store and the aggregation CAM |
| [phy_cal_csr_contract.md](../../../common-ip/docs/phy_cal_csr_contract.md) | The training to PHY contract |

: Table 8.4: Documentation map

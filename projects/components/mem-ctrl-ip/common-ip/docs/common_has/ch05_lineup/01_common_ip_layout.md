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

common-ip holds what no single controller owns. The layout is the
architecture of Chapter 2 made into a directory tree.

```
common-ip/
├── rtl/
│   ├── includes/mc_common_pkg.sv      the family package: memtype enum,
│   │                                  shared types, opcode encodings,
│   │                                  pick-core and lookup-lane codes
│   ├── includes/mc_rec_pkg.sv         the record store's record types
│   ├── fub/                           the shared FUBs (54 today)
│   ├── macro/                         the planes (13 today)
│   └── filelists/                     .f files: one per FUB/plane + mc_common_all.f
├── dv/                                shared verification collateral (grows per campaign)
└── docs/                              family docs (this book, doctrine, lineage,
                                       knobs inventories, design notes, per-block MAS)
```

## The blocks (as of 2026-12-20)

The Phase-2 campaign (2026-10-10) extracted one package, eight planes and
seventeen FUBs. The two-customer rule has brought more in since; the tables
below are the tree as it stands.

**Packages.** `mc_common_pkg`: the family memtype enum (six members, one LP
bit + two-bit generation field; design owned by
[01_mem_ctrl_pkg.md](../../01_mem_ctrl_pkg.md)), shared timing-struct
inventory, shared opcodes, the head-record type `mc_head_rec_t`, the
pick-core codes (`MC_SCHED_*`), the lookup-lane codes (`MC_LU_*`) and the
record-lock facts (`MC_HX_*`). `mc_rec_pkg`: the record types of the record
store.

**Planes (macro/).**

| Plane | State | Customers |
|---|---|---|
| `mc_axi4_rec_plane` | the record store (MC-043; on granite from MC-045, 2026-12-15, until the 2026-12-18 revert) | pumice |
| `mc_axi4_plane` | the per-burst host plane | granite, gabbro, scoria, andesite |
| `mc_storage_plane` | the pooled / head-record CAM store | scoria, andesite |
| `mc_init_plane` | DDR2 / LPDDR2 init + mode-register shadow | pumice, granite |
| `mc_scheduler_plane` | the one scheduler plane | pumice, granite, gabbro, scoria; andesite through `andesite_scheduler_plane` |
| `mc_training_plane` | LPDDR2 ZQ / DQ calibration | pumice, granite |
| `mc_xddr3_training_plane` | DDR3 ZQCS + write leveling | gabbro, scoria |
| `mc_training_shell` | the maintenance-slot shell both training planes are built on | (inside the two training planes) |
| `mc_ras_plane` | skeleton per doctrine 9, instantiated nowhere | none yet; that is honest |
| `mc_dfi_2p1_plane` | DFI 2.1 | pumice, granite |
| `mc_dfi_3p1_plane` | DFI 3.1 | gabbro, scoria |
| `mc_dfi_4p0_plane` | DFI 4.0 | andesite |
| `mc_ocelus_plane` | Ocelus observability | pumice, granite, gabbro, scoria |

: The planes in common-ip and their customers

**Shared FUBs (fub/), by the plane or core that instantiates them.**

| Owner | FUBs |
|---|---|
| `mc_axi4_rec_plane` | `mc_rec_wr_intake`, `mc_rec_rd_intake`, `mc_rec_page_split`, `mc_rec_wr_cam`, `mc_rec_rd_cam`, `mc_rec_rd_return`, `mc_bank_head_records`, `mc_addr_mapper`; `mc_agg_wr`, `mc_agg_rd`, `mc_agg_cam` (the MC-044 aggregation CAM, built only with `AGG_DEPTH > 0`) |
| `mc_axi4_plane` | `mc_addr_mapper`, `mc_wr_splitter`, `mc_axi_burst_chopper`, `mc_wr_intake`, `mc_rd_intake`, `mc_rd_return_ring`, `mc_rd_return_ring_id`, `mc_axi4_narrow_pack` |
| `mc_storage_plane` | `mc_wr_data_cam`, `mc_rd_cmd_cam`, `mc_bank_head_records` |
| core-level stores (granite, gabbro) | `mc_bank_fifo_store` with `mc_bank_queue`; `mc_xddr2_entry_store` (with `mc_bank_head_records`, `STORE_BACKEND = 0`) |
| `mc_scheduler_plane` | `mc_bank_timer`, `mc_bank_timers`, `mc_global_timers`, `mc_cmd_arb_bank`, `mc_cmd_arb_frfcfs`, `mc_row_lane` (inside both pick cores), `mc_row_hit_track`, `mc_sched_blk_mask`, `mc_cmd_release`, `mc_page_policy`, `mc_xddr2_refresh_ctrl`, `mc_cmd_history_checker` (DV); `mc_xddr2_init_sequencer` and `mc_xddr2_mode_register` in its internal-init mode |
| `mc_init_plane` | `mc_xddr2_init_sequencer`, `mc_xddr2_mode_register` |
| DDR3 cores (gabbro, scoria) | `mc_xddr3_init_sequencer`, `mc_xddr3_mode_register`, `mc_xddr3_refresh_ctrl` |
| training planes | `mc_lpddr2_zq_ctrl`, `mc_lpddr2_dq_cal` (`mc_training_plane`); `mc_xddr3_zq_ctrl`, `mc_xddr3_wrlvl_ifc` (`mc_xddr3_training_plane`) |
| DFI planes | `mc_dfi_cdc`, `mc_dfi_wr_serializer`, `mc_dfi_rd_aligner` (all three); `mc_dfi_cmd_path` with `mc_xddr2_cmd_formatter` (2.1); `mc_dfi_3p1_cmd_path` with `mc_xddr3_dfi_cmd_formatter` (3.1); `mc_dfi_4p0_cmd_path` (4.0) |
| observability | `mc_monlite` (`mc_ocelus_plane`); `mc_perf_counters` (pumice, granite and gabbro cores, behind `*_PERF_CNT`) |

: The shared FUBs and the block that instantiates each

Each block is documented in its plane's
[common_mas](../../common_mas/common_mas_index.md) chapter; the knobs
inventories (`mc_*_knobs.md` beside this book) record the parameter surface
per block, and the design notes ([mc_record_store.md](../../mc_record_store.md),
[mc_agg_cam.md](../../mc_agg_cam.md)) record why the newer blocks are
shaped as they are.

## The ownership rule (restated so this book is self-sufficient)

A design or doctrine that no single controller owns lives at this level; a
controller's book references these documents and never restates them. A
block enters common-ip through the two-customer rule (doctrine 11, which
also records its one exception, the record store). A block
leaves only by obsolescence of all its customers.

## Documentation map

| Doc | Owns |
|---|---|
| this book (`common_has/`) | the plane-stack architecture, the seam, DFI naming, new doctrines |
| [common_mas/](../../common_mas/common_mas_index.md) | per-block microarchitecture of every block above |
| [01_mem_ctrl_pkg.md](../../01_mem_ctrl_pkg.md) | the shared package design |
| [02_family_doctrine.md](../../02_family_doctrine.md) | the original five doctrines |
| [03_dfi_boundary_lineage.md](../../03_dfi_boundary_lineage.md) | DFI clause-level lineage |
| [04_jedec_generation_deltas.md](../../04_jedec_generation_deltas.md) | JEDEC generation reuse argument |
| [mc_record_store.md](../../mc_record_store.md) | the record store design (MC-043, with MC-048 and MC-049) |
| [mc_agg_cam.md](../../mc_agg_cam.md) | the aggregation CAM design (MC-044) |
| `mc_*_knobs.md` | parameter/knob inventories (measured, dated) |
| [phy_cal_csr_contract.md](../../phy_cal_csr_contract.md) | the training↔PHY contract surface |

: Documentation map

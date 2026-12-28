# common-ip

Shared planes for the memory-controller family — the logic that was
previously duplicated across `pumice-*`/`scoria-*`/`andesite-*` now lives
here once.

**Eventually** (Phase 2 of the reorg, see
[the design spec](../../../../docs/superpowers/specs/2026-10-09-mem-ctrl-ip-reorg-design.md)):

- `mc_axi4_plane` — one parameterized source (`.MEMTYPE`, geometry knobs)
- `mc_dfi_2p1_plane` / `mc_dfi_3p0_plane` — per-DFI-revision planes
- `mc_scheduler_plane` — policy-parameterized (FR-FCFS default)
- `mc_training_plane` — training control plane (PHY mechanism stays behind
  a documented CSR contract)
- storage — CAMs/SRAMs as a pipeline drop-in (it landed as
  `mc_storage_plane`, archived 2026-12-27; today the two storage-planes
  `mc_store_cam` and `mc_store_bank_fifo`)

**Today** (2026-12-27; the extraction landed 2026-10-10): `rtl/` holds
the packages (`mc_common_pkg`, `mc_rec_pkg`), the planes in `rtl/macro/`
and the shared FUBs in `rtl/fub/`, each with a filelist. Every controller
core (granite, gabbro, pumice, scoria, andesite) builds ONE axi4-plane,
`mc_axi4_plane`, which hands records to one of the two storage-planes:
`mc_store_cam` (pumice, scoria, andesite) or `mc_store_bank_fifo`
(granite, gabbro; `NUM_QUEUES`, around `mc_bank_fifo_store`), then
`mc_scheduler_plane` with the BANK_PICK core. The read return is a
parameter of the axi4-plane: `RD_RETURN_RING` 1 = `mc_rd_return_ring`
(granite, gabbro), 0 = the issue-order FIFO (pumice, scoria, andesite).
The other planes are `mc_init_plane`, `mc_training_plane`,
`mc_xddr3_training_plane`, `mc_ras_plane`, `mc_ocelus_plane`,
`mc_dfi_2p1_plane`, `mc_dfi_3p1_plane` and `mc_dfi_4p0_plane`. Archived
under `rtl/*/archive/` and built by no controller: `mc_storage_plane`,
`mc_axi4_rec_plane`, the per-burst axi4 plane, the per-burst CAMs,
`mc_dir_fifo_store`, `mc_tagq_fifo_store`, `mc_rd_return_fifo` and
`mc_xddr2_entry_store` (memory-controllers MC-060, MC-062). The architecture is specified in
[docs/common_has/](../docs/family_has/family_has_index.md) and the per-block
microarchitecture in [docs/common_mas/](../docs/common_mas/common_mas_index.md)
— read those first.

Boundary rule: a block moves here only when it has **two live customers**
at extraction time — speculative one-customer abstractions stay in the
research controllers.

## Further reading

The maintainer's calibre library holds the books this architecture is built
against; the subset closest to the common planes:

- *Cache and Memory Hierarchy Design* — Steven A. Przybylski (Morgan
  Kaufmann). What the schedulable-entry view and the pick machinery are for.
- *Principles and Practices of Interconnection Networks* — Dally & Towles.
  Ordering and flow control — the descriptor seam's return path is its own
  chapter in here in spirit.
- *Error Correction Coding* — Todd K. Moon. The theory the `mc_ras_plane`
  transform pair will draw on when its first feature lands.
- *Computer Architecture: A Quantitative Approach* — Hennessy & Patterson.
  The source of the measured-number-beside-the-claim habit the family's
  books follow.
- *Python for RTL Verification* — Ray Salemi. The cocotb discipline the
  shared DV collateral follows.

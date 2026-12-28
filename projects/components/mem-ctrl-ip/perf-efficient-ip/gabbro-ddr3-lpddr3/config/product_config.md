# gabbro product configuration

The chosen configuration for the gabbro SKU — the single source of truth
for "what makes this SKU this SKU". Filled at build time; every row that is
not yet decided stays `TBD` rather than guessing.

Status: scaffolded 2026-10-11; built and board-run on the Genesys2 since
2026-12-03. The plane selection below is synced to `rtl/top/gabbro_core.sv`
(2026-12-20; the axi4-plane and storage rows again on 2026-12-27, memory-controllers MC-062).

## Plane selection

| Common plane | Configuration for gabbro |
|---|---|
| `mc_axi4_plane` | The single axi4-plane every controller builds (record intakes, write padder), with the AR-order return ring (`RD_RETURN_RING = 1`, `mc_rd_return_ring`), as granite. It builds no combining, no snarf and no shared address mapper (`STORE_MERGE_EN`, `HAS_SNARF`, `SHARED_ADDR_MAP` must be 0). The Micro Architect ruled on 2026-12-20 that gabbro stays on the ring return and the per-bank FIFO store (memory-controllers MC-046, the move to the record store, not taken); granite, which ran on the record store from 2026-12-15 (MC-045), was reverted to the same pair on 2026-12-18 |
| `mc_store_bank_fifo` | The per-bank FIFO storage-plane (`STORE_BACKEND = 1`, the only backend built): record expanders, one queue entry per DRAM burst, in front of `mc_bank_fifo_store`; `STORE_QUEUES` is its `NUM_QUEUES` (0 = one queue per bank and direction). `STORE_BACKEND = 0` (`mc_xddr2_entry_store` + `mc_bank_head_records`) is archived and an elaboration error, as is the former `mc_storage_plane` |
| `mc_scheduler_plane` | BANK_PICK core, external init and refresh (`HAS_ZQ = 1`); DDR3 init through `mc_xddr3_init_sequencer` + `mc_xddr3_mode_register`, and the elastic DDR3 refresh `mc_xddr3_refresh_ctrl` outside the plane, wired as `scoria_core` wires them |
| `mc_training_plane` | Through `mc_xddr3_training_plane` (ZQCS scheduling + write leveling) |
| `mc_ras_plane` | **Absent** in `gabbro_core` today. ECC remains a candidate, doctrine-9 gated (params select the feature set; no area for unused features) |
| `mc_dfi_3p1_plane` | Full — 2p1 pipeline + v3.1 generation surface (command dfi_3p1, leveling handshake) |

Never-omitted check (ch5.2): store (the storage-plane above),
write-data staging, CDC (in the DFI plane), maintenance request/grant — all
present. `mc_ocelus_plane` (port monitors + events) is built behind
`HAS_MON` (default 0). The plane list is `gabbro_core.sv`'s header.

## Parameters / knobs

In `rtl/includes/gabbro_pkg.sv`: 100 MHz controller clock / 400 MHz DRAM
CK (DDR3-800; `GABBRO_ACLK_MHZ`, `GABBRO_DFI_MHZ`), `GABBRO_SEAM_N = 16`
entries per direction, `GABBRO_DIR_BATCH_MAX = 255`, DRAM BL8, and the
store and release knobs. The scheduler settings live in
`rtl/includes/gabbro_sched_cfg.svh` (`CFG_*`) since 2026-12-28 and equal
granite's, the close-page sibling hold included; the one declared
difference is `CFG_RESTART_QUIESCE` 1 (a DDR3 restart drops RESET#). Timer CSRs are
frequency-bound (see the common HAS frequency warning); their resets are
the 100 MHz point below.

## CSR baseline

`regs/gabbro_csr.rdl` (generated into `regs/generated/` by
`bin/peakrdl_generate.py ... -o regs/generated --no-html`; register reference
`regs/generated/docs/gabbro_csr.md`). granite's map narrowed to gabbro_core's
ports plus scoria's DDR3 registers (`INIT_TIMING2`, `ZQ_*`, `WRLVL_*`,
`REF_CTRL` elastic fields, refresh counters); resets are the Genesys2 point
(100 MHz controller, 400 MHz CK, DDR3-800, 2 x MT41J256M16), each also safe
at the 80 MHz build. The rdl header lists every register dropped
and the addressing rule. Consumed by `rtl/top/gabbro_top_geared.sv`.

## Board

Genesys2 (Kintex-7, DDR3): `projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/`.
Board point 100 MHz controller / 400 MHz CK (DDR3-800) since 2026-12-03,
with the 80 MHz build kept selectable (`SYS_CLK_HZ=80000000`).

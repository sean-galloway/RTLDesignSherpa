# gabbro product configuration

The chosen configuration for the gabbro SKU — the single source of truth
for "what makes this SKU this SKU". Filled at build time; every row that is
not yet decided stays `TBD` rather than guessing.

Status: scaffolded 2026-10-11; the plane selection below is synced to
`rtl/top/gabbro_core.sv` (2026-12-17). Rows still marked TBD are open.

## Plane selection

| Common plane | Configuration for gabbro |
|---|---|
| `mc_axi4_plane` | Host AXI plane (intakes + AR-order return ring), as granite before MC-045 (granite has since moved to the record store, `mc_axi4_rec_plane`) |
| `mc_storage_plane` | **Absent.** `gabbro_core` builds a storage backend in its place, chosen by `STORE_BACKEND`: 1 (default) = `mc_bank_fifo_store`, the per-bank FIFO store; 0 = `mc_xddr2_entry_store` + `mc_bank_head_records` |
| `mc_scheduler_plane` | BANK_PICK core, external init and refresh (`HAS_ZQ = 1`); DDR3 init through `mc_xddr3_init_sequencer` + `mc_xddr3_mode_register`, and the elastic DDR3 refresh `mc_xddr3_refresh_ctrl` outside the plane, wired as `scoria_core` wires them |
| `mc_training_plane` | Through `mc_xddr3_training_plane` (ZQCS scheduling + write leveling) |
| `mc_ras_plane` | **Absent** in `gabbro_core` today. ECC remains a candidate, doctrine-9 gated (params select the feature set; no area for unused features) |
| `mc_dfi_3p1_plane` | Full — 2p1 pipeline + v3.1 generation surface (command dfi_3p1, leveling handshake) |

Never-omitted check (ch5.2): entry store (the storage backend above),
write-data staging, CDC (in the DFI plane), maintenance request/grant — all
present. `mc_ocelus_plane` (port monitors + events) is built behind
`HAS_MON` (default 0). The plane list is `gabbro_core.sv`'s header.

## Parameters / knobs

TBD at build: frequencies, burst profile, pool depths, timer CSRs
(frequency-bound; see the common HAS frequency warning).

## CSR baseline

`regs/gabbro_csr.rdl` (generated into `regs/generated/` by
`bin/peakrdl_generate.py ... -o regs/generated --no-html`; register reference
`regs/generated/docs/gabbro_csr.md`). granite's map narrowed to gabbro_core's
ports plus scoria's DDR3 registers (`INIT_TIMING2`, `ZQ_*`, `WRLVL_*`,
`REF_CTRL` elastic fields, refresh counters); resets are the Genesys2 point
(80 MHz, MT41J256M16, DDR3-640). The rdl header lists every register dropped
and the addressing rule. Consumed by `rtl/top/gabbro_top_geared.sv`.

## Board

TBD: Micro Architect's Kintex-7 board (planned, shared with the LPDDR2/3/4 bring-up
plan); constraint source and PHY part committed at build.

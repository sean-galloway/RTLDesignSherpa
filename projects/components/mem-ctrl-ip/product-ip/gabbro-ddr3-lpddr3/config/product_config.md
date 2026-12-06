# gabbro product configuration

The chosen configuration for the gabbro SKU — the single source of truth
for "what makes this SKU this SKU". Filled at build time; every row that is
not yet decided stays `TBD` rather than guessing.

Status: **scaffold** (2026-10-11) — no values committed yet.

## Plane selection

| Common plane | Configuration for gabbro |
|---|---|
| `mc_axi4_plane` | TBD |
| `mc_storage_plane` | Full (v3 benefits from reordering; no lite default) |
| `mc_scheduler_plane` | TBD; refresh base = scoria-proven **elastic refresh (v3)** once converged into the common plane |
| `mc_training_plane` | DDR3/LPDDR3 client set — TBD |
| `mc_ras_plane` | Per SKU need — ECC candidate, doctrine-9 gated (params select the feature set; no area for unused features) |
| `mc_dfi_3p1_plane` | Full — 2p1 pipeline + v3.1 generation surface (command dfi_3p1, leveling handshake) |

Never-omitted check (ch5.2): entry store, write-data staging, CDC,
maintenance request/grant — all present in the full configuration above.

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

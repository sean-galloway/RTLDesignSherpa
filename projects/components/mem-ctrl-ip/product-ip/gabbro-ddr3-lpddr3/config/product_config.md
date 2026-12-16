# gabbro product configuration

The chosen configuration for the gabbro SKU — the single source of truth
for "what makes this SKU this SKU". Filled at build time; every row that is
not yet decided stays `TBD` rather than guessing.

Status: **scaffold** (2026-10-11) — no values committed yet.

## Plane selection

| Common plane | Configuration for gabbro |
|---|---|
| `mc_axi4_rec_plane` | **The record store** (memory-controllers MC-046, 2026-12-16; the plane pumice proved in MC-043, granite took in MC-045): one CAM record per page chunk of an AR / AW, 16 records per direction (`GABBRO_SEAM_N`), 16 write-data burst slots, exact per-bank head records with the row-hit lookup lane, the read return a FIFO in issue order (R interleaves ids), one B per AW in AW order per id. `mc_axi4_narrow_pack` (NARROW_EN, the board build) in front of it in its per-id R form (`R_PER_ID`), since the half-burst host traffic is narrow on the 32-byte word. Replaced `mc_axi4_plane` + `mc_bank_fifo_store` outright; the retired parameters stay on the list and refuse any non-SKU value at elaboration. |
| `mc_storage_plane` | ABSENT (the record store holds the records) |
| `mc_scheduler_plane` | BANK_PICK on the record store (granite's record configuration: `REC_LOCK`, `HEAD_EXACT`, the MC-037 streak cap, the adaptive direction switch `DIR_ADAPT`, no direction batch cap), external init and refresh (`mc_xddr3_init_sequencer`, the elastic `mc_xddr3_refresh_ctrl`), the quiescing runtime restart, the ZQ port, the row lane |
| `mc_training_plane` | DDR3/LPDDR3 client set — TBD |
| `mc_ras_plane` | Per SKU need — ECC candidate, doctrine-9 gated (params select the feature set; no area for unused features) |
| `mc_dfi_3p1_plane` | Full — 2p1 pipeline + v3.1 generation surface (command dfi_3p1, leveling handshake) |

Never-omitted check (ch5.2): entry store (the record CAMs), write-data
staging (the record store's write-data pool), CDC, maintenance request/grant
— all present in the configuration above.

## Parameters / knobs

TBD at build: frequencies, burst profile, pool depths, timer CSRs
(frequency-bound; see the common HAS frequency warning).

## CSR baseline

`regs/gabbro_csr.rdl` (generated into `regs/generated/` by
`bin/peakrdl_generate.py ... -o regs/generated --no-html`; register reference
`regs/generated/docs/gabbro_csr.md`). granite's map narrowed to gabbro_core's
ports plus scoria's DDR3 registers (`INIT_TIMING2`, `ZQ_*`, `WRLVL_*`,
`REF_CTRL` elastic fields, refresh counters) and, since the record store
(MC-046), pumice's `SCHED_FAIR_CFG` / `SCHED_DIR_ADAPT` / `SCHED_DIR_STARVE` at
pumice's addresses and resets; resets are the Genesys2 point
(80 MHz, MT41J256M16, DDR3-640). The rdl header lists every register dropped
and the addressing rule. Consumed by `rtl/top/gabbro_top_geared.sv`.

## Board

TBD: Micro Architect's Kintex-7 board (planned, shared with the LPDDR2/3/4 bring-up
plan); constraint source and PHY part committed at build.

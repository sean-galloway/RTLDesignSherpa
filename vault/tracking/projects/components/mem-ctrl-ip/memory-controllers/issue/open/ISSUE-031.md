# ISSUE-031: scoria on the single axi4-plane and mc_store_cam: 33 of 189 board cells slower than the 2026-12-06 pass

**Priority:** P2
**Status:** open, not root-caused
**Owner:** TBD
**Filed:** 2026-12-27 (MC-060, scoria port; board pass `sku100axi1`)

## Observed

Genesys2, 100 MHz, 189 cells, all clean, 0 mismatched. Old = `sku100hr`
(2026-12-06, BANK_PICK on the head-record CAM store, 16 entries); new =
`sku100axi1` (2026-12-27, `mc_axi4_plane` + `mc_store_cam`).

Means: total 2,557.0 to 2,934.8 MB/s; read latency mean 105.8 to 171.3
cycles, worst 156.5 to 215.4. 62 cells rose 2 percent or more, 33 fell.

The 33 fallers, in three groups:

| Group | Cells | Example | Old MB/s | New MB/s |
|---|---|---|---|---|
| column-major under `defaults` / `open_page` / `bank_interleave` | 15 | `concurrent/open_page/col_major_bl8` | 1,662.9 | 1,050.3 |
| | | `multigen/open_page/col_major_bl8` | 1,731.4 | 1,210.0 |
| | | `every/bank_interleave/col_major_bl8` | 4,629.4 | 4,069.7 |
| single-burst `half_*` under `close_page` | 16 | typical cell | 315.4 | 288.7 |
| `windows/defaults` | 2 | `mixed_bl8` | 2,051.4 | 1,417.3 |

`concurrent/open_page/col_major_bl8` read latency mean went 169.8 to 1,036.4
cycles.

Per-cell data:
`projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/results/csv/char_scoria_board_axi1_old_vs_new_2026-12-27.csv`.

## Not done

- No root cause. No simulation reproduction of a falling cell.
- No board A/B of the knobs that changed with the port: the knob-latch
  resets (scoria 0, pumice 1), `REC_FAIR_AGE` = 2048, the adaptive
  direction switch now on constants.
- No Ramulator2 run for the port.

## Ruled out

The streak cap (MC-037) on the `multigen` traffic shape: in simulation at
cap 16 the core runs about 955 columns per 1,000 cycles and no fairness batch
ends on the escape (top-suite cells `multigen_row_major`,
`multigen_incremental`). A "collapse" seen earlier that day came from the
2026-12-06 bitstream programmed by mistake and does not apply.

## 2026-12-28: three knob resets explain 29 of the 33

Model first (Ramulator2 pumice model, DDR2 at 75 MHz, 112 cells over the four
board presets), the three settings scoria reset to 0 and pumice builds at 1:
mean total 954.5 MB/s with all on; 948.4 with `ap_drain_armed` off, 907.7
with `ap_sibling_hold` off, 950.5 with `row_fire_stale` off, 861.4 with all
three off. No DDR3 model exists; this priced direction, not magnitude.
Data: `projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/ddr2-characterization/char_results/csv/model_mc060_research_knobs_pumice75_2026-12-28.csv`.

Board, register A/B on the 2026-12-27 bitstream (sha `35a295f18d423601`),
189 cells clean in every pass, mean total MB/s and read latency mean:

| Pass | Total | Latency | Up | Down |
|---|---|---|---|---|
| baseline | 2,934.7 | 171.3 | | |
| baseline repeated | 2,936.4 | 171.2 | 2 | 0 |
| `bank_ap_drain_armed` 1 | 2,964.9 | 168.7 | 12 | 0 |
| `bank_ap_sibling_hold` 1 | 3,504.1 | 147.1 | 54 | 0 |
| `bank_row_fire_stale` 1 | 2,991.1 | 157.6 | 66 | 1 |
| all three 1 | 3,571.8 | 134.9 | 79 | 0 |
| all three 1, `bank_rd_prio` 1 | 3,570.0 | 140.4 | 79 | 1 |

Change made: the three `SCHED_KNOBS` fields reset to 1 (`scoria_csr.rdl`,
regenerated; `scoria_core.sv:1124-1126`; the core test bench defaults).
scoria top suite 13 passed, 11 skipped; lint 0 errors. Rebuilt bitstream
(sha `48fdd36fa5992276`, WNS +0.678, WHS +0.036), board pass at reset
values `sku100conv`: 189 clean, mean total 3,571.9 MB/s, latency 134.9;
against the 2026-12-06 pass 2,557.0 to 3,571.9, 104 up, 4 down.

Still below the 2026-12-06 pass: `concurrent` and `multigen`
`col_major_bl8` under `defaults` and `open_page` (1,423.7 and 1,391.9 MB/s
against 1,554.6 to 1,731.4; read latency about 513 cycles against 127 to
180). `bank_rd_prio` 1 lifts them to 1,680.4 and 1,741.2 but lowers
`windows/*/mixed_bl8` (4,305.3 to 3,622.6) and is left at reset 0, to rule.
Not tried: `FAST_REARM_SPAN` (0 on scoria, 1 on pumice; build parameter, no
register), `NUM_ENTRIES` 8 against 16, `REC_FAIR_AGE`.

Data: `projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/results/csv/char_scoria_board_knobs_ab_2026-12-28.csv`,
`char_scoria_board_converged_old_vs_new_2026-12-28.csv`.

## Next

Root-cause the read latency of the four remaining cells in the scoria rig
simulation; rule on `bank_rd_prio`; price `FAST_REARM_SPAN` on the board.

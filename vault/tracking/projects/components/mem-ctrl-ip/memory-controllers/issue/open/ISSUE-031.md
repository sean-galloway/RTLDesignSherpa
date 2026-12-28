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

## Next

Reproduce `concurrent/open_page/col_major_bl8` in the scoria rig simulation
on both trees, bucket the lost cycles, then A/B the three knob groups above
on the board.

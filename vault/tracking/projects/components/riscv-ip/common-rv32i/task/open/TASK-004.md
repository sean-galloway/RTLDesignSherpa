# TASK-004: move peregrine's machine-mode, bus, predictor and I$ blocks into common-rv32i so peregrine and gyrfalcon share one source

**Priority:** P2
**Status:** open (filed 2026-11-29)
**Owner:** Claude (owner, 2026-11-29: "can the reused parts be stored in the common area?", then "follow your recommendations")

## What

gyrfalcon PRD G16 (DECIDED 2026-11-29): the blocks gyrfalcon reuses from
peregrine move to `common-rv32i/rtl/fub/`, renamed off the `peregrine_`
prefix, and both cores instantiate them. The P11 precedent: one shared
source behind parameters, not copies.

| peregrine block | Change in the move |
|---|---|
| `peregrine_mdu` | none (no package import) |
| `peregrine_clint` | none |
| `peregrine_axi4_arb` | none |
| `peregrine_uc_axi` | none |
| `peregrine_csr` | CSR addresses and trap codes split out of `peregrine_pkg` into a common package; `A_EXT` parameter sets `misa.A` (default 0) |
| `peregrine_bpred` | `FETCH_W` parameter (default 1 = today's logic; 2 = gyrfalcon's fetch pair, PRD G12) |
| `peregrine_icache` | `FETCH_W` parameter (default 1 = today's logic; 2 = an 8-byte fetch pair) |

Names: settle the new prefix in the first step (`rv32_*` proposed, since
`rv32i_*` would misname M-mode and bus blocks).

Everything that points at the old names moves with them: filelists and
their `bin/filelists.toml` entries, peregrine's unit tests and testplans,
`formal/peregrine/mdu_ref` and the riscv-formal Makefile, and the
peregrine MAS chapters that name the modules. The peregrine books stay at
v0.1 (no bump); a book that names a module is rebuilt at its revision.

## Gate

peregrine unchanged, measured:
- `make clean-all && make run-all-full-parallel` in peregrine: FULL pass
  count equal to before the move;
- riscv-formal 52/52 on both `MUL_DSP` builds; core_props, top_props and
  `mdu_ref` PASS;
- OOC at 13.333 ns (75 MHz floor, P14) with 0.2 ns uncertainty: meets on
  both `MUL_DSP` builds, LUT/FF within noise of the pre-move run;
- `peregrine_top`'s port list unchanged, so hive's glue is untouched;
- the new `FETCH_W=2` paths get unit tests of their own; `FETCH_W=1` is
  proven by the peregrine numbers above.

Then gyrfalcon-rv32ima TASK-001 builds on the shared blocks.

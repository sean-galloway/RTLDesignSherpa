# TASK-004: move peregrine's machine-mode, bus, predictor and I$ blocks into common-rv32i so peregrine and gyrfalcon share one source

**Priority:** P2
**Status:** closed (filed and closed 2026-11-29)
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

## As built

- Prefix `rv32_*`. `common-rv32i/rtl/fub/rv32_{csr,mdu,bpred,icache,clint,uc_axi,axi4_arb}.sv`
  (git mv, history kept), filelists under `common-rv32i/rtl/filelists/fub/`,
  all in `rv32i_common_all.f`. Instance names inside peregrine unchanged.
- `rv32_csr_pkg` (`rtl/includes/`) holds the `MCAUSE_*` and `CSR_*`
  constants, removed from `peregrine_pkg`; `rv32_csr` imports it and gains
  `A_EXT` (`misa.A`, default 0).
- `rv32_bpred` `FETCH_W` (1 or 2): a second read port per table; slot i
  looks up `{pc[31:3], i, 2'b00}`; `pred_taken` / `pred_target` are
  `[FETCH_W-1:0]`; one update port.
- `rv32_icache` `FETCH_W` (1, or 2 with `AXI_DW=64`): `fetch_rdata` is the
  8-byte pair, the beat itself.
- mdu, clint, axi4_arb and uc_axi: 0 non-comment lines differ from HEAD
  modulo the rename.
- Unit tests stay in peregrine `dv/`, renamed `test_rv32_*` (a second
  `tbclasses` package in common-rv32i would collide with peregrine's, and
  keeping them in place keeps the cell counts comparable). bpred adds a
  `(BP_EN=1, FETCH_W=2)` cell, icache runs `FETCH_W` in {1, 2}.
- Everything naming the old modules moved: peregrine filelists and
  `bin/filelists.toml`, `formal/peregrine/mdu_ref` and the riscv-formal
  harness comments, `bin/apps/core_drills` (pack cite and the regenerated
  `bpred_streams.js` fixture), the peregrine HAS / MAS / SIMPLIFIED_RV32IM
  books (rebuilt at v0.1; `gen_port_tables.py` reads the common paths and
  multi-dimension packed ports; five .dot labels fixed and re-rendered).

## Results

Baseline is a `git archive` snapshot of HEAD before the move.

| Gate | Before | After |
|---|---|---|
| peregrine FULL, from clean | 101/101 | 107/107, 0 reruns (101 + 6 `FETCH_W=2` cells) |
| OOC 13.333 ns, 0.2 ns unc., `MUL_DSP=0` | WNS +0.273, 5061 LUT / 3065 FF / 9 BRAM36 / 958 LUTRAM | identical |
| OOC, `MUL_DSP=1` | WNS +0.466, 5076 LUT / 3065 FF | identical |
| riscv-formal `checks` / `checks_dsp` | 52/52, 52/52 | 52/52, 52/52 |
| core_props, top_props (prove + cover) | PASS | PASS |
| `mdu_ref` covers | PASS | PASS |
| `mdu_ref` div / divu / rem / remu | PASS | PASS (2056 / 1579 / 2029 / 2499 s) |
| `mdu_ref` mul / mulhu | PASS (2592 / 2952 s) | PASS (4016 / 5166 s, run alone on a load-82 host) |
| `mdu_ref` mulh / mulhsu | capped (step 38 / 37, peregrine TASK-001 stage 5) | capped (step 37 / 37, 50 min cap) -- the known limit, unchanged |
| lint, all warnings with names normalized | 179 | 179, identical |

- `peregrine_top` port list unchanged (hive untouched).
- common-rv32i 12/12, kestrel 66/66, merlin 66/66; registry, links,
  task-ID checks and core_drills node tests (1650) pass.
- Mutants: swapping the two slots in each `FETCH_W=2` path (bpred lookup,
  icache pair) is caught by that block's fw2 cell and by nothing else.
- The FULL run found peregrine BUG-001 (a test defect, reproduced on the
  pre-move tree with the same seed), fixed in fa469c8dd.
- `mdu_ref` runs from one directory in parallel collide on sby's sqlite
  status db; each op needs its own directory.

# TASK-046: restore complete RAPIDS regression and lint dispatch

**Status:** OPEN
**Priority:** P1
**Found by:** 2026-12-31 DMA-IP correctness audit

## Defect/work item

- Root `test_environments.toml:110` lists only `fub fub_beats macro macro_beats top_beats`, omitting byte `top`, `fub_g`, `macro_g`, `top_g`, and `models`. The component-local Makefile includes all nine cocotb areas, so global aggregation is the gap for those. The configured `coverage-full-report` target is nonexistent in all nine areas (`make -n` exits 2).
- `dv/tests/models/test_tile_intake_model.py` has 32 passing cells but no Makefile and is not in the local `AREAS` list. The audit ran it through an external standard `make/tests.mk` harness.
- `rtl/filelists/rapids_all.f` reaches 60 of 81 RAPIDS-owned module files. Missing are 21 firmware, CXS and fixed-channel wrapper files, including `scheduler_g`, `scheduler_g_base_fifo`, `rapids_seq_g`, `rapids_g_reg_arb`, both CXS planes, and generated g/16-channel/CXS tops. Standard lint passes without these variants.

## Completion evidence

Local and global regression reports enumerate all cocotb areas and the pure-Python model suite. The model has a permanent standard Makefile/dispatch entry. Lint covers every owned variant through the master or explicit targeted closures.

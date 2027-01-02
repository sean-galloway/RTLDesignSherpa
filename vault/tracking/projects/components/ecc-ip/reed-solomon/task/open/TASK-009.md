# TASK-009: Integrate ECC into standard lint, regression, and coverage flows

**Priority:** P1
**Status:** open
**Owner:** TBD
**Found:** 2026-12-31, ecc-ip audit continuation

## Evidence

`reed_solomon_all.f` claims to cover every RS module but omits `rs_beat_packer`, both AXI engines, all four AXIS/AXI4 tops, and `rs_pkg`. Seven implementation modules therefore miss normal lint. The generic read-engine lint target falls back to this core-only master and reports that `rs_axi4_read_engine` is missing; direct lint through `rs_axi4_engines.f` passes both engines.

`projects/components/Makefile` includes RS but not BCH. `test_environments.toml` includes neither codec. Standard `COVERAGE=1` has no ECC compile/aggregation hook: RS has no area conftest, BCH's conftest only wires imports/logging, and only one test references coverage. The audit needed an off-tree pytest plugin to obtain FULL coverage.

## Definition of done

Make the RS master filelist complete and route every implementation top through a valid lint closure. Register BCH in component regression/lint/clean dispatch and both codecs in global test-environment aggregation. Add standard per-area coverage instrumentation and aggregation so `COVERAGE=1` works without an audit plugin. Run clean component and global dispatch checks and archive nonzero coverage reports.

Evidence: `reports/ecc-ip-audit/2026-12-31/final-audit-report.md` and its lint/coverage logs.

# TASK-001: Preserve per-test logs for every lattice regression case

**Priority:** P3
**Status:** open
**Owner:** TBD

## Intent

Make every lattice APB crossbar simulation emit a durable per-test log with its actual simulator seed and testcase name, so failures can be replayed without relying on aggregate pytest output.

## Observed gap

The stock lattice regression passed GATE 11, FUNC 22, and FULL 33 cases, and all 22 raw FUNC `coverage.dat` inputs were preserved. Only `pytest_apbx_xbar.log` exists in each preserved level log directory; no per-test simulation log exists. FUNC therefore has 22 unique raw simulation directories but zero corresponding per-test logs.

This is a DV observability gap, not missing test execution or a product failure. The wrappers show two forms of the problem: `test_apbx_xbar_1to1.py:298-321` constructs `log_path` but deliberately leaves `LOG_PATH` unset because the TB uses `dut._log`; `test_apbx_xbar_2to2_mixed.py:318-342` passes `LOG_PATH`, yet no corresponding log survived. The other variants must be checked individually rather than assuming one wrapper pattern explains all missing files.

## Work items

1. Diagnose log emission for all seven lattice test files, including wrappers that pass `LOG_PATH` and those that omit it.
2. Emit unique nonempty gate/func/full logs with the actual simulator seed and testcase name.
3. Add a post-regression inventory check that requires one per-test log for every collected simulation case.

## Done when

The per-test log inventory matches GATE 11, FUNC 22, and FULL 33 collected cases, with focused seed replay available for every case and no aggregate-only simulation.

## Evidence

- `reports/fabric-gen-ip-audit/2027-01-01/regressions/lattice-log-preservation.log`
- `reports/fabric-gen-ip-audit/2027-01-01/regressions/{gate,func,full}-lattice.log`
- Raw FUNC build names under `reports/fabric-gen-ip-audit/2027-01-01/coverage/lattice/per-test-dat/`
- Related Delta observability gap: delta DELTA-015

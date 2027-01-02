# ISSUE-001: Compute-engine suites are omitted from global verification dispatch

**Priority:** P1
**Status:** open -- 2026-12-31
**Owner:** TBD

## Anomaly

ALU-INFER, cell, and HIVE have working local GATE/FUNC/FULL Makefiles, but `projects/components/Makefile:31-44` omits all three from `COMPONENTS`; its HIVE comment incorrectly says no DV Makefile exists. `test_environments.toml` has no compute-engine environment. `formal/Makefile` and `bin/cov_utils/unified_coverage_report.py` have no compute-engine entries either.

## Impact

Component/global test, lint, clean, result aggregation, coverage, and formal targets can report green without executing any compute-engine suite. The root `Makefile:293-302` has only a legacy HIVE target that calls default FUNC and masks failure with `|| true`.

## Evidence

Fresh local regression logs under `reports/compute-eng-ip-audit/2026-12-31/logs/` demonstrate the suites that global dispatch omits. Add ALU-INFER, cell, and HIVE to the component and environment dispatch tables, result aggregation, coverage, and lint paths. Add explicit formal entries when dedicated proof units exist; none exists today. Found by the compute-eng-ip audit.

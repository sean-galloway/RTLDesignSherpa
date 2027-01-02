# TASK-013: Add an ECC-specific Verilator resource policy

**Priority:** P1
**Status:** open
**Owner:** TBD
**Found:** 2026-12-31, ecc-ip audit continuation

## Evidence

Kernel logs show global OOM kills in the launching terminal cgroup. One failed run had 24 large OSS CAD Suite loader processes holding 179.37 GiB before other workload memory. Controlled builds identified `verilator_bin` as the peak executable: the serial BCH AXI4-loop m=13/n=4224/t=8/B=32 build reached 48.10 GiB, with a 48.36 GiB process tree.

Generic `make/tests.mk` assumes 2 GiB per worker and can launch 48 workers. That policy can multiply ECC elaboration beyond the 188 GiB host capacity. Serial BCH GATE/FUNC passed, but unrestricted parallel ECC regressions remain capable of killing the terminal.

## Definition of done

Add an ECC-specific worker/resource policy that identifies flash-class profiles, serializes heavy elaborations, bounds aggregate memory for parallel jobs, and fails with a clear resource message instead of invoking the OOM killer. Verify the policy from clean GATE/FUNC/FULL runs and record peak process/tree memory. Preserve a replay for the former terminal-kill configuration.

Evidence: `reports/ecc-ip-audit/2026-12-31/logs/oom-summary.json`, `bch-gate-serial-memory.json`, and `bch-func-serial-memory.json`.

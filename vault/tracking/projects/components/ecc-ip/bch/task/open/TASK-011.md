# TASK-011: Add BCH mid-block reset and recovery tests

**Priority:** P2
**Status:** open
**Owner:** TBD
**Found:** 2026-12-31, focused ecc-ip audit

## Evidence

BCH TBs assert and deassert reset only in `setup_clocks_and_reset`. No scenario resets a stateful encoder/decoder during receive, solve, Chien, re-check, release, AXI streaming, or a memory-to-memory job. Existing framing tests do not prove recovery from asynchronous state abandonment.

## Definition of done

Add directed mid-block reset cases for the encoder and decoder cores, AXIS wrappers, and AXI engines/jobs. Require no stale valid/status/frame error after reset, clean acceptance and correction of a following block, no spurious AXI request after job abandonment, and deterministic replay. Run clean BCH gate/func/FULL regressions.

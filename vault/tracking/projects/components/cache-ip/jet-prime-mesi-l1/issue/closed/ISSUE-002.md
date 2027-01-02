# ISSUE-002: Twelve jet-prime FULL core cells fail WB/order and soak checks

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, cache-ip FULL regression

## Expected

Every jet-prime FULL geometry and replacement policy passes its write-back and coherence lockstep checks, including the long OracleLockstepSoak. Gate and func are green; FULL must remain 100% reliable.

## Observed

Clean FULL with coverage finished **149 passed, 12 failed** (161 cells), with 36 deterministic reruns in 45m10s:

- `test_jet_prime_core_s128w4_m08v2_rand_full`
- `test_jet_prime_core_s016w2_m16v4_lru_full`
- `test_jet_prime_core_s016w2_m16v4_fifo_full`
- `test_jet_prime_core_s016w2_m16v4_rand_full`
- `test_jet_prime_core_s016w2_m08v2_rand_full`
- `test_jet_prime_core_s016w2_m02v4_lru_full`
- `test_jet_prime_core_s016w2_m02v4_rand_full`
- `test_jet_prime_core_s016w2_m02v4_fifo_full`
- `test_jet_prime_core_s016w2_m04v2_fifo_full`
- `test_jet_prime_core_s016w2_m02v1_fifo_full`
- `test_jet_prime_core_s016w2_m16v1_lru_full`
- `test_jet_prime_core_s016w2_m02v1_rand_full`

The failures include write-back oldest-line address mismatches, line payload mismatches, and drain events against an empty TB WB model. They span corner and soak contexts, so the list is not yet a single diagnosed RTL defect.

## Deterministic default-cell replay

`test_jet_prime_core_s128w4_m08v2_rand_full` uses `SEED=20079`. A separate clean, no-rerun Makefile replay reproduced **exactly 14 mismatches in 379,723 checks**, all in OracleLockstepSoak. ComposedCorner was clean and the run reached 11,116 actual MSHR-full/WB-full corner cycles.

First errors include:

```text
drain addr is the oldest WB line: got 42752 expected 129984
drain payload line=0x7ef: ... expected ...
drain_start with empty WB model: got 1 expected 0
drain_done with no drain in flight: got 1 expected 0
```

Replay:

```bash
source env_python
make -C projects/components/cache-ip/jet-prime-mesi-l1/dv/tests clean-all
SEED=20079 make -C projects/components/cache-ip/jet-prime-mesi-l1/dv/tests \
  PYTEST_RERUNS= \
  PYTEST_EXTRA='-k test_jet_prime_core_s128w4_m08v2_rand_full' \
  run-jet_prime_core-full-serial
```

The replay completed in 91.84 seconds and failed with `1 failed, 35 deselected`. FULL line coverage was 86.0% from 161 merged data files.

## Resolution

Diagnose the first divergent WB allocation/drain/snarf event and determine whether the RTL or TB WB model is wrong. Compare against jet ISSUE-007, but preserve the distinction that jet's default replay fails inside ComposedCorner while jet-prime's default replay has a clean corner and fails later in the soak. Add a focused test for the actual mechanism, require this exact seed replay to pass, and finish with a clean FULL run.

## Resolution (closed 2026-12-30)

Same TB model defect as jet ISSUE-007 (DVM on a write-back-buffer line ended
the model's entry, not the RTL's). Fixed in `jet_prime_core_tb.py` with the
same directed scenario. SEED=20079 passes; restoring the old rule fails the
gate core run; clean FULL 161/161.

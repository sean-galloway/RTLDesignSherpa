# ISSUE-007: Eleven jet FULL core cells fail with WB/order and soak mismatches

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, cache-ip FULL regression

## Expected

All jet FULL core geometries and replacement policies pass their lockstep write-back, coherence, and soak checks. Gate and func are green; FULL adds the corner and long-soak content and must remain 100% reliable.

## Observed

Clean FULL with coverage finished **144 passed, 11 failed** (155 cells), with 33 deterministic reruns in 51m44s:

- `test_jet_core_s128w4_m02v4_rand_full`
- `test_jet_core_s128w4_m16v4_lru_full`
- `test_jet_core_s016w2_m02v4_lru_full`
- `test_jet_core_s016w2_m08v2_lru_full`
- `test_jet_core_s016w2_m02v4_rand_full`
- `test_jet_core_s016w2_m16v4_fifo_full`
- `test_jet_core_s016w2_m02v4_fifo_full`
- `test_jet_core_s016w2_m04v2_lru_full`
- `test_jet_core_s016w2_m16v1_lru_full`
- `test_jet_core_s016w2_m16v1_rand_full`
- `test_jet_core_s016w2_m16v1_fifo_full`

The dominant signature is write-back address ordering and payload divergence (`drain addr is the oldest WB line`, `drain payload`, then an empty WB model). The final MSHR=16/VICTIM_DEPTH=1 FIFO report instead has **2 mismatches in 184,437 checks in OracleLockstepSoak**, with ComposedCorner clean. Treating all eleven cells as one diagnosed root cause would therefore be premature.

## Deterministic default-cell replay

`test_jet_core_s016w2_m08v2_lru_full` uses `SEED=11804`. A separate clean, no-rerun Makefile replay reproduced **exactly 18 mismatches in 184,181 checks**, all originating in ComposedCorner; the subsequent soak added no new mismatch. Its first errors include:

```text
drain addr is the oldest WB line: got 531520 expected 532544
drain payload line=0x2081: ... expected ...
drain_start with empty WB model: got 1 expected 0
ComposedCorner: 23 iterations, 0 corner cycles, 6 snoops
```

Replay:

```bash
source env_python
make -C projects/components/cache-ip/jet-mesi-l1/dv/tests clean-all
SEED=11804 make -C projects/components/cache-ip/jet-mesi-l1/dv/tests \
  PYTEST_RERUNS= \
  PYTEST_EXTRA='-k test_jet_core_s016w2_m08v2_lru_full' \
  run-jet_core-full-serial
```

Other captured handles include `SEED=8574` for s128w4_m02v4_rand and `SEED=79861` for s128w4_m16v4_lru. The FULL session's coverage report reached 82.2% line coverage, so these failures are in exercised logic rather than unbuilt cells.

## Resolution

First separate RTL corruption from TB WB-model desynchronization at the earliest mismatched drain, then handle the MSHR=16/VICTIM_DEPTH=1 soak class independently if its first failing event differs. Preserve the seed reproducers and add a focused regression for the diagnosed mechanism. Do not close this issue on a rerun that merely changes the random sequence; require the exact seed replay and a clean FULL result.

## Resolution (closed 2026-12-30)

TB model defect, not RTL. `jet_core_tb._mon_snoop_grant` ended a write-back
entry on every snoop; since common-ip BUG-003 a DVM leaves M as M, so the RTL
kept the entry and drained it while the model had dropped it. The model now
ends or passes the entry only when the oracle's next state leaves M. Directed
scenario `_s_wb_dvm_noop` covers it at every level. SEED=11804 passes;
restoring the old rule fails the gate core run; clean FULL 155/155.

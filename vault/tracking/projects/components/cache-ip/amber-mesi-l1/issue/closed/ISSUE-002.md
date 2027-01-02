# ISSUE-002: FULL pair-rig seed 32870 gets no targeted mid-WriteClean snoop

**Priority:** P1
**Status:** closed
**Owner:** TBD
**Found:** 2026-12-30, cache-ip FULL regression

## Expected

`test_amber_pair_rig_s016w2l64b64_mon_full` scenario (g) must provoke and check a snoop on the exact line whose clean-all WriteClean is in flight. The directed targeting should not depend on whether the peer can satisfy its own request as a hit.

## Observed

Clean FULL with coverage completed **126 passed, 1 failed**, with three deterministic reruns. A separate clean, no-rerun Makefile replay with `SEED=32870` reproduced the same signature in 42 seconds:

```text
CHECK FAIL: g: a snoop granted on the line whose WriteClean is in flight:
got False expected True
g: 3 targeted peer requests, 0 snoops on the line mid-WriteClean
g: 15 snoops granted inside clean-all walks, at ctrl_state [0, 6, 12]
AssertionError: amber_pair_rig: 1 mismatches in 34621 checks
```

Replay command:

```bash
source env_python
make -C projects/components/cache-ip/amber-mesi-l1/dv/tests clean-all
SEED=32870 make -C projects/components/cache-ip/amber-mesi-l1/dv/tests \
  PYTEST_RERUNS= \
  PYTEST_EXTRA='-k test_amber_pair_rig_s016w2l64b64_mon_full' \
  run-amber_pair_rig-full-serial
```

The run also records `RDS_SEED_BASE=2752010242`; the single-cell replay uses the TB's printed `SEED=32870` handle.

## Investigation lead

`amber_pair_rig_tb.py:1619-1633` issued one targeted request in each of three rounds (`n_target == 3`). With `seen == 1` in each round, `we = 1 if (seen + rnd) % 2 else 0` evaluates to **zero for rnd 0, 1, and 2**. All three targeted operations are therefore reads. A peer that already holds the line can answer a read as a hit and create no fabric request or snoop, so the scenario is not guaranteed to exercise its stated contract.

This explains how zero targeted snoops can occur without coherence-data corruption, but it is still a hypothesis until the peer's tag state at `gt{0,1,2}_p1` or a waveform confirms it. Inspect those states and the fabric grant attempt. If the peer hits, repair the stimulus to force a miss/upgrade and retain the zero-data-loss checks; if a fabric request is present but not granted, convert the issue into an RTL bug and link amber ISSUE-001.

## Definition of done

- Identify RTL versus stimulus cause from the targeted requests' peer states and fabric handshakes.
- Make the mid-WriteClean snoop deterministic and mutation-check the scenario so removing the grant fails this test.
- Replay SEED=32870 and run clean amber gate/func/full with no failures.

## Resolution (2026-12-30): stimulus, not RTL

The lead above was wrong: the peer missed (state I) in all three rounds and
two were writes. The snoop was simply granted after the WriteClean had
committed. The fabric presents AC only while the cache is snoop-safe, so a
grant inside the drain needs an AC already in flight when the drain starts,
a window of a couple of cycles.

Fix (test harness): `ac0_hold` delays AC delivery to cache 0 and
`mem_w_hold` stalls the memory W channel until the walk is draining the
target line; scenario (g) now scores all three rounds individually.
SEED=32870 passes with 3 of 3 snoops mid-WriteClean. Mutation: removing the
fabric's AC hold (ISSUE-001) makes all three rounds fail. Amber gate 39,
func 84, full 129 passed.

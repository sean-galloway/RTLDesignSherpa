# TASK-003: Re-prove onyx safety and liveness on current flats

**Priority:** P1
**Status:** open
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip formal audit

## Evidence

`onyx_ccu.sby:9-14` records cover, depth-24 prove, and depth-16 prove_book PASS against flat MD5 `f77bfd0f`. Current N=2 `onyx_ccu_flat.v` is `ace3863c18077e8cb9207c111b17f6b4`. The audit freshly passed N=2/3/4 cover tasks, but those covers do not carry the historical safety PASS forward to the changed flat.

Deep N=2/3/4 prove/prove_book and the auxiliary live/overtake groups remain unrefreshed. During the audit, N=4 `prove_fast` freshly passed on the current flat with Boolector BMC depth 32 in 10,534 seconds (2:55:34), with no counterexample; this discharges only that one bounded safety task. Tooling BUG-019 tracks the runner's omitted/hyphenated tasks.

## Definition of done

- Re-run N=2/3/4 safety prove, prove_fast, and prove_book against their current flats with per-task verdicts and runtimes.
- Refresh the live safety/liveness groups needed for current N-port claims, including the auxiliary overtake and memory-fairness tasks omitted by the status runner.
- Preserve mutation evidence for AR/AC/R stability, per-peer gathering, and bookkeeping.
- Update the status pages only with results tied to current flat hashes and explicit bounded or unbounded proof kind.

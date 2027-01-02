# TASK-007: Re-prove jet-prime control and pair fabric on current flats

**Priority:** P1
**Status:** open
**Owner:** TBD
**Found:** 2026-12-30, focused cache-ip formal audit

## Evidence

`jet_prime_pair_fabric.sby:8-16` records PASS for cover, depth-24 prove, and depth-16 prove_book against flat MD5 `bcd74b2b`. The current flat is `67e5f931744944eb03307d509246765d`. The recorded PASS therefore does not certify the current inputs. The audit freshly passed the pair-fabric cover only.

Likewise, current `jet_prime_control_flat.v` is `e6235aea3d692a4e859de1993413d7bf`; the safety/live cover tasks passed freshly (253 and 74 seconds), but deep control safety/liveness and M3 proofs were not refreshed. Existing records describe earlier flats and solver budgets.

## Definition of done

- Re-run pair-fabric `prove` and `prove-book` on the current flat, with mutation evidence for AR stability and release bookkeeping.
- Re-run control safety, liveness, `prove-rstall`, and the M3 unit on the current control flat; preserve bounded/inconclusive results honestly.
- Re-run pair-fabric liveness groups needed to certify the current pipeline and record their derived bounds.
- Update status only with verdicts tied to the current flat hashes and property names.

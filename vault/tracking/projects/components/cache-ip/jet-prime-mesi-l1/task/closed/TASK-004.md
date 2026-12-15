# TASK-004: label the single-miss latency as handshake latency, not load-to-use

> Source: the Chinnakonda conformance review of the cache-ip HAS/MAS (external review, 2026-12-10), each finding verified against the book (print section numbers) and the docs/RTL by the cache-ip session the same day.

**Priority:** P3
**Status:** CLOSED 2026-12-14 (on the Micro Architect's word)
**Owner:** cache-ip

## Why

`docs/delta/03_single_miss_path.md:53` measures "request handshake to response handshake". Chinnakonda §9.10.3 asks for load-to-use latency (address calculation to data usable), but allows other measures "when comparing two different configurations", which this doc does (jet-prime against HPDcache on one rig). There is no core here, so load-to-use cannot be measured.

## Progress (2026-12-12)

Done in eaa6135c8 (conformance batches 1-2, validated in those review rounds); the tracker was not updated then. `docs/delta/03_single_miss_path.md` "The anatomy, measured" names the metric as handshake latency at the cache's CPU port, says why it is not §9.10.3's load-to-use (no core on the rig), and that the HPDcache comparison is between two designs, outside the book's "two different L2 configurations" allowance. Re-checked against §9.10.3's text 2026-12-12: the quote and the reading hold. No re-measurement. Ready to close on the Micro Architect's word.

## Done when

The doc names its metric as handshake latency at the cache's CPU port and says why it is not load-to-use; no re-measurement.

Validated in a small batch by a fresh reviewer given the book sections and the changed files, not this item's conclusions; the verdict is recorded here.

## Closure (2026-12-14)

Closed on the Micro Architect's word.

# ISSUE-006: N3 liveness: a snoop answer against a fabric that holds R behind the snoop is unproven

**Priority:** P3
**Status:** open
**Owner:** cache-ip

Filed 2026-12-14 from ISSUE-005 (N3 ruling) and amber BUG-009.

## What is missing

N3's cache half is proven as safety: with no fill beat landed, the snoop answers not present and records nothing against the pending fill (amber `prove_pfg`, BMC depth 48; jet and jet-prime `ap_zero_beat_i`). What no proof covers is liveness: that the snoop answer, and the fill behind it, always complete when onyx (or a pair fabric) holds the fill's R beats behind a snoop. That needs a fabric model in the harness; none exists.

## Resolves into

A formal fabric model under the cache-side harness (or an onyx-side harness with a cache model) and a liveness property on the snoop answer and the fill; or a recorded no-action with the Micro Architect's reason.

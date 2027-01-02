# ISSUE-002: Urgent traffic can starve non-urgent HIVE uplinks

**Priority:** P2
**Status:** open -- 2026-12-31
**Owner:** TBD

## Anomaly

`control_arbiter.sv:79-83` replaces the request mask with `req & urgent` whenever any urgent frame is present. Sustained urgent traffic can therefore prevent non-urgent frames from receiving a grant, while the MAS states unqualifiedly that starvation is impossible (`docs/hive_mas/ch02_blocks/04_control_network.md:68-72`).

## Expected investigation

Either define and document an urgency bound, or add a fairness rule that preserves urgent next-grant priority without unbounded non-urgent starvation. Exercise mixed sustained urgent and non-urgent streams and measure worst-case service intervals.

## Current evidence

CN-05/06 return early after CN-04, so the current suite cannot measure this case. This is a specification/fairness question, not a newly demonstrated RTL failure. Found by the compute-eng-ip audit and related to hive TASK-000.

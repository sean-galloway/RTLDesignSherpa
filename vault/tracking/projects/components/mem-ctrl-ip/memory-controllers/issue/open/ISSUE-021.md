# ISSUE-021: mc_bank_head_records exceeds slang's default unroll limit (4,000)

> Filed 2026-12-16 (Micro Architect), found in the granite / pumice ASAP7 area
> run (`docs/granite_vs_pare_uarch.md` section 5.1).

**Priority:** P3
**Status:** open
**Owner:** TBD

## Observation

`common-ip/rtl/fub/mc_bank_head_records.sv:380` (the nested loops of
`f_therm`, the parallel-prefix popcount thermometer) makes yosys-slang stop
with "unroll limit of 4000 exhausted". The area run passed
`--unroll-limit=200000`. Verilator and Vivado elaborate it as it stands.

## Why it is an issue, not a bug

Nothing behaves wrongly. It is a tool limit, but it points at a real cost:
the two head-record instances are the largest logic block in the record
store on ASAP7 (4,879 um^2 on 1,968 flops, about 25k cells each, larger than
both CAMs together). The function's O(N^2) loops, called per bank, are a
likely contributor.

## Resolves into

Either a recorded no-action (raise the limit in the ASAP7 flow script), or a
task to restructure the thermometer / head search for area, measured on the
same ASAP7 run.

## Status 2026-12-20

Unchanged, but narrower in reach: the record store is pumice's only
(granite back on the per-bank FIFO store, 959490acf, 2026-12-18). Granite's
shipping build (`STORE_BACKEND` 1) does not instantiate
`mc_bank_head_records`; only its `STORE_BACKEND` 0 entry-store branch does.

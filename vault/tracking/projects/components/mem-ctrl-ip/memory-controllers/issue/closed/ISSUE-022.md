# ISSUE-022: the record store drops the rank, but a `NUM_RANKS` > 1 build elaborates without an error

> Filed 2026-12-17, found while syncing the pumice HAS to the RTL (DDR2
> wrap-up).

**Priority:** P3 -- no shipped build has more than one rank.
**Status:** closed 2026-12-17 -- resolved into MC-050
**Owner:** Micro Architect (decision)

## Observation

`mc_axi4_rec_plane` takes `NUM_RANKS` and passes it down, but the rank never
reaches a record: the intakes' `rec_rank_o` are left open
(`mc_axi4_rec_plane.sv:480`, `:702`) and the head records are fed
`map_rank_i ('0)` (`:494`, `:718`). Every access of a `NUM_RANKS` 2 build
therefore goes to rank 0, silently. pumice and granite (both on the record
store since MC-043 / MC-045) elaborate such a build without an error; their
HAS / MAS now document multi-rank as not supported.

## Question

Either an elaboration guard (`$error` when `NUM_RANKS` > 1 on the record
store, like the retired-path guards in `pumice_core.sv:595-614`), or carrying
the rank through the records and head records. The guard is the cheap,
honest option until a multi-rank board exists.

## Ruling (Micro Architect, 2026-12-17)

"Don't drop rank; we will need it someday." No elaboration guard: the rank
is carried through the record store and BANK_PICK in
[MC-050](../../task/open/MC-050.md).

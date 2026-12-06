# TASK-011: scoria HAS / MAS rebuilt from pumice's books for DDR3

> Filed 2026-12-05 (Micro Architect): "yes scoria, go with your four picks;
> implement with an eye to the future where the scheduler/arbiter are common
> for FR-FCFS, and a scheduler/arbiter common for age fifo's storage."

**Priority:** P1
**Status:** open 2026-12-05
**Owner:** TBD
**Supersedes:** TASK-008 (reconcile the old HAS to a 1.0).

## Scope

1. Scoria HAS and MAS take the structure of pumice's HAS 1.2 / MAS 0.11:
   plane stack, pick cores, CAM store, return ring, CSRs, verification.
2. DDR3 facts replace DDR2 ones: 8 banks, BL8 with BC4 on the fly (MR0),
   CWL and AL, `RESET_n` and the JEDEC init order, ZQCL / ZQCS, write
   leveling and MPR read leveling, dynamic ODT (RTT_WR), DLL, refresh
   postpone / pull-in (8 / 8), LPDDR3 per-bank refresh.
3. A chapter on the four DDR3 modes (memory-controllers MC-037..MC-040),
   each marked planned until its RTL lands, with the common-core rule: the
   hook each attaches at and how FR-FCFS and BANK_PICK both consume it.
4. Parts not yet in scoria's RTL (TASK-010) are marked planned, never
   described as built. Abbreviation list, the Micro Architect named as such,
   old revisions to `Archived/`.

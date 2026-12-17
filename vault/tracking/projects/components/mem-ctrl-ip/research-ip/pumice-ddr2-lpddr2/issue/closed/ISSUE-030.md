# ISSUE-030: BANK_PICK on the head-record CAM store stops issuing at NUM_ENTRIES 64 (windows mixed, open_page)

> Source: pumice TASK-063 round 10 (2026-12-09), the `NUM_ENTRIES` sweep for
> memory-controllers MC-043. Measurement run, no RTL change.

**Status:** closed 2026-12-16 -- does not reproduce on the record store (memory-controllers MC-043), which replaced the head-record CAM store this was seen on; 64 records elaborate and run clean. One latent width bug found on the way, fixed.
**Where:** ddr2_char perf proxy, `windows`, `CHAR_FAMILIES=mixed`,
`--txn-scale 32`, 75 MHz, BANK_PICK on the head-record CAM store,
`WR_CAM_DEPTH` = 64 (`NUM_ENTRIES` = `N_SRAM_SLOTS` = 64), tree at 4f151edb5.

## Observed

- The `defaults` cell of the 3-config run finished (1024 ARs, 11.91 cycles
  per AR, worse than 11.33 at 32).
- The `open_page` cell then accepted no AR after cycle 246,651 and was
  killed by the 2-hour timeout (the whole 32-entry run took 25 minutes).
- `MC_HEAD_SLOT_W` is 8, so the slot handle is not the width limit.

## Not yet known

Hang or livelock; whether the per-entry arbiter at 64 does the same; which
width or count (`CNTW`, `PTRW`, the return ring's in-flight counter `INFLW`,
`RD_RET_DEPTH` = 32 below `CAM_N`) misbehaves at 64. Every config is
legal, so either the RTL rejects 64 at elaboration or it works there.

## Why it matters

MC-043 (the record store) and any deeper-pool build must not inherit it.
Repro artifacts: the session scratchpad `r10/` (AR logs, traces).

## Closed 2026-12-16: does not reproduce on the record store

Pumice now ships the record store (`common-ip/rtl/macro/mc_axi4_rec_plane.sv`,
memory-controllers MC-043); the head-record CAM store this was seen on is
retired. Rerun on today's tree: `make perf`-equivalent
(`../scripts/pumice_char_perf.py --profiles windows --families mixed
--txn-scale 32 --split profile --jobs 1`, 75 MHz, BANK_PICK, board geometry)
with `PERF_PARAMS="WR_CAM_DEPTH=64,N_SRAM_SLOTS=64"` (confirmed 0x40 in the
generated model):

| records | config | wr / rd cycles | wr / rd / union MB/s |
|---|---|---|---|
| 16 (shipped) | defaults / open_page / close_page | 18,054 / 11,623 | 272.2 / 422.9 / 695.1 |
| 64 | all three, with and without the per-cell reset | 17,487 / 11,933 | 281.1 / 411.9 / 693.0 |

0 mismatches, every cell ok; `--no-cell-reset` carries the defaults cell's
state into open_page as the 12-09 UART proxy did, and open_page still runs.
64 elaborates with no `$error`: `MC_HEAD_SLOT_W` 8 (256), power-of-2 guards
pass, PTRW 6 / CNTW 7, the rd CAM's ahead counter scales with PTRW, the
return ring is no longer tied to the record count. The 64 model is slow to
build (810 s against 129 s) and about 10x slower per cycle.

**Latent bug found and fixed (2026-12-16):** `mc_axi4_rec_plane` `g_agg`
compared the live record count with `6'(r_wr_live)` / `6'(r_rd_live)`; at 64
records (CNTW 7) a full pool truncated to 0 and read as no backlog. Now
compared at `BLW = max(CNTW, 5)` (the threshold input is 5 bits).
Cycle-identical at 16 records (the same zero-extended compare) and absent
unless `AGG_DEPTH > 0`, which no shipped build sets (MC-044 is deferred).

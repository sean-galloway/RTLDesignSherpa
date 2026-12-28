# Scheduler Plane v2 — per-bank in-order core (family design)

Status: design, 2026-10-15; section 5 updated 2026-10-22 for the landed core. Micro Architect direction: "the scheduler_plane in general
should work like this. Lets get the scheduler plane designed correctly and
validated." This document is the design record for the rework; MC-003 tracks
the work.

> **Status 2026-12-27:** a design record (history). The landed core is
> BANK_PICK (`mc_cmd_arb_bank`), the core every controller builds. Granite
> and gabbro run it over the per-bank FIFO storage-plane
> (`mc_store_bank_fifo` around `mc_bank_fifo_store`, 16 slots per
> direction; granite back on it since 2026-12-18); pumice, scoria and
> andesite run it over the record store (`mc_store_cam`). The granite
> entry-store plan, the pumice storage-plane paragraph and the board
> targets below are from 2026-10 to 2026-12-06: `mc_xddr2_entry_store`,
> `mc_storage_plane` and the pooled per-burst CAMs they name are archived
> (2026-12-27, memory-controllers MC-060 / MC-062), and no controller
> builds the FR-FCFS core.

## 1. The architecture

The scheduler plane's DEFAULT core is per-bank in-order, LiteDRAM-class:

```
                 storage (per-bank in-order queues, one per direction)
                    |  per (dir, bank): head_valid, head_row, head_col,
                    v  head_id/len, queue_empty_behind_head
        +---------------------------+
        |  per-(dir,bank) head       |   each sequencer is INDEPENDENT:
        |  sequencers:               |   ACT -> columns -> AP-on-drain
        |   HEAD_ACT / HEAD_COL /    |   for its own bank's head entry
        |   HEAD_PRE                 |
        +------------+---------------+
                     | per-bank "head op ready" (advisory: registered
                     v  bank image + timers, LA where useful)
        +---------------------------+
        |  cross-bank arbitration mux|  round-robin bank rotor,
        |  (+ rd/wr preference +     |  1 command/cycle
        |   write-batching watermarks|  maintenance/refresh/init/ZQ
        |   + maintenance override)  |  override at top priority
        +------------+---------------+
                     |
        +---------------------------+
        |  shared output register +  |  THE JEDEC AUTHORITY (unchanged
        |  LIVE fire-stage re-check  |  pattern): bank_act/rdwr/pre_ready
        |  (hold-not-drop, bounded)  |  + global windows re-checked live;
                     |               |  a rejected pick is re-evaluated
                     v               |  next cycle, never executed
                  DFI cmd push
```

What makes this different from the current shared FR-FCFS pick core, and why
the mask-on-shared-pipe approach (commit 52829bbf3, reverted 7a7f80b00)
failed: the FR-FCFS core routes every pick through ONE 5-stage class
pipeline (classify -> 1a -> 1b -> pre-pick -> output). Restricting its
candidate mask to per-bank heads leaves at most one same-bank candidate, and
the successor head only appears when the predecessor FIRES -- single-bank
issue rate becomes pipeline-depth-bound (~4-5 cyc/col) instead of
tCCD-bound. The per-bank sequencers have no shared pipe: each bank's head
FSM advances on its own, the mux selects among ready banks each cycle, and
single-bank throughput is tCCD-bound.

## 2. Per-bank head sequencer semantics

Per (direction, bank), over that bank's in-order queue:

- HEAD_ACT: head exists && head.row != open_row && bank precharged/ready.
  Fires ACT(head.row). (The PRE below precedes it as needed.)
- HEAD_PRE: head exists && head.row != open_row && bank open (stale row)
  && tRAS + tRTP/tWR met. Because the queue is in-order, when the head's
  row differs from the open row, every older same-bank request has already
  issued -- the close decision is exact, no demand-wait, no heuristic.
- HEAD_COL: head.row == open_row && rdwr ready && tCCD/tWTR/tRTW gates.
  Each head entry carries its beat count; the LAST beat of the head, when
  the queue behind it is EMPTY, issues as RDA/WRA (CLOSE_ON_DRAIN -- per
  this core it is queue-empty, exact, replacing the FR-FCFS
  youngest-same-row heuristic). Otherwise RD/WR.

Order within a bank is arrival order by construction. Across banks the mux
picks one ready bank per cycle (round-robin; write-batching watermarks and
direction preference layered on top as today).

## 3. JEDEC authority (unchanged contract)

Bank timers (mc_bank_timers), global timers (tCCD/tWTR/tRTW/tFAW/tRRD), and
the fire-stage live re-check carry over verbatim from the current core: the
sequencers advise from the registered image; the output register re-checks
the LIVE safe_* before anything leaves; holds (not drops) for
timer-in-flight ACTs/PREs with bounded waits; maintenance (training/ZQ),
refresh (incl. per-bank drain PREs -- natural in this model: the drain IS a
per-bank PRE sequence), and init command injection keep their override
priority and all-banks-idle gates.

## 4. Storage seam (per-bank in-order queues)

The plane consumes a per-bank head interface instead of the N-wide
CAM-shaped vectors:

- storage -> sched, per (dir, bank): head_valid, head_row, head_col,
  head_id/len/etc, behind_empty (no younger entry in this bank's queue).
  (As landed the record is `mc_head_rec_t`: vld, slot, behind_empty,
  behind_same_row, age_exceed, hit. Row and column were dropped in pumice
  TASK-063: the pick core has looked the payload up by slot since pumice
  TASK-051. See common MAS chapter 1.)
- sched -> storage: head pop / commit strobes (fire-qualified), per bank.

Granite entry store: allocation becomes per-bank physical queues
(depth 2/bank, total 16 at 8 banks; A7 already runs NUM_ENTRIES=16). The
wr-data fill path lands beats by (bank, slot) exactly as today; BRAM data
path unchanged.

Pumice storage plane: keeps the per-entry arbiter (`mc_cmd_arb_frfcfs`) as
its default build; its migration to the per-bank seam is a separate step.
That step exists since pumice TASK-063 (2026-12-06): `HEAD_REC_STORE = 1`
runs BANK_PICK on the head-record CAM store, where `mc_bank_head_records`
derives the per-bank heads from the pooled CAM (exact with `HEAD_EXACT`,
lagged otherwise) and adds the CAM lookup lanes (`CAM_LOOKUP`) and per-bank
counts (`BANK_CNT`); BANK_PICK gained the lookup consumer and the adaptive
read / write switch (`DIR_ADAPT`). Common MAS chapters 3 and 4 describe
them.

The AGENTS.md storage-backend co-verification rule applies per backend at
max depth with >N chunks in flight.

## 5. Modes and the research core

Plane param `SCHED_CORE` (int, `mc_common_pkg`): `MC_SCHED_BANK_PICK` (1,
the default and the family design: `mc_cmd_arb_bank` on the per-bank head
records, landed 2026-10-22 as mem-ctrl recovery Phase 2) or
`MC_SCHED_FRFCFS` (0: `mc_cmd_arb_frfcfs` on the per-entry vectors).
`mc_cmd_arb_frfcfs` remains the research core for pumice's window/ordering
studies (order modes, row/col selectors, access preference, QoS) and for A/B
characterization; it is selected, not replaced. The earlier `BANK_FIFO`
parameter and its core `mc_bank_sched` (the 2026-10-15 skid-seat design that
read the store's live head views, MC-003) are retired; the `BANK_IN_ORDER`
pick-mask plumbing in `mc_cmd_arb_frfcfs` (52829bbf3) is gone with them.

What the landed core looks like, against sections 1-3 above: the per-(dir,
bank) "head sequencers" are a one-cycle decode over the REGISTERED records
(`mc_head_rec_t`, [[plane-boundary-registered-snapshots]]) rather than
skids over a live view; the cross-bank mux is a registered round-robin with
aging and class-alternation overlays; the fire stage is unchanged in
contract (live JEDEC re-check). Two additions were needed to land dependent
hops on the JEDEC floor through a two-stage pipe: a one-cycle pop shadow
(the record lags a pop by a cycle; the fired pair is served from its second
record) and a next-op hint (a fire tells the arbiter what the same pair
wants next when the hop equals the pipe depth). Read the header of
`common-ip/rtl/fub/mc_cmd_arb_bank.sv` for the mechanism; the plan
`docs/superpowers/plans/2026-10-21-mem-ctrl-recovery.md` section 2.2 for the
reasoning.

Phase 3 (timing, 2026-10-22) restructured the core so that no arc from the
fire cone reaches the winner register: the record carries its hit
(classified at the storage edge against the scheduler's registered row
image, one cycle stale, ANDed with live row-active at fire); the pop shadow
is one bit per pair (no slot compare); the pick register loads every cycle
and the winner that waits on a timer holds through a register-to-register
mux (a registered "waiting" bit selects last cycle's effective winner over
the fresh pick, bounded by the bank's lookahead bit), so the oldest
requester keeps its place without a fire-cone load enable, and the winner's
own pair is masked out of the pick while its request is stale (a row
command, or a column with nothing behind it); hops shorter than the pipe
are speculated on the held winner from registers only (ACT->COL,
PRE->ACT, last COL->PRE, and COL->COL on the same row when no other pair
asks); the write sink is one register-only predicate from the CAM
(`wr_commit_ready_now`, the CAM's own accept condition, no commit_valid and
no drain-pop term), gated at the arbiter and re-checked at fire. Measured
on `pumice_core` out of context, post-route, aclk 10 ns: the Phase 2 text
missed by -3.175 ns at 75 MHz in the board build with the record-mux cone
on the winner register; the Phase 3 text closes 75 MHz and sits within
0.2 ns of 100 MHz (report `reports/regr/mem-ctrl-recovery-phase3-2026-10-22.md`).

## 6. Validation plan

1. Common-ip macro: new store<->per-bank-sched contract test at NUM_ENTRIES=16,
   >16 chunks/direction, commit/drain/B/issue completion (AGENTS.md rule).
2. Granite dv: geared suite (incl. gate-8-12 at depth 16), core, uart smoke
   at board geometry.
3. Directed stream checks: test_pumice_close_drain equivalents for the
   per-bank core (group drain -> exactly one AP close; steady col_major at
   the 13-cycle floor; zero explicit PREs).
4. Pumice regression on FRFCFS (unchanged path).
5. A7 board: all 14 scenarios on granite (expect row_major >= 570 held,
   col_ilv >= 354 held or better, col_major toward the 369 floor, 14/14
   integrity), pumice spot-check unchanged.
6. Whole-harness lint incl. decl-order.

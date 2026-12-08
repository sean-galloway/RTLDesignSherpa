# TASK-003: a third write slot (`WR_SLOTS`, 2 to 4)

**Priority:** P2
**Status:** closed (2026-12-07)
**Owner:** TBD

Filed 2026-12-06 from basalt ISSUE-006, by the Micro Architect's decision:
add a third write slot. ISSUE-006 measured the allocating write pass at
about 11 cycles a line against the bypass's 8. Each write holds one of the
two slots from AW to `BRESP` for about 21 cycles (AW, 8 W beats, the
deferred lookup, the copy, B).

Scope:

- `basalt_ctrl`'s write slots become `WR_SLOTS` (2 to 4, an elaboration
  parameter; the PRD gives the range only). This covers:
  - the per-slot state arrays;
  - the slot pointers (next AW, W arrival, W-buffer head, next B) from a
    toggle to a counter modulo `WR_SLOTS`;
  - the older-first lookup rule over every older slot;
  - the busy vector and lookup key widths;
  - the W line buffer sized to `WR_SLOTS` lines.
- `WR_SLOTS = 2` must stay the RTL it is today, cycle for cycle (the latency
  probe's numbers unchanged), so rig (b) and the existing proofs are a
  regression check.
- DV: the latency probe at 2 and 3 slots, `test_basalt_top` cells at 3 and
  4, the func regression.
- Formal: the harness's per-slot properties generalised; the suite at the
  formal geometry; time-boxed.
- The Genesys2 rig: a `BASALT_WR_SLOTS` geometry define and `GEOM` field;
  bitstreams, three placements, the A/B on the board.
- MAS 2.6 / 3.1 / 5 and the book.

Done when: the board shows the write pass's cycles at 3 slots against 2,
timing closes over three placements, and the Micro Architect picks the
rig's value.

## Done so far (2026-12-06)

- **RTL.** `basalt_ctrl` has `WS` slots (`basalt_top` `WR_SLOTS`, 2 to 4,
  elaboration-checked):
  - per-slot arrays and vectors;
  - the AW / W / W-head / B pointers as counters modulo `WS`;
  - the older-first lookup rule over every older slot (age from `r_wb`),
    with the pick and the held hit event taking the oldest;
  - the end-point overlap wait over every other slot (`r_c_ovws_ws` per
    slot, own bit 0);
  - one pass-through write in `W_MEMB` across all slots;
  - busy `M + V + WS + 1`;
  - the W buffer at `WS` lines rounded to a power of two (16 / 32).

  Lint is clean at 2, 3 and 4.
- **WS = 2 is the old RTL cycle for cycle.** basalt func 33/33 before the
  new cells, with the latency probe's exact counts unchanged.
- **DV.**
  - `test_basalt_top` has a write-slot dimension: five FUNC cells at 3 and
    4 slots, plus 48 FULL. A `TEST_WRITERS` knob sets one more writer than
    slots.
  - The latency probe runs at 2, 3 and 4 slots: stream 175 / 140 / 140,
    every one-at-a-time kind unchanged.
  - basalt func 40/40, exit 0, no reruns.
  - Mutation: the older-first rule off fails 3 of the 5 multi-slot cells
    with data mismatches.
- **Formal**, first pass at `WR_SLOTS` 2 (named for the specialiser):
  - init, all ten prove tasks, cover, prove_cold and prove_cold_exokay PASS;
    cover_cold PASS on its own run (all 25 covers, deepest `cp_vict_err` at
    step 60).
  - The harness's `ap_inv_lkc` compared the now per-slot `r_c_ovws_ws` as a
    scalar, which made every prove task UNKNOWN. Fixed to compare the other
    slot's bit and to require the own bit 0. A mutant with the own bit
    uncleared fails `ap_inv_lkc`.
  - **3 slots proven (2026-12-07).** The harness is generalised: the
    Makefile's `FWS` (default 3) sets the flat's `WR_SLOTS` and the
    harness's `basalt_fws.vh` together, and every per-slot property loops
    over the slots in age order from the oldest write (the W-buffer
    ordering as age-ordered open / in / consumed prefixes).
  - At `FWS` 3, every target rc=0: the ten prove groups PROVED (355..498 s
    k-induction, p_proto_exokay 212 s pdr), prove_cold 417 s,
    prove_cold_exokay 358 s, init 11 s, cover 27/27 (deepest step 44,
    3707 s), cover_cold 27/27 (deepest step 60, 1033 s). New covers
    `cp_ws_all` (every slot owned) and `cp_ws_wrap` (pointer wrap).
  - `FWS=2` reruns clean on the same harness (ten groups, both cold tasks,
    init).
  - Mutant: slot 2 never seen as overlapping in `r_c_ovws_ws` fails
    `ap_t5_ww` at step 18 (p_t5_bmc) and `ap_inv_lkc` (p_t5 induction).
  - 4 slots is not run formally (sim and board only); the third slot costs
    about 4x per group over 2 slots.
- **Rig.**
  - `BASALT_WR_SLOTS` define; the client's `GEOM2` (0x44) reports it.
  - Board, 3 and 4 slots, victim 4: 30/30 rows each, 0 failed rows.
  - Fit write passes at depth 4/16: 2,704 to 2,069 (8.08 a line, the W
    channel's bound).
  - Over capacity: -27..-29% at 3 slots; 4 adds only 1-3%.
  - 3 slots: +492 LUTs, three placements +0.831 / +0.981 / +0.962 ns.
  - **Adopted on the Genesys2 rig:** `gabbro_ext_client` defaults to 3.
    Rig (b) and `basalt_top` keep 2.
  - Results in `build-gabbro/results/wrslots_2026-12-06/`.

Closed 2026-12-07: the Micro Architect keeps the Genesys2 rig at 3 write
slots. Formal proven at 3 (7742ac3d5); 4 stays sim and board only. The
remaining gap to 8 cycles a line is TASK-004.

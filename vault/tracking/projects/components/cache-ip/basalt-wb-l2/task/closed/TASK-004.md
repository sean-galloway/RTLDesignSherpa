# TASK-004: investigate restructuring the write path to reach 8 cycles a line

**Priority:** P3
**Status:** closed (2026-12-07)
**Owner:** TBD

Filed 2026-12-06 from basalt ISSUE-006, by the Micro Architect's decision:
an investigation, not an implementation. TASK-003's third slot overlaps
writes, but the single copy engine (8 beats a line plus its turnaround)
and the per-write lookup after WLAST stay serial.

Questions to answer with measurements, then a recommendation:

- **Slot at WLAST.** AWs queue in a small FIFO and the W beats stream into
  the W buffer, so a slot is held only for lookup, copy and `BRESP`
  (about 14 cycles). The early lookup for hits (ISSUE-002) still takes a
  slot at AW when one is free. What does it cost in area, and what does it
  do to the formal surface?
- **Copy while the beats arrive, for allocating writes.** A whole-line,
  write-back-allocate write could take its way at AW, like a hit does. That
  needs a way to back out when a strobe turns out partial: the way is not
  validated until WLAST, and the write is then passed through from the W
  buffer.
- **The lookup after WLAST:** can the deferred lookup start on the WLAST
  cycle itself without a new path from an input pin?
- **What bounds the stream after each change:** the W channel (8 a line),
  the copy engine, or the array write port shared with fills.

Output: a short write-up in this file. For each structure: the cycles a
line measured in `test_basalt_latency`'s stream (a prototype in a branch is
fine), area out of context, and the formal changes it needs. Then a
recommendation for the Micro Architect.

## Assessment (2026-12-07, before any prototype)

**Where the gap is now.** TASK-003's third slot already puts writes that fit
in the cache at the W channel's bound: 16k-128k, depth 4/16, 8.08 cycles a
line, 1.00-1.06x the bypass (board, `wrslots_2026-12-06`). The gap left is
over capacity, where allocating writes evict dirty lines:

| Row (3 slots, victim 4) | basalt cycles a line | bypass | dirty victims / lines |
|---|---|---|---|
| 256k d4 / d16 | 9.48 / 9.47 | 8.44 / 8.01 | 2,048 / 4,096 |
| 1m d4 / d16 | 10.57 / 10.57 | 8.43 / 8.00 | 14,336 / 16,384 |

Both rows fit 8.08 + 2.8 x (dirty fraction): each dirty victim adds about
2.8 cycles over the W bound.

**Mechanism (from the RTL; a model, to be confirmed by a trace).**
1. **Slot lifetime.** A dirty allocating write holds its slot for AW, 8
   beats, the 3-cycle deferred lookup, and then the victim copy. The copy
   presents 8 beats; a capture cycle comes before the next line can start,
   then `r_copied`, then `r_ws_go`, about 11 cycles in all. After that come
   the 8-beat copy into the array and B. That is about 32-33 cycles, so
   3 slots give about 10.7 cycles a line, matching the 10.57 measured.
2. **Victim lifetime.** At 4 slots the slot bound moves to about 8.2, and
   the victim buffer becomes the bound: `vict_full` goes from 280 to 13,433
   of 16,384 lines at 1m d4, and the rate is 10.26 a line. Each of the 4
   entries is held from reservation through copy, drain and memory's BRESP,
   about 41 cycles (inferred from 10.26 x 4).

The model's consequence: no slot-side change alone reaches 8 over capacity,
because the victim buffer then bounds it. Getting below about 10 needs both
a shorter or more parallel slot lifetime and more than 4 victim entries.

**Options.** The two "cycles a line" columns are projections from the model,
not measurements.

| Option | Over capacity alone | With V 8 | Cost | Formal |
|---|---|---|---|---|
| (a) VICTIM_DEPTH range 1..8 | about 10.6 (slot-bound at 3) | -- | victim RAM 8 lines of distributed RAM, 4 more entries' line, set and way, and owner compares; AWID needs 4 bits (rig has 8) | none structural; formal runs V 1 |
| (b) WR_SLOTS 4 (exists) | 10.26 (measured, victim-bound) | about 8.2-8.3 | +258 LUT over 3 slots (measured) | 4 slots not proven; the generalised harness could run FWS=4, probably about 4x the 3-slot run time again |
| (c) copy-engine and go handoff trims: no capture bubble between lines, go on the beat-7 capture instead of after `r_copied` | about 10.0 at 3 slots | helps both lifetimes by about 2 | small, local | `ap_fence` / `ap_fill_ar_after_vic` cases re-proven; mutation |
| (d) slot taken at WLAST (AW FIFO; W buffer owned by AW order) | victim-bound, about 10.3 | about 8.1 (slot lifetime about 23 / 3) | AW FIFO, W-buffer ownership decoupled from slots; early hit lookup still at AW | large: the W-buffer prefix invariants and pointer tracker rewritten again |
| (e) victim copy started at AW for a whole-line write-back-allocate candidate (the victim choice does not depend on strobes) | victim-bound | about 8.1 | a lookup and victim reservation at AW, and a back-out when the strobes turn partial (the eviction stands: a clean way, no harm) | new verdict point; T5 and `ap_t5_alloc` re-argued |
| (f) lookup on the WLAST cycle | -1 to -2 cycles of slot lifetime | small | a path from `s_axi_wlast` / `wstrb` into the lookup (timing risk) | small |
| (g) copy-in while beats arrive (the original question 2) | no gain here: with a dirty victim the way cannot be written before the victim copy, and fit writes are already at the W bound | -- | the back-out machinery | large |

**Recommendation.**
1. Add an over-capacity dirty-victim stream to `test_basalt_latency`; it
   is the measurement every option needs. Then confirm the slot and victim
   lifetimes on a trace.
2. Cheapest candidate: (b) + (a), WR_SLOTS 4 with VICTIM_DEPTH 8. This is
   parameters only, but (a) widens PRD D7's victim range, which is the
   Micro Architect's call. Measure in sim, then on the board.
3. Add (c) if the copy-engine handoff is confirmed; it is cheap and helps
   at any geometry.
4. Hold (d) and (e) until (b) + (a) is measured; take one of them only if
   a 4-slot, 8-victim build falls short or costs too much area. Drop (g)
   for this goal.

Not in scope here but seen in the same rows: over-capacity reads after the
write pass (rd2) are 1.35-1.46x the bypass (1m d4: 196,646 counter /
678,942 fixed against 145,994 / 464,699). That is the read path, with dirty
victims copied out before each fill, and a candidate for its own item.

## Result (2026-12-07, steps 1-4 of the recommendation)

The Micro Architect approved steps 1-4 on 2026-12-07. The trace confirmed
the model, and it showed three serial handoffs that parameters alone cannot
remove. Fixing those in the RTL reached the W bound over capacity at
3 slots, so a 4th slot and options (d)/(e) were not needed.

**1. Measurement.** `test_basalt_latency` gained a dirty-victim stream
(`run_dirty`, `cocotb_test_basalt_dirty_stream`). It runs a clean control
stream, fills WAYS dirty lines in 4 sets, then runs 64 allocating writes
that each evict a dirty line. There are 18 cells: WR_SLOTS {2,3,4} x
VICTIM_DEPTH {2,4,8} x memory delay {1,16}. Each cell has exact expected
values for total cycles, cycles a line, and slot and drain occupancy. The
trace (busy events on the array write port, copy capture and memory W)
gave:
- A dirty write held its slot about 30 cycles. 3 slots therefore gave
  10.36 a line.
- The copy engine took 9 cycles a line: 8 beats plus a capture bubble.
- The drain sequencer took 10 cycles a burst: IDLE, then AW, then 8 W.
- With DRAM's B latency added, a victim entry's lifetime bounds a 4-entry
  buffer.

**2-3. RTL (basalt_ctrl, basalt_victim, basalt_top).**
- **The write copy follows the victim's copy-out beat by beat.**
  - A dirty victim no longer holds `r_ws_go`.
  - The slot's array write of beat b waits until the copy-out has read
    beat b through port B. `basalt_victim` exports this as `vic_rd_e` /
    `vic_rd_n`; `w_ws_vsafe` in `basalt_ctrl` gates on it.
  - A dirty write's slot time drops from 30 to 21 cycles.
- **The copy engine runs back to back.** A separate read pointer,
  `r_cpp`, advances on beat 7, which removes the capture bubble. The
  engine now takes 8 cycles a line.
- **The drain sequencer is pipelined.** An AW stage feeds a 2-place W
  queue, so the next AW is issued under the current burst's W beats.
- **VICTIM_DEPTH range 1..8.** PRD D7 is widened to 1..8; the check in
  `basalt_top` now accepts 1..8.

**Sim, dirty stream, cycles a line (exact, at memory delay 1 / 16):**

| Build | md 1 | md 16 |
|---|---|---|
| before, 3 slots victim 4 | 10.36 | 10.36 |
| before, 4 slots victim 8 | 9.19 | 9.51 |
| after, 3 slots victim 4 | 8.00 | 10.11 |
| after, 3 slots victim 8 | 8.00 | 8.00 |
| clean control | 8.00 | 8.00 |

The one-at-a-time latencies are unchanged. The basalt func regression is
58/58 (40 earlier cells plus 18 new dirty cells), rc=0.

**Formal (FWS 3, V 1).**
- New property `ap_wr_after_vic` in p_fence: a slot's array write into an
  uncopied victim's `{set, way}` rewrites only a beat that the copy-out
  has already read. It uses helper `ap_inv_vce` and a ghost mask of the
  beats read.
- New cover `cp_wr_follow` (warm step 25).
- The drain-queue invariants were rewritten.
- All ten prove groups PROVED (85-453 s). prove_cold (55 asserts, 334 s),
  prove_cold_exokay (381 s) and init (14 s) also PASS.
- cover_cold reached 28/28 (1645 s).
- The warm cover TIMED OUT at 24/28. It ran alongside cover_cold and a
  mutant BMC. The four covers it missed are all reached cold.
- Mutants:
  - Gate forced open: fails `ap_wr_after_vic` at BMC step 24 and in
    induction.
  - Gate off by one: fails at BMC step 24 and in induction.
  - Drain AW guard removed: equivalent at V 1 (p_proto PROVED). The
    func regression kills it (2 of 58 cells fail).

**Board (Genesys2, 3 slots,** `build-gabbro/results/dirty_2026-12-07/`**).**
Both builds passed 30/30 rows with 0 failures. Over-capacity write passes,
cycles a line:

| Row | before (v4) | t4 v4 | t4 v8 | bypass |
|---|---|---|---|---|
| 256k d4 / d16 | 9.48 / 9.47 | 9.04 / 9.04 | 8.07 / 8.07 | 8.44 / 8.01 |
| 1m d4 / d16 | 10.57 / 10.57 | 9.81 / 9.81 | 8.12 / 8.12 | 8.43 / 8.00 |

- With victim 8, basalt runs at 0.96-1.01x the bypass over capacity.
- Victim-full events at 1m d4 fall from 10,411 lines (v4) to 187 (v8).
- Fit rows and every read pass are unchanged.

**Area and timing.**
- The RTL change is area-neutral: t4 v4 is 9,313 LUT / 5,946 FF against
  9,323 / 5,936 before.
- Victim 8 costs +367 LUT (9,680 / 6,163).
- t4 v8 met timing at 100 MHz with the 0.2 ns budget over three
  placements:
  - AltSpreadLogic_high: WNS +0.230, WHS +0.015. The worst path is
    gabbro's reset fanout; no basalt path is among the 20 worst.
  - Explore: +0.737.
  - ExtraNetDelay_high: +0.845.

**Recommendation and what the rig adopts.**
- Keep the three RTL changes.
- `gabbro_ext_client` defaults to 3 write slots with VICTIM_DEPTH 8. The
  bitstream is kept in the results dir.
- WR_SLOTS 4 is not needed for this goal. It stays a supported value
  (sim and board only).
- (d) and (e) are not needed: 8 cycles a line is reached without them.
- (f) and (g) are dropped.

**Still open, and out of scope here:** over-capacity reads after the write
pass (rd2) are unchanged at 1.35-1.46x the bypass. That gap is the read
path and is a candidate for its own item.

Closed 2026-12-07: the Micro Architect confirmed the adopted geometry,
3 write slots with victim 8 on the Genesys2 rig (the approved step 2 had
named 4 slots with victim 8). Committed 353d618f4 and e47ecf634.

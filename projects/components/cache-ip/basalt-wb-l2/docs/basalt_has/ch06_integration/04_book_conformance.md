<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/sean-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/sean-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/sean-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/sean-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# Conformance to Chinnakonda

The Micro Architect asked (2026-12-01) that basalt follow the guidelines of Murali Chinnakonda, *Designing a Multiprocessor Cache Subsystem*. Every guideline that bears on a last-level cache was checked against the PRD, this book and the MAS; the result after the same day's revisions is below. It was rechecked row by row against the current MAS and RTL on 2026-12-10 (basalt TASK-008, after an external conformance review): rows that basalt meets only in a bounded or partial form moved to their own table. Section numbers are the book's own headings (the converted files carry different prefixes).

The book's model is an inclusive cluster L2 that is itself the coherency point and talks ACE to the system interconnect. basalt is a memory-side L2 below onyx, so some guidance does not apply; each such row says why, from basalt's position.

## Followed

| Book | Guideline | Where basalt follows it |
|---|---|---|
| §10.1 | Banks at least the number of masters sending at once | One master port, one bank; `BANKS` reserved (PRD D5) |
| §10.0 | Bandwidth matters more than latency for a shared L2 | One lookup per three cycles (four after a tag write), at least two per line transfer; the claim is measured per cell (PRD criterion 5) |
| §10.3.3 | Return beat 0 first | Fills are INCR from the line base (Chapter 4.2) |
| §10.10 | Size the miss buffers from the loaded latency; know the unloaded latency too | `MSHR_COUNT` from the formula, swept; latency sweep and depth-1 hit latency measured (Chapter 3.3, 6.2) |
| §10.10 | A similar outstanding budget is needed for writes | Up to `VICTIM_DEPTH` drains plus one pass-through write outstanding (Chapter 3.4) |
| §10.10 | Separate read and write channels | AXI4 on both ports |
| §9.10.2 | Fills have the highest priority for the array | Write port: fills first (MAS 2.3) |
| §10.10.3.2 | Front-end victimization; an index with every way reserved blocks | Victim chosen with the hit compare; reserved ways (Chapter 3.2, MAS 1.1) |
| §10.10.3.1.1 | Reserve a victim buffer per fill; no reservation for a clean victim when no Evict is owed | Slot reserved at miss start for dirty victims only (Chapter 3.4) |
| §10.10.1 | L2 writes are not posted: keep the address until `BRESP`; hold off same-address reads until then | Victim entries own their lines until `BRESP` (Chapter 3.4, T5) |
| §10.12.1 | Make the read-after-write check in the L2, keep the bus interface shallow and posted | Owner CAMs in `basalt_ctrl`; posted master skids (Chapter 3.2) |
| §10.10.2 | Unique write IDs for victims | `AWID` = the victim entry (Chapter 4.2) |
| §7.7.1, §10.8.2 | An accepted write completes without depending on any other operation | A write's `BRESP` never waits on upstream R (Chapter 3.4, T6) |
| §7.19, §10.12.3 | Never a read and a write to the same address in flight at once | One owner per line (T5) |
| §8.2 item 4 | Reserve entries so no buffer fills with entries that cannot leave | Resources taken whole at the verdict; every read owns its line buffers from acceptance (MAS 2.2, 2.8) |
| §8.3 | No fixed priority without a bound | Write port yields after one fill burst; bounded replay pick; round-robin R pick and write side (MAS 2.3, 2.5, 2.7) |
| §8.1 | No retry loop that cannot progress | Errored fills answered once, never re-fetched (Chapter 3.3) |
| §10.13.4 | A posted write's error can arrive after the writer has moved on, and must still be reported (the book's case: wait for every write before a CPU sleeps) | Drain errors counted and reported on MonBus; the upstream write they belong to was answered earlier (Chapter 3.4) |
| §9.10.7, §7.14 | Device reads come from the end point; a device write completes with the end point's response | Device accesses evict and pass through (Chapter 3.1, T7) |
| §14.2, §14.37 | The outer attributes govern the last-level cache: non-cacheable must not allocate | Only write-back-allocate traffic allocates (Chapter 3.1) |
| §9.10.12, §14.5 | With mismatched attributes either result is allowed, provided nothing hangs | Modifiable non-allocating hits served from the held line (Chapter 3.1) |
| §7.14 | Non-cacheable data goes only to its requester | Pass-throughs never install (Chapter 3.1) |
| §7.12, §14.36 | Unsupported exclusives must fail, not loop | `AxLOCK` dropped, never `EXOKAY` (Chapter 4.1) |
| §14.38 | `AxPROT` may drive firewalls | Fills and drains carry `3'b000`; memory must not filter on it (Chapter 4.2) |
| §7.16.1.3 | Maintenance to the point of coherency must reach the last-level cache | basalt is the point of coherency; no master reaches memory except through it (Chapter 2.3) |
| §14.21-14.22 | Zero and sparse strobes are legal | Strobes classify and merge (Chapter 3.1) |
| §7.1 | Use a standard bus and reuse its monitors | AXI4 and the RDS-DV BFMs (Chapter 6.1) |
| §10.15 | Configuration writes need a path outside the functional queues | No CSRs; tallies through `monbus_tally_axil` (Chapter 2.3) |

: Table 6.4: Guidelines basalt follows

## Followed in part

| Book | Guideline | What basalt does, and where it falls short |
|---|---|---|
| §10.9 | The bank is the point of serialization; accesses to one address are linked and the older finishes before the next is picked; a replay queue holds waiters | Serialization: the one lookup and the one-owner rule (Chapter 3.2); waiters wait in the read table and the write slots; different addresses in any order, as the book allows. Not by age: writes reach the lookup in AW order, but the reads waiting on one line are offered together when it is released, and the read table's index pick, not age, chooses among them |
| §9.3 | Pick the oldest ready entry | A bounded form only: the hybrid slot pick takes the lowest eligible entry and passes an entry at most `(SLOT_PICK_T + 1)(RD_INFLIGHT - 1)` times while it stays eligible (Chapter 3.2). Reads on different IDs may complete out of AR order, as AXI allows |
| §10.10, §9.10.4 | Cover what the levels above can issue; add margin | The sizing formula is followed and swept, but 8 MSHRs cover fewer than onyx's 18 possible slots; the shortfall is stated (Chapter 3.3) |
| §9.10.2 | Read the victim out before the miss is sent | The purpose, not the sequence: a dirty victim's fill AR leaves once its copy-out has started (the same cycle when the copy engine is idle), and every victim beat is read before the fill can write it, by construction (TASK-007; MAS 2.4; formal `ap_fill_after_vic`, `ap_inv_evd`). A speculative AR adopted by a miss whose victim needs a job is skipped and reissued for the same reason. The drain overlapping the fill is §10.10.3.2's front-end victimization (Table 6.4) |
: Table 6.5: Guidelines followed in part

## Deliberately not adopted

| Book | Guideline | Why not, for v1 |
|---|---|---|
| §10.14 | LRU is blind in a non-L1 cache; RRIP is the starting point | LRU kept for the cache simulator's parity (PRD criterion 2); RRIP a recorded hook (Chapter 3.5, 6.3) |
| §9.10.7, §10.9.1 | A Device load waits for earlier Device writes' `BRESP`, checked at every cache level; Device accesses keep program order | No such check: a Device read and an earlier Device write to another address are not ordered against each other, and Device reads on different IDs may complete out of order. What basalt keeps: a Device write's `BRESP` is the end point's (Chapter 3.4), so an issuer that waits for `BRESP` before a dependent Device read keeps program order through basalt; same-ID reads stay in order (T3) |
| §9.10.3 | Quote load-to-use latency | basalt quotes L2-only handshake latencies at its slave port (MAS 3.1): load-to-use runs from an L1's access, and basalt's rigs have no L1. Comparing basalt configurations with them is the use the book allows; basalt against the bypass is not |
| §8.0 | Design breakers (hang detectors with an exit) liberally | House rule: hang detection belongs to the AXI monitor on the ports; basalt proves its waits bounded instead (MAS 2.8) |
| §10.9.2, §9.10.6 | Allow many outstanding non-cacheable accesses | One read and one write pass-through; v1 traffic has few (Chapter 1.2, 6.3) |
| §10.10.1 | Free a victim's data at W acceptance | Kept until `BRESP`; a recorded hook if the buffer limits drains (Chapter 6.3) |
| §11.4.1 | Allocation hints on full-line writes | basalt reads the allocate bits of `AxCACHE` and nothing else |
| §13.5 | Prefetch into the L2's miss pool, capped per core | Prefetch is a non-goal; recorded hook (Chapter 6.3) |

: Table 6.6: Guidelines deliberately not adopted

## Not applicable to a memory-side L2

| Book | Guideline | Why it does not apply |
|---|---|---|
| §10.4, §10.5 | Inclusion and L1 tracking (tag copy, L1ID bits, snoop filter); an exclusive L2 must snoop the CPUs | No snoop port and no back-invalidate path (PRD D3) |
| §10.6, §10.7 | MOESI and L1ID upkeep; where the coherency logic lives | onyx is the coherency point (PRD D1, D2) |
| §10.14 | Prefer victims no L1 holds | basalt has no L1 presence information |
| §10.8.1, §7.8 | Snoop responses must always progress (snarf) | No snoop port; basalt relies on the caches above doing it (Chapter 2.3) |
| §10.11 | CleanUnique livelock | No ownership requests below onyx |
| §10.13.1-10.13.2 | Barrier and DVM completion | No barriers or DVM below onyx |
| §10.13.5-10.13.6, §14.27 | Power-down flush | One power domain (Chapter 1.2) |
| §10.12, §7.23 | Asynchronous bridge, ACLKEN | One clock with onyx |
| §7.22, §14.39 | RACK / WACK | AXI4 |
| §7.17 | Read-after-read ordering | The load / store unit's concern; T5 keeps a hit from passing a same-line miss |
| §10.2 | Tag in 1-2 cycles, data in 3-4 | FPGA block RAM with a one-cycle registered read |
| §10.3.1-10.3.2 | Distributed banks with per-bank buffers and a hash | Applies when `BANKS > 1` is built (Chapter 6.3) |

: Table 6.7: Guidelines that do not apply

The book is silent on ECC for an L2, on QoS and on clock gating within the chapters checked; basalt's non-goals cover them.

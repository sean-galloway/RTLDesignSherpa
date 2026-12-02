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

# Lookup and the Verdict

**Unit:** `basalt_ctrl`.

## The pick

Candidates each cycle:

1. **Retire** (at most one per cycle): an MSHR's install, a victim entry's release, a pass-through register's release, the end of a write hit.
2. **Replay**: parked pieces whose owner has retired. They wait in the **park list** (`PARK_DEPTH` entries, default `MSHR_COUNT + 2`); the choice among ready entries is onyx's `slot_pick` (lowest ready by default, the turn-holder from `r_park_ptr` once `r_park_ovt` reaches `SLOT_PICK_T`), so a ready waiter is passed at most `(SLOT_PICK_T + 1)(PARK_DEPTH - 1)` times (Chinnakonda §9.3 asks for oldest-first; this is the bounded form the family uses).
3. **New piece**: the front end's AR or AW piece, alternating when both are offered.

Retires are bounded in number (each retire is the end of an owner, and owners are bounded), so they cannot starve replays or new pieces indefinitely. A full park list stops new pieces; retires and replays continue and drain it. Parked pieces wait only on owners, never on upstream R, so the park list always drains.

## The verdict

| Verdict | When | Action |
|---|---|---|
| `WAIT` | the line has an owner, or a set conflict | park (or squash and re-present for a set conflict) |
| `HIT` | Valid tag match, class not Device | read piece: a hit job into the reserved hit buffer; write piece: the piece becomes the line's **write-hit owner** until its last array beat, then an array write and Dirty set |
| `ALLOC` | `RD_LINE` / `WR_LINE`, miss, a free MSHR, and a victim slot if the victim is dirty | take the MSHR, reserve the way, invalidate its tag, start the victim job; a read issues its fill after the victim job (Chapter 2.4) |
| `EVICT` | Device class, Valid tag match | the line leaves the array: invalidate the tag; a dirty line goes to the victim buffer and drains; the piece parks on that victim entry and replays as a miss |
| `PASS` | non-allocating class and miss, and the pass-through register for its direction free | take the register (it owns the line) and forward the piece (a Device burst: after its last piece, the whole burst) |
| `WAIT` (resource) | allocating miss with no MSHR or no victim slot; pass-through register busy | park; counted as `MSHR_FULL` / `VICT_FULL` |

: Table 2.2: Verdicts

**Device accesses complete at the end point** (Chinnakonda §9.10.7, §7.14): a Device read is never served from the array and a Device write is never merged into it; a line basalt holds is evicted first, so memory holds the newest bytes when the Device access reaches it (T1 holds).

**Non-allocating, modifiable hits** (`RD_NA`, `WR_NA`, `RD_PART`, `WR_PART`) are served from, or merged into, the line basalt holds: the line is cacheable data aliased by a weaker attribute, and serving it keeps T1 (Chinnakonda §9.10.12: with mismatched attributes the result may be either, provided nothing hangs).

## Two pass-through registers

One for reads, one for writes, so a pass-through read whose upstream R is slow never holds a write (Chapter 2.8). Each owns its piece's line (or a Device burst's lines) until memory's last beat (a read) or `BRESP` (a write). One of each in flight caps non-cacheable and Device throughput; that is a recorded v1 limit (HAS 1.2, Chinnakonda §10.9.2).

## Tag writes

The tag array's one write port is shared by the init sweep, installs (retire), invalidations (allocation, eviction) and Dirty sets (write hits), all of which leave the act stage or the retire slot one per cycle.

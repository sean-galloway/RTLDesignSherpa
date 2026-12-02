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

1. **Retire** (at most one per cycle): an MSHR's install, a victim entry's release, the pass-through register's release.
2. **Replay**: parked pieces whose owner has retired. They wait in the **park list** (`PARK_DEPTH` entries, default `MSHR_COUNT + 2`); the choice among ready entries is onyx's `slot_pick` (lowest ready by default, the turn-holder from `r_park_ptr` once `r_park_ovt` reaches `SLOT_PICK_T`), so a ready waiter is passed at most `(SLOT_PICK_T + 1)(PARK_DEPTH - 1)` times.
3. **New piece**: the front end's AR or AW piece, alternating when both are offered.

A full park list stops new pieces (a piece that would have to park has nowhere to go); retires and replays continue, so the list drains.

## The verdict

| Verdict | When | Action |
|---|---|---|
| `WAIT` | the line has an owner, or a set conflict | park (or squash and re-present for a set conflict) |
| `HIT` | Valid tag match | read piece: queue a hit job; write piece: an array write behind the fence, set Dirty |
| `ALLOC` | allocating class, miss, a free MSHR, and a victim slot if the chosen victim is dirty | take the MSHR, reserve the way, invalidate its tag, queue the victim job; a read issues its fill |
| `PASS` | non-allocating class and miss, and the pass-through register free | take the pass-through register (it owns the line) and forward the piece |
| `WAIT` (resource) | allocating miss with no MSHR or no victim slot; pass-through register busy | park; counted as `MSHR_FULL` / `VICT_FULL` |

: Table 2.1: Verdicts

## Victim way choice

An invalid, unreserved way first; else `l1_repl`'s choice; if that way is reserved by an in-flight MSHR in the set, the first unreserved way (counted as `REPL_FALLBACK`). If every way in the set is reserved, `WAIT`.

## Tag writes

The tag array's one write port is shared by the init sweep, installs (retire), invalidations (allocation) and Dirty sets (write hits), all of which leave the lookup's act stage, so at most one is issued per cycle and no arbitration beyond the pick is needed.

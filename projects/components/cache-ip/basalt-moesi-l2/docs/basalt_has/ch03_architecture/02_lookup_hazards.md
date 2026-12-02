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

# Lookup, Hazards and the One-Owner Rule

## One lookup per cycle

All requests reach the tags through one lookup stage. Its candidates, in the order they are favoured:

1. **Retires** -- an MSHR's tag install, a victim entry's release. These must always make progress (they are what every waiter waits for).
2. **Replays** -- requests that waited on an owner and are now free to look up again. Several can be ready together; the choice among them is onyx's hybrid slot pick (`SLOT_PICK_T`), so a waiter is passed at most `(T + 1)(W - 1)` times while it stays ready, `W` the number of waiting entries.
3. **New requests** -- the front end's AR and AW heads, alternating when both are present.

The tag array is read in the lookup cycle; the miss file's and victim buffer's line CAMs compare in the same cycle; the verdict is formed one cycle later (MAS 2.2).

## The one-owner rule (T5)

At any time a line has at most one owner among:

- **an MSHR** (a fill or a write allocation in flight),
- **a victim-buffer entry** (a dirty line on its way to memory, until memory's `BRESP`),
- **a pass-through** (a forwarded request until its response).

A request that finds its line owned is parked and replayed when the owner retires. This is what makes the flows of Chapter 3.1 safe to run concurrently: no two structures can hold different versions of the same bytes, and no read can overtake a write to the same line in basalt. It also covers the read-after-write hazard against a victim drain that Chinnakonda §10.10.1 places in the L2.

## Way reservation

An allocation picks a victim way and reserves it until the MSHR retires; the replacement choice for any later miss in that set skips reserved ways. If every way of a set is reserved, a miss to that set waits until one retires (Chinnakonda §10.10.3.2).

## Why a second read waits rather than merges

jet J3 merges same-line misses. basalt's upstream is onyx, which never has two reads of one line in flight (onyx's per-line lock), so a same-line second request is rare: an IO access, or a write behind a read. Waiting keeps the one-owner rule exact and the formal surface small; a merge can be added if the counters show the waits matter.

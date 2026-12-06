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

All requests reach the tags through one lookup stage, the point of serialization (Chinnakonda §10.9: the point of serialization is in the bank). Its candidates, in the order they are favoured:

1. **Retires** -- an MSHR's install, a victim entry's release, a pass-through's end, a write hit's end. These are what every waiter waits for, and there are at most as many as there are owners.
2. **Replays** -- requests that waited on an owner and are now free to look up again. Several can be ready together; the choice among them is onyx's hybrid slot pick (`SLOT_PICK_T`), so a waiter is passed at most `(T + 1)(W - 1)` times while it stays ready, `W` the number of waiting entries. The book asks for oldest-first (§9.3); this is the bounded form the family already proves.
3. **New requests** -- the front end's AR and AW pieces, alternating when both are present. A read is offered only when a hit buffer is free for it (MAS 2.1).

The tag array is read in the lookup cycle; the owner CAMs compare in the same cycle; the verdict and the victim way are formed one cycle later (MAS 1.1).

## The one-Micro Architect rule (T5)

At any time a line has at most one owner among:

- **an MSHR** (a fill in flight),
- **a victim-buffer entry** (a dirty line on its way to memory, until memory's `BRESP`),
- **the write slot** (the one upstream write in flight: a hit or allocation until its last array beat, a pass-through or Device write until memory's `BRESP`; a Device or odd-shaped write owns every line it touches),
- **the read slot** (a pass-through or Device read, until memory's last beat; likewise over every line it touches).

A request that finds its line owned waits and is looked up again when the owner releases it. No two structures can hold different versions of the same bytes, and no read can overtake a write to the same line in basalt. The read-after-write check against an outstanding write is made here, in the L2, not in the bus interface, which stays shallow and posted (Chinnakonda §10.12.1, §10.10.1).

## Way reservation

An allocation picks a victim way and reserves it until the MSHR retires; the replacement choice for any later miss in that set skips reserved ways. If every way of a set is reserved, a miss to that set waits until one retires (Chinnakonda §10.10.3.2).

## Why a second read waits rather than merges

jet J3 merges same-line misses. basalt's upstream is onyx, which never has two reads of one line in flight (onyx's per-line lock), so a same-line second request is rare: an IO access, or a write behind a read. Waiting keeps the one-Micro Architect rule exact and the formal surface small; a merge can be added if the counters show the waits matter.

## When the park list is full

New pieces stop, reads and writes alike, until replays drain it. At the defaults the list (`MSHR_COUNT + 2` = 10) is sized to the waiters onyx can create; "MSHR full stalls only new misses" (Chapter 3.3) holds while the list has room.

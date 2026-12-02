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

# Write Path, Victims and Completion

## One write at a time

basalt processes one write burst at a time, from AW to `BRESP`. onyx never presents more than one, so nothing is lost on the measured system, and per-ID `B` order (T3) holds trivially.

## Allocating writes

A `WR_LINE` that hits overwrites the line; one that misses allocates a way (capturing a dirty victim first) and needs no fetch, because every byte is overwritten. In both cases `BRESP` returns once the last beat is in the array. Early completion is safe because every later read of the line passes through basalt, which then holds the newest bytes (T4).

## Partial writes

A `WR_PART` that hits merges under its strobes and sets Dirty. One that misses passes through to memory unchanged; basalt returns memory's `BRESP`. A non-modifiable write that hits is merged too: bypassing a line basalt holds dirty would leave memory and basalt disagreeing.

## Victims

When an allocation evicts a dirty line, the line is copied into a victim-buffer slot reserved at miss start, before the fill can overwrite the way (front-end victimization, Chinnakonda §10.10.3). Reserving the slot at miss start avoids the deadlock of §10.10.3.1.1, a fill holding its data with no victim buffer free (T6). Victims drain oldest-first through the master port's write channel. An entry keeps its address until memory's `BRESP` (§10.10.1), and while it does it owns the line (T5).

Victim buffer full stalls only allocating misses that need a dirty victim (jet J5). Clean victims are dropped: with no snoop filter below basalt there is no Evict to send (§10.10.3.1.1).

## The master port's write channel

Victim drains and pass-through writes share it, one burst at a time, round-robin. A drain depends only on memory's write channel, never on a fill, so the write side always makes progress.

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

## Upstream writes in flight

basalt holds `WR_SLOTS` upstream writes at a time (2 to 4, a build parameter; 3 on the Genesys2 rig), each from its AW to its `BRESP`. Writes are taken, fed and answered in AW order, so `B` order (T3) holds for every ID; a younger write to a line an older one owns waits for it (MAS 2.6). onyx's write port carries one write at a time, so on the onyx rig basalt never holds two.

## Allocating writes

A `LINE` write that hits overwrites the line; one that misses allocates a way (a dirty victim takes a victim entry, and the beats follow its copy-out beat by beat) and needs no fetch, because every byte is overwritten (Chinnakonda §7.4: a whole-line write has no reason to fetch the line). In both cases `BRESP` returns once the last beat is in the array. Early completion is safe because basalt is the point of coherency (Chapter 2.3): every later read of the line passes through basalt, which then holds the newest bytes (T4).

## Partial and non-allocating writes

A `PART` write that hits merges under its strobes and sets Dirty; one that misses passes through to memory unchanged and returns memory's `BRESP`. An `EP` write (Device, or not regular) walks its lines, evicting any basalt holds (a dirty one drains first), and then goes to memory whole; its `BRESP` is memory's (Chinnakonda §9.10.7: a device write completes only with the end point's response).

## What a write waits on

The W line buffer, the fence against older hit jobs (bounded), the array's write port (fills first, but a write takes it after at most one fill burst, Chinnakonda §8.3), a victim slot, and memory's W / B for a pass-through. Never upstream R: once accepted, a write completes without depending on any other operation (Chinnakonda §7.7.1, §10.8.2).

## Victims

When an allocation, or a Device access, evicts a dirty line, the line is copied into a victim-buffer slot reserved at that moment, before anything can overwrite the way (front-end victimization, Chinnakonda §10.10.3.2). Reserving the slot up front means no fill or write ever holds its data with no victim buffer free (§10.10.3.1.1, T6). Clean victims are dropped: with no snoop filter below basalt there is no Evict to send (same section).

Victims drain oldest-first, and **several drains are outstanding at once** (up to `VICTIM_DEPTH`, plus one pass-through write), each with its own `AWID`: the write side needs its own outstanding budget, not one burst per memory latency (Chinnakonda §10.10). An entry keeps its address until its own memory `BRESP` (§10.10.1: L2 writes are not posted), and while it does it owns the line (T5).

Victim buffer full stalls only allocating misses that need a dirty victim (jet J5).

**A drain answered with an error** is released, counted and reported on MonBus; it is not retried. The upstream write that dirtied the line was answered long before, so the error can only be reported asynchronously (Chinnakonda §10.13.4).

**Drain attributes.** A drain carries `AWCACHE = 4'b1111` and `AWPROT = 3'b000`: basalt does not store the protection of a line's writers, so memory behind basalt must not filter on `AWPROT` (Chinnakonda §14.38).

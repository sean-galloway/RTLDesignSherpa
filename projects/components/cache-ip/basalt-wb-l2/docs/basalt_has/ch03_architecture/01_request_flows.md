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

# Request Classes and Flows

## One lookup per burst

A burst is not split. A full-width INCR or WRAP burst that lies inside one 64-byte line is **regular** and is looked up once. Any other burst (narrow, FIXED, or crossing a line), and every Device burst, is an **end-point** (EP) access: its lines are walked one lookup at a time to evict any copy basalt holds (a dirty one drains first), and then the burst goes to memory whole with its original fields. AXI4 forbids splitting a non-modifiable burst, and the caches above issue only whole lines, so measured traffic never walks; the walk exists so that every legal access is answered correctly (MAS 2.1, 2.2).

A write's shape (and so `EP`) is known at its AW; whether a regular write is `LINE` or `PART` is known once its last beat is in the W line buffer, because a whole-line write needs every strobe. A write is looked up early, from the cycle after its AW: a hit does not depend on the strobes, and a miss whose beats are not all in is looked up again at `WLAST` (MAS 2.6).

## Classes

The outer attributes govern a last-level cache (Chinnakonda §14.2): only write-back-allocate traffic allocates.

| Class | `AxCACHE` | Shape | Hit | Miss |
|---|---|---|---|---|
| `LINE` | write-back with an allocate bit | a whole line (INCR from beat 0 or WRAP 8; a write: every strobe set) | served / overwritten | allocate |
| `PART` | modifiable: Normal Non-cacheable, write-through, write-back with or without allocate | regular, not `LINE` | served / merged | pass through |
| `EP` | Device (non-modifiable), or any | not regular (narrow, FIXED, line-crossing), or Device | walk: evict each held line, then pass the whole burst through | the same |

: Table 3.1: Request classes

The caches' fills and write-backs are `LINE`. onyx's absorptions are `LINE` as well since onyx BUG-009 (they carried `AWCACHE` `0000`, Device, and so were `EP`, before it).

A modifiable non-allocating hit is served from, or merged into, the line basalt holds: the line is cacheable data aliased by a weaker attribute, and serving it keeps T1 (Chinnakonda §9.10.12 allows either result with mismatched attributes, provided nothing hangs). A Device access never completes in the array: device loads come from the end point and a device write completes only with the end point's response (Chinnakonda §9.10.7, §7.14), so the held line is evicted first and memory is current when the Device access reaches it.

## Flows

| Class | Hit | Miss |
|---|---|---|
| `LINE` read | Burst from the array into a hit buffer | Allocate an MSHR and a way; copy out a dirty victim; issue the fill once the copy-out has started; forward the fill's beats into the way and upstream |
| `LINE` write | Overwrite the line, set Dirty | Allocate a way (a dirty victim takes a victim entry); write the beats behind the victim's copy-out; Valid + Dirty from the verdict |
| `PART` read | Beats from the array | Pass through |
| `PART` write | Merge under strobes, set Dirty | Pass through |
| `EP` | Walk: evict each held line (a dirty one drains), then pass the whole burst through | the same |

: Table 3.2: Flows by class and lookup result

A write's `BRESP` returns once its last beat is in the array for a hit or an allocation, and with memory's `BRESP` for a pass-through or an end-point write. An access whose line has an owner waits and is looked up again when that owner retires (Chapter 3.2).

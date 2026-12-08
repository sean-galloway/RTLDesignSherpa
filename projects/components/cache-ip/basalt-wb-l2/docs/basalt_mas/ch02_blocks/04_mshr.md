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

# Miss File

**Unit:** `basalt_ctrl`. `MSHR_COUNT` entries, used by read allocations only; a write allocation is owned by the write slot.

| Field | Meaning |
|---|---|
| `busy` | the entry owns its line (from the verdict to the last fill beat, or to an errored fill's invalidation) |
| `line`, `set`, `way` | the line (CAM key) and its way |
| `ent` | the waiting read's read-table entry |
| `vh`, `vi` | a dirty victim, and its victim entry |
| `vd` | `vic_done`: the victim is copied out (or there was none) and no hit job on the way is unfinished |
| `ar` | the fill AR is loaded |
| `beat`, `err` | fill beats written; an error response seen |

: Table 2.6: MSHR entry

## Fill

The fill AR (`ARID` = entry index, the line base, `ARLEN` 7, full width, INCR, `ARCACHE` `1111`, `ARPROT` `000`) is offered **once `vd` is set** (Chinnakonda §9.10.2, §10.10.4: read the victim out before the miss is sent), round robin with the pass-through read. When the victim is clean (or the way invalid) and no hit job is reading the way, `vd` is set at allocation and the fill is an AR candidate in its own verdict cycle, so its AR is in the AR register the cycle after the verdict (TASK-005, 2026-12-08; it was two cycles later: `busy`, then `vd`, then the AR register). A dirty victim's fill still waits for `vd` from the copy-out. Each beat is routed by `RID`, written into the way (taking the write port, Chapter 2.3) and into the read's memory buffer in the same cycle: every fill is forwarded, so memory's R channel and the MSHR never wait for upstream R.

## Retire

After the eighth beat the entry is free; its line's data is in and its tag was written at the verdict. **An errored fill** (any beat not `OKAY`) has already sent its error upstream with the beats; the entry stays busy and takes a pick cycle to invalidate its way, then frees. The read is answered once and never re-fetches (Chinnakonda §8.1).

## Why second requests wait

onyx never has two reads of one line in flight, so a second access to an MSHR's line is an IO access or a write. It waits on the MSHR and is looked up again after it frees. No merge logic, no secondary-miss list.

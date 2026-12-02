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

**Unit:** `basalt_mshr`. `MSHR_COUNT` entries.

| Field | Meaning |
|---|---|
| `vld` | entry in use |
| `line` | the line (CAM key) |
| `set`, `way` | the reserved way |
| `kind` | `FILL` (a read allocation) or `WRITE` (a write allocation, no fill) |
| `vic_done` | the victim job has finished (copy or fence) |
| `ar_sent` | the fill AR has been taken by memory |
| `beats` | fill or write beats written into the array |
| `req_id`, `fwd` | the waiting read's upstream ID; whether its beats go to the forward buffer |
| `err` | the fill returned an error response |

: Table 2.5: MSHR entry

## Fill

The fill AR (`ARID` = entry index, the line, `ARLEN` 7, full width, INCR from the line's base, so beat 0 first, Chinnakonda §10.3.3) is offered to `axi4_master_rd` **once `vic_done` is set**: immediately for an invalid or clean victim, after the copy for a dirty one (Chinnakonda §9.10.2, §10.10.4: read the victim out before the miss is sent). A fill beat then waits only for the data array's write port, which it takes first (Chapter 2.3), so memory's R channel is never held by a fill. Several fills are outstanding; their beats are routed by `RID`.

## Forwarding

At the fill's first beat, if the forward buffer is free, the fill takes it (`fwd` = 1) and every beat is written both into the array and into the buffer; the R pick sends the buffer upstream. If the buffer is busy the fill is installed without forwarding and its read replays as a hit after the install.

## Retire

After the eighth beat, the entry requests the retire slot: install `{valid, dirty = (kind == WRITE), tag}`, update `l1_repl` for the way, release the reservation, wake parked pieces, free the entry.

**A fill with an error response** installs nothing. If it was forwarded, the error has gone upstream with the beats. If not (`fwd` = 0), the entry keeps the way reserved and hands its waiting read a hit job on that way flagged `err`, so the read receives the beats with the error `RRESP`; then it invalidates the way and frees. The read is answered once, with the error, and never re-fetches (Chinnakonda §8.1: no retry loop that cannot progress).

## Why second requests park

onyx never has two reads of one line in flight, so a second piece to an MSHR's line is an IO access or a write. It parks and replays after the retire. No merge logic, no secondary-miss list.

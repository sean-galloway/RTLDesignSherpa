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
| `req_id`, `fwd` | the waiting read's upstream ID; whether its beats are being forwarded |
| `err` | the fill returned an error response |

: Table 2.3: MSHR entry

## Fill

The fill AR (`ARID` = entry index, the line, `ARLEN` 7, full width, INCR) is offered to `axi4_master_rd` at the act stage; several fills are outstanding and their R beats are routed by `RID`. A fill beat is accepted (`m_axi_rready`) only when the entry's `vic_done` is set and the data array's write port is free (fills have priority, so only a write beat already in progress delays it), and, for a forwarded fill, when the upstream R pick holds the entry (Chapter 2.5).

## Retire

After the eighth beat, the entry requests the retire slot: install `{valid, dirty = (kind == WRITE), tag}`, update `l1_repl` for the way, release the reservation, wake parked pieces on the line, and free the entry. A fill with an error response installs nothing: the way is left invalid and the error has been forwarded to the requester with the beats.

## Why second requests park

onyx never has two reads of one line in flight, so a second piece to an MSHR's line is an IO access or a write. It parks and replays after the retire, as a hit. No merge logic, no secondary-miss list.

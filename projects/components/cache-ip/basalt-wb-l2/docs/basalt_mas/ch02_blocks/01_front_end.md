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

# Read Table, Classes and the ID-Order Stall

**Unit:** `basalt_rtab` (the read side) and `basalt_ctrl` (the write slot).

## Skids and the W line buffer

AR enters through `gaxi_skid_buffer` (depth 2). AW is taken directly into a write slot: `s_axi_awready` is high while the slot the next AW goes to is idle (`WR_SLOTS` upstream writes at a time, Chapter 2.6). W enters the **W line buffer**, a `gaxi_fifo_sync` of `WR_SLOTS` lines (rounded up to a power of two: 16 beats at 2 slots, 32 at 3 or 4) of data, strobes and `WLAST`; `s_axi_wready` is high while it has room and a write is still receiving beats (W in AW order, each write until its `WLAST`), so the buffer holds the beats of up to `WR_SLOTS` writes.

## One lookup per burst

A burst is not split. A full-width INCR or WRAP burst that lies inside one line (INCR ending at or before the line's last beat; WRAP of 2, 4 or 8 beats) is **regular** and is looked up once. Every other burst is an **end-point** (EP) access: its lines are walked one lookup at a time to evict any held copy, and then the burst goes to memory whole, with its original fields (Chapter 2.2). AXI4 forbids splitting a non-modifiable burst, and the house caches issue only whole lines, so nothing measured passes through the walk; it exists so that every legal access is answered correctly.

## Classification

| Class | `AxCACHE` | Shape | Verdicts |
|---|---|---|---|
| `LINE` | write-back with an allocate bit: `[1]` and `[0]` set, `[3:2]` not 0 | a whole line (INCR from beat 0 or WRAP 8; a write: every strobe of every beat set) | `HIT`, `ALLOC` |
| `PART` | modifiable (`[1]` set) | regular, not `LINE` | `HIT` (served from, or merged into, the held line), `PASS` |
| `EP` | non-modifiable (Device), or any `AxCACHE` | not regular (narrow, FIXED, line-crossing), or Device | walk, then `PASS` of the whole burst |

: Table 2.1: Classes by AxCACHE and shape

A read is classified when it enters the read table. A write is classified once its last beat is in the W line buffer, because `LINE` needs every strobe; an EP write needs no data to start its walk and streams its beats to memory after it. The caches' fills and write-backs carry `4'b1111` and are `LINE`. onyx's absorptions carry `4'b1111` since onyx BUG-009 (2026-12-03) and are `LINE`; before it they carried `4'b0000` and were `EP`.

## The read table

`RD_INFLIGHT` entries (default `MSHR_COUNT + 4`), one per accepted read, holding its fields, class, line range, state and two line buffers (Chapter 2.3). The table is both the park list and the ID-order table:

- **T3.** An AR leaves the skid only into a free entry and only when no live entry carries its ID. Reads on distinct IDs (all of onyx's) never wait here; a master that reuses an ID gets its reads one at a time, so per-ID order needs no reorder buffer.
- **Waiting.** An entry whose verdict is `WAIT` keeps its wait vector and is offered to the pick again when one of its bits clears. Parked entries wait only on owners, never on upstream R.
- **Freed** when its last beat leaves the read stage into the R skid. Its last pick only marks it done, so a beat waiting in the read stage behind a stalled R skid keeps its buffer.

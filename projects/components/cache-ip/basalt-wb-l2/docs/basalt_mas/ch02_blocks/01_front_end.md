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

# Front End: Skids, Line Pieces and the ID-Order Stall

**Unit:** `basalt_front`.

## Skids

AR and AW enter through `gaxi_skid_buffer` (depth 2), so `s_axi_arready` and `s_axi_awready` are registered. W enters the **W line buffer**, a `gaxi_fifo_sync` one line deep (`FILL_BEATS` = 8 entries of data + strobes).

## Splitting into pieces

A burst register holds the head burst's current address, beats left, size and burst type. Each cycle the splitter can emit one piece: the beats from the current address to the end of the line or the end of the burst, whichever is first (WRAP bursts wrap within their boundary, which for 8-byte beats of up to 8 beats lies inside a line; FIXED bursts emit one piece per beat). A piece carries `{line, first_beat, nbeats, size, id, class, attrs, last_piece}`.

The pieces of one burst are released one at a time: piece n + 1 is offered to the lookup only after piece n's response has started (a read) or completed (a write). Only the IO port and standalone masters produce multi-piece bursts.

**Non-modifiable bursts are not split on the master port** (AXI4: a non-modifiable transaction must not be split or merged). Their pieces are looked up one by one only to evict any line basalt holds (Chapter 2.2); the burst then goes to memory whole, as one pass-through, with its original fields.

## Classification

From the piece's `AxCACHE` and, for a write, the W line buffer's strobes once the piece's beats are all in:

| Class | `AxCACHE` | Shape | Lookup | Allocates |
|---|---|---|---|---|
| `RD_LINE` / `WR_LINE` | write-back with an allocate bit: `[1]` and `[0]` set, `[3:2]` not 0 | whole line (a write: every strobe set) | yes | yes |
| `RD_PART` / `WR_PART` | as above | any other shape | yes | no |
| `RD_NA` / `WR_NA` | modifiable but not write-back-allocate: Normal Non-cacheable, write-through, write-back no-allocate | any | yes | no |
| `RD_DEV` / `WR_DEV` | non-modifiable (`[1]` clear): Device | any | yes, to evict | never |

: Table 2.1: Classes by AxCACHE and shape

The caches' fills and write-backs carry `4'b1111` and are `RD_LINE` / `WR_LINE`. onyx's absorptions carry `4'b0000` today, so they are `WR_DEV`; onyx BUG-009 changes them to the line's own attributes.

## The ID-order stall (T3)

An **ID table** of `RD_INFLIGHT = MSHR_COUNT + 4` entries holds the IDs of reads accepted and not yet finished on R. An AR whose ID is in the table waits in its skid. Reads on distinct IDs (all of onyx's) never wait here. Writes need no table: one upstream write is in flight at a time.

## Offering a read

A read piece is offered to the pick only while one of the two **hit buffers** is free, and the pick reserves it with the offer; a piece that does not hit releases it at its verdict. A read that hits therefore always has a buffer to read the array into, so a hit never parks waiting on upstream R (Chapter 2.8).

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

## Classification

From the piece and, for a write, the W line buffer's strobes once the piece's beats are all in: `RD_LINE`, `RD_PART`, `WR_LINE`, `WR_PART` (HAS Table 3.1). Modifiable is `AxCACHE[1]`. A write piece is not offered to the lookup until its beats are in the W buffer, so `s_axi_wready` follows the buffer's space.

## The ID-order stall (T3)

An **ID table** of `RD_INFLIGHT = MSHR_COUNT + 4` entries holds the IDs of reads accepted and not yet finished on R. An AR whose ID is in the table waits in its skid. Reads on distinct IDs (all of onyx's) never wait here. Writes need no table: one write is in flight at a time.

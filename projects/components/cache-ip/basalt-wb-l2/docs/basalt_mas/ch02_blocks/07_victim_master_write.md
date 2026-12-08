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

# Victim Buffer and the Master Write Side

## Victim buffer

**Unit:** `basalt_victim`. `VICTIM_DEPTH` entries, each `{busy, copied, line, set, way}`, the data in a small distributed RAM.

- **Reserve** at the verdict of an allocation whose victim is dirty, or of a walk step that finds a dirty line; the entry now owns the line (T5). Reserving at the verdict avoids a fill or write that holds its data with no victim entry free (Chinnakonda §10.10.3.1.1). A clean victim needs no entry: there is no snoop filter below basalt to send an Evict to.
- **Copy** in reservation order: 8 beats through data-array port B, one per cycle, back to back across entries. The copy engine's read pointer passes an entry as its eighth beat goes out, so the next entry's first beat goes out in that beat's capture cycle: 8 cycles a line, not 9 (TASK-004). `copied` sets after the eighth capture. Until then the way stays reserved (Chapter 2.2): no fill writes it, and the allocating write that evicted the line writes only beats the copy has already read (Chapter 2.6). The engine reports the entry it is reading and how many of its beats went out on earlier cycles (`vic_rd_e`, `vic_rd_n`, 0 to 8).
- **Drain** oldest first once `copied`: AW then 8 W beats to the master write side.
- **Release** at memory's `BRESP` for that entry (Chinnakonda §10.10.1: the address stays until the response), which clears its busy bit and so wakes whatever waits on it.
- **A drain error** (`BRESP` not `OKAY`): the entry is released, not retried; `cnt_vict_err` counts it. The upstream write that made the line dirty was answered `OKAY` long before, so the error is reportable only asynchronously (Chinnakonda §10.13.3); a retry would loop on a persistent error.

A reservation-order ring of entry indices keeps the copy and the drain in order.

## Master write side

A small sequencer issues bursts in two stages with one burst queued between them, so the next burst's AW goes out while the current burst's W beats run, and drains stream at 8 cycles a line (TASK-004; the one-stage `IDLE`, `AW`, `W` sequencer took 10, an idle cycle and the AW cycle per burst). Responses are collected separately by ID with `BREADY` high, so **up to `VICTIM_DEPTH` drains and the pass-through write are outstanding** (Chinnakonda §10.10).

| Stage | Action |
|---|---|
| AW stage, empty | pick the oldest copied, undrained victim, or the write slot's pass-through write, alternating when both wait |
| AW stage, holding | present `AWVALID` while the W queue has a free place (a drain: `AWID` = entry index, the line, `AWLEN` 7; the pass-through: `AWID` = `VICTIM_DEPTH`, the write's own fields); the handshake moves the burst to the W queue |
| W queue (2 places) | its head sends 8 beats from the victim RAM, or the write's beats streamed from the W line buffer; `WLAST` retires it and the next moves up |

: Table 2.8: Master write sequencer

W beats follow AW order. Distinct `AWID`s keep responses attributable; no order between them is needed, because two outstanding writes never name the same line (T5).

**Drain attributes.** `AWCACHE = 4'b1111`, `AWPROT = 3'b000` (basalt does not store the protection of a line's writers; memory behind basalt must not filter on `AWPROT`, Chinnakonda §14.38), `AWLOCK`, `AWQOS`, `AWREGION`, `AWUSER` zero.

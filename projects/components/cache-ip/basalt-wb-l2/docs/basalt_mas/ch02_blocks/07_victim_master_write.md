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

**Unit:** `basalt_victim`. `VICTIM_DEPTH` entries, each `{vld, line, data[8 beats], copied, aw_sent, held}`, data in a small `sdpram_core`.

- **Reserve** at the act stage of an allocation whose victim is dirty, or of a Device eviction of a dirty line; the entry now owns the victim's line (T5). Reserving at miss start avoids a fill or write that holds its data with no victim buffer free (Chinnakonda §10.10.3.1.1). A clean victim needs no entry: there is no snoop filter below basalt to send an Evict to (same section), so its victim job is only the fence.
- **Copy** 8 beats through data array port B, one per cycle after the registered read; `copied` sets after the eighth; the MSHR's `vic_done` sets with it.
- **Drain** oldest first once `copied`: AW then 8 W beats to the master write side.
- **Release** at memory's `BRESP` for that entry (Chinnakonda §10.10.1: L2 writes are not posted; the address stays until the response), through the retire slot, which wakes pieces parked on the line.
- **A drain error** (`BRESP` not `OKAY`): the entry is released, not retried; `cnt_vict_err` counts it and a `VICT_ERR` MonBus event carries the line. The upstream write that made the line dirty was answered `OKAY` long before, so the error is reportable only asynchronously (Chinnakonda §10.13.3); a retry would loop on a persistent error.

## Master write side

**Unit:** `basalt_mem` (write half). One small FSM issues bursts (`IDLE`, `AW`, `W`); responses are collected separately by ID, so **up to `VICTIM_DEPTH` drains and one pass-through write are outstanding** (Chinnakonda §10.10: the write side needs its own outstanding budget, not one burst per memory latency).

| State | Action |
|---|---|
| `IDLE` | pick the next burst: round-robin between the oldest copied, not yet sent victim and the pass-through write; go to `AW` |
| `AW` | present `m_axi_awvalid` (victim: `AWID = 0x80 \| entry`, the line, `AWLEN` 7; pass-through: `AWID = 0xC0`, the piece's or Device burst's fields); on ready go to `W` |
| `W` | beats from the victim entry or the W line buffer; `WLAST` on the last; go to `IDLE` |

: Table 2.7: Master write sequencer states

`m_axi_bready` is always 1; each `BID` releases its victim entry or completes the pass-through write. W beats follow AW order (AXI4). Distinct `AWID`s per entry keep the responses attributable; they impose no order, and none is needed: two outstanding writes never name the same line (T5).

**Drain attributes.** `AWCACHE = 4'b1111`, `AWPROT = 3'b000` (basalt does not store the protection of a line's writers; memory behind basalt must not filter on `AWPROT`, Chinnakonda §14.38), `AWLOCK`, `AWQOS`, `AWREGION`, `AWUSER` zero.

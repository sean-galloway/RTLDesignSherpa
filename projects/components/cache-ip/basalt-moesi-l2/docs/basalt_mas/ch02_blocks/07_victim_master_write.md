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

# Victim Buffer and the Master Write Sequencer

## Victim buffer

**Unit:** `basalt_victim`. `VICTIM_DEPTH` entries, each `{vld, line, data[8 beats], copied, aw_sent, held}`, data in a small `sdpram_core`.

- **Reserve** at the act stage of an allocation whose victim is dirty; the entry now owns the victim's line (T5).
- **Copy** 8 beats through data array port B, one per cycle after the registered read; `copied` sets after the eighth; the MSHR's `vic_done` sets with it. A clean victim needs no entry: its victim job is a fence that completes at once (no older hit job on the way) or when the fence clears.
- **Drain** oldest first once `copied`: AW then 8 W beats to the master write sequencer.
- **Release** at memory's `BRESP` (Chinnakonda §10.10.1: the address stays until the response), through the retire slot, which wakes pieces parked on the line.

## Master write sequencer

**Unit:** `basalt_mem` (write half). The one FSM in basalt: `IDLE`, `AW`, `W`, `B`, one burst at a time, round-robin between the oldest ready victim and the pass-through write.

| State | Action |
|---|---|
| `IDLE` | latch the winner; go to `AW` |
| `AW` | present `m_axi_awvalid` (victim: `AWID = 0x80 \| entry`, the line, `AWLEN` 7; pass-through: `AWID = 0xC0`, the piece's fields); on ready go to `W` |
| `W` | beats from the victim entry or the W line buffer; `WLAST` on the last; go to `B` |
| `B` | `m_axi_bready` = 1; on the handshake release the victim entry or complete the pass-through write; go to `IDLE` |

: Table 2.6: Master write sequencer

A victim's drain depends only on memory's W and B channels.

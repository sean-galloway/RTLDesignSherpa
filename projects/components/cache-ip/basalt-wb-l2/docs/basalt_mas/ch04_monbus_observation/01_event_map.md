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

# Event Classes and Payloads

`basalt_monlite` (the `*_monlite` pattern, amber D8; the structure is `onyx_monlite`'s): every tap is registered first, each class has a two-deep holder, the holders drain round robin into a 16-deep output queue (`MON_OUT_DEPTH`), and the 128-bit house-format packets carry `AGENT_ID` `0x00A4` and `UNIT_ID` `0x01`, `PktTypePerf`, `PROTOCOL_CORE`. The observer never stalls a measured path: a class firing into its own full holder loses that event, and the losses accumulate in an 8-bit saturating count re-emitted as `PktTypeError` / `AMBER_EV_DROPPED` (`0x09`) when nothing waits.

Codes start at `0x30` (amber uses `0x00`-`0x09`, jet `0x10`-`0x16`, onyx `0x20`-`0x27`), so one tally profile holds all four agents; the class index is the code's low nibble. Every payload carries the line in `[25:0]`.

| Code | Class | Tap | Payload beyond the line |
|---|---|---|---|
| `0x30` | `RD_HIT` | read verdict `HIT` | `[39:32]` read-table entry |
| `0x31` | `RD_MISS` | read verdict `ALLOC` | `[39:32]` MSHR |
| `0x32` | `WR_ALLOC` | write verdict `ALLOC` | none |
| `0x33` | `WR_MERGE` | write verdict `HIT`; a hit looked up before its `WLAST`: the first cycle after `WLAST` with no verdict (Chapter 2.6) | `[39:32]` beats, `[40]` a whole-line write |
| `0x34` | `PASS` | verdict `PASS` or `TAKE` | `[32]` write, `[33]` end point (walked) |
| `0x35` | `EVICT` | a walk step invalidates a held line | `[32]` dirty, `[33]` by the write slot |
| `0x36` | `FILL` | fill AR handshake on the master port | `[39:32]` `ARID` |
| `0x37` | `VICTIM` | victim drain `BRESP` | none |
| `0x38` | `VICT_ERR` | victim drain `BRESP` not `OKAY` | `[33:32]` `BRESP` |
| `0x39` | `MSHR_FULL` | allocating read waits for an MSHR | none |
| `0x3A` | `VICT_FULL` | allocation or walk waits for a victim entry | none |

: Table 4.1: MonBus event classes

The verdict classes are exclusive (one verdict a cycle, and an early write hit's held event goes out in a cycle with none); `FILL` and the drain classes can land in the same cycle as a verdict, which the holders absorb.

**Masks** (the ocelus layers; enables 1 = on, masks bit set = drop): `mon_cfg_enable`, `mon_cfg_perf_enable`, `mon_cfg_error_enable`, `mon_cfg_pkt_mask[type]`, `mon_cfg_perf_mask[code[3:0]]`, `mon_cfg_error_mask[code[3:0]]`, and the content filter, an inclusive address window (`mon_cfg_addr_win_*`) on the event's line base. A masked or filtered event enters no holder and is not counted as lost; the drop report is never windowed. `USE_MONITOR = 0` ties the observer off; the counters stay.

**Each class matches a counter** (Chapter 4.2): `RD_HIT` = `cnt_rd_hit`, `RD_MISS` = `FILL` = `cnt_rd_miss`, `WR_ALLOC` = `cnt_wr_alloc`, `WR_MERGE` = `cnt_wr_hit + cnt_wr_merge`, `PASS` = `cnt_pass_rd + cnt_pass_wr`, `EVICT` = `cnt_evict_dev`, `VICTIM` = `cnt_mem_wr - cnt_pass_wr`, `VICT_ERR` = `cnt_vict_err`, `MSHR_FULL` = `cnt_mshr_full`, `VICT_FULL` = `cnt_vict_full`. Net of the drop reports, the simulation holds every class to its counter.

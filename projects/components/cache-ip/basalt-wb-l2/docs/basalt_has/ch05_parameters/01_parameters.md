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

# Build-Time Parameters

| Parameter | Default | Range | Meaning |
|---|---|---|---|
| `ADDR_WIDTH` | 32 | 32 | address bits, both ports |
| `BUS_WIDTH` | 64 | 64 | data bits, both ports (the family's) |
| `LINE_BYTES` | 64 | 64 | line size (the family's) |
| `AXI_ID_WIDTH` | 8 | 5 to 8 | ID bits, both ports; must hold `MSHR_COUNT + 1` read IDs and the write IDs |
| `AXI_USER_WIDTH` | 1 | 1 to 8 | USER bits |
| `CACHE_KB` | 128 | 32 to 512, power of 2 | capacity |
| `WAYS` | 8 | 4 to 16 (2 for the formal configuration) | associativity |
| `SETS` | derived | `CACHE_KB x 1024 / (LINE_BYTES x WAYS)` | 256 at the default; 16 in the formal configuration |
| `BANKS` | 1 | 1 (2 and 4 reserved; elaboration rejects them) | set-interleaved banks (PRD D5) |
| `MSHR_COUNT` | 8 | 1 to 16 | miss file entries (PRD D6) |
| `VICTIM_DEPTH` | 2 | 1 to 8 | victim buffer entries (PRD D7) |
| `WR_SLOTS` | 2 | 2 to 4 | upstream writes in flight at once (TASK-003) |
| `REPL_POLICY` | LRU | LRU, PLRU, FIFO, RANDOM | `l1_repl` policy (PRD D8) |
| `SLOT_PICK_T` | 64 | 1 to 255 | overtake limit of the replay pick (onyx's) |
| `RD_INFLIGHT` | `MSHR_COUNT + 4` | 1 and up | read-table entries: reads accepted at once (MAS 2.1) |
| `SPEC_EN` | 1 | 0, 1 | build the speculative memory AR at the pick (TASK-006; MAS 2.4) |
| `USE_MONITOR` | 1 | 0, 1 | build the MonBus observer; the counters are always built (PRD D9) |
| `MON_OUT_DEPTH` | 16 | 1 and up | the observer's output queue depth |

: Table 5.1: Build-time parameters

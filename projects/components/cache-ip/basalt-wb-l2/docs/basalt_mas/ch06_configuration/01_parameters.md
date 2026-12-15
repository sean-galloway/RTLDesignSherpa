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

# Parameters and Derived Constants

The user parameters are HAS Table 5.1, plus `RD_INFLIGHT` (read-table entries). Derived inside `basalt_top`:

| Constant | Value |
|---|---|
| `STRB_W` | `BUS_WIDTH / 8` (8) |
| `FILL_BEATS` | `LINE_BYTES / STRB_W` (8) |
| `SETS` | `CACHE_KB x 1024 / (LINE_BYTES x WAYS)` (256) |
| `SET_W`, `WAY_W` | `clog2(SETS)`, `clog2(WAYS)` |
| `TAG_W` | `ADDR_WIDTH - clog2(LINE_BYTES) - SET_W` (18) |
| `RD_INFLIGHT` | parameter, default `MSHR_COUNT + 4` (12) |
| busy vector | `MSHR_COUNT + VICTIM_DEPTH + 2 x WR_SLOTS + 1` bits (owners, then a claim bit per write slot, ISSUE-001) |
| W line buffer | `WR_SLOTS` lines, rounded up to a power of two (16 beats at 2 slots, 32 at 3 or 4) |
| read line buffers | 2 per read-table entry, 8 beats each, in two distributed RAMs |

: Table 6.1: Derived constants (defaults in brackets)

**Elaboration checks:** `ADDR_WIDTH` 32, `BUS_WIDTH` 64 and `LINE_BYTES` 64 (the family's); `SETS` a power of two; `WAYS` a power of two (the data array and `l1_repl` require it); `MSHR_COUNT` 1 to 16; `VICTIM_DEPTH` 1 to 8; `WR_SLOTS` 2 to 4; `AXI_ID_WIDTH` large enough for `MSHR_COUNT + 1` read IDs and `VICTIM_DEPTH + 1` write IDs; `BANKS` = 1 until banking is built (PRD D5 reserves the parameter; when it is built, the MSHRs and victim entries are per bank and the bank index is a hash of the line, not only its low set bits, Chinnakonda §10.3.2).

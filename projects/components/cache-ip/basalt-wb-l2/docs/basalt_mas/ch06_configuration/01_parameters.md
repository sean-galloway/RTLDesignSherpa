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

The user parameters are HAS Table 5.1. Derived inside `basalt_top`:

| Constant | Value |
|---|---|
| `STRB_W` | `BUS_WIDTH / 8` (8) |
| `FILL_BEATS` | `LINE_BYTES / STRB_W` (8) |
| `SETS` | `CACHE_KB x 1024 / (LINE_BYTES x WAYS)` (256) |
| `SET_W`, `WAY_W` | `clog2(SETS)`, `clog2(WAYS)` |
| `TAG_W` | `ADDR_WIDTH - clog2(LINE_BYTES) - SET_W` (18) |
| `RD_INFLIGHT` | `MSHR_COUNT + 4` |
| `PARK_DEPTH` | `MSHR_COUNT + 2` |
| `HJQ_DEPTH` | 2 (one per hit buffer) |
| R line buffers | 2 hit + 1 forward + 1 pass-through, `FILL_BEATS` deep each |

: Table 6.1: Derived constants (defaults in brackets)

**Elaboration checks:** `SETS` a power of two; `BUS_WIDTH` 64 and `LINE_BYTES` 64 (the family's); `AXI_ID_WIDTH` large enough for `0xC0` and `MSHR_COUNT + 1` read IDs; `BANKS` = 1 until banking is built (PRD D5 reserves the parameter; when it is built, the MSHRs and victim entries are per bank and the bank index is a hash of the line, not only its low set bits, Chinnakonda §10.3.2).

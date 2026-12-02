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

# Scope and Non-Goals

## In scope

- One AXI4 slave port, the contract onyx's memory side presents (Chapter 4.1).
- One AXI4 master port toward the house memory path (Chapter 4.2).
- A write-back, set-associative array of Valid / Dirty lines, non-inclusive (PRD D2, D3).
- A miss file of 1 to 16 MSHRs with hits under misses (PRD D6).
- A victim buffer that drains dirty lines independently of fills, several drains outstanding (PRD D7).
- Pass-through for requests that miss and do not allocate, and end-point completion for Device accesses (PRD D7).
- MonBus observation and exact counters behind `USE_MONITOR` (PRD D9).

## Non-goals

| Non-goal | Why |
|---|---|
| Snoop port, coherence state | basalt is below the coherency point (PRD D1); onyx resolves coherence. |
| Inclusion, back-invalidation | No path exists to invalidate an L1 (PRD D3). |
| Directory or snoop filter | Belongs beside onyx's snoop path if anywhere (onyx D3). |
| Cache-maintenance operations, flush | onyx's D2 subset carries none; basalt is the point of coherency (Chapter 2.3), so nothing below it needs them. |
| Exclusive access | `AxLOCK` is dropped; basalt never answers `EXOKAY` (Chapter 4.1). |
| Prefetching | Not part of the v1 claim (Chapter 6.3). |
| ECC on the arrays | Family-wide non-goal; the book is silent on it for an L2. |
| QoS, multiple slave ports, address striping | One manager above, one memory below. |
| Many outstanding non-cacheable / Device accesses | One pass-through read and one write in flight; a recorded throughput limit, not a correctness one (Chinnakonda §10.9.2 asks for many; v1 traffic has few). |
| Power-down, an internal watchdog | One power domain; hang detection belongs to the AXI monitor on the ports (MAS 2.8). |
| L3 | Out of the family's scope. |

: Table 1.1: Non-goals

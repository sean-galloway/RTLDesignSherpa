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

# Document Information

| Field | Value |
|---|---|
| Title | basalt — Shared Memory-Side L2 — Hardware Architecture Specification |
| Version | 0.1 |
| Date | 2026-12-01 |
| Status | Written against the recommended candidates of PRD v0.3; no row DECIDED; no RTL. |
| Scope | `basalt` as the family's shared last-level cache below the coherency point: one AXI4 slave port (from onyx), one AXI4 master port (to memory), MonBus observation. |
| Not in scope | Snoop ports and coherence state, inclusion and back-invalidation, a directory or snoop filter, prefetching, ECC, QoS, multiple slave ports, cache-maintenance operations. |

: Table 0.1: Document information

## Terminology

**Below the coherency point.** Coherence is resolved in onyx before a transaction reaches basalt. basalt never sees an ACE snoop or a coherent transaction type; it sees AXI4 reads and writes of addresses.

**Transparency.** basalt's one correctness obligation: every read returns the bytes memory would have returned without basalt (Chapter 3.6, T1).

**Line.** 64 bytes, the family's line, 8 beats on the 64-bit bus.

**Allocating request.** A full-line read or a full-line write with `AxCACHE[1]` (Modifiable) set. Only these install a line.

**Pass-through.** A request that misses and does not allocate: it is forwarded to memory as it arrived, and its response is returned as memory gave it.

**MSHR.** Miss-status holding register: one outstanding fill, keyed by line (jet J1).

**Victim buffer.** Holds dirty lines evicted by allocating misses until memory acknowledges their write (jet J5).

**Owner of a line.** The one structure that may change a line's bytes at a time: the array, an MSHR, a victim-buffer entry, or a pass-through (Chapter 3.2, T5).

**NINE.** Non-inclusive, non-exclusive: a line may be in an L1, in basalt, in both or in neither, and nothing enforces either relation (PRD D3).

## Revision history

| Version | Date | Change |
|---|---|---|
| 0.1 | 2026-12-01 | First book, written against PRD v0.3's recommended candidates. |

: Table 0.2: Revision history

## How to read this book

Chapter 1 is purpose and scope. Chapter 2 is the system shape. Chapter 3 is the architecture: the request classes, the lookup and its hazards, the miss file, the write path, replacement, and the invariants that tie them together. Chapter 4 is the port contracts. Chapter 5 is the parameters. Chapter 6 is how basalt is verified and measured, and what is deliberately left for later.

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

# Replacement

basalt reuses `l1_repl` from common-ip by parameter (PRD D8, D12): LRU (default), tree-PLRU, FIFO and RANDOM. LRU, FIFO and RANDOM match the cache simulator exactly, which keeps hit and miss parity possible (PRD success criterion 2).

- **Update.** A hit or an install updates the set's state for that way. A pass-through updates nothing.
- **Choice.** The victim is the policy's choice, with no preference for an invalid way (as amber's, which keeps the cache simulator's parity). If that way is reserved (held by an in-flight MSHR or write slot, or still being copied out by a victim entry; Chapter 3.2), the first unreserved way is taken instead and the fallback is counted. `l1_repl` has no way mask, and adding one would change a common-ip block (PRD D12), so parity with the cache simulator is exact at `MSHR_COUNT = 1` and the fallbacks measure the gap above it.

**What LRU cannot see.** basalt sees only the L1s' misses and write-backs, never their hits, so its recency order is partly blind (Chinnakonda §10.14, which names RRIP as the starting point instead). That is a known limit of v1, recorded as the candidate for a later row once the cache simulator can model an insertion policy.

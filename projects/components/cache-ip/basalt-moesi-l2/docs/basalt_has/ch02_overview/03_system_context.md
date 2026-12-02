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

# System Context

```
  jet-prime 0        jet-prime 1          (ACE-shaped L1s)
        \                 /
         \               /
          onyx ACE CCU                    (coherency point)
               |
               |  AXI4: line reads (ARID = slot), one write burst at a time
               v
          basalt_top                      (this book)
               |
               |  AXI4: fills (ARID = MSHR), victim drains, pass-throughs
               v
     latency stage + block RAM    or    granite DDR2 controller
```

basalt shares onyx's clock and reset (`aclk`, `aresetn`). It has no CSR block of its own: its tallies are read through `monbus_tally_axil`, like every family member's.

What onyx guarantees on basalt's port, and what basalt may rely on only as a performance property (never as a correctness one, because standalone BFM masters do not give it):

| onyx behaviour | basalt's use |
|---|---|
| At most one write burst in flight | basalt processes one write at a time anyway (Chapter 3.4) |
| Reads carry distinct IDs per slot | hits may pass misses without an ID-order stall |
| No read to a line while a write to it is in flight | basalt still orders same-line read after write itself (T5) |
| Per-line serialization: no two reads of one line in flight | an MSHR hit by a second read is rare; it waits rather than merges (Chapter 3.3) |

: Table 2.2: onyx guarantees and how basalt treats them

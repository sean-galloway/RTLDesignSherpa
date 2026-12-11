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
          onyx ACE CCU                    (coherency point for the L1s)
               |
               |  AXI4: line reads (ARID = slot), one write burst at a time
               v
          basalt_top                      (this book; point of coherency
               |                           for memory)
               |  AXI4: fills (ARID = MSHR), victim drains, pass-throughs
               v
     latency stage + block RAM    or    granite DDR2 controller
```

basalt shares onyx's clock and reset (`aclk`, `aresetn`). It has no CSR block of its own: its tallies are read through `monbus_tally_axil`, like every family member's.

## basalt is the point of coherency for memory

Every read and write of the memory behind basalt must pass through basalt's slave port. No other master, debug back door or harness may read or write that memory directly: while basalt holds a dirty line, memory's copy is stale, and basalt has no flush (Chinnakonda §7.16.1.3 requires maintenance to the point of coherency to reach a last-level cache; with basalt as that point, no operation needs to look past it). This is what makes the early `BRESP` (Chapter 3.4) and the absence of maintenance operations safe. A rig that loads or inspects memory directly must do it before basalt is used or through basalt.

## What onyx guarantees

What onyx guarantees on basalt's port, and what basalt may rely on only as a performance property (never as a correctness one, because standalone BFM masters do not give it):

| onyx behaviour | basalt's use |
|---|---|
| At most one write burst in flight | basalt holds up to `WR_SLOTS` writes (Chapter 3.4); onyx's one at a time uses one slot |
| Reads carry distinct IDs per slot | hits may pass misses without an ID-order stall |
| No read to a line while a write to it is in flight | basalt still orders same-line read after write itself (T5) |
| Per-line serialization: no two reads of one line in flight | an MSHR hit by a second read is rare; it waits rather than merges (Chapter 3.3) |
| Caches' fills and write-backs carry `AxCACHE = 4'b1111` | they allocate (Chapter 3.1) |
| Absorptions carry `AWCACHE = 4'b1111` (onyx BUG-009; `4'b0000` before it) | they allocate like the caches' write-backs; as Device they evicted and passed through |

: Table 2.2: onyx guarantees and how basalt treats them

basalt's upstream R completes only if onyx accepts R; onyx's acceptance depends on its peers answering snoops, which the house caches do without waiting on their own outstanding write-backs (jet-prime snarf, Chinnakonda §10.8.1). basalt's writes never depend on upstream R (Chapter 3.4), so no cycle runs through basalt.

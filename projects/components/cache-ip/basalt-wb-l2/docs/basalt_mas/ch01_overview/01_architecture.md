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

# Architecture and the Pipeline

basalt is one clock domain (`aclk`), one bank at the default, and one lookup per cycle. Every piece passes the same two-stage lookup; its verdict starts one action, and the actions run concurrently under the one-owner rule.

### Figure 1.1: The lookup pipeline

![basalt lookup pipeline](../assets/graphviz/01_pipeline.png)

**Source:** [01_pipeline.dot](../assets/graphviz/01_pipeline.dot)

| Stage | Cycle | Work |
|---|---|---|
| Pick | t | choose one candidate: a retire, else a replay (hybrid slot pick), else a new AR / AW piece |
| L0 | t | present the set to the tag array and to `l1_repl` (both registered reads); compare the line against the owner CAMs (MSHRs, victim entries, the write-hit owner, the two pass-through registers); register the compare |
| L1 | t + 1 | tag data arrives; hit compare over the ways; the victim way chosen here (an invalid unreserved way, else `l1_repl`'s choice, else the first unreserved way); combine with the registered CAM result and the set-conflict check; register the verdict and the victim way |
| Act | t + 2 | start the verdict's action: a hit job, an allocation, an array write, an eviction for a Device hit, a pass-through, or park as a waiter |

: Table 1.1: Lookup stages

The victim choice sits in L1, beside the hit compare, because the book's front-end victimization decides the victim during the hit / miss determination (Chinnakonda §10.10.3.2); it is the stage's longest path and the first place to look if L1 does not close timing.

**Set conflict.** A piece in L0 whose set equals the set of the piece in L1 that changes it (an allocation, an install, a Dirty set, an eviction) is squashed and re-presented through the pick, because its tag read is older than that change. One bubble; no bypass network.

**Latency targets** (design, at the default parameters): a read hit's first beat leaves on R at t + 5 (L0, L1, act, the array's registered read into the hit buffer, the R pick); a forwarded read miss's first beat leaves two cycles after memory's first fill beat; an allocating write's `BRESP` leaves two cycles after its last beat is written.

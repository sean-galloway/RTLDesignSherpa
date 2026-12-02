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

# Architecture and the Lookup

basalt is one clock domain (`aclk`) and one bank. Every access is looked up once (a Device or odd-shaped access once per line it touches); its verdict starts one action, and the actions run concurrently under the one-owner rule (T5).

### Figure 1.1: The lookup and the actions it starts

![basalt lookup](../assets/graphviz/01_pipeline.png)

**Source:** [01_pipeline.dot](../assets/graphviz/01_pipeline.dot)

| Cycle | Work |
|---|---|
| pick (t) | choose one candidate: an errored fill's invalidation, else round robin among the read table (onyx's hybrid slot pick), the write slot, and the read slot's walk; present the candidate's set to the tag array (registered read) |
| verdict (t + 1) | tag data arrives; hit compare over the ways; owner compare (MSHRs, victim entries, the write slot's line range, the read slot's line range); the reserved-way mask for the set; the victim way (`l1_repl`'s choice, else the first unreserved way); the verdict, and its tag and replacement writes at the edge |

: Table 1.1: Lookup cycles

**One lookup per two cycles.** The next pick follows the verdict cycle, so it reads the tag the verdict wrote and no set-conflict squash or bypass exists. Four lookups per line transfer is more than the slave port can present: onyx delivers at most one line request per 8-beat burst.

**Owners and waits.** Every line in flight has one owner (T5): an MSHR, a victim entry, the write slot or the read slot. A request that cannot proceed records a **wait vector** over the owners' busy bits (its line's owner, any MSHR, any victim entry, the read slot, or the owners reserving a way of its set) and is offered again once one of those bits clears. Waiting is level-sensitive, so a release in the verdict cycle is never missed.

**Latency** (simulation, default parameters): a read hit's first beat leaves basalt four to five cycles after its AR leaves the skid (pick, verdict, the hit engine's registered read, the R pick, the R skid); a forwarded miss's first beat follows memory's first fill beat by three cycles; an allocating write's `BRESP` follows its last array beat by one cycle. These are the as-built paths; the board numbers are PRD criterion 5's.

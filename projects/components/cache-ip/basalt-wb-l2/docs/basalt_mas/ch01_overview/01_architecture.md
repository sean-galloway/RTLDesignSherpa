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
| pick (t) | choose one candidate: an errored fill's invalidation, else round robin among the read table (onyx's hybrid slot pick), the write slots (the older first), and the read slot's walk; present the candidate's set to the tag array (registered read) |
| compare (t + 1) | tag data arrives; hit compare over the ways; `l1_repl`'s victim way; registered at the edge with every way's valid, dirty and tag bits and the request's class |
| verdict (t + 2) | owner compare (MSHRs, victim entries, the write slots' line ranges, the read slot's line range); the reserved-way mask for the set; the victim way (the registered `l1_repl` choice, else the first unreserved way); the free MSHR and victim entry; the verdict, and its tag, replacement and miss-file writes at the edge |

: Table 1.1: Lookup cycles

**One lookup per three cycles, or four after a tag write.** A verdict's tag write is registered and lands the cycle after the verdict (ISSUE-004), and no pick is taken in that cycle. The next pick therefore reads the tag the verdict wrote, and no set-conflict squash or bypass exists. Two lookups per line transfer is still more than the slave port can present: onyx delivers at most one line request per 8-beat burst.

**Why the lookup has a compare cycle (ISSUE-003).** In one cycle, the LRU read, the tag compare, the owner compares, the victim choice, the verdict and its tag, LRU and miss-file updates were 17 logic levels, 2.2 ns over 75 MHz on the Nexys A7's Artix-7 -1. The compare cycle registers only what cannot change before the verdict: the tag array is written only by verdicts, invalidations (in a pick cycle) and the reset sweep, and `l1_repl` only by verdicts. Ownership, reservations and the free MSHR and victim entry stay live in the verdict cycle. Registering those too was correct (an owner or reservation can only end in that cycle) but conservative: a release in that cycle read as busy, and on the onyx pair rig the replacement fallbacks rose 2.4x and the MSHR-full waits 20%, enough on two seeds to hold onyx's reads past their 1000-cycle bound behind a write-heavy hot set. With the live owner view the decisions are the two-cycle lookup's, one cycle later.

**Owners and waits.** Every line in flight has one owner (T5): an MSHR, a victim entry, one of the write slots or the read slot. A request that cannot proceed records a **wait vector** over the owners' busy bits (its line's owner, any MSHR, any victim entry, the read slot, or the owners reserving a way of its set) and is offered again once one of those bits clears. Waiting is level-sensitive, so a release in the verdict cycle is never missed, and the wake sticks: once a bit has cleared, the request stays offered until its next verdict, even if a new owner takes that bit before the request is picked (ISSUE-001, Chapter 2.2).

**Latency** (simulation, default parameters): a read hit's first beat leaves basalt six to seven cycles after its AR leaves the skid (pick, compare, verdict, the hit engine's registered read, the R pick, the read stage, the R skid). That is the four to five cycles measured before ISSUE-003 plus its two added stages. Rig (b)'s simulation measures the step at the engines: 11 cycles from AR to first beat at depth 1, against 10 before the read stage; a forwarded miss's first beat follows memory's first fill beat by three cycles; an allocating write's `BRESP` follows its last array beat by one cycle. These are the as-built paths; the board numbers are PRD criterion 5's.

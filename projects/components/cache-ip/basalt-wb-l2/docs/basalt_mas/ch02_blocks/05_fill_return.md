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

# Fills, Forwarding and the Upstream R Pick

**Unit:** `basalt_rtab`.

## The hit engine

One hit job at a time on port A, round robin among entries with a job waiting: beat k's word presented at t, captured into the entry's hit buffer at t + 1, so a job takes `nbeats + 1` cycles and back-to-back jobs overlap by one.

## The R pick

Each cycle the pick names one beat, and the next cycle a read stage reads that beat's buffer into the R skid (`gaxi_skid_buffer`, depth 2, so `s_axi_rvalid` is registered). The pick:

- it stays with the read it is sending while that read's next beat is in its buffer;
- otherwise it moves to the first read, at or after its pointer, whose next beat is in.

"Next beat is in" is a flop per entry (`r_brdy`, ISSUE-004). The source of a beat sets the test: a hit's beats against the hit buffer's count, a pass-through's against the ring's, and a fill's next word against the memory beats in. Each cycle computes the next value of that test from each count's next value, once for "this entry was pushed" and once for "it was not". The push then selects between the two, so the pick starts from a flop. With the twelve 9-bit compares in front of the priority pick, the pick and its enables were 17-18 levels and met 75 MHz on the Artix-7 -1 only under the board flow's placement directives. The flop is exact, not early or late: the read numbers in Chapter 3.1 did not move.

The two stages are ISSUE-003's response-table fix. With the pick and the buffer read in one cycle, the per-entry readiness compares and the priority pick reached the buffer address and the skid's data in 13-14 levels, which missed 75 MHz on the Artix-7 -1. The pick registers the entry, the word and the beat's source, and the read stage reads from that registered address. A beat in the read stage has left the entry's count of beats sent, so the pass-through ring's space check counts it too; otherwise memory could refill the slot it is still reading.

Reads on different IDs may therefore interleave (AXI4 allows it; onyx routes memory R by `RID`). They must: a pick that held one read until its last beat would wait on that read's fill beats, which could sit in memory's R channel behind a long pass-through read whose ring is full and is waiting for the pick. The first FUNC regression found exactly that hang; the interleaving pick removes the wait.

## What waits on upstream R

Only the buffers' draining, and through them the freeing of read-table entries (new reads wait for a free entry). Memory's R channel does not, except for a pass-through read longer than 8 beats (Chapter 2.3). The array's ports do not: hit jobs read unconditionally into their own buffers. So when onyx holds a beat (`DEFER_AR = 0` holds `mem_rready` low for a slot whose gather is incomplete, onyx MAS 2.4), fills, victim copies, writes and memory traffic continue.

## The assumption about onyx

basalt's upstream R completes only if onyx accepts R. onyx's acceptance depends on its gathers, which depend on its peer caches answering snoops; the house caches answer a snoop that meets their own outstanding write-back without waiting for that write-back (jet-prime's snarf, `docs/delta/05_wb_ownership.md`; Chinnakonda §10.8.1). basalt's writes never depend on upstream R (Chapter 2.8), so the write-back basalt is completing cannot be what onyx's snoop is waiting for.

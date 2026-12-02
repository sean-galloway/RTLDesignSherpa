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

## The R pick

The **upstream R pick** drains the R line buffers (Chapter 2.3): a hit buffer, the forward buffer or the pass-through buffer, one piece at a time with no interleaving, round-robin among buffers with a piece ready. `s_axi_rvalid` leaves a registered skid. A buffer is ready to start when its first beat is in; the pick then streams the piece as its beats arrive.

## What waits on upstream R

Only the buffers' draining. Memory's R channel never waits on `s_axi_rready`: a fill's beats need only the write port, and a pass-through read's beats land in the pass-through buffer, which is free before the pass-through is issued. The array's read ports never wait on it either: hit jobs read into their buffers unconditionally.

So when onyx holds a beat (`DEFER_AR = 0` holds `mem_rready` low for a slot whose gather is incomplete, onyx MAS 2.4), only that buffer's piece and the pieces queued behind it in the R pick wait; fills, victim copies, writes and memory traffic continue. A new read waits for a free hit buffer before it is offered (Chapter 2.1).

## The assumption about onyx

basalt's upstream R completes only if onyx accepts R. onyx's acceptance depends on its gathers, which depend on its peer caches answering snoops; the house caches answer a snoop that meets their own outstanding write-back without waiting for that write-back (jet-prime's snarf, `docs/delta/05_wb_ownership.md`; Chinnakonda §10.8.1). basalt's writes never depend on upstream R (Chapter 2.8), so the write-back basalt is completing cannot be what onyx's snoop is waiting for.

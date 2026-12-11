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

# Future Hooks

Recorded so they are not closed off by accident. None is architecture at 0.1.

## RRIP-style insertion

Chinnakonda §10.14 names RRIP as the starting point for a non-L1 cache. A later row, once the cache simulator can model an insertion policy, so parity survives.

## Same-line merging in the miss file

Chapter 3.2 waits instead of merging. If the counters show replays matter (IO traffic, standalone masters), jet J3's exact-line merge is the upgrade.

## Several upstream writes in flight

Done: basalt holds `WR_SLOTS` upstream writes (2 to 4; ISSUE-005, TASK-003), taken and answered in AW order, so `B` order holds for every ID (Chapter 3.4). onyx still issues one at a time; a manager that issues several, on several IDs, gains from it.

## Freeing victim data at W acceptance

Chinnakonda §10.10.1 allows a victim's data buffer to be freed once its beats are accepted, keeping only the address until `BRESP`, so address and data entries need not be one to one. basalt keeps both until `BRESP`; split them if the `VICT_FULL` count shows the buffer limits drains.

## More pass-throughs in flight

One read and one write pass-through are in flight (Chapter 1.2). Chinnakonda §10.9.2 asks for many outstanding non-cacheable accesses; add registers if IO traffic grows.

## Prefetch into basalt

Chinnakonda §13.5 lets prefetchers use the L2's larger miss pool, with a cap so one core's prefetcher cannot take every shared entry. Plain AXI4 has no prefetch request, so it would need a hint on the slave port.

## Banking

`BANKS` is reserved (PRD D5). It becomes worth building only if one bank's lookup rate is shown to limit a rig; then the MSHRs and victim entries are per bank and the bank index is a hash of the line (Chinnakonda §10.3.2).

## A cluster L2

The rejected D1 candidate: an L2 beside the snoop path with MOESI state and an L1ID sharer vector (Chinnakonda §10.4-10.5). That is a different IP, and it reopens onyx's contract.

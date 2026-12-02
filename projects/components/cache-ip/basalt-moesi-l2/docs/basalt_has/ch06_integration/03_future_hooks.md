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

## Several writes in flight

basalt processes one write at a time because onyx issues one. A manager that issues several would want write IDs tracked per entry.

## Banking

`BANKS` is reserved (PRD D5). It becomes worth building only if one bank's lookup rate is shown to limit a rig.

## A cluster L2

The rejected D1 candidate: an L2 beside the snoop path with MOESI state and an L1ID sharer vector (Chinnakonda §10.4-10.5). That is a different IP, and it reopens onyx's contract.

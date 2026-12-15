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

# Drop-and-Count Behavior and monbus_tally_axil

**Status:** planned contract, inherited from amber's observation
integration (amber MAS ch04/02) with the jet classes added.

## Tally structure

The standard `monbus_tally_axil` agent bins jet's classes the same way it
bins amber's; the J7 histograms come from two places:

- **Occupancy histograms:** the tally's per-class bins count alloc/retire
  events; the occupancy DISTRIBUTION comes from the gauge payloads binned
  by the host-side reduction (the events carry occupancy-after).
- **Latency distributions:** fill latency and hit-under-miss latency ride
  as payload fields; the host bins them (the tally counts, the host
  histograms — same split as amber's perf counters).

## Drop policy under concurrency

MSHR concurrency raises the event rate at fixed observer bandwidth; the
drop counter is therefore a first-class J7 output: a sweep point whose drop
count is nonzero reports its metrics with the drop count attached, and the
observer-cost experiment (HAS ch04/02) re-runs with `jet_monlite` removed
to quantify perturbation.

Since jet ISSUE-005 (2026-12-15) both observers run the cycle-group queue
(`GROUP_QUEUE=1`, `MON_GROUP_DEPTH` 32 busy cycles) behind `jet_mon_merge`,
one packet a cycle with no idle grant: jet-prime's
[delta 07](../../../../jet-prime-mesi-l1/docs/delta/07_observer_path.md),
ported unchanged. An observer loses events only when a cycle fires into
its full queue. On the Genesys2 jet rig each cache feeds its own tally lane
at one packet a cycle (`monbus_tally_lanes_axil`); before, both caches
shared an arbiter into a three-beat record path that carried about 0.22
packets a cycle, and every dual sweep cell dropped events. The rig's
`observer_exact_test` asserts zero loss, no drop report and bins equal to
the events offered on the heaviest cells.

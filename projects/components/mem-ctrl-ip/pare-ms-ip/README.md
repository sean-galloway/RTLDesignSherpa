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

# PARE-MS line — rhyolite

The PARE-MS flavor: a record FIFO store with the MS-PARE guard (PARE, MICRO 2026) on the common stack.
rhyolite (DDR2) is the first controller here, a configuration of
[`common-ip`](../common-ip/), not a new RTL tree.

rhyolite has no directory yet; it is modeled in Ramulator2 first. It gets
`rhyolite-ddr2-lpddr2/` here when it has its own core, CSR block and tests.

- Proposal: [`../docs/rhyolite_uarch_proposal.md`](../docs/rhyolite_uarch_proposal.md)
- Comparison with granite: [`../docs/granite_vs_pare_uarch.md`](../docs/granite_vs_pare_uarch.md)
- Tracker: `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/task/active/MC-052.md`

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

# Budget line — aplite

The budget flavor: the least area for traffic that keeps one or two banks
active at a time. aplite (DDR2) is the first controller here. Like the
perf-efficient line it is a configuration of the
[`common-ip`](../common-ip/) stack, not a new RTL tree.

aplite's whole RTL is one wrapper,
[`aplite_top_geared`](aplite-ddr2-lpddr2/rtl/top/aplite_top_geared.sv), which
instantiates `granite_top_geared` with aplite's options fixed. There is no aplite
core, CSR block or register map: software drives it as granite.

- Product: [`aplite-ddr2-lpddr2/`](aplite-ddr2-lpddr2/README.md)
- Proposal: [`../docs/aplite_uarch_proposal.md`](../docs/aplite_uarch_proposal.md)
- Tracker: `vault/tracking/projects/components/mem-ctrl-ip/memory-controllers/task/active/MC-051.md`

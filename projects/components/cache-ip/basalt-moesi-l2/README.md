<!-- RTL Design Sherpa Documentation Header -->
<table>
<tr>
<td width="80">
  <a href="https://github.com/seang-galloway/RTLDesignSherpa">
    <img src="https://raw.githubusercontent.com/seang-galloway/RTLDesignSherpa/main/docs/logos/Logo_200px.png" alt="RTL Design Sherpa" width="70">
  </a>
</td>
<td>
  <strong>RTL Design Sherpa</strong> · <em>Learning Hardware Design Through Practice</em><br>
  <sub>
    <a href="https://github.com/seang-galloway/RTLDesignSherpa">GitHub</a> ·
    <a href="https://github.com/seang-galloway/RTLDesignSherpa/blob/main/docs/DOCUMENTATION_INDEX.md">Documentation Index</a> ·
    <a href="https://github.com/seang-galloway/RTLDesignSherpa/blob/main/LICENSE">MIT License</a>
  </sub>
</td>
</tr>
</table>

---

<!-- End Header -->

# basalt — Shared L2

Named for columnar basalt — the layered foundation everything above rests
on. The cache-ip family's shared last-level cache: write-back,
set-associative and non-inclusive, on onyx's memory side, below the
coherency point.

**Status: specified, no RTL.** [PRD](PRD.md) v0.3 (2026-12-01) carries a
recommended candidate on every decision row; none is DECIDED yet. The
[HAS](docs/basalt_has/basalt_has_index.md) and the
[MAS](docs/basalt_mas/basalt_mas_index.md) (both 0.1) are written against
those recommendations. PRD D2 recommends renaming this directory
`basalt-wb-l2` while nothing depends on its path.

See the family [README](../README.md) for the vision and the
[onyx future-hooks chapter](../onyx-ace-ccu/docs/onyx_has/ch06_integration/03_future_hooks.md)
for how basalt attaches without touching the onyx contract.

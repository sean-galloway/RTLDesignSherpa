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

# Area and Timing

andesite has no synthesized build and no routed build: it has been run in
simulation only, and no FPGA project, synthesis script or board target for it
exists in the repository (there is no DDR4 board target at all). This book
therefore gives **no area figure, no timing figure and no performance figure**
for andesite at the geometry it builds today (16 flat banks, 16 records per
direction, `DFI_RATE` 2). It does not borrow gabbro's or scoria's numbers: they
are different controllers on DDR3 and a board.

What has not been run, so that no number can be read into the absence of one:

| Not run | Status |
|---|---|
| Synthesis (any tool) | not run |
| Static timing, any clock | not run |
| Routed build, any FPGA or ASIC flow | not run |
| FULL test level | not run |
| Formal proofs | not run |
| Any board, any PHY | no DDR4 board target exists |
| Bandwidth or latency on any model | none: there is no DDR4 model, and the scheduler settings are pumice's DDR2 values (the scheduler plane chapter) |

: Table 10.1: What has not been run for andesite

Two timing facts of the RTL that a future build will meet, stated from the
source and not from a run: the register block and the core release from reset
through separate 3-flop synchronizers of the same input on the same clock
(`andesite_top.sv:232-243`; `andesite_core.sv:433-458`), and `aclk` to
`dfi_clk` crossings that are not all synchronized (ISSUE-035, ISSUE-036, in
the last chapter).

When a build exists, its per-block area and its timing closure belong in
this chapter.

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

# Area and Timing

## Status

**No area or timing number exists for diorite.** The controller has never been
synthesized, placed, routed or timed, on an FPGA or in an ASIC flow, and no
board exists for it. This book quotes no area and no frequency for diorite, and
borrows none from gabbro, granite, scoria or andesite: a different DRAM, store
depth, bank count and DFI width change both.

What is known is limited to the elaboration level:

- Verilator lint reports 0 errors on `diorite_core` and `diorite_top_geared`
  (2026-12-29).
- The geometry at the design point: 16 banks, a 256-bit DFI word at 1:4, a
  256-bit core AXI port (Chapter 3), seam of 16 entries per direction, per-bank
  FIFO queues 8 deep (Chapter 22).
- The clock plan is design intent, not a closure result: `aclk` 200 MHz and
  `dfi_clk` 800 MHz at the 1:4 ratio in the package
  (`diorite_pkg.sv:57-58`); in the testbench the two clocks are one and the
  same.

## What is needed

| Need | Why | Where it would land |
|---|---|---|
| Synthesis of `diorite_top_geared` at the design point, both host widths (128, 256) | LUT, flop, RAM and DSP counts; the width converters are built only when the host width differs from 256 | a new area table in this chapter |
| The same with `DIORITE_PERF_CNT` 1 and `HAS_MON` 1 | the observers' cost is not known | Table in this chapter |
| Timing closure at 200 MHz `aclk` | the pick core and 16-bank structure are new to DDR4; the pool and queue depths (MC-065) are not measured | WNS and critical path |
| A board XDC with the `aclk` and `dfi_clk` relationship and a CDC check | ISSUE-035 lists the unsynchronized crossings; no CDC tool has run | Chapter 13 and 24 |
| A synthesis of the training plane and DFI plane | ISSUE-036: a combinational mux feeds a synchronizer | Chapters 12 and 13 |
| A PHY decision (a PHY with a ready DFI 4.0 interface) | board bring-up; there is no PHY in the tree | open |

: Table 23.1: What an area and timing chapter needs

Until these exist, a statement about diorite's size or speed in any document is
a guess and is labelled as one.

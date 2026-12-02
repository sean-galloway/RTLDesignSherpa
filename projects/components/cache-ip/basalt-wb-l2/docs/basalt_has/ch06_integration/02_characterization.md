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

# Rigs and Characterization

PRD D11 and success criteria 4 to 6.

## Rig (a): the Genesys2 reference rig

A new `REF_CACHE_SEL` configuration: onyx SEL 4 (two jet-primes, `DEFER_AR = 0`) with basalt on onyx's memory port, and a programmable read-latency stage between the cache side and the block-RAM memory. The no-L2 baseline is the same rig with basalt bypassed and the same latency programmed. The stage is rig collateral, not basalt RTL; no AXI latency stage exists in the house library today.

The comparison is cell by cell on the sweeps that measured onyx: the dual and single sweeps at depths 1 to 16 and the onyx hot set, at the same `--count`, launched by the harness GO. The board is cycle-deterministic, so cells are compared exactly. The latency sweep finds the memory latency at which basalt breaks even.

## Rig (b): the Nexys A7 with granite

basalt in front of granite (DDR2 at 75 MHz), the real-DRAM number, against granite with no L2. DDR2 only: pumice or granite.

## What is reported

Cycles per transaction per cell, basalt's hit rate, memory read and write bursts with and without basalt, the hit latency added at depth 1, the break-even latency, and area and WNS with and without the observers at each rig's clock with the house 0.2 ns uncertainty budget.

## Correctness on the board

Every sweep 0 errors and 0 UNEXPECTED. On the single-core sweep and the `disjoint64k_we64` rows, where the read data does not depend on timing, every response CRC equals the no-L2 run's.

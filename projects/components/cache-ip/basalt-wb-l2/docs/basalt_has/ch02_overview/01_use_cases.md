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

# Use Cases

## The onyx rig (the measured system)

Two jet-primes behind onyx at SEL 4 on the Genesys2 reference rig, with basalt on onyx's memory port and a programmable-latency stage between basalt and the rig's block-RAM memory (PRD D11 (a)). The same sweeps that measured onyx run again; the no-L2 baseline runs on the same rig with basalt removed and the same latency set.

## The gyrfalcon-A / garuda coherent rig (the target client)

jet x N behind onyx, basalt below, a DDR2 controller below basalt (PRD v0.2). basalt is ISA-neutral by construction: no RV32A traffic reaches it, because AMOs complete in the L1 (jet J8).

## The Nexys A7 DRAM rig

basalt in front of granite (DDR2, 75 MHz) for the real-DRAM number (PRD D11 (b)).

## Standalone

`basalt_top` with RDS-DV AXI4 master BFMs above and an AXI4 memory BFM below, the transparency scoreboard checking every read beat (PRD D10). This is where basalt is brought up, long before it sits behind onyx.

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

# APB CSR Slave

Configuration is by name from the PeakRDL-generated `scoria_csr` block
(`rtl/macro/scoria_csr.rdl`): `scoria_top` drives every timing, phase and
policy input of `scoria_core` from the generated `hwif_out` structure, and has
no configuration ports of its own. The register map is in Chapter 6.3.

## The register interface

`scoria_top` exposes the generated passthrough cpuif (`s_cpuif_req`,
`s_cpuif_req_is_wr`, `s_cpuif_addr`, `s_cpuif_wr_data`, `s_cpuif_wr_biten`,
the stall, acknowledge, error and read-data returns); an APB-to-cpuif bridge
sits above it in a system, as on pumice's board. The register set grew in
TASK-010 to carry pumice's mode CSRs, gabbro's DDR3 and Ocelus registers
(Chapter 6.3); the interface and the generation flow did not change. The CSR
block runs on `aclk` with the synchronized controller reset
(`scoria_top.sv:341-358`). The RDL output directory is
`regs/generated/`.

**Important — the regeneration rule applies unchanged.** The register block is
generated through `bin/peakrdl_generate.py`, never raw `peakrdl`, and always with
an explicit `-o`. The wrapper emits the RTL, the documentation and the Python
regmap together; raw peakrdl skips the latter two and the default output path can
write an orphan copy the build never reads, which then drifts.

**Important — registers are accessed by NAME.** Host code reads and writes
through the generated regmap, never by hardcoded offset. Offsets churn whenever
the RDL changes, and a host that hardcodes them fails silently by hitting a
neighbouring register that happens to decode.

## The CDC on the CSR path, and why it is an async FIFO

If scoria is integrated the way pumice is on its board — an APB window on one
reset domain reaching a core on another — then the CDC between them must be a
gray-pointer async FIFO, not a toggle-parity handshake.

The reason is an asymmetric reset, and it is worth carrying forward because it
cost real debugging on pumice: the APB side runs on `presetn` and the core side
on `aresetn`, and a soft reset pulses **only the core side**. A toggle-parity
handshake desynchronises across that and leaves the response stream permanently
offset by one transaction — every readback returns the answer to the previous
question, which looks like a lagging register file rather than a CDC fault.

This is a note about integration rather than about scoria's own ports, but it
belongs here because the next person to simplify that CDC will be reading this
chapter.

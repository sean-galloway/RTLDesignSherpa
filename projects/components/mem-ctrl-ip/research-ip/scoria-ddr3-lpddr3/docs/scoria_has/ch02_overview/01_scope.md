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

# Scope and Goals

## What scoria is

A memory controller with an AXI4 slave on the host side and a DFI v3.1 master
on the PHY side, supporting DDR3 and LPDDR3 from one parameterized design, and
serving as the family's DDR3 research controller.

## Goals

1. **Be pumice, for DDR3.** Same planes, same pick core by default, same
   mode CSRs (scheduling, paging and refresh axes). A scheduling result
   measured on pumice should be reproducible on scoria by setting the same
   CSRs, and a result found on scoria should port back.
2. **Share every block that is not generation-specific.** The front end, the
   CAM store, the scheduler, the timers, the DFI datapath and the
   observability plane are common-ip. What is DDR3-specific (init, mode
   registers, refresh, ZQ, write leveling, the DFI 3.1 command formatter)
   is common-ip too, already wired and board-run in gabbro.
3. **Prove ideas at the common level.** The four DDR3 modes (Chapter 3.8)
   attach where both pick cores can use them, default off, so a mode taken on
   scoria reaches gabbro without a second implementation, and pumice and
   granite never change behaviour because of DDR3 work.
4. **Every enforced timing a runtime CSR.** The precondition for
   characterization.
5. **Verifiable before hardware.** The DFI bus functional model is the
   verification target, with a Genesys 2 simulation gate on gabbro's board
   flow (built in TASK-010, Chapter 6.4).

## Non-goals

**Product area and timing.** Gabbro is the DDR3 product. Scoria spends area on
the CAM store and the FR-FCFS core because the research needs them; it does
not chase gabbro's LUT count.

**The DDR4 feature set.** DFI v3.1 carries it; scoria does not implement it.

**Multi-rank beyond the parameterization.** `NUM_RANKS` is a parameter; the
board has one rank.

## What makes DDR3 easier than it looks

- **The DDR3 blocks already exist and are board-run.** Scoria wrote them
  first (2026-09/10); gabbro TASK-001 promoted them to common-ip as
  `mc_xddr3_*` and runs them on the Genesys 2 at 100 MHz. TASK-010 was
  wiring, not design: no common-ip file changed in it.
- **The DFI datapath is the one pumice uses.** `mc_dfi_3p1_plane` shares the
  CDC, write serializer and read aligner with `mc_dfi_2p1_plane`; only the
  command path and the v3.1 surface differ.
- **LPDDR3 keeps LPDDR2's CA bus.** JESD209-3C keeps the 10-bit
  double-data-rate CA bus, so LPDDR3 is timings and mode registers rather than
  a new command encoding.

## What is genuinely harder

- **Write leveling.** New in DDR3; it spans the controller, the DRAM's MR1
  and the PHY.
- **ZQ calibration as maintenance traffic.** Periodic ZQCS interleaves with
  demand, like refresh.
- **A four-register mode-register set in JEDEC's order** (MR2, MR3, MR1, MR0),
  plus a `RESET#` pin and CKE timing the DDR2 init never had.
- **Eight banks at 800 MT/s on a 32-bit bus.** 3200 MB/s peak is 5.3 times
  pumice's 600 MB/s; the front end and the pick have to sustain it.

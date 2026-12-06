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

# Purpose and Scope

## Purpose

scoria is a parameterized memory controller for DDR3 and LPDDR3 SDRAM. It
presents an AXI4 slave to the host, an APB register block for configuration,
and a DFI v3.1 master to the PHY.

It is the DDR3 member of the family's **research** line. pumice is the DDR2 /
LPDDR2 research controller; granite and gabbro are the products. The research
controllers are where a scheduling, paging or refresh idea is built behind a
CSR, measured on the board, and either taken or dropped; a product takes what
survived. On 2026-12-05 the Micro Architect set scoria's direction:

> "yes scoria, go with your four picks; implement with an eye to the future
> where the scheduler/arbiter are common for FR-FCFS, and a scheduler/arbiter
> common for age fifo's storage."

Two things follow, and they shape this book:

1. **Scoria is rebuilt on pumice's plane stack** (scoria TASK-010, in the
   working tree since 2026-12-05). Its bespoke scheduler plane, arbiter and
   page policy are retired; it uses the common `mc_scheduler_plane` with the
   FR-FCFS pick core, exactly as pumice does, plus the DDR3 blocks gabbro
   already uses (`scoria_core.sv:7-27` lists the eight blocks).
2. **The four DDR3 modes are built at the common level** (memory-controllers
   MC-037 .. MC-040). Each attaches at an interface both pick cores consume,
   so the CAM-store controllers (pumice, scoria) and the per-bank-FIFO-store
   controllers (granite, gabbro) can share it. Scoria is the first consumer.

## What a reader gets from this book

- the architecture, plane by plane, with every built block cited to the RTL
  that exists today;
- the DDR3 and LPDDR3 protocol facts the controller depends on;
- the four planned modes, each with its hook, its default, and the rule that
  keeps the DDR2 controllers unchanged;
- what is planned and what is built, never blurred.

## What is in scope

The controller between the AXI4 slave port and the DFI v3.1 master port: the
host front end, the CAM store, the scheduler and its pick cores, bank and
global timing, refresh, initialization and mode registers, ZQ calibration, the
write-leveling interface, the DFI command and data paths, the observability
plane, and the CSR block.

## What is out of scope

**The PHY.** DFI is the boundary, as it is for every controller in the family.
IOB serdes, bitslip and delay-line calibration are FPGA-specific and do not
belong in a portable controller. On the Genesys 2 the PHY is LiteDRAM's
`K7DDRPHY`.

**The leveling searches.** Scoria provides the write-leveling interface (the
DFI handshake, the MR1 path, the timing windows and telemetry); the search
runs in host software (decision D2). Read leveling is done by the host through
the PHY; MPR-pattern read leveling would need a runtime MRS path the
controller does not have (Chapter 3.6).

**The DDR4 / LPDDR4 half of DFI v3.1.** `dfi_act_n`, bank groups, chip ID,
CA parity and `dfi_alert_n`, data bus inversion and CA training. Named so
their absence is a decision on the record (Chapter 4.2).

**Board bring-up.** The board target is fixed (Chapter 2.4) and TASK-010
added a Genesys 2 simulation gate on gabbro's board flow
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/`); bring-up itself is
outside this book.

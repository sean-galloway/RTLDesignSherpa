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

# The DFI Generations

## Overview

The plane at the bottom of the stack delivers commands and data to the PHY
over DFI. There are three of them, named for the DFI revision each
implements: `mc_dfi_2p1_plane`, `mc_dfi_3p1_plane` and `mc_dfi_4p0_plane`.
**The DFI revision is a family boundary, not a parameter.** A controller
picks exactly one plane. Under the name, three of the four blocks inside
are shared.

### Figure 6.1: A DFI plane

![A DFI plane: the shared clock boundary, write serializer and read aligner, and the command path that differs per DFI revision](../assets/graphviz/04_dfi_generations.png)

**Source:** [04_dfi_generations.dot](../assets/graphviz/04_dfi_generations.dot)

Commands and write data enter at the top on the controller clock, cross
the clock boundary, and leave to the PHY on the DFI clock. Read data comes
back up the right side through the read aligner and the same boundary
(`common-ip/rtl/macro/mc_dfi_2p1_plane.sv:8-22`).

## Why the revision is a block

A controller's DFI revision is fixed by the DRAM generation it serves and
by the PHY it talks to: DDR2 and LPDDR2 use DFI 2.1, DDR3 and LPDDR3 use
DFI 3.1, DDR4 and LPDDR4 use DFI 4.0. One build never changes it. A
parameter that selected the protocol generation would fail the test of
doctrine 7: most of its combinations with the other parameters would be
illegal, and the verification cost is per generation whatever the
packaging. So each revision is its own named plane.

| DRAM generation | DFI plane | Research controller | Perf-efficient controller |
|---|---|---|---|
| DDR2 / LPDDR2 | `mc_dfi_2p1_plane` | pumice | granite |
| DDR3 / LPDDR3 | `mc_dfi_3p1_plane` | scoria | gabbro |
| DDR4 / LPDDR4 | `mc_dfi_4p0_plane` | andesite | diorite (simulated, no board) |

: Table 6.1: One DFI plane per DRAM generation (`pumice_core.sv:1409`, `granite_core.sv:1106`, `scoria_core.sv:1472`, `gabbro_core.sv:1308`, `andesite_core.sv:1133`, `diorite_core.sv:1346`)

Within one revision the usual sizes are parameters: widths, the number of
DFI phases, FIFO depths. The DFI gear ratio must be the same on the
controller side and the PHY side.

## What is shared

| Block | Role | Shared by |
|---|---|---|
| `mc_dfi_cdc` | The one boundary between the controller clock and the DFI clock: FIFOs for the command, the write data and the read data. With `DFI_CDC_EN` 0 the two clocks are one net and the FIFOs are synchronous (`common-ip/rtl/fub/mc_dfi_cdc.sv:57`, `:128`, `:314`) | All three planes |
| `mc_dfi_wr_serializer` | Places write data on the DFI write bus at the write latency | All three planes |
| `mc_dfi_rd_aligner` | Captures read data from the DFI read bus and aligns it | All three planes |
| Command path | Formats the DRAM command for the revision's pins | One per revision: `mc_dfi_cmd_path` with `mc_xddr2_cmd_formatter` (2.1), `mc_dfi_3p1_cmd_path` with `mc_xddr3_dfi_cmd_formatter` (3.1), `mc_dfi_4p0_cmd_path` (4.0) |

: Table 6.2: The blocks inside a DFI plane

The boundary FIFOs are never optional. With one clock they are
synchronous, but they stay.

The clause-level lineage of the three revisions is
[03_dfi_boundary_lineage.md](../../../common-ip/docs/03_dfi_boundary_lineage.md).
The microarchitecture of each plane is in the common MAS:
[DFI 2.1 and the shared pipeline](../../shared_mas/ch_dfi_2p1_plane/01_dfi_2p1_plane.md),
[DFI 3.1](../../shared_mas/ch_dfi_3p1_plane/01_dfi_3p1_plane.md),
[DFI 4.0](../../shared_mas/ch_dfi_4p0_plane/01_dfi_4p0_plane.md).

## What a DFI plane never does

A DFI plane does not take on the PHY's work: no training search, no
calibration algorithm, no IO timing closure. The training plane sends
calibration requests through the scheduler and talks to the PHY through
the documented register contract
([phy_cal_csr_contract.md](../../../common-ip/docs/phy_cal_csr_contract.md));
the PHY owns the mechanism. A DFI plane that starts to calibrate is a
defect against this chapter.

## LPDDR

Each plane carries the LPDDR generation of its DRAM generation where the
RTL has been written. None of it has run on a board, because there is no
LPDDR board; LPDDR work is taken up once one exists (doctrine 15).

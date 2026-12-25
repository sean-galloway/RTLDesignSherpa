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

# basalt on the Genesys 2 -- The FPGA System

**Version:** 0.1
**Date:** 2026-12-05
**Purpose:** What is on the bench and in the bitstream for basalt TASK-002:
the basalt write-back L2 between the shared characterization engines and the
gabbro DDR3 controller on the Digilent Genesys 2. The board and its clocks,
every block of the harness around the client, the address map, how the basalt
build differs from the gabbro build it is made from (the `EXT_AXI` insertion
point, the 64 to 256 gearing, basalt's geometry), and how a host program
becomes an A/B measurement. basalt's own architecture lives in its PRD and MAS
under `projects/components/cache-ip/basalt-wb-l2/`; gabbro's in
`projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3/`.

> Unreleased: this book stays at 0.1 while the rig is brought up. No board
> results exist yet; every number in it comes from the sim gate and the first
> bitstream's reports.

---

## Document Organization

### Front Matter
- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: The System
- [Board, Host, Clocks and the Two USB Chips](ch01_overview/01_system.md)

### Chapter 2: The Harness
- [Every Block Around the Client, the Client, the Address Map](ch02_harness/01_harness.md)

### Chapter 3: The Build
- [The basalt Build Against the gabbro Build](ch03_builds/01_build_variants.md)

### Chapter 4: Host Tools and Flow
- [Sim Gate, Lint, Bitstream, Leveling, Smoke, the A/B Runner](ch04_host_and_flow/01_host_and_flow.md)

---

## Diagrams

Every figure is a Graphviz source in `assets/graphviz/`, rendered to PNG by
`assets/graphviz/regenerate_all_graphviz.sh` (`bin/render_block_diagram.py`,
which generates each key). Edit the `.dot` and re-run the script; never
hand-edit a PNG.

| Figure | Source | Subject |
|---|---|---|
| 1.1 | `01_board_and_host.dot` | Host, two USB chips, clocking, harness, PHY, board parts |
| 2.1 | `02_harness_blocks.dot` | The full harness with the client at EXT_AXI |
| 2.2 | `03_client_internals.dot` | Inside gabbro_ext_client |
| 2.3 | `04_address_map.dot` | The host address map and the client window |
| 3.1 | `05_build_variants.dot` | One board top, two builds |
| 4.1 | `06_ab_measurement.dot` | One basalt_ab row |

: The diagrams and their sources

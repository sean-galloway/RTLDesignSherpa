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

# scoria DDR3/LPDDR3 Family Controller — Micro-Architecture Specification Index

## Overview

**Version:** 0.4
**Date:** 2026-12-05
**Status:** Rebuilt on the structure of pumice MAS 0.11 and reconciled to
the scoria TASK-010 RTL in the working tree (2026-12-05): the common-ip plane
stack pumice runs (CAM store, FR-FCFS pick core by default, BANK_PICK
selectable) with the DDR3 blocks gabbro runs (`mc_xddr3_*`, `mc_dfi_3p1_plane`,
static ODT, `tphy_wrdata`), cited by file and line. What TASK-010 did not land
is stated as such; the four DDR3 modes are **Planned (MC-037)** to
**Planned (MC-040)**.

---

## Related Modules

Listed as paths, not links: the document build inlines every Markdown link in
this index, and these are companions, not chapters.

- **HAS** - `projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/docs/scoria_has/scoria_has_index.md`
- **PRD** - `projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/PRD.md`
- **design requirements** - `projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/docs/design-requirements.md`
- **common MAS** - `projects/components/mem-ctrl-ip/common-ip/docs/common_mas/common_mas_index.md` - owns every common block
- **pumice MAS** - `projects/components/mem-ctrl-ip/research-ip/pumice-ddr2-lpddr2/docs/pumice_mas/` - the structure this book follows
- **gabbro** - `projects/components/mem-ctrl-ip/perf-efficient-ip/gabbro-ddr3-lpddr3/` - the DDR3 product on the same DDR3 blocks

---

## Navigation

**Note:** Every chapter below is one source file; the document build assembles
the spec from these links.

### Front Matter
- [Document Information](ch00_front_matter/00_document_info.md)

### Chapter 1: Overview
- [Architecture and Datapath](ch01_overview/01_architecture.md)
- [Top-Level Port List](ch01_overview/02_port_list.md)
- [Clocks, Reset, and Gearing](ch01_overview/03_clocks_reset_gearing.md)
- [What Changes vs pumice and gabbro](ch01_overview/04_what_changes.md)

### Chapter 2: Planes and Blocks

**Planes (structural):**
- [Core Integration (`scoria_core`)](ch02_macros/01_core_integration.md)
- [AXI4 Plane (`mc_axi4_plane`)](ch02_macros/02_axi4_plane.md)
- [Storage Plane (`mc_storage_plane`)](ch02_macros/03_storage_plane.md)
- [Scheduler Plane (`mc_scheduler_plane`)](ch02_macros/04_scheduler_plane.md)
- [DDR3 Training Plane (`mc_xddr3_training_plane`)](ch02_macros/05_training_plane.md)
- [DFI 3.1 Plane (`mc_dfi_3p1_plane`)](ch02_macros/06_dfi_3p1_plane.md)
- [Ocelus Plane (`mc_ocelus_plane`)](ch02_macros/07_ocelus_plane.md)

**Common blocks (summaries; owned by common_mas):**
- [Host-Side and Storage FUBs](ch02_blocks/08_host_storage_fubs.md)
- [Bank and Global Timers](ch02_blocks/09_timers.md)
- [Pick Cores (`mc_cmd_arb_frfcfs`, `mc_cmd_arb_bank`)](ch02_blocks/10_pick_cores.md)
- [Page Policy (`mc_page_policy`)](ch02_blocks/11_page_policy.md)

**DDR3 blocks:**
- [DFI Command Formatter (`mc_xddr3_dfi_cmd_formatter`)](ch02_blocks/12_dfi_cmd_formatter.md)
- [Retired scoria FUBs and the Dormant Pair](ch02_blocks/13_retired_scoria_fubs.md)
- [Refresh Controller (`mc_xddr3_refresh_ctrl`)](ch02_blocks/14_refresh_ctrl.md)
- [ZQ Controller (`mc_xddr3_zq_ctrl`)](ch02_blocks/15_zq_ctrl.md)
- [Init Sequencer (`mc_xddr3_init_sequencer`)](ch02_blocks/16_init_sequencer.md)
- [Mode Register (`mc_xddr3_mode_register`)](ch02_blocks/17_mode_register.md)
- [Write Leveling Interface (`mc_xddr3_wrlvl_ifc`)](ch02_blocks/18_wrlvl_ifc.md)
- [DFI Datapath FUBs](ch02_blocks/19_dfi_datapath_fubs.md)

### Chapter 3: DDR3 Modes (Planned)
- [The Common-Core Rule](ch03_ddr3_modes/01_common_core_rule.md)
- [MC-037: BC4 on the Fly](ch03_ddr3_modes/02_mc037_bc4_otf.md)
- [MC-038: Elastic Refresh with Write Drain](ch03_ddr3_modes/03_mc038_elastic_refresh_drain.md)
- [MC-039: Per-Bank Row-Close Predictor](ch03_ddr3_modes/04_mc039_row_close_predictor.md)
- [MC-040: Rowhammer Guard](ch03_ddr3_modes/05_mc040_rowhammer_guard.md)

### Chapter 4: Interfaces
- [AXI4 Slave and APB CSR at Pin Level](ch04_interfaces/01_axi4_apb_pins.md)
- [DFI v3.1 Pin-Level Table](ch04_interfaces/02_dfi_v31_pins.md)

### Chapter 5: Registers
- [CSR Map](ch05_csr/01_csr_map.md)

### Chapter 6: Signal Contracts
- [Core Signal Contracts](ch06_contracts/01_core_contracts.md)

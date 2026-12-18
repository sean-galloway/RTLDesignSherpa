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

## Document Purpose

This Hardware Architecture Specification (HAS) defines the high-level architecture of the DDR2 / LPDDR2 Family Memory Controller. It serves as the primary reference for:

- **System Integration** — understanding the controller's external interfaces and system-level requirements
- **RTL Implementation Planning** — module decomposition, interface contracts, and parameter sweeps
- **Verification Planning** — system-level test scenarios and the characterization sweep matrix
- **Driver Development** — programming model and the CSR register interface (a PeakRDL passthrough cpuif, not APB)

This document complements the pumice Micro-Architecture Specification (MAS) and the common-ip MAS, which give the block-level implementation, signal-level pinouts and timing.

---

## Scope

This HAS covers a single unified controller that supports both DDR2 and LPDDR2 memory. The memory type is a runtime CSR selection (`PHY_TIMING.memtype`: 0 = DDR2, 1 = LPDDR2). `pumice_core` is built from common-ip macros instantiated directly (there is no pumice-local plane or wrapper). As of 2026-12-17:

- **`mc_axi4_rec_plane`**: the AXI4 slave and the record store (memory-controllers MC-043). The write and read intakes split each AW and AR at DRAM page boundaries and map it (`mc_addr_mapper`); each page chunk becomes one record in `mc_rec_wr_cam` or `mc_rec_rd_cam`. Write data fills a pool of burst slots. Two `mc_bank_head_records` blocks present each bank's oldest records to the scheduler. Reads return through a FIFO in issue order; reads of different IDs may interleave on R, reads of one ID stay in AR order. An optional aggregation CAM (`AGG_DEPTH > 0`, MC-044) sits in front of the intakes.
- **`mc_init_plane`**: `mc_xddr2_init_sequencer` (DDR2 and LPDDR2 JEDEC MR init) and `mc_xddr2_mode_register` (CL / CWL / BL / AL decode), with the DFI init handshake.
- **`mc_scheduler_plane`**: the BANK_PICK pick core (`mc_cmd_arb_bank`, with the record lock, the streak cap and the `mc_row_lane` second command slot), per-(rank, bank) FSM-free JEDEC timers (`mc_bank_timers` / `mc_bank_timer`), global timers (`mc_global_timers`: tFAW / tRRD / tWTR / tRTW / tCCD), `mc_xddr2_refresh_ctrl` and `mc_page_policy`.
- **`mc_training_plane`**: the LPDDR2 maintenance clients `mc_lpddr2_zq_ctrl` (periodic ZQ calibration) and `mc_lpddr2_dq_cal` (MRR DQ calibration) behind a two-slot arbiter, plus the `mc_training_shell` calibration-data crossing. Inert for DDR2.
- **`mc_dfi_2p1_plane`**: the controller-to-PHY datapath clock crossing (`mc_dfi_cdc`, async FIFOs), the DFI-domain command path (`mc_dfi_cmd_path` around `mc_xddr2_cmd_formatter`), the write serializer and the read aligner, presenting the DFI v2.1 pin bus.
- **`mc_perf_counters`** (only when `PUMICE_PERF_CNT = 1`) and **`mc_ocelus_plane`** (monitors only when `HAS_MON = 1`): observability.

Configuration (timings, phases, page policy, address map, memtype) is delivered by name from a PeakRDL-generated CSR register block (`pumice_csr`) instantiated in `pumice_top`. An optional outer wrapper, `pumice_top_geared`, gives the host a free AXI data width by inserting the repository's formally-verified `axi4_dwidth_converter_wr` / `_rd` between a host-width slave and the fixed-width core.

The differences between DDR2 and LPDDR2 are the command encoding (DDR2 ras/cas/we vs the LPDDR2 10-bit CA bus, both in `mc_xddr2_cmd_formatter`), the init MR sequence in `mc_xddr2_init_sequencer`, and a small number of mode-register decode differences. Both memtypes pass the full simulation suite; everything else is shared.

---

## Design Philosophy

This controller is intended as a **characterization-first** design. Algorithmic choices that have meaningful research-backed alternatives — page policy, refresh policy, refresh deferral depth, address mapping — are exposed as CSR fields rather than hardcoded. The verification plan includes a benchmark sweep over representative AXI traffic patterns to pick defaults from data, not assumption.

The principal characterization knobs, all programmed by name through the CSR block, are:

- **Page policy** — static OPEN / CLOSE via `REFRESH_TUNING.page_policy_or`, plus the runtime page-policy engine (`mc_page_policy`, selected by `PAGE_POLICY_CFG.policy_mode`): `fixed_open` idle-timeout close. The adaptive modes are retired: `adapt_time` (the Ghasempour-2015 adapting-timeout scheme) and `adapt_access` (a per-row 2-bit close predictor) were removed 2026-09-27 — `adapt_time` measured as `fixed_open(tr_min)` and `adapt_access` drove auto-precharge at 4.9x the activations (TASK-014). The earlier HAPPY_HYBRID address-hash predictor had already been retired; it was never wired into the rearchitected core. Close-on-drain (`CLOSE_ON_DRAIN`) auto-precharges a row's last visible column.
- **Refresh** (`REF_CTRL.mode`, `postpone_limit`, `pullin_limit`; `PHY_TIMING.refresh_burst`; `REF_TIMING_PB`): all-bank or (LPDDR2) per-bank refresh, postpone and pull-in credits, and the drain burst. The earlier `REFRESH_TUNING.refpb_policy_or` (ROUND_ROBIN / OLDEST_FIRST / DARP) was retired 2026-09-09; per-bank refresh rotates over the banks.
- **Scheduling** (`SCHED_FAIR_CFG`, `SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`): the row-hit streak cap and the read/write direction policy of the BANK_PICK core.
- **Address map** (`ADDR_MAP.bank_lsb`, `hash_en`, `hash_seed`) — a single knob that slides the bank field within the word address, subsuming the classic ROW_MAJOR / BANK_INTERLEAVE schemes, with an optional bank XOR-hash.

These are described in detail in Chapter 5.

---

## Audience

This document assumes the reader is familiar with:

- AXI4 protocol semantics (handshakes, burst types, ID-based ordering)
- DFI v2.1 specification (control / write-data / read-data sub-interfaces)
- JEDEC DDR2 (JESD79-2F) and LPDDR2 (JESD209-2F) command tables
- Basic memory-controller concepts (open vs closed page policy, refresh deadlines, bank state machines)

Readers new to these topics should first consult the companion `paging-refresh-notes.md` in the family working area for an entry-point bibliography.

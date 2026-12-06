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

# Architecture and Datapath

This chapter is the implementation-level architectural orientation: the live
seven-plane hierarchy, the read/write datapath flow, and the clocking
topology. Per-macro detail is in section 2; per-interface detail is in
section 3.

## Plane Hierarchy

The controller is a **seven-plane core** of common-ip macros wrapped by a top that adds the
PeakRDL-generated register block. The top-of-tree is `pumice_top`
(`rtl/top/pumice_top.sv`), with an optional host-width wrapper
`pumice_top_geared` above it:

```
pumice_top_geared (rtl/top/pumice_top_geared.sv)   -- OPTIONAL host-width wrapper
  |- axi4_dwidth_converter_wr/_rd (formal IP; only when HOST_AXI_DATA_WIDTH != DW)
  |- pumice_top (rtl/top/pumice_top.sv)
       |- pumice_csr (regs/generated/rtl/, PeakRDL passthrough cpuif)
       |- pumice_core (rtl/top/pumice_core.sv)
            |- mc_axi4_plane       (common-ip/rtl/macro/mc_axi4_plane.sv)
            |- mc_storage_plane    (common-ip/rtl/macro/mc_storage_plane.sv)
            |- mc_init_plane       (common-ip/rtl/macro/mc_init_plane.sv, JEDEC init + MR shadow)
            |- mc_scheduler_plane  (common-ip/rtl/macro/mc_scheduler_plane.sv)
            |- mc_training_plane   (common-ip/rtl/macro/mc_training_plane.sv, LPDDR2 cal/training)
            |- mc_dfi_2p1_plane    (common-ip/rtl/macro/mc_dfi_2p1_plane.sv)
            |- mc_ocelus_plane     (common-ip/rtl/macro/mc_ocelus_plane.sv, monitors; pruned at HAS_MON = 0)
```

`pumice_core` instantiates all seven directly; there is no pumice-local plane
or wrapper (the interim `pumice_scheduler_plane` / `pumice_training_plane`
wrappers were removed on 2026-10-11). Pumice's choices are parameters on the
common planes (see [Top-Level Integration](../ch02_blocks/01_top_integration.md)).

| Macro (module)             | Role                                                          | Chapter |
|----------------------------|---------------------------------------------------------------|---------|
| `mc_axi4_plane`          | Host AXI4 slave + burst splitters + intakes + read-return ring + snarf probe | 2.1     |
| `mc_storage_plane`       | Write-data CAM + read-command CAM + scheduling window          | 2.3     |
| `mc_init_plane`          | JEDEC init sequencer + mode-register shadow (`cl_o` / `cwl_o` / `bl_o`) | 2.2 |
| `mc_scheduler_plane`     | Arbiter + per-bank/global timers + refresh + page policy (external-init mode) | 2.2     |
| `mc_training_plane`      | ZQ calibration + DQ-cal (MRR) sequencer + `trn_cmd` mux + cal CDC (LPDDR2 only) | 2.5 |
| `mc_dfi_2p1_plane`         | Single async-FIFO CDC + DFI-clock command/write/read datapath  | 2.4     |
| `mc_ocelus_plane`        | Ocelus port monitors + internal-event taps on `m_axil_mon_*` (`HAS_MON`) | — |

The data path is **not** a standalone macro. Write and read burst buffers live
in the CAMs inside `mc_storage_plane` (SRAM-backed, de-FSM'd streaming readers);
the DFI-clock serializer / aligner live in `mc_dfi_2p1_plane`. Section 2.3
documents this split in place of the old `data_path_macro`.

Configuration (timings, DFI phases, page policy, address map) is delivered to
`pumice_core` on ports, driven **by name** from the CSR `hwif_out.*` fields in
`pumice_top`. There are no config ports on `pumice_top` other than the register
cpuif -- software programs every timing/phase/policy through the register bus.

## Read / Write Datapath: AXI -> split -> intake -> CAM

The host AXI4 face is `mc_axi4_plane`. Each host burst is first split at
DRAM-burst-byte boundaries by `mc_wr_splitter` (write) and
`mc_axi_burst_chopper` (read; the write splitter uses one too), one DRAM burst
per sub-command, then handed to the dumb 1:1 intakes:

- `mc_wr_intake` (`axi4_slave_wr` + AW-meta FIFO + wr-data FIFO + `mc_addr_mapper`)
  pushes `(bank, row, col, id)` plus write data into `mc_wr_data_cam`.
- `mc_rd_intake` (`axi4_slave_rd` + `mc_addr_mapper` + snarf probe) pushes
  `(bank, row, col, id)` into `mc_rd_cmd_cam`, and probes the write CAM for
  read-your-write forwarding.

The salient property: there is exactly **one** stage where AXI-plane concepts
(burst, ID, write strobe) cross into DRAM-plane concepts (rank, bank, row,
column). That stage is `mc_addr_mapper` inside each intake. Upstream everything is
AXI; downstream of the CAMs everything is DRAM.

### Why Two CAMs, Not One

The CAM split is between the write and read paths because the two CAMs hold
**different metadata**, carry **different data**, and have **different
lifetimes**:

| CAM                  | Key         | Data / storage                                                          | Retired on           |
|----------------------|-------------|-------------------------------------------------------------------------|----------------------|
| `mc_wr_data_cam` | (bank, row) | (col, id, age, qos, slot) + write-data SRAM; fill/commit-drain/snarf movers | commit drain, at fetch-last |
| `mc_rd_cmd_cam`  | (bank, row) | (col, id, age, qos) + return-ring ticket; no data storage (the return ring in `mc_axi4_plane` owns the return) | issue |

A single unified CAM would either carry both data sets (the write CAM needs a
write-data SRAM the read CAM does not) or force an awkward "is_write" predicate
on every scheduler lookup. Keeping them separate lets the read and write paths
size independently.

Both CAMs are **de-FSM'd** -- no active/slot state latch. The write CAM stores
burst data in an SRAM behind a FIFO-fed streaming read engine; the read CAM
holds only the scheduling key and frees its entry at issue (until 2026-09-08 it
also buffered the returned data). On the write side the `r_fdone`
fill-complete flag gates schedulability and snarf.

### Snarf (read-your-write forwarding)

`mc_rd_intake` probes the write CAM before scheduling a read. On a hit the
read is streamed directly from the write CAM's SRAM via the **snarf mover** in
`mc_wr_data_cam` -- there is no standalone `wr2rd_forward` block in the live
path. Snarf is limited to unscheduled writes with the same id and same burst
length.

## Scheduler and Command Stream

`mc_scheduler_plane` reads both CAMs' per-entry schedulable vectors
(valid, bank, row, col, older matrix, age, qos), picks one command with
`mc_cmd_arb_frfcfs` (the open-page decision is **inline** in the arbiter --
there is no separate `page_predictor` in the issue path), and emits a single
abstract DRAM command `{op, rank, bank, row, col, ap, mrr}` into an output command
FIFO. The scheduler is single-issue, PHY/nphases-agnostic, and runs entirely on
`aclk`. Per-bank JEDEC readiness is stamped by `mc_bank_timers` (wrapping
the FSM-free `mc_bank_timer`); cross-bank turnaround windows
(tFAW/tRRD/tWTR/tRTW/tCCD) come from `mc_global_timers`.

## Clocking Topology

Two external clocks; exactly one datapath CDC.

| Clock     | Domain members                                                          |
|-----------|-------------------------------------------------------------------------|
| `aclk`    | Host AXI, burst splitters, both CAMs, and the whole command scheduler   |
| `dfi_clk` | DFI command path, write serializer, read aligner, DFI 2.1 pin bus       |

The single CDC lives inside `mc_dfi_2p1_plane` (`mc_dfi_cdc`) and is built
from **async gaxi FIFOs only** -- the command, write-data, and read-data streams
plus the init handshake cross there. The only other crossing is the narrow
calibration sideband inside `mc_training_plane` (`mc_training_shell`:
`sync_pulse` / `cdc_synchronizer`, no FIFOs), which carries no datapath
traffic. If the SoC's AXI master is on a different clock than `aclk`, an
external clock converter is required upstream. See section 1.3 for the reset
topology.

## DFI Phase / Rate Topology

The internal data unit is the **DFI word**: `DW = DRAM_BEAT_WIDTH * DFI_RATE`
(128 by default). One AXI beat == one DFI word == `DFI_RATE` DRAM beats; one AXI
burst (`BL/DFI_RATE` beats) == one DRAM burst (`BL` beats). The DFI command path
in `mc_dfi_2p1_plane` phase-packs the abstract command onto the `DFI_RATE`
phases, placing the command and CS/ODT on `wr_phase` / `rd_phase` as programmed
by the `DFI_PHASE` CSR; `mc_dfi_wr_serializer` and `mc_dfi_rd_aligner`
handle the DFI-word to per-phase data split. The scheduler never sees the phase
dimension -- its issue rate is one command per `aclk`.

The old "AXI_DATA_WIDTH == DRAM_BEAT_WIDTH" coupling is gone. Host-width freedom
is a separate concern handled by the optional `pumice_top_geared` wrapper, which
inserts the formally-verified `axi4_dwidth_converter_wr/_rd` between a
host-width AXI slave and the fixed-`DW` core (HOST == DW is a bit-identical
generate bypass). See `docs/AXI_DRAM_GEARING_SCOPE.md`.

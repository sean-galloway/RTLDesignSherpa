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

## High-Level Goals

This controller provides one parameterized RTL implementation for both DDR2
and LPDDR2 devices over DFI v2.1. Pumice is the family's research
controller: new scheduler and storage structures are proven here first and
then carried to the product controllers. The design goals:

1. **One engine, one command formatter with a memtype branch.** DDR2 and
   LPDDR2 differ only in the wire encoding (ras/cas/we vs the 10-bit CA bus,
   both in `mc_xddr2_cmd_formatter`) and in the init MR sequence. The record
   store, the pick core, the bank and global timers, refresh, init and the
   AXI interface are shared. Memtype is a runtime CSR selection
   (`PHY_TIMING.memtype`).
2. **Embedded and mid-range SoC targets.** Not aimed at server DRAM (DDR5,
   RDIMM, multi-rank).
3. **Characterization first.** Policies with research-backed alternatives
   are runtime CSR fields where that is safe, so one bitstream can be swept
   on real workloads before defaults are fixed.
4. **Verification-friendly.** The address mapping, timing parameters and
   command encodings mirror the DDR2 / LPDDR2 DFI BFM in the DV repository,
   so the same objects drive the RTL and the simulation.

---

## In Scope (implemented)

The features below are in the RTL as of 2026-12-17:

- **AXI4 slave** at the core data width `DW = DRAM_BEAT_WIDTH * DFI_RATE`,
  INCR bursts only (FIXED and WRAP are answered SLVERR). The optional
  `pumice_top_geared` wrapper gives the host a free AXI data width through
  formally verified data-width converters; `test_pumice_top_geared.py`
  covers host widths 64, 128 and 256 against `DW = 128`.
- **Record store** (`mc_axi4_rec_plane`, MC-043): one CAM record per page
  chunk of an AR or AW, 16 per direction by default, with a write burst-slot
  pool and exact per-bank head records.
- **BANK_PICK scheduling with a record lock**: the pick core streams one
  record's bursts until the record drains or a cap, age, refresh or
  maintenance ends the lock, with a row-hit streak cap and AXI-ID batch
  fairness (`SCHED_FAIR_CFG`) and an adaptive read/write direction policy
  (`SCHED_DIR_ADAPT`, `SCHED_DIR_STARVE`).
- **Optional aggregation CAM** (`AGG_DEPTH > 0`, MC-044): gathers
  consecutive same-ID sub-burst transactions into one DRAM burst. Off in the
  default and board builds; MC-044 is deferred.
- **DFI v2.1 master** driving the command, write-data, read-data and init
  handshake sub-interfaces.
- **CSR register block** (PeakRDL-generated `pumice_csr`, passthrough cpuif)
  for configuration and observation, programmed by name.
- **DDR2 and LPDDR2** selected at runtime by `PHY_TIMING.memtype`.
- **DFI frequency ratio** set by `DFI_RATE` (default 2; the board build uses
  2).
- **Page policies**: OPEN and CLOSE build defaults through
  `REFRESH_TUNING.page_policy_or`, the runtime page-policy engine
  (`PAGE_POLICY_CFG.policy_mode`; the adaptive modes retired 2026-09-27) and
  close-on-drain (`CLOSE_ON_DRAIN`).
- **Refresh**: all-bank refresh for DDR2 and LPDDR2; per-bank refresh
  (REFpb) on LPDDR2 with `REF_CTRL.mode = 2`; postpone and pull-in credits up
  to the JEDEC limit (`REF_CTRL.postpone_limit`, `pullin_limit`); a
  back-to-back drain burst (`PHY_TIMING.refresh_burst`).
- **LPDDR2 maintenance**: periodic ZQ calibration and MRR DQ calibration
  (`mc_training_plane`).
- **Cold-boot initialization** for DDR2 and LPDDR2 from CSR-held MR values,
  and a runtime re-init (`CTRL.init_force_restart`), optionally quiescing
  first (`RESTART_QUIESCE`, `CTRL.restart_quiesce_en`).
- **Observability**: page, scheduler, stall and refresh counters, the
  optional PERF_* counter block (`PUMICE_PERF_CNT`) and the optional Ocelus
  monitor bus (`HAS_MON`).

## In the CSR map but not implemented

These have registers or fields but no logic behind them in the current RTL
(`pumice_top.sv` does not read them):

- PASR (`PASR_BANK_MASK_RANK0`, `PASR_SEG_MASK_RANK0`) and temperature
  derating (`TEMP_DERATE_RANK0`).
- Power states: `CTRL.pwr_req_low_power`, `pwr_req_dpd`, `pwr_req_active`,
  `pwr_req_self_refresh`. Active power-down, self-refresh and deep power-down
  are not implemented (Ch 3.5).
- `CTRL.init_start`, `CTRL.soft_reset`, `INIT_TUNING`.

## Not supported by the current build

- **More than one rank.** `NUM_RANKS` is a parameter, but the record plane
  discards the mapper's rank field (`mc_axi4_rec_plane.sv:480, :494, :702,
  :718`) and the head records read rank 0 only. Build with `NUM_RANKS = 1`.
- **ODT.** The formatter drives `dfi_odt_o` to 0 for every command
  (`mc_xddr2_cmd_formatter.sv:140`).
- **Narrow transfers.** A narrow INCR is treated as full width
  (`NARROW_EN` must be 0).
- **QoS.** `AxQOS` is not read by the BANK_PICK core.

---

## Out of Scope

| Feature                        | Reason                                                       |
|--------------------------------|--------------------------------------------------------------|
| Inline ECC                     | Out-of-controller responsibility (SoC sideband)              |
| DFI training sub-interface     | Not required for v2.1 DDR2 / LPDDR2 operation                |
| DFI frequency-change protocol  | No use case for this generation                              |
| DFI low-power sub-interface    | No power states are implemented                              |
| AXI exclusive accesses         | Not required by the embedded targets                         |
| Bank groups                    | Not present in DDR2 / LPDDR2 (introduced in DDR4 / LPDDR4)   |
| Command/Address parity         | Not present in DDR2 / LPDDR2 (introduced in DDR4 / LPDDR4)   |
| Write CRC                      | Not present in DDR2 / LPDDR2                                 |
| Data Bus Inversion (DBI)       | Not present in DDR2 / LPDDR2                                 |
| DDR3 write leveling            | Not present in DDR2 / LPDDR2                                 |
| DDR3 ZQCS / ZQCL               | DDR2 uses OCD calibration; LPDDR2 uses MR10 ZQ               |
| Higher DDR / LPDDR generations | Covered by the DDR3 and DDR4 controllers                     |

---

## Target Performance Envelope

These are the original design targets. They are goals, not measurements,
and most have not been checked against the current RTL:

| Metric                          | Target                                    | Status |
|---------------------------------|-------------------------------------------|--------|
| DRAM data rate                  | Up to DDR2-800 / LPDDR2-1066              | not measured; the board runs DDR2-300 (75 MHz controller clock, Nexys A7) |
| AXI clock                       | Up to 200 MHz                             | not met on FPGA; the board build closes at 75 MHz with a 0.2 ns uncertainty budget (MC-049, 2026-12-15) |
| Sustained read bandwidth        | at least 70% of peak on stream workloads  | not re-measured as a stream fraction on the record store; see Ch 5.3 |
| 99th-percentile read latency    | at most 200 ns                            | not measured |
| Refresh blocking overhead       | under 8% (DDR2)                           | not measured |
| Area                            | under 50K gates                           | not met on FPGA: about 59.9k LUT / 41.0k FF for the whole board build at c30 + BUG-036 (MC-043, 2026-12-13), which includes the characterization harness |

---

## Differentiating Features

The controller draws on published memory-controller work and on the
open-source ecosystem (LiteDRAM in particular, the cross-validation
reference, see Ch 6.4), but it is not a re-implementation of an existing
controller. Its distinguishing features as built:

1. **A record per AXI transaction, not per DRAM burst.** Each AR and AW
   becomes one record per DRAM page chunk, holding the count of its bursts.
   With 16 records per direction the scheduler sees up to 16 transactions,
   not 16 bursts. MC-043 measured this as the main gain over the per-burst
   CAMs: the per-burst pool saw about two 8-burst ARs at a time in the
   `windows` mixed profile (MC-043 round 10, 2026-12-09).
2. **Bank pick on exact head records, with a record lock.** The pick
   chooses among the banks' oldest records and then streams the chosen
   record's bursts, so a row is used to the end of the record. A row-hit
   streak cap with AXI-ID batch fairness bounds how long one stream can hold
   a row while other IDs wait.
3. **Unified DDR2 + LPDDR2 engine with one command formatter.** The LPDDR2
   path includes the 10-bit CA bus encoding (JESD209-2F Table 60), per-bank
   refresh, ZQ calibration and MRR DQ calibration. LPDDR2 passes the
   simulation suite; it has not been run on a board.
4. **Characterization-first configuration.** Page policy, close-on-drain,
   refresh credits and drain, direction policy, streak cap and address
   mapping are runtime CSR fields (Ch 5).
5. **Closed-page policy as an explicit option**
   (`REFRESH_TUNING.page_policy_or`, `PAGE_POLICY_CFG.policy_mode`), useful
   for adversarial workloads where row state is a side channel.
6. **Single-knob address mapping.** `ADDR_MAP.bank_lsb` slides the bank
   field within the word address; the column splits below and above it
   while row and rank stay fixed. `bank_lsb == COL_WIDTH` is row-major;
   `bank_lsb == log2(DRAM_BL)` is maximum bank interleave. An optional bank
   XOR-hash (`ADDR_MAP.hash_en` / `hash_seed`) folds row bits into the bank.
7. **AXI4 first.** Reads of different IDs return out of order and may
   interleave on R at DRAM-burst granularity; reads of one ID stay in AR
   order, and writes return one B per AW in AW order.
8. **Mirrored verification address-mapping object.** `mc_addr_mapper`
   mirrors the Python mapping class used by the DFI BFM.

### Features Adopted from Standard Memory-Controller Patterns

- **Per-bank FSM-free JEDEC timers** (`mc_bank_timer`, stamped per
  (rank, bank) by `mc_bank_timers`) and a cross-bank timer pool
  (`mc_global_timers`: tRRD / tFAW / tWTR / tRTW / tCCD).
- **First-ready scheduling** (Rixner et al., ISCA 2000), applied per bank to
  the head records rather than per entry.
- **Refresh postpone and pull-in** with a back-to-back drain, in
  `mc_xddr2_refresh_ctrl`.
- **Refresh arbitrated against bank readiness**: the core precharges the
  open banks, then issues REF.
- **JEDEC init sequencer** (`mc_xddr2_init_sequencer`).

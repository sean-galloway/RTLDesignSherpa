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
plane hierarchy, the read/write datapath flow, and the clocking topology.
Per-macro detail is in chapter 2; per-interface detail is in chapter 3.

## Plane Hierarchy

The controller is a core of common-ip planes wrapped by a top that adds the
PeakRDL-generated register block. The top-of-tree is `pumice_top`
(`rtl/top/pumice_top.sv`), with an optional host-width wrapper
`pumice_top_geared` above it:

```
pumice_top_geared (rtl/top/pumice_top_geared.sv)   -- OPTIONAL host-width wrapper
  |- axi4_dwidth_converter_wr/_rd (formal IP; only when HOST_AXI_DATA_WIDTH != DW)
  |- pumice_top (rtl/top/pumice_top.sv)
       |- pumice_csr (regs/generated/rtl/, PeakRDL passthrough cpuif)
       |- pumice_core (rtl/top/pumice_core.sv)
            |- mc_axi4_rec_plane   (common-ip/rtl/macro/mc_axi4_rec_plane.sv, the record store)
            |- mc_init_plane       (common-ip/rtl/macro/mc_init_plane.sv, JEDEC init + MR shadow)
            |- mc_scheduler_plane  (common-ip/rtl/macro/mc_scheduler_plane.sv, BANK_PICK)
            |- mc_training_plane   (common-ip/rtl/macro/mc_training_plane.sv, LPDDR2 cal/training)
            |- mc_dfi_2p1_plane    (common-ip/rtl/macro/mc_dfi_2p1_plane.sv)
            |- mc_perf_counters    (common-ip/rtl/fub/mc_perf_counters.sv; PUMICE_PERF_CNT = 1 only)
            |- mc_ocelus_plane     (common-ip/rtl/macro/mc_ocelus_plane.sv, monitors; pruned at HAS_MON = 0)
```

`pumice_core` instantiates the six planes and the optional performance
counters directly; there is no pumice-local plane or wrapper. Pumice's
choices are parameters on the common planes (see
[Top-Level Integration](../ch02_blocks/01_top_integration.md)).

| Macro (module)             | Role                                                          | Chapter |
|----------------------------|---------------------------------------------------------------|---------|
| `mc_axi4_rec_plane`      | Host AXI4 slave, record intakes (page split + address map), read and write record CAMs, write-data pool, exact per-bank head records, read return FIFO, one B per AW; the optional MC-044 aggregation CAM in front | 2.1, 2.3 |
| `mc_init_plane`          | JEDEC init sequencer + mode-register shadow (`cl_o` / `cwl_o` / `bl_o`); injects init commands into the scheduler | 2.2 |
| `mc_scheduler_plane`     | `mc_cmd_arb_bank` (BANK_PICK with the record lock, streak cap and adaptive direction switch) + per-bank/global timers + refresh + page policy + command release (external-init mode) | 2.2     |
| `mc_training_plane`      | ZQ calibration + DQ-cal (MRR) sequencer + `trn_cmd` mux + cal CDC (LPDDR2 only) | 2.5 |
| `mc_dfi_2p1_plane`         | Single async-FIFO CDC + DFI-clock command/write/read datapath  | 2.4     |
| `mc_perf_counters`       | PERF_* counters with snap-to-shadow (`PUMICE_PERF_CNT`, default 0) | 2 |
| `mc_ocelus_plane`        | Ocelus port monitors + internal-event taps on `m_axil_mon_*` (`HAS_MON`, default 0) | -- |

: Table 1.1.1: pumice_core planes

**Since memory-controllers MC-043 (2026-12-12/13) pumice is on the record
store, outright.** `mc_axi4_rec_plane` replaces the earlier pair
`mc_axi4_plane` + `mc_storage_plane` (burst splitter and chopper, per-burst
intakes, the pooled per-burst CAMs `mc_wr_data_cam` / `mc_rd_cmd_cam`, the
read-return ring) and the per-entry arbiter `mc_cmd_arb_frfcfs`. None of
those is built by pumice. The `pumice_core` parameters that selected them
stay on the port list only so existing instantiations elaborate; a value that
asks for the retired path is an elaboration `$error`
(`rtl/top/pumice_core.sv:603-622`):

| Parameter | Required value | Retired path it selected |
|---|---|---|
| `SCHED_CORE` | 1 (BANK_PICK) | 0 = `mc_cmd_arb_frfcfs` |
| `HEAD_REC_STORE` | 1 | 0 = per-entry store |
| `BANK_CAM_DEPTH`, `BANK_CAM_WR_POOL` | 0 | per-bank CAM store |
| `HEAD_HIT_FIRST` | 0 | hit-first head records |
| `WR_MERGE_EN`, `RD_MERGE_EN` | 0 | write / read combining |
| `HAS_SNARF` | 0 | read-your-write forward |
| `NARROW_EN` | 0 | narrow-transfer pack |
| `RD_PER_ID` | 1 | AR-order return ring |
| `RD_RET_BYPASS`, `RD_RET_FALLTHRU` | 0 | return-ring options |

: Table 1.1.2: Retired-path parameters guarded in pumice_core

`HEAD_REC_EXACT` and `HAS_STREAK_CAP` are unread: the record store's head
records are always exact and the MC-037 streak cap is always built
(`rtl/top/pumice_core.sv:592`, `:598`, `:1084-1086`).

The data path is **not** a standalone macro. Write data lives in the write
record CAM's slot pool inside `mc_axi4_rec_plane`; the read return is a FIFO
in the same plane; the DFI-clock serializer and aligner live in
`mc_dfi_2p1_plane`. Section 2.3 documents this split.

Configuration (timings, DFI phases, page policy, address map, scheduler
knobs) is delivered to `pumice_core` on ports, driven **by name** from the CSR
`hwif_out.*` fields in `pumice_top`. There are no config ports on
`pumice_top` other than the register cpuif: software programs every
timing/phase/policy through the register bus.

## Read / Write Datapath: AXI -> record intake -> record CAM

The host AXI4 face is `mc_axi4_rec_plane` (`u_rec_plane`,
`rtl/top/pumice_core.sv:832-957`). Each AR or AW becomes **one record per
page chunk it touches** -- the span over which the mapped (bank, row) is
constant -- so a record never changes bank or row. The split is made in the
intakes by `mc_rec_page_split`; there is no burst splitter or chopper:

- `mc_rec_wr_intake` (`axi4_slave_wr` + page split + its own
  `mc_addr_mapper` + the W-beat information FIFO) pushes write records and
  their W beats into `mc_rec_wr_cam`.
- `mc_rec_rd_intake` (`axi4_slave_rd` + page split + its own
  `mc_addr_mapper`) pushes read records into `mc_rec_rd_cam`, and drives R
  from the return FIFO `mc_rec_rd_return`.

A record carries the number of DRAM bursts it still has to issue (`left`) and
issues them in column order, `COL_STRIDE` mapper columns apart; it pops from
its CAM only at its last burst. `REC_MAX_BURSTS` (255 in pumice) caps one
record and sizes the counters; a longer transfer is cut into more records.
FIXED and WRAP bursts are not supported: they get no record and are answered
SLVERR by the intake (`common-ip/rtl/fub/mc_rec_rd_intake.sv:29-31`).

As before, there is exactly **one** place where AXI-plane concepts (burst,
ID, write strobe) become DRAM-plane concepts (rank, bank, row, column): the
`mc_addr_mapper` in each intake.

### Why Two Record CAMs, Not One

| CAM                  | Holds                                                                    | Retired on           |
|----------------------|--------------------------------------------------------------------------|----------------------|
| `mc_rec_wr_cam` | write records (bank, row, next column, bursts left, id, age, qos, W-stream position) + a circular pool of `N_SRAM_SLOTS` write-data burst slots; the AW-order B release queue | the fetch of its last burst from the slot pool (the record leaves the schedulable set when that burst commits) |
| `mc_rec_rd_cam`  | read records (bank, row, next column, bursts left, id, age, qos) + the per-id issue gate that keeps same-id reads in AR order | the record's last burst issued |

: Table 1.1.3: The two record CAMs

The two directions carry different data and have different lifetimes: only
the write side holds data, and a read record frees at issue while its data
comes back through the return FIFO. Both CAMs feed one
`mc_bank_head_records` instance each (`u_wr_heads`, `u_rd_heads`), which
forms the exact per-bank head records the pick core reads.

### Read return

The read return is a **plain FIFO in issue order** (`mc_rec_rd_return`): one
entry is taken per DRAM burst at issue, the DRAM answers in issue order, and
the read CAM's same-id issue gate makes issue order AR order within each AXI
ID. R therefore interleaves bursts of different IDs (AXI4-legal); same-ID
order and each burst's beat order are exact. RLAST rides the AR's last
record's last kept beat. There is no per-ID return ring and no snarf forward in
the pumice build.

### Aggregation CAM (optional)

With `AGG_DEPTH > 0` (MC-044) an aggregation CAM per direction
(`mc_agg_wr` / `mc_agg_rd`) sits in front of the record intakes and
gathers consecutive same-ID sub-burst transfers that fall inside one DRAM
burst into one AW or AR; the write B is repeated once per member and the
read return marks an RLAST for each member, so every member keeps its own
response in AXI order. `AGG_DEPTH`
defaults to 0 in `pumice_core` and `pumice_top` (not built; the BL4 board
SKU); runtime control is the `AGG` CSR. See
[Aggregation CAM](../ch02_blocks/27_agg_cam.md).

## Scheduler and Command Stream

`mc_scheduler_plane` reads the per-bank head records and lookup lanes of both
directions, picks one command per `aclk` with `mc_cmd_arb_bank` (BANK_PICK,
`SCHED_CORE_EFF`, `rtl/top/pumice_core.sv:632`), and emits a single abstract
DRAM command `{op, rank, bank, row, col, ap, mrr}` plus, with `DUAL_ISSUE`,
a row-lane ACT/PRE in the same word, through the command release stage into
the DFI plane. Pumice builds the pick core with:

- the **record lock** (`REC_LOCK`): a record that keeps going holds the
  search so it streams one column per cycle, until its last burst, the
  direction batch cap, an aged request elsewhere, refresh / maintenance or
  the streak cap;
- the **MC-037 streak cap with AXI-ID fairness** (`HAS_STREAK_CAP`, runtime
  `SCHED_FAIR_CFG`), whose age gate (`REC_FAIR_AGE`, 2048 cycles) lets it act
  only once another ID's record has waited;
- the **adaptive read/write switch** (`DIR_ADAPT`, runtime `SCHED_DIR_ADAPT` /
  `SCHED_DIR_STARVE`);
- read priority, the armed drain close and the sibling hold
  (`rtl/top/pumice_core.sv:629-645`).

Per-bank JEDEC readiness is stamped by `mc_bank_timers` (wrapping the
FSM-free `mc_bank_timer`); cross-bank windows (tFAW / tRRD / tWTR / tRTW /
tCCD) come from `mc_global_timers`. Init commands come from `mc_init_plane`
on the scheduler plane's external-init port (`HAS_INIT_SEQUENCER = 0`,
`HAS_MODE_REGISTER = 0`, `rtl/top/pumice_core.sv:1053-1054`).

## Clocking Topology

Two external clocks; exactly one datapath CDC.

| Clock     | Domain members                                                          |
|-----------|-------------------------------------------------------------------------|
| `aclk`    | Host AXI, the record store (intakes, CAMs, head records, return FIFO), init plane, the whole command scheduler, training-plane clients, performance counters, monitors, CSR block |
| `dfi_clk` | DFI command path, write serializer, read aligner, DFI 2.1 pin bus       |

: Table 1.1.4: Clock domains

The single datapath CDC lives inside `mc_dfi_2p1_plane` (`mc_dfi_cdc`) and is
built from **async gaxi FIFOs only**: the command, write-data and read-data
streams plus the init handshake cross there. With `DFI_CDC_EN = 0` the two
clocks are one and the FIFOs are synchronous. The only other crossing is the
narrow calibration sideband inside `mc_training_plane` (`mc_training_shell`),
which carries no datapath traffic. If the SoC's AXI master is on a different
clock than `aclk`, an external clock converter is required upstream. See
section 1.3 for the reset topology.

## DFI Phase / Rate Topology

The internal data unit is the **DFI word**: `DW = DRAM_BEAT_WIDTH * DFI_RATE`
(128 by default). One AXI beat == one DFI word == `DFI_RATE` DRAM beats. A
DRAM burst is `BURST_WORDS` DFI words when it fills at least one word
(`BURST_WORDS = BL_PUMICE / DFI_RATE`); when it is shorter than a DFI word
(the board: gear 1:4 with x16 BL4) one DFI word carries `N_SUBCMD` JEDEC
bursts and the DFI plane issues that many consecutive-column commands per word
(`rtl/top/pumice_core.sv:338-359`). The record store works in DFI words
(`AXI_BEATS_PER_BURST = BURST_WORDS`, `COL_STRIDE = REC_COL_STRIDE`,
`rtl/top/pumice_core.sv:650`, `:845-846`). The DFI command path phase-packs
the abstract command onto the `DFI_RATE` phases, placing column commands on
`wr_phase` / `rd_phase` and every other command on `row_phase` as programmed
by the `DFI_PHASE` CSR; `mc_dfi_wr_serializer` and `mc_dfi_rd_aligner`
handle the DFI-word to per-phase data split. The scheduler never sees the
phase dimension.

Host-width freedom is a separate concern handled by the optional
`pumice_top_geared` wrapper, which inserts the formally-verified
`axi4_dwidth_converter_wr/_rd` between a host-width AXI slave and the
fixed-`DW` core (HOST == DW is a bit-identical generate bypass). See
`docs/AXI_DRAM_GEARING_SCOPE.md`.

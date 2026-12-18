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

# Module Hierarchy

`pumice_core` instantiates five common-ip planes always, and two more
optionally: `mc_axi4_rec_plane`, `mc_init_plane`, `mc_scheduler_plane`,
`mc_training_plane` and `mc_dfi_2p1_plane`, plus `mc_perf_counters` (when
`PUMICE_PERF_CNT = 1`) and `mc_ocelus_plane` (always instantiated; its
monitors are built only when `HAS_MON = 1`). There is no pumice-local plane
or wrapper. The pumice-specific choices are parameters and the elaboration
guards in `pumice_core` (`rtl/top/pumice_core.sv:585-622`, see Ch 5.2). Each
FUB is verified at the unit level, and each plane as an integration
("macro") unit. See [FUB Breakdown](05_fub_breakdown.md) for the per-FUB
roles and [Chapter 3](../ch03_architecture/) for the behavior.

## Hierarchy Tree

![Module Hierarchy](../assets/mermaid/02_module_hierarchy.png)

**Source:** [02_module_hierarchy.mmd](../assets/mermaid/02_module_hierarchy.mmd)

## Plane Organization

```
SoC level
+-- pumice_top_geared                 <- OPTIONAL host-width wrapper
    |                                    (axi4_dwidth_converter_wr/_rd when HOST != DW)
    +-- pumice_top                    <- instantiated by the SoC
        +-- pumice_csr                <- PeakRDL passthrough cpuif register block
        +-- pumice_core               <- the controller proper
            +-- mc_axi4_rec_plane     <- common-ip; AXI4 slave + record store
            |   +-- mc_agg_wr, mc_agg_rd      (only when AGG_DEPTH > 0; each holds mc_agg_cam)
            |   +-- mc_rec_wr_intake  (axi4_slave_wr, mc_rec_page_split, mc_addr_mapper)
            |   +-- mc_rec_rd_intake  (axi4_slave_rd, mc_rec_page_split, mc_addr_mapper)
            |   +-- mc_rec_wr_cam     (write records + burst-slot pool)
            |   +-- mc_rec_rd_cam     (read records + same-id issue gate)
            |   +-- mc_rec_rd_return  (read return FIFO, issue order)
            |   +-- mc_bank_head_records x 2  (exact per-bank head records, lookup lanes, counts)
            +-- mc_init_plane         <- common-ip; init + mode registers
            |   +-- mc_xddr2_init_sequencer
            |   +-- mc_xddr2_mode_register
            +-- mc_scheduler_plane    <- common-ip; built with HAS_INIT_SEQUENCER = HAS_MODE_REGISTER = 0
            |   +-- mc_xddr2_refresh_ctrl
            |   +-- mc_page_policy
            |   +-- mc_bank_timers    (one mc_bank_timer per rank/bank)
            |   +-- mc_global_timers
            |   +-- mc_sched_blk_mask (MC-037 streak cap block)
            |   +-- mc_cmd_arb_bank   (BANK_PICK, the only buildable core)
            |   |   +-- mc_row_lane   (DUAL_ISSUE = 1, the default)
            |   +-- mc_cmd_release    (command FIFO + release line to the DFI plane)
            +-- mc_training_plane     <- common-ip; HAS_LP_ZQ = HAS_LP_DQ_CAL = HAS_LPDDR2
            |   +-- mc_lpddr2_zq_ctrl  (slot 0)
            |   +-- mc_lpddr2_dq_cal   (slot 1)
            |   +-- mc_training_shell  (cal-data sideband CDC)
            +-- mc_dfi_2p1_plane      <- common-ip; the datapath CDC + DFI v2.1 datapath
            |   +-- mc_dfi_cdc
            |   +-- mc_dfi_cmd_path
            |   |   +-- mc_xddr2_cmd_formatter  (one more for the row lane)
            |   |   +-- mc_cmd_history_checker  (only when CMD_HISTORY_EN != 0)
            |   +-- mc_dfi_wr_serializer
            |   +-- mc_dfi_rd_aligner
            +-- mc_perf_counters      <- common-ip; only when PUMICE_PERF_CNT = 1
            +-- mc_ocelus_plane       <- common-ip; monitors only when HAS_MON = 1
                +-- mc_monlite, monbus_arbiter, monbus_axil4_group_1wr
```

The controller-to-PHY clock crossing for the datapaths lives inside
`mc_dfi_2p1_plane` (common-ip async FIFOs only). The training plane owns one
small sideband crossing of its own (`cal_expect` down, captured MRR data up)
for the read aligner's calibration capture; see
[Training](../ch03_architecture/09_training.md). The host AXI interface, the
record store and the command scheduler all run on `aclk`. The DFI command
path, write serializer and read aligner run on `dfi_clk`.

## Plane Groupings

| Plane / macro | Ownership | FUBs |
|---|---|---|
| `mc_axi4_rec_plane` | common-ip | AXI4 slave intakes, page split, address map, write and read record CAMs, burst-slot pool, read return FIFO, head records, optional aggregation CAM ([mc_record_store.md](../../../../../common-ip/docs/mc_record_store.md)) |
| `mc_init_plane` | common-ip | `mc_xddr2_init_sequencer`, `mc_xddr2_mode_register`, DFI init handshake |
| `mc_scheduler_plane` | common-ip | `mc_cmd_arb_bank` (with `mc_row_lane`), `mc_bank_timers`, `mc_global_timers`, `mc_sched_blk_mask`, `mc_cmd_release`; children `mc_xddr2_refresh_ctrl`, `mc_page_policy` ([common_mas ch04](../../../../../common-ip/docs/common_mas/ch04_scheduler_plane/01_mc_scheduler_plane.md)) |
| `mc_training_plane` | common-ip | `mc_lpddr2_zq_ctrl`, `mc_lpddr2_dq_cal`, two-slot arbiter, `mc_training_shell` ([common_mas ch05](../../../../../common-ip/docs/common_mas/ch05_training_plane/01_mc_training_plane.md)) |
| `mc_dfi_2p1_plane` | common-ip | datapath CDC, command formatter and pipeline, write serializer, read aligner ([common_mas ch07](../../../../../common-ip/docs/common_mas/ch07_dfi_2p1_plane/01_mc_dfi_2p1_plane.md)) |
| `mc_perf_counters` | common-ip | PERF_* event counters with snapshot shadows (MC-042) |
| `mc_ocelus_plane` | common-ip | Ocelus monitor bus and its AXI4-Lite write master |
| `pumice_core` | pumice | composes the planes above; parameter guards; restart-quiesce counters |

There are no optional pumice FUBs outside this tree. `page_predictor` and
`powerdown_ctrl` were removed (see [FUB Breakdown](05_fub_breakdown.md)), and
the pumice `rtl/` directory holds only the three tops and `pumice_pkg`.

Chapter 3 follows the plane ordering, one section per architectural plane.

## Memtype-Conditional Logic

Memtype (DDR2 vs LPDDR2) is a runtime CSR selection (`PHY_TIMING.memtype`),
not an elaboration parameter. The memtype-dependent logic lives in:

- **`mc_dfi_2p1_plane`**: its command formatter branches on memtype. DDR2
  drives ras/cas/we; LPDDR2 packs the 10-bit JESD209-2F CA-bus command (two
  edges) onto `dfi_address`
  ([common_mas ch07](../../../../../common-ip/docs/common_mas/ch07_dfi_2p1_plane/01_mc_dfi_2p1_plane.md)).
- **`mc_xddr2_init_sequencer`** (in `mc_init_plane`): runs the DDR2 or
  LPDDR2 JEDEC MR/init sequence.
- **`mc_xddr2_mode_register`** (in `mc_init_plane`): the CL / CWL / BL / AL
  decode differs by memtype.
- **`mc_scheduler_plane`**: per-bank refresh (REFpb) is allowed only on
  LPDDR2 (`REF_CTRL.mode = 2`).
- **`mc_training_plane`**: both LPDDR2 FUBs gate on
  `memtype == MEMTYPE_LPDDR2`. DDR2 has no ZQ pin and no MRR, so the plane is
  inert for DDR2. With `HAS_LPDDR2 = 0` neither client is built.

## Clock-Domain Crossings

There is one datapath clock-domain crossing: the CDC inside
`mc_dfi_2p1_plane`, built from asynchronous gaxi FIFOs. One FIFO word is one
DFI cycle, so the command, write-data and read-data datapaths are
bubble-free. Everything before the CDC is on `aclk`; everything after it is
on `dfi_clk`.

The training plane adds one narrow sideband crossing (`sync_pulse` /
`cdc_synchronizer`, not FIFOs): `cal_expect` down to `dfi_clk` to arm the
read aligner's calibration capture, and the captured MRR beat back up to
`aclk`. It carries no datapath traffic; see Chapter 3.9.

## What Changed vs the Earlier Architectures

The controller was first an FSM-based, elaboration-time decomposition. It
was rearchitected into a three-plane, CSR-driven design, implemented until
2026-10-09 with pumice-local planes (`pumice_axi4_plane`,
`pumice_scheduler_plane`, `pumice_dfi_plane`). The 2026-10-09 Phase-2
common-IP campaign moved the shared logic into `common-ip`
(`mc_axi4_plane`, `mc_storage_plane`, `mc_scheduler_plane`,
`mc_training_plane`, `mc_dfi_2p1_plane`). On 2026-10-11 the
generation-specific children moved there too (`mc_xddr2_*`, `mc_lpddr2_*`,
`mc_page_policy`) and the pumice wrappers were removed. See the family
architecture in
[common_has](../../../../../common-ip/docs/common_has/ch02_architecture/01_plane_stack.md).

MC-043 (closed 2026-12-15) then replaced `mc_axi4_plane` and
`mc_storage_plane` with the record store, `mc_axi4_rec_plane`, and retired
the per-entry FR-FCFS core (`mc_cmd_arb_frfcfs`) on pumice. Init and the mode
registers moved out of the scheduler plane into `mc_init_plane`.

Notable changes across these transitions:

- **Retired on pumice**: `txn_queue`, `bank_machine`, `xbank_timers`,
  `cmd_encoder`, `odt_ctrl`, the scheme selector, `axi_intake` /
  `axi_frontend`, the pumice-local planes and wrappers, `dfi_signal_pack`,
  `page_predictor`, `powerdown_ctrl`; and in MC-043 `mc_axi4_plane`
  (`mc_wr_splitter`, `mc_axi_burst_chopper`, `mc_wr_intake`, `mc_rd_intake`,
  `mc_rd_return_ring`, `mc_rd_return_ring_id`), `mc_storage_plane`
  (`mc_wr_data_cam`, `mc_rd_cmd_cam`), `mc_cmd_arb_frfcfs`, and the snarf,
  write-merge and read-merge paths. These modules stay in common-ip for the
  controllers that have not migrated.
- **Introduced**: the common single-CDC `mc_dfi_2p1_plane`, the common
  `mc_training_plane` (with its `mc_training_shell` crossing), the PeakRDL
  `pumice_csr` block, the optional `pumice_top_geared` wrapper, and in
  MC-043 and after: `mc_axi4_rec_plane`, `mc_init_plane`, the
  `mc_perf_counters` block (MC-042) and the aggregation CAM (MC-044).

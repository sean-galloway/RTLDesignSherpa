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

## What this book describes

scoria is the DDR3 / LPDDR3 counterpart of pumice: the research controller of
the family, built from the same common-ip plane stack pumice uses, with the
DDR3 blocks the gabbro product runs on. scoria TASK-010 rebuilt `scoria_core`
on that stack. This edition (0.4) describes the RTL as it stands in the
working tree on 2026-12-05, after that rebuild. TASK-010 is not yet committed
and is awaiting the Micro Architect's review; its open items are recorded
where they apply.

The composition was taken from two controllers that already run it:

- `pumice_core` (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_core.sv`) for
  the plane stack and the research-controller defaults: the CAM store, the
  FR-FCFS pick core (`SCHED_CORE = MC_SCHED_FRFCFS`, `pumice_core.sv:66`), the
  read-priority direction register (`FR_RD_PRIO = 1`, `:182`), the row lane
  (`DUAL_ISSUE = 1`, `:224`) and the Ocelus plane (`:1273`);
- `gabbro_core` (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv`) for
  the DDR3 wiring: the `mc_xddr3_*` init, mode-register and refresh blocks at
  core level feeding the scheduler plane's external ports (`:991`, `:1029`,
  `:1070`), the ZQ port (`:1307-1309`), `mc_xddr3_training_plane` (`:1315`),
  `mc_dfi_3p1_plane` (`:1379`) and the two DFI-side stages after it.

The common-ip RTL (`common-ip/rtl/`) owns every leaf block. TASK-010 made no
common-ip edit.

**Marking rule for this book.** What is in scoria's working-tree RTL is
described as built and cited by file and line (`scoria_core.sv`,
`scoria_top.sv`, `scoria_top_geared.sv`, `scoria_pkg.sv`, `scoria_csr.rdl`, all
under `research-ip/scoria-ddr3-lpddr3/rtl/`). Where TASK-010 set out to do
something and did not, the text says so plainly. The four DDR3 modes are
marked **Planned (MC-037)** through **Planned (MC-040)**; no RTL exists for
them. Line numbers are as of 2026-12-05.

## scoria_core as built

`scoria_core` (`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_core.sv`) wires
the common planes directly, with no scoria-local plane (its header lists them,
`scoria_core.sv:7-27`). `scoria_pkg` is a re-export of `mc_common_pkg` plus the
Genesys2 board-point constants `SCORIA_G2_*` (`scoria_pkg.sv:34-50`).

| Plane or block | Role in scoria | Instance |
|-------------------------------|----------------------------------|---------------|
| `mc_axi4_plane` | host AXI4 slave: burst chop and split, intakes with `mc_addr_mapper`, read-return ring, snarf probe, narrow pack | `u_axi_plane`, `scoria_core.sv:571` |
| `mc_storage_plane` | the CAM store: `mc_wr_data_cam` + `mc_rd_cmd_cam`, per-entry schedulable vectors for FR-FCFS, per-bank head records for BANK_PICK | `u_store_plane`, `scoria_core.sv:699` |
| `mc_xddr3_init_sequencer`, `mc_xddr3_mode_register` | JESD79-3 power-up (RESET#, CKE, tXPR, MR2/MR3/MR1/MR0, ZQCL), MR shadow and live decode | `u_init`, `u_mode_reg`, `scoria_core.sv:810`, `:848` |
| `mc_xddr3_refresh_ctrl` | tREFI credit machine, postpone / pull-in 8/8, elastic and TCR modes, REFpb rotor | `u_refresh`, `scoria_core.sv:888` |
| `mc_scheduler_plane` | pick core (`SCHED_CORE`), bank and global timers, `mc_page_policy`, command FIFO; external init / refresh, ZQ port on | `u_sched_plane`, `scoria_core.sv:927` |
| `mc_xddr3_training_plane` | `mc_xddr3_zq_ctrl` (periodic ZQCS) and `mc_xddr3_wrlvl_ifc` (write-leveling interface) | `u_train_plane`, `scoria_core.sv:1150` |
| `mc_dfi_3p1_plane` | the ctl / phy crossing, DFI 3.1 command path with `mc_xddr3_dfi_cmd_formatter` (and the row-lane copy), write serializer, read aligner | `u_dfi_plane`, `scoria_core.sv:1218` |
| static ODT, write-data offset | gabbro's two `dfi_clk` stages after the DFI plane | `scoria_core.sv:1302-1348` |
| `mc_ocelus_plane` | Ocelus port monitors and core events on an AXI-Lite master; `HAS_MON = 0` by default | `u_ocelus_plane`, `scoria_core.sv:1354` |
| `scoria_csr` | PeakRDL register block, configuration by name, regenerated with pumice's and gabbro's mode CSRs | `u_csr`, `scoria_top.sv:341` |

: Table 1.1: The scoria_core composition as built

## Datapath

The flow is pumice's, with DDR3 at the bottom of it.

**Write.** AW/W enter `mc_axi4_plane`, which chops the host burst at DRAM-burst
boundaries and maps each piece to `{rank, bank, row, col}`. The descriptor and
its data fill a slot of `mc_wr_data_cam` in `mc_storage_plane`; the slot becomes
schedulable when the fill completes. The pick core in `mc_scheduler_plane`
commits the slot (ACT if needed, then WR or WRA), the command leaves through the
scheduler's command FIFO after its `CMD_DELAY` token matures, crosses the CDC in
`mc_dfi_3p1_plane` (or a synchronous FIFO when `DFI_CDC_EN = 0`), and is
encoded by `mc_xddr3_dfi_cmd_formatter`. The write serializer drains the slot's
data onto `dfi_wrdata` with the PHY write latency, and the write-data offset
stage applies `tphy_wrdata`; the B response returns from `mc_axi4_plane` in AW
order per id (`WR_B_AW_ORDER = 1`, `scoria_core.sv:140`).

**Read.** AR enters `mc_axi4_plane`; the read probes the write CAM (snarf) and,
on a miss, takes a return-ring ticket and a `mc_rd_cmd_cam` slot. The pick core
issues ACT then RD / RDA; the CAM slot frees at issue and the ticket follows the
command. `mc_dfi_rd_aligner` opens the `dfi_rddata_en` window and captures the
burst; the beats land in the ticket's ring slot and drain in AR order to R.

**Maintenance.** `mc_xddr3_refresh_ctrl` raises REF on the scheduler's external
refresh port; `mc_xddr3_zq_ctrl` raises ZQCS on the scheduler's ZQ port
(`zq_req_i` / `zq_grant_o` / `t_zqcs_i`, `mc_scheduler_plane.sv:269-271`;
`scoria_core.sv:1142-1144`). Both request and wait; neither preempts. The
generic maintenance slot (`maint_req_i` .. `maint_busy_i`,
`mc_scheduler_plane.sv:274-281`) is tied off on DDR3, as on gabbro
(`gabbro_core.sv:1286-1293`, `scoria_core.sv:1122-1129`); MC-040 is its first
DDR3 client.

**Init.** `mc_xddr3_init_sequencer` drives RESET# and CKE, injects its MRS and
ZQCL commands through the scheduler's external init port while `init_done` is
low (`scoria_core.sv:1038-1042`), and writes the MR shadow in
`mc_xddr3_mode_register` in lockstep.

## Pick-core selection

`SCHED_CORE` chooses the pick core inside `mc_scheduler_plane`
(`mc_scheduler_plane.sv:107`): `MC_SCHED_FRFCFS` builds `mc_cmd_arb_frfcfs`
on the CAM store's per-entry vectors (`:1031`), `MC_SCHED_BANK_PICK` builds
`mc_cmd_arb_bank` on per-bank head records (`:883`). scoria defaults to FR-FCFS
(`scoria_core.sv:102`), as pumice does, and exposes the choice on
`scoria_core`, `scoria_top` and `scoria_top_geared` (`scoria_top.sv:50`,
`scoria_top_geared.sv:98`).

BANK_PICK takes its head records from the same `mc_storage_plane`
(`wr_head_o` .. `rd_head2_o`, `scoria_core.sv:798-801`, into the scheduler at
`:1082-1085`): the pooled CAM store by default, or the per-bank CAM store with
`BANK_CAM_DEPTH > 0`, which elaboration refuses on any core but BANK_PICK
(`scoria_core.sv:404-413`). This is pumice's arrangement, not gabbro's
per-bank FIFO store; gabbro's store is not built into scoria. TASK-010's top
suite runs traffic on both cores.

## Clocks

Two domains, one crossing: everything up to the CDC in `mc_dfi_3p1_plane` runs
on `aclk`, everything past it on `dfi_clk` (Chapter 1.3). With
`DFI_CDC_EN = 0`, the Genesys2 board build, the two are one clock. The training
plane adds its own narrow sideband crossing in `mc_training_shell`.

## Open items after TASK-010

| Item | State | Where |
|-----------------------|--------------------------------------------|--------------|
| TASK-010 itself | in the working tree, uncommitted, awaiting the Micro Architect's review; top suite 9/9 func, Genesys2 sim gate 6/6 func (four mutants killed) | `vault/tracking/.../scoria-ddr3-lpddr3/task/open/TASK-010.md` |
| Runtime init restart | not quiesced: `RESTART_QUIESCE` is available only with BANK_PICK and scoria does not enable it; restart only from an idle controller | `scoria_core.sv:61-65`, `:813`, `:832`; Chapter 2.16 |
| ZQ placement 1 | inert: `mc_xddr3_training_plane` ties ZQ demand low (memory-controllers BUG-008, open) | Chapter 2.5 |
| Perf proxy against gabbro | not run; the FR-FCFS knob values and the `tr_init` reset are pumice's, not a DDR3 measurement | Chapter 2.1, Chapter 2.11 |
| scoria formal | none of its own: `formal/scoria/` tracks only its `Makefile`; the common blocks are proven in `formal/mc_common/` | Chapter 2.8, Chapter 6 |
| Stale bank-timer test | retired: `test_scoria_bank_timer.py` (pre-MC-007 `mc_bank_timer` ports) deleted | Chapter 2.13 |
| Board | no scoria bitstream at the 100 MHz board point yet | Chapter 1.3 |
| CSR fields without hardware | power-request, PASR, `INIT_TUNING` and most `STATUS` fields are inert; `ID.n_phases` is a constant 4 | Chapter 5 |

: Table 1.9: Open items after TASK-010

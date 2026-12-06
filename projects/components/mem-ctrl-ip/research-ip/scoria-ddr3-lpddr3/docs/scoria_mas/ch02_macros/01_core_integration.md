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

# Core Integration (`scoria_core`)

**Module:** `scoria_core.sv` / **Location:** `research-ip/scoria-ddr3-lpddr3/rtl/top/` / **Category:** structural top / **Status:** built on the common planes (scoria TASK-010, working tree)

---

## Purpose

`scoria_core` is pure structure: it instantiates the planes, derives the
burst geometry, applies the integration-time timing floors (Chapter 1.3),
builds the row-lane enable and the refresh demand term, and carries gabbro's
two DFI-side stages. It holds no protocol logic of its own beyond those
derivations. Configuration arrives on ports; `scoria_top` drives them from the
CSR block's `hwif_out` by name.

## Instances

| Instance | Module | Line | Wired as |
|-------------------|------------------------------|---------|-------------------------------|
| `u_axi_plane` | `mc_axi4_plane` | `scoria_core.sv:571` | pumice; `HAS_SNARF`, `NARROW_EN` from the core |
| `u_store_plane` | `mc_storage_plane` | `:699` | pumice; `WR_MERGE_EN`, `RD_MERGE_EN`, `WR_B_AW_ORDER`, `HEAD_HIT_FIRST`, `BANK_CAM_DEPTH` from the core (`:712-716`) |
| `u_init`, `u_mode_reg` | `mc_xddr3_init_sequencer`, `mc_xddr3_mode_register` | `:810`, `:848` | gabbro (`gabbro_core.sv:991`, `:1029`); `RESTART_QUIESCE` left at 0 |
| `u_refresh` | `mc_xddr3_refresh_ctrl` | `:888` | gabbro (`gabbro_core.sv:1070`); `demand_i` is the OR of the CAM per-entry valids (`:880`); `grant_was_pb_i` from the push-side op (`:886`) |
| `u_sched_plane` | `mc_scheduler_plane` | `:927` | external init and refresh, `HAS_ZQ = 1`, pumice's pick knobs (Table 2.1.2) |
| `u_train_plane` | `mc_xddr3_training_plane` | `:1150` | gabbro (`gabbro_core.sv:1315`) |
| `u_dfi_plane` | `mc_dfi_3p1_plane` | `:1218` | gabbro (`gabbro_core.sv:1379`); `DUAL_ISSUE` and `DFI_CDC_EN` from the core |
| static ODT, write-data offset | inline | `:1302-1348` | gabbro (`gabbro_core.sv:1463-1516`), Chapter 1.2 |
| `u_ocelus_plane` | `mc_ocelus_plane` | `:1354` | pumice / gabbro (`pumice_core.sv:1273`, `gabbro_core.sv:1522`); `HAS_MON` default 0 |

: Table 2.1.1: scoria_core instances

## Integration rules

- **One AXI beat is one DFI word.** `mc_axi4_plane` and `mc_storage_plane` are
  built with `DRAM_BEAT_WIDTH = DW` and `AXI_BEATS_PER_BURST = BURST_WORDS`
  (`scoria_core.sv:576-584`, `:706`); sub-DFI-word bursts expand downstream in
  the DFI plane (`N_SUBCMD`).
- **The read return is sized for every read in flight.** The PHY cannot
  backpressure `dfi_rddata_valid`, so `RD_MAX_OUTSTANDING = RD_RET_DEPTH` and,
  with the crossing on, `RD_FIFO_DEPTH = RD_RET_DEPTH * BURST_WORDS`
  (`scoria_core.sv:1194-1205`, `:1233-1234`). A same-clock build
  (`DFI_CDC_EN = 0`) uses `DFI_RD_FIFO_DEPTH` (default 4) instead.
- **Write data leads its command.** `CMD_DELAY` auto is `5 + 2 * BURST_WORDS`
  (`:421`); with the crossing on, the write-data FIFO is raised to the next power
  of two at or above `CMD_DELAY_EFF + 1 + BURST_WORDS` when the 32-entry default
  is too small (`:1201-1203`), and the command FIFO is at least 32 (`:1204-1205`).
- **`RD_EN_CYC` is set explicitly** (scoria TASK-004) to gabbro's derivation,
  one read's DQ occupancy in DFI cycles (`:176`, `:1232`). A parameter nobody
  sets is how the plane's wrong default went unnoticed.
- **`tCCD` never below a column's DQ occupancy** (`:423-427`).
- **Row-lane enable.** `w_dual_en` is `DUAL_ISSUE && SCHED_POLICY.dual_issue`
  on DDR3 only, with `row_phase` different from both column phases and one
  column command per DFI word (`:446-453`). An ACT AND-merged onto a WR phase
  decodes as MRS, which is why the phase rule is in hardware.
  `SCHED_POLICY.dual_issue` resets to 0, so the lane is built but off until
  software enables it.

## Scheduler-plane wiring

The scheduler plane is wired the way `gabbro_core` wires it
(`gabbro_core.sv:1112-1141`), with pumice's research choices where the two
differ (`scoria_core.sv:927-967`).

| Parameter | scoria value | Source |
|-------------------------|----------------------|---------------------------------|
| `SCHED_CORE` | `MC_SCHED_FRFCFS` (BANK_PICK selectable) | `scoria_core.sv:102`; pumice `pumice_core.sv:66` |
| `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER` | 0 | external DDR3 sequencer and shadow (`:939-940`) |
| `HAS_REFRESH_CTRL` | 0 | external `mc_xddr3_refresh_ctrl` (`:941`) |
| `HAS_PAGE_POLICY` | 1 (`mc_page_policy` inside) | the plane default; not overridden. `ap_mode_en_i`, `ap_close_i` and the timeout-PRE inputs are tied off (`:1048-1051`) |
| `HAS_ZQ` | 1 | ZQCS from `mc_xddr3_training_plane` (`:937`) |
| `FR_RD_PRIO`, `ROW_HIT_HELD`, `DUAL_ISSUE`, `FAST_RD_RELEASE` | 1, 1 (only with `WR_MERGE_EN = 0`), 1, 1 | `scoria_core.sv:113`, `:121`, `:103`, `:104`; passed at `:954`, `:963-965`; pumice defaults (`pumice_core.sv:182`, `:216`, `:224`) |
| `RESTART_QUIESCE` | 0 (plane default) | the plane accepts 1 only with BANK_PICK (`mc_scheduler_plane.sv:374-377`); scoria does not expose it |
| `MAINT_EXTRA_WIDTH` | 1 | slot tied off until MC-040 (`:938`, `:1122-1129`) |
| BANK_PICK knobs (`BANK_*`, `HEAD_HIT_FIRST`) | pumice's, inert on FR-FCFS | `scoria_core.sv:122-133`; the read-priority enable and starve / burst limits are build constants (`:1102-1104`) |

: Table 2.1.2: Scheduler-plane parameters as scoria sets them

Most of these knobs exist only on `scoria_core`. `scoria_top` and
`scoria_top_geared` pass the geometry, `SCHED_CORE`, `DUAL_ISSUE`,
`FAST_RD_RELEASE`, `RUNTIME_PICK_MODES`, the AXI-plane and store merge knobs,
`DFI_CDC_EN` and the Ocelus parameters (`scoria_top.sv:407-442`); a build that
needs the others instantiates `scoria_core`.

Whether `FR_RD_PRIO`, `ROW_HIT_HELD` and `DUAL_ISSUE` measure the same on DDR3
as on DDR2 was to be TASK-010's perf-proxy comparison against gabbro at the
same clock. That comparison has not been run; the values above are pumice's,
not a DDR3 measurement.

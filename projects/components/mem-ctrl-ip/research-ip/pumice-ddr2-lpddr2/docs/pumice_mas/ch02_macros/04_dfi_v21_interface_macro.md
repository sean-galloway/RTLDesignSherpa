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

# Pumice DFI v2.1 interface (`mc_dfi_2p1_plane`)

**Module:** `mc_dfi_2p1_plane` (common IP)
**Location:** `common-ip/rtl/macro/`
**Category:** Plane-3 PHY-facing plane, instantiated directly in `pumice_core`

## Purpose

`pumice_core` consumes the common `mc_dfi_2p1_plane` directly; there is no pumice-specific DFI wrapper. The common plane translates the controller-clock command, write-data, and read-data streams into DFI v2.1 pins and holds the single controller-to-PHY clock-domain crossing.

Until 2026-10-09 pumice used a local `mc_dfi_cmd_path` / `mc_dfi_cdc` / `mc_dfi_wr_serializer` / `mc_dfi_rd_aligner` stack, corresponding to the old `dfi_v21_interface_macro`; the Phase-2 extraction moved that logic into `mc_dfi_2p1_plane`.

The common DFI 2.1 microarchitecture is documented in [Chapter 7 of the common MAS](../../../../../common-ip/docs/common_mas/ch07_dfi_2p1_plane/01_mc_dfi_2p1_plane.md); the family plane-stack and descriptor-seam architecture are defined in the [common HAS](../../../../../common-ip/docs/common_has/common_has_index.md).

## Pumice integration details

### Instantiation in `pumice_core`

`pumice_core` instantiates `mc_dfi_2p1_plane` as `u_dfi_plane` (`rtl/top/pumice_core.sv:1344-1420`). The parameters pumice supplies are:

| Parameter | Pumice value / source | Purpose |
|---|---|---|
| `NUM_RANKS` | `NUM_RANKS` | CS/rank fan-out |
| `NUM_BANKS` | `NUM_BANKS` | Bank count |
| `ROW_WIDTH` / `COL_WIDTH` | top-level params | Address widths |
| `DFI_RATE` | top-level param | Compile-time phase count |
| `DRAM_BEAT_WIDTH` | top-level param | One DRAM beat data width |
| `DFI_BEATS_PER_BURST` | `BL_PUMICE` | DRAM beats mapped to one DFI word |
| `N_SUBCMD` | `(DFI_RATE > BL_PUMICE) ? DFI_RATE / BL_PUMICE : 1` | Sub-column commands packed per DFI word (2 at the board's 1:4 gear with x16 BL4) |
| `SUB_COL_STRIDE` | `DRAM_BL` | Column stride between packed sub-bursts |
| `SUB_PHASE_STRIDE` | `(N_SUBCMD > 1) ? DFI_RATE / N_SUBCMD : 1` | Phase stride between packed sub-bursts |
| `SUBW_MAX` | `$clog2(N_SUBCMD + 1)` | Width holding `N_SUBCMD` |
| `BURST_WORDS` | `(BL_PUMICE >= DFI_RATE) ? BL_PUMICE / DFI_RATE : 1` | DFI words per burst group |
| `RD_MAX_OUTSTANDING` | `RD_RET_DEPTH` | Aligner outstanding-read depth |
| `RD_FIFO_DEPTH` | `RD_RET_DEPTH * BURST_WORDS` | Read-return CDC FIFO depth |
| `WD_FIFO_DEPTH` | `32` | Write-data CDC FIFO depth |
| `CMD_FIFO_DEPTH` | `DFI_CMD_FIFO_DEPTH` (32) | Command CDC FIFO depth |
| `DFI_CDC_EN` | top-level param (1) | 0 = `aclk` and `dfi_clk` are one clock: no crossing, synchronous FIFOs |
| `CMD_HISTORY_EN` / `HIST_T_*` | top-level params | DFI-wire command-history audit |
| `DUAL_ISSUE` | top-level param (1) | Row-lane command (`cmd2_*`) carried beside the column in one DFI word |

: Table M4.1: `mc_dfi_2p1_plane` parameters bound by `pumice_core`

The plane's `N_FLOP_CROSS` (2), `USE_JOHNSON` (0, Gray pointers) and `CMD_FALLTHRU` (0) keep their defaults (`common-ip/rtl/macro/mc_dfi_2p1_plane.sv:33-39`).

The command word the plane carries is `CMD_DW = $bits(dram_op_e) + RKW + BKW + ROW_WIDTH + COL_WIDTH + 1 + 1`, plus `2 + BKW + ROW_WIDTH` when `DUAL_ISSUE = 1` (`pumice_core.sv:651-652`). `pumice_core` packs it as `{cmd2_act, cmd2_pre, cmd2_bank, cmd2_row, mrr, ap, col, row, bank, rank, op}`, or without the four row-lane fields when the lane is not built (`pumice_core.sv:748-754`). Write data is `{last, strb, data}` and read data `{last, resp, data}`.

The controller-side clock and reset are wired to `aclk` and `aresetn`; the PHY side uses `dfi_clk` and `dfi_rstn`. The abstract command stream comes from `mc_scheduler_plane`'s release FIFO. Write data comes from the record store's write CAM (`mc_rec_wr_cam` in `mc_axi4_rec_plane`, the `w_cm_*` stream), and read returns go to the record store's return FIFO (`mc_rec_rd_return`, the `w_ret_*` stream). The plane's `rd_ret_busy_o` (a `dfi_clk`-domain level, synchronized inside `mc_scheduler_plane`) goes back to the scheduler plane's `rd_ret_busy_i`, and `rd_beat_lost_o` (a lost read beat, already on `aclk`) is an Ocelus internal event (`pumice_core.sv:1386-1389`).

The framing inputs come from `pumice_core`'s own arithmetic (`pumice_core.sv:678-694`) on `gear_i` (the active DFI rate is `1 << gear_i`; `pumice_top` drives it with the build constant log2(`DFI_RATE`), and `DFI_PHASE.gear_ratio` reports the same value read-only since the 2026-12-17 CSR reset ruling) and `bl_i`: `n_subcmd_i`, `sub_col_stride_i` and `sub_phase_stride_i` are derived from `bl_i` (`DFI_PHASE.bl`) and `gear_i`. At the board values (`bl_i == DRAM_BL`, `gear_i == log2(DFI_RATE)`) they equal the compile-time `N_SUBCMD`, `SUB_COL_STRIDE` and `SUB_PHASE_STRIDE`. `row_phase_i` (`DFI_PHASE.row_phase`) places every non-column command and the row lane.

### Generation FUBs inside the plane

The common `mc_dfi_cmd_path` instantiates `mc_xddr2_cmd_formatter` (`common-ip/rtl/fub/mc_xddr2_cmd_formatter.sv`), the DDR2/LPDDR2-generation formatter that used to be pumice's `dfi_cmd_formatter`, to place the JEDEC command on the selected DFI phase: one instance per packed sub-command (`u_fmt` in `g_sub[*]`, `mc_dfi_cmd_path.sv:264-319`) and, with `DUAL_ISSUE = 1`, one more for the row lane on `row_phase_i` (`g_row2.u_fmt_row2`, `mc_dfi_cmd_path.sv:336-377`). Their registered outputs are merged onto the pins with no further register; the legacy `dfi_signal_pack` relatch stage was removed on 2026-10-11.

### PHY timing programming

The PHY-integration knobs are programmed through the `PHY_TIMING` and `DFI_PHASE` CSRs:

| Knob | CSR / bits | Measured pumice value |
|---|---|---|
| `t_phy_wrlat_i` | `PHY_TIMING` 7:0 | 1 on Nexys A7 a7ddrphy ([CSR map](../ch04_apb_config/02_csr_map.md)) |
| `t_rddata_en_i` | `PHY_TIMING` 15:8 | 6 on Nexys A7 a7ddrphy ([CSR map](../ch04_apb_config/02_csr_map.md)) |
| `rd_phase_i` / `wr_phase_i` | `DFI_PHASE` 2:0 / 6:4 | 0 / 0 on Nexys A7 ([error-handling chapter](../ch05_programming/04_error_handling.md)) |
| `row_phase_i` | `DFI_PHASE` 15:13 | Reset 0; the row lane runs only with it off both column phases |

: Table M4.2: PHY timing and phase knobs

These are not datapath constants; pumice is the measured customer (Nexys A7, 66.67 / 75 MHz). The board-validated tuple (2026-07-21) is `rd_phase=0`, `t_rddata_en=6`, `t_phy_wrlat=1`, plus harness `DFI_TUNING.rddata_delay=7` ([runtime overrides](../ch04_apb_config/03_runtime_overrides.md)).

### CDC clocking

The single controller↔PHY crossing is inside `mc_dfi_2p1_plane` (`mc_dfi_cdc`) and uses async FIFOs for command, write-data, and read-data, plus token crossings for `init_start` and `init_complete`. With `DFI_CDC_EN = 0` the same module builds synchronous FIFOs and no crossing (one clock). `pumice_core` adds no datapath crossing of its own; the only other crossing is the calibration sideband in `mc_training_shell` (see [the training plane](05_training_plane_macro.md)).

## Tests

Unit tests for the common CDC, command path, write serializer, and read aligner live in `common-ip`; the pumice integration is exercised by the `pumice_core` plane-level test against the DFI slave BFM.

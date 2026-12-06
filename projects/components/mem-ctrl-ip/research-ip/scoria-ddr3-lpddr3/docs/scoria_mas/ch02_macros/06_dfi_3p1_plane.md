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

# DFI 3.1 Plane (`mc_dfi_3p1_plane`, common-ip)

**Module:** `common-ip/rtl/macro/mc_dfi_3p1_plane.sv` / **Instance:** `scoria_core.sv:1218` (`u_dfi_plane`); gabbro `gabbro_core.sv:1379` / **Status:** built

> **Owned by common-ip.** Microarchitecture:
> `common-ip/docs/common_mas/ch08_dfi_3p1_plane/01_mc_dfi_3p1_plane.md`.
> The plane was extracted from scoria's own DFI plane in the Phase-2
> reorganization (2026-10-10), so the DDR3 surface it carries is scoria's.

## Purpose

The PHY side of the controller. It holds the one controller-to-PHY crossing
(`mc_dfi_cdc`, `:269`), the `dfi_clk`-domain command path
(`mc_dfi_3p1_cmd_path`, `:317`) with the DDR3 formatter, the write serializer
and the read aligner. One FIFO word is one DFI cycle, so the datapath is
bubble-free.

## What scoria configures

| Parameter | scoria value | Note |
|---------------------------|---------------------|--------------------------------|
| `DFI_RATE` | 4 at the Genesys2 board point (RTL default 2) | must equal the PHY's nphases |
| `DFI_BEATS_PER_BURST` | `BL_PUMICE` (BL8) | DRAM beats per burst |
| `N_SUBCMD`, `SUB_COL_STRIDE`, `SUB_PHASE_STRIDE` | derived in `scoria_core` | sub-DFI-word bursts; `N_SUBCMD = 1` at the board point |
| `RD_EN_CYC` | `RD_EN_CYC_CORE = (BL_PUMICE + DFI_RATE - 1) / DFI_RATE`, set explicitly (`scoria_core.sv:176`, `:1232`) | scoria TASK-004; gabbro's derivation |
| `RD_MAX_OUTSTANDING`, `RD_FIFO_DEPTH` | `RD_RET_DEPTH`; `RD_RET_DEPTH * BURST_WORDS` with the crossing on, `DFI_RD_FIFO_DEPTH` (4) on a same-clock build (`scoria_core.sv:1199-1200`) | no PHY backpressure on read return |
| `WD_FIFO_DEPTH`, `CMD_FIFO_DEPTH` | 32, 32; raised when the crossing is on and 32 does not cover the `CMD_DELAY` staging (`scoria_core.sv:1201-1205`) | covers the `CMD_DELAY` staging |
| `DFI_CDC_EN` | 1 by default (`scoria_core.sv:143`); 0 on the Genesys2 board build, as gabbro | the crossing compiled out on a one-clock board |
| `DUAL_ISSUE` | 1 (`scoria_core.sv:103`, passed at `:1238`) | builds the row-lane formatter `u_fmt_row2` (`mc_dfi_3p1_cmd_path.sv:388`); the command word carries `{row_phase, act, pre, bank, row}` above the column fields (`scoria_core.sv:415-418`, `:496-503`) |
| `CMD_HISTORY_EN` | 0 (DV knob) | arms the DFI-wire JEDEC checker |

: Table 2.6.1: mc_dfi_3p1_plane parameters as scoria sets them

## DDR3-specific surface

- **Formatter.** `mc_xddr3_dfi_cmd_formatter`, instantiated as `u_fmt`
  (`mc_dfi_3p1_cmd_path.sv:306`), Chapter 2.12.
- **`dfi_reset_n`.** Presented from the init sequencer's RESET# latch; inside
  the controller it is `dram_reset_n_o`. It is an `aclk`-domain level that moves
  only during init.
- **Data-phase chip selects** `dfi_wrdata_cs_n` / `dfi_rddata_cs_n` (DFI 3.1
  only), constant 0 at one rank.
- **Write-leveling pins** pass from `mc_xddr3_training_plane` to the top.

Static ODT and the `tphy_wrdata` offset are not in the plane; `scoria_core`
adds them after it, as gabbro does (`scoria_core.sv:1302-1348`, Chapter 1.2).
The data-phase chip selects are driven in `scoria_core` (`:1209-1210`).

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

# Clocks, Reset, and Gearing

## The two domains

scoria has exactly two clock domains, and the boundary between them is a
single block.

| Domain | Signals | Clock | What lives there |
|----------------|----------------|------------|------------------------------------|
| Controller | `aclk` / `aresetn` | host/MC clock | AXI4 front-end, CAMs, return ring, scheduler (arbiter, timers), init / refresh / training blocks, CSRs, the controller side of the CDC |
| PHY / DFI | `dfi_clk` / `dfi_rstn` | PHY clock | DFI command path, write serializer, read aligner, the static-ODT and write-data-offset stages, the PHY side of the CDC |

: Table 1.6: Clock domains

Every datapath crossing between them goes through `mc_dfi_cdc` inside
`mc_dfi_3p1_plane` (`mc_dfi_3p1_plane.sv:269`; Chapter 2.19): `gaxi_fifo_async`
instances for commands, write data, read data, and the init/leveling event
tokens. The only other crossings are the training plane's narrow sideband in
`mc_training_shell` and the static-ODT synchronizer (`scoria_core.sv:1308-1314`,
Chapter 1.2). There are no hand-rolled synchronizers elsewhere in the design,
and the DFI plane is deliberately never allowed to stall: all JEDEC spacing is
enforced on the controller side, upstream of the FIFOs.

The init handshake crosses as rising-edge tokens and latches sticky on the
far side: `dfi_init_start_o` (controller to PHY) and `dfi_init_complete_i`
(PHY to controller). Software sees the far end of the same handshake as
`STATUS.init_done`.

Both resets are active-low, asynchronous-assert, synchronous-deassert.
`scoria_top` synchronizes each one with an N = 3 `reset_sync`
(`scoria_top.sv:223-247`); `scoria_core` uses its resets as given
(`scoria_core.sv:59-60`). Each side of the CDC has its own reset.

## The Genesys2 board point

The board point is gabbro's: 2 x MT41J256M16 behind the LiteDRAM k7ddrphy at
1:4, carried as `SCORIA_G2_*` constants in `scoria_pkg` (`scoria_pkg.sv:34-50`).
The board harness and the Genesys2 sim gate take their geometry from there;
`scoria_core` and `scoria_top` keep their own sim defaults (Table 1.8). The
`scoria_csr` timing, mode-register and init resets are derived for this point
(Chapter 5).

| Property | Value |
|----------------|----------------------------------------------------------------|
| Board / PHY | Genesys 2, LiteDRAM k7ddrphy |
| Devices | 2 x MT41J256M16, 32-bit DQ, 1 GiB (`SCORIA_G2_DRAM_DEVICE_WIDTH = 32`) |
| Grade | DDR3-800: 400 MHz DRAM clock, 3200 MB/s peak |
| MC clock (`aclk`) | 100 MHz (`SCORIA_G2_ACLK_MHZ`), the gabbro board point; `dfi_clk` is the same net |
| `DFI_RATE` | 4, the k7ddrphy nphases (`SCORIA_G2_DFI_RATE`) |
| DFI data per phase | 64 bits, two DQ beats (`SCORIA_G2_DRAM_BEAT_WIDTH`); DFI word 256 bits |
| Burst | BL8 |
| Address geometry | 1 rank, 8 banks, row 15 / col 10 |
| CAM entries per direction | 16 (`SCORIA_G2_NUM_ENTRIES`, pumice MC-031's depth) |

: Table 1.7: The Genesys2 board point (scoria_pkg SCORIA_G2_*)

The 0.2 and 0.3 editions gave a 75 MHz controller clock (scoria BUG-003,
closed). TASK-010 moved scoria onto gabbro's board flow, and gabbro's board
point is 100 MHz; that is the point the RDL resets and the sim gate now use. No
scoria bitstream has been built at it yet.

| Parameter | `scoria_core` / `scoria_top` default | Board point |
|----------------|------------------|------------------|
| `DFI_RATE` | 2 | 4 |
| `DRAM_BEAT_WIDTH`, `DRAM_DEVICE_WIDTH` | 64, 64 | 64, 32 |
| `ROW_WIDTH` | 14 | 15 |
| `NUM_ENTRIES` | 8 | 16 |
| `DFI_CDC_EN` | 1 | 0 |
| `HAS_MON` | 0 | 0 |

: Table 1.8: Sim defaults against the board point

## Width gearing

`scoria_core` ties the host AXI data width to the DFI word width
(`DW = DRAM_BEAT_WIDTH * DFI_RATE`, `scoria_core.sv:178-179`). When a host needs
a different width, `scoria_top_geared` wraps `scoria_top` with formally verified
AXI data-width converters (write and read directions) and enforces a
power-of-two ratio between `HOST_AXI_DATA_WIDTH` and `DW` at elaboration
(`scoria_top_geared.sv:229-236`). When the widths already match, the converters
are bypassed (`g_direct`, `scoria_top_geared.sv:260`) and the build is
bit-identical to `scoria_top`. The board harness runs a 256-bit host, equal to
the DFI word, so the converters are bypassed there.

**Board clocking.** The Genesys2 build sets `DFI_CDC_EN = 0`
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/scoria_char_macro.sv:370`):
`aclk` and `dfi_clk` are one net, the crossing becomes synchronous FIFOs and the
static-ODT synchronizer becomes one register. `DFI_RD_FIFO_DEPTH` (default 4)
is honoured only in that case; with the crossing on, the read FIFO covers every
read the ring can hold (`scoria_core.sv:1199-1205`).

## Timing floors worth knowing up front

Four floor rules are set at integration in `scoria_core` / `scoria_top`, long
before any block page gets to them:

- `w_t_rtw_eff` is floored at `t_rddata_en + RD_EN_CYC_TOP - t_phy_wrlat`
  (pumice BUG-014), computed one bit wider and clamped to [0, 255] at both ends
  as gabbro does, so a write can never land inside the controller's own read
  window (`scoria_top.sv:374-388`).
- `RD_EN_CYC` is set explicitly to one read's DQ occupancy in DFI cycles,
  `(BL_PUMICE + DFI_RATE - 1) / DFI_RATE` (`scoria_core.sv:176`, passed at
  `:1232`). This is gabbro's derivation; scoria's old
  `ceil(DRAM_BL / DFI_RATE)` double-counted when a phase carries two device
  beats, as on the k7ddrphy, where BL8 on a 32-bit DQ is one 4-phase cycle
  (`scoria_core.sv:66-69`).
- `tCCD` is clamped to at least `BURST_WORDS` (`scoria_core.sv:423-427`). The
  DFI command path does not pace columns, so this clamp is what keeps a
  too-small `tCCD` CSR from issuing a column on top of the previous burst's
  data.
- `CMD_DELAY` defaults to auto (`5 + 2 * BURST_WORDS`, `scoria_core.sv:421`):
  the scheduler's output FIFO releases each command only after its token
  matures, so write data always reaches the DFI no later than the command
  (Chapter 2.4).

Two CSR-encoding landmines were disarmed at the top level and are recorded
where they belong: the page-policy encoding is translated from software
values to the internal enum in `scoria_top` (`scoria_top.sv:363-372`; a raw
cast once swapped OPEN/CLOSE, issue #42), and `STATUS.init_done` plus the
per-bank `OBS_ROW_HIT` registers are actually driven (`scoria_top.sv:278`,
`:311-312`; they were not, once, and software polled forever, pumice BUG-020).

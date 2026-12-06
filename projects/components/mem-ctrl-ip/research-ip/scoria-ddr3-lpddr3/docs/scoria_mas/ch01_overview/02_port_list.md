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

# Top-Level Port List

`scoria_top` (`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top.sv`) wraps
`scoria_core` and the generated `scoria_csr` block. Configuration reaches the
core by name from the register block's `hwif_out`, so the top has no
configuration ports beyond the test-only `refi_reload_i`. This page lists the
port groups (`scoria_top.sv:85-171`); the pin-level tables are in Chapter 4.

| Group | Ports | Width | State |
|-----------|-------------------------------------|--------------------|-------------|
| Clocks and resets | `aclk`, `aresetn`, `dfi_clk`, `dfi_rstn` | 1 each | built; one N = 3 `reset_sync` per domain (`scoria_top.sv:223-247`) |
| Register access | `s_cpuif_req`, `_req_is_wr`, `_addr`, `_wr_data`, `_wr_biten`, `_req_stall_wr/rd`, `_rd_ack/err/data`, `_wr_ack/err` | 12-bit address, 32-bit data | built |
| Status | `init_done_o` | 1 | built |
| Test | `refi_reload_i` (refresh alignment, memory-controllers MC-025); tie 0 in a product | 1 | built (`scoria_top.sv:105`) |
| Ocelus master | `m_axil_mon_*` AXI-Lite write master and `mon_irq_o` | 32-bit address, 64-bit data | built (`scoria_top.sv:108-119`); idle with `HAS_MON = 0` |
| AXI4 slave | `s_axi_aw*`, `s_axi_w*`, `s_axi_b*`, `s_axi_ar*`, `s_axi_r*` | ID 8, address 32, user `AXI_USER_WIDTH`, data `DW` | built |
| DFI command | `dfi_address_o`, `dfi_bank_o`, `dfi_ras_n_o`, `dfi_cas_n_o`, `dfi_we_n_o`, `dfi_cs_n_o`, `dfi_odt_o`, `dfi_reset_n_o` | phase-packed by `DFI_RATE` | built |
| DFI CKE | `dfi_cke_o`, from `mc_xddr3_init_sequencer.cke_o`, repeated per rank and phase (`scoria_core.sv:517`) | `NUM_RANKS * DFI_RATE` | built (`scoria_top.sv:152`) |
| DFI write data | `dfi_wrdata_o`, `dfi_wrdata_en_o`, `dfi_wrdata_mask_o`, `dfi_wrdata_cs_n_o` | `DFI_DATA_WIDTH` | built |
| DFI read data | `dfi_rddata_en_o`, `dfi_rddata_i`, `dfi_rddata_valid_i`, `dfi_rddata_cs_n_o` | `DFI_DATA_WIDTH` | built |
| DFI init | `dfi_init_start_o`, `dfi_init_complete_i` | 1 each | built |
| DFI write leveling | `dfi_phylvl_req_cs_n_o`, `dfi_phylvl_ack_cs_n_i`, `dfi_phy_wrlvl_cs_n_o`, `dfi_wrlvl_strobe_o`, `dfi_prime_dq_i` | `NUM_CS` or 1 | built |

: Table 1.2: scoria_top port groups

## The two DFI-side stages

`scoria_core` carries gabbro's two small `dfi_clk` stages after the DFI plane,
unchanged from `gabbro_core.sv:1463-1516`:

- **Static ODT** (`scoria_core.sv:1302-1323`): `odt_static_i` gated by
  `init_done`, synchronized to `dfi_clk` (a 3-flop `cdc_synchronizer` with
  `DFI_CDC_EN = 1`, one register otherwise), ORed into the plane's per-command
  `dfi_odt`. ODT is held low through the JESD79-3 power-up and every init MRS
  and ZQCL, high from init done, and low again the cycle a runtime restart
  drops `init_done`. `PHY_TIMING.odt_static` resets to 1.
- **Write-data offset** (`scoria_core.sv:1325-1348`): a 0..3-cycle delay line on
  `dfi_wrdata` / `dfi_wrdata_mask` selected by `t_phy_wrdata_i` (DFI 3.1
  `tphy_wrdata`); the enable is not delayed. Tap 0 is the plane output
  unregistered, the DFI 2.1 contract. `PHY_TIMING.t_phy_wrdata` resets to 0;
  the k7ddrphy wants 1 and the board host programs it.

## The width wrapper

`scoria_top_geared` is port- and knob-compatible with `gabbro_top_geared`
(`AXI_USER_WIDTH`, `refi_reload_i`, the Ocelus AXI-Lite writer, `dfi_cke_o`;
`scoria_top_geared.sv:55-58`), so the Genesys2 harness built for gabbro binds
scoria with a module-name swap (Chapter 1.3).

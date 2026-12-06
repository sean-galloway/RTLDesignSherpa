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

# DFI Datapath FUBs (common-ip)

**Location:** `common-ip/rtl/fub/` / **Parent:** `mc_dfi_3p1_plane` / **Status:** built

> **Owned by common-ip.** Signal-level description:
> `common-ip/docs/common_mas/ch08_dfi_3p1_plane/01_mc_dfi_3p1_plane.md`;
> the CDC and the serializer / aligner are shared with the DFI 2.1 plane,
> `common-ip/docs/common_mas/ch07_dfi_2p1_plane/01_mc_dfi_2p1_plane.md`.
> Proof: `formal/mc_common/mc_dfi_cdc`.

| Block | Function | What matters to scoria |
|---------------------------|--------------------------------|---------------------|
| `mc_dfi_cdc` | the one controller-to-PHY crossing: async gaxi FIFOs for commands, write data, read data and the init / staged-write tokens | a write burst crosses with a staged token, so a WR can never reach the PHY ahead of its data; `DFI_CDC_EN = 0` makes the FIFOs synchronous on a one-clock board |
| `mc_dfi_3p1_cmd_path` | abstract commands to DFI phases, `dfi_clk` side; instantiates `mc_xddr3_dfi_cmd_formatter` (`:306`) and the row-lane copy (`:388`) | does not pace: every timing is enforced upstream; the only holds are structural (aligner slot free, write data staged) |
| `mc_dfi_wr_serializer` | `t_phy_wrlat` delay line to `dfi_wrdata_en`, drains the staged burst onto `dfi_wrdata` / `dfi_wrdata_mask` | the `tphy_wrdata` offset follows the plane in `scoria_core` (`scoria_core.sv:1325-1348`, Chapter 1.2) |
| `mc_dfi_rd_aligner` | opens `dfi_rddata_en` windows `t_rddata_en` after each RD, captures `dfi_rddata`, pushes return words | `RD_EN_CYC` is one read's DQ occupancy in DFI cycles, `(BL_PUMICE + DFI_RATE - 1) / DFI_RATE`, set explicitly (`scoria_core.sv:176`; scoria TASK-004); tracking depth covers every read in flight because `dfi_rddata_valid` cannot be backpressured |
| `mc_cmd_history_checker` | DV-only JEDEC audit of the issued stream on the DFI wire | generate-gated by `CMD_HISTORY_EN`, default off |

: Table 2.19.1: DFI datapath FUBs

## DDR3 and BC4

None of these blocks frames a burst shorter than BL8 today. A BC4 column
(MC-037) would need the serializer to mask the unused half of the write burst
and the aligner to accept four beats into an eight-beat slot; both are in
MC-037's scope (Chapter 3.2).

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

# AXI4 Plane (`mc_axi4_plane`, common-ip)

**Module:** `common-ip/rtl/macro/mc_axi4_plane.sv` / **Instance:** `scoria_core.sv:571` (`u_axi_plane`) / **Status:** built

> **Owned by common-ip.** The plane's microarchitecture is in the family MAS,
> `common-ip/docs/common_mas/ch02_axi4_plane/01_mc_axi4_plane.md`. This page
> records only what scoria configures. Nothing in this plane is DDR3-specific.

## What the plane does

It terminates the host AXI4 slave, chops AR at DRAM-burst boundaries
(`mc_axi_burst_chopper`), reframes AW/W with WLAST and zero-strobe padding
(`mc_wr_splitter`), maps addresses in each intake (`mc_wr_intake`,
`mc_rd_intake`, each with `mc_addr_mapper`), pushes descriptors across the
descriptor seam into `mc_storage_plane`, probes the write CAM for snarf hits,
and returns read data in AR order through `mc_rd_return_ring`. The leaf blocks
are summarized in Chapter 2.8.

## What scoria configures

| Parameter | scoria value | Why |
|-----------------------------|------------------------|---------------------------|
| `AXI_DATA_WIDTH`, `DRAM_BEAT_WIDTH` | `DW = DRAM_BEAT_WIDTH * DFI_RATE` | one AXI beat is one DFI word; host-width freedom is `scoria_top_geared`'s job |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS` | DFI words per DRAM burst group (BL8 at 1:4 on the 32-bit board DQ is 1) |
| `NUM_ENTRIES`, `N_SRAM_SLOTS` | `CAM_N`, `CAM_SRAM_N`: 8 by default, 16 on the board build (`SCORIA_G2_NUM_ENTRIES`, pumice MC-031); `NUM_BANKS * BANK_CAM_DEPTH` with the per-bank CAM store (`scoria_core.sv:407-409`) | scheduling window per direction |
| `RD_RET_DEPTH` | 32 | reads in flight, independent of the window |
| `N_SCHED_LU` | `NUM_BANKS` | lookup width shared with the scheduler |
| `HAS_SNARF` | 1 (`scoria_core.sv:136`) | the snarf probe of the old scoria build |
| `NARROW_EN` | 1 (`scoria_core.sv:137`) | `mc_axi4_narrow_pack` behind the host edge, as the old scoria build had it |

: Table 2.2.1: mc_axi4_plane parameters as scoria sets them (`scoria_core.sv:571-591`)

The remaining plane knobs (FIFO and skid depths, `SHARED_ADDR_MAP`, the
return-ring options) stay at the plane's defaults; scoria does not expose them.
gabbro's lean settings (`HAS_SNARF = 0` and its intake / skid depths,
`gabbro_core.sv:93-95`) are not taken.

## Address map

`ADDR_MAP.bank_lsb` places the bank field in the word address; the column
splits around it, row and rank are invariant. `ADDR_MAP.hash_en` /
`hash_seed` overlay a bank XOR-hash. Software keeps
`log2(DRAM_BL) <= bank_lsb <= COL_WIDTH` so one DRAM burst stays in one bank
(pumice BUG-022). The register resets to `bank_lsb = 10`, `hash_en = 0`
(`scoria_csr.md`, `ADDR_MAP` at 0x04C).

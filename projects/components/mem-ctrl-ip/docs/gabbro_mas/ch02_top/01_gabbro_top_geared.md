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

# The Top, `gabbro_top_geared`

## Block diagram

### Figure 4.1: gabbro_top_geared on the Genesys2 board build: host AXI, the bypassed width converters, the reset synchronizers, the CSR block and its config and status glue, the core, and the DFI 3.1 pins

![gabbro_top_geared on the Genesys2 board build: host AXI, the bypassed width converters, the reset synchronizers, the CSR block and its config and status glue, the core, and the DFI 3.1 pins](../assets/graphviz/21_gabbro_top_geared.png)

**Source:** [21_gabbro_top_geared.dot](../assets/graphviz/21_gabbro_top_geared.dot)

The figure draws the board build (host width 256 = core width, `aclk` = `dfi_clk`, `HAS_MON` 0, `GABBRO_PERF_CNT` 1) and reads in five columns. From the left: the Ocelus packet writer port, the register port, the host write channels, the host read channels, and the clocks and resets. Everything meets at the core, `u_core`, and the core's DFI 3.1 pins leave through the bar at the bottom.

The register column is the only one with logic of the top's own. A register access reaches `u_csr`; the stored field values (`hwif_out`) pass through one combinational decode (the page-policy override, the tRTW floor, the phase clamp, the monitor configuration bundle) and enter the core as configuration ports. Status climbs back up the left: the core's status outputs are assembled into `hwif_in` and read back through `u_csr`. The CSR block is the only registered boundary in this column; the decode and the status assembly are wires.

The two width converters are dashed because the board does not build them: host width equals core width, the generate takes `g_direct`, and the host AXI channels are wired straight into the core, so the host port is combinational into the core and is first registered at the axi4-plane's skids. On the right, two `reset_sync` instances (three flops each) release `aresetn` and `dfi_rstn` synchronously; the synchronized resets go to the core, the CSR block and the converters.

## Purpose

`gabbro_top_geared` is the integration top of the gabbro controller. It is
granite's top reshaped for the DDR3 core, and it holds four things
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv:7-23`):

- one reset synchronizer per clock domain
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv:320-344`);
- an optional pair of AXI4 data-width converters between a host AXI4 slave
  of free width (`HOST_AXI_DATA_WIDTH`) and the core, which runs at its
  natural width `DW = DRAM_BEAT_WIDTH * DFI_RATE`
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv:109,349-481`);
- the PeakRDL-generated register block `gabbro_csr`, with the glue that
  turns its fields into the core's configuration ports and returns the
  core's status into its read-only fields
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv:486-651`);
- the controller core `gabbro_core`
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv:656-910`),
  described in [Chapter 5](../ch03_core/01_gabbro_core.md).

In the rest of this chapter a bare line number such as `:320` is a line of
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_top_geared.sv` in the
documented tree (commit ae51a748f with the fixes of 2026-12-27 applied). "Board" is the Genesys2 build, whose
instance of this top is `u_ctrl` in
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:668-793`
(repo-relative); the build is traced in
Chapter 17.

The CSR block and both converters run on `aclk`; the converters and the
core take the synchronized reset `w_aresetn`, and the CSR block takes its
inverse (`:378-379`, `:437-438`, `:586-587`, `:705-706`). `dfi_clk` passes
straight to the core with the synchronized `w_dfi_rstn` (`:707-708`). The
top has no memory-type input: gabbro is DDR3 only, and `PHY_TIMING.memtype`
is a read-only constant in the register block (`:33-34`;
`perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:257`).

The top drives the whole DDR3 DFI 3.1 pin bus, including `dfi_reset_n_o`,
`dfi_cke_o`, the data-phase chip selects and the write-leveling handshake
(`:193-218`). It drives no `dfi_dram_clk_disable`, `dfi_ctrlupd` or
`dfi_phyupd` signal; no such port exists on the top or the core.

## Hierarchy

| Instance | Module | Built when | Role |
|---|---|---|---|
| `u_reset_sync_aclk` | `reset_sync` | always (`:320-331`) | Synchronizes `aresetn` to `aclk`; output `w_aresetn` |
| `u_reset_sync_dfi_clk` | `reset_sync` | always (`:333-344`) | Synchronizes `dfi_rstn` to `dfi_clk`; output `w_dfi_rstn` |
| `g_conv.u_wr_conv` | `axi4_dwidth_converter_wr` | `HOST_AXI_DATA_WIDTH != DW` (`:371-428`) | AW / W / B width conversion |
| `g_conv.u_rd_conv` | `axi4_dwidth_converter_rd` | `HOST_AXI_DATA_WIDTH != DW` (`:430-479`) | AR / R width conversion |
| `u_csr` | `gabbro_csr` | always (`:585-602`) | PeakRDL register block |
| `u_core` | `gabbro_core` | always (`:656-910`) | The controller core |

: Table 4.1: Instances in `gabbro_top_geared`

The compile closure is
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/top/gabbro_top_geared.f`,
which composes the core's filelist `gabbro.f`, the CSR filelist, the reset
synchronizer and the four converter filelists
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/top/gabbro_top_geared.f:8-24`).

## Parameters

The top's parameters mirror the core's and are passed through unchanged,
with these exceptions: `HOST_AXI_DATA_WIDTH` and `CSR_ADDR_W` are the top's
own, `DIR_BATCH_MAX` becomes a constant on a core port instead of a core
parameter, `GEAR_RATIO` becomes a constant on `gear_i`, and
`AXI_USER_WIDTH` becomes the core's `UW`. The meaning of every pass-through
parameter is in [Chapter 5](../ch03_core/01_gabbro_core.md). The board
column is what `gabbro_char_macro` passes to `u_ctrl`
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:668-688`);
"default" there means the macro does not override the parameter.

| Parameter | Top default | Board build | Where it goes |
|---|---|---|---|
| `HOST_AXI_DATA_WIDTH` | 128 | 256 | converter slave width, or direct (`:48`, `:350`) |
| `AXI_USER_WIDTH` | 8 | 8 | core `UW` (`:49`, `:659`) |
| `AXI_ID_WIDTH` | 8 | 8 | core (`:52`) |
| `AXI_ADDR_WIDTH` | 32 | 32 | core (`:53`) |
| `NUM_RANKS` | `GABBRO_NUM_RANKS` (1) | 1 | core (`:54`) |
| `NUM_CS` | `NUM_RANKS` | default (1) | core; width of the leveling handshake (`:55`, `:214-216`) |
| `NUM_BANKS` | `GABBRO_NUM_BANKS` (8) | 8 | core (`:56`) |
| `ROW_WIDTH` | `GABBRO_ROW_WIDTH` (15) | 15 | core (`:57`) |
| `COL_WIDTH` | `GABBRO_COL_WIDTH` (10) | 10 | core (`:58`) |
| `DFI_RATE` | `GABBRO_DFI_RATE` (4) | 4 | core; `PHW`, `GEAR_RATIO`, the phase clamp (`:59`, `:123-126`, `:641`) |
| `DRAM_BEAT_WIDTH` | `GABBRO_DRAM_BEAT_WIDTH` (64) | 64 | core; `DW`; the tRTW floor geometry (`:60`, `:109`, `:243-246`) |
| `DRAM_DEVICE_WIDTH` | `GABBRO_DRAM_DEVICE_WIDTH` (32) | 32 | core; the tRTW floor geometry (`:61`) |
| `DRAM_BL` | `GABBRO_DRAM_BL` (8) | 8 | core; the tRTW floor geometry (`:62`, `:245`) |
| `NUM_ENTRIES` | `GABBRO_SEAM_N` (16) | default | core (`:63`) |
| `RD_RET_DEPTH` | 32 | default | core (`:64`) |
| `CMD_DELAY` | 0 | default | core (`:65`) |
| `AGE_WIDTH` | 16 | default | core (`:66`) |
| `STORE_BACKEND` | 1 | default | core (`:67`) |
| `DUAL_ISSUE` | 1 | 1 | core (`:68-71`) |
| `BANK_FIFO_DEPTH` | 0 | default | core (`:72`) |
| `HEAD2_EN` | 1 | default | core (`:73`) |
| `DFI_CDC_EN` | 1 | 0 | core (`:74`) |
| `HAS_SNARF` | 0 | default | core (`:76`); must be 0, the core stops elaboration at 1 (`gabbro_core.sv:578-580`) |
| `INTAKE_FIFO_DEPTH` | 0 | default | core (`:77`); the core no longer reads it |
| `AXI_SKID_DEPTH` | 2 | default | core (`:78`) |
| `SHARED_ADDR_MAP` | 0 | default | core (`:79`); must be 0, the core stops elaboration at 1 (`gabbro_core.sv:578-580`) |
| `HAS_PAGE_POLICY` | 1 | default | core (`:80`) |
| `BANK_CAP_MIXED` | 6 | default | core (`:81`) |
| `HAS_AGE` | 1 | default | core (`:82`); the store's pool age |
| `PP_TIMEOUT_CLOSE` | 1 | default | core (`:83`) |
| `BANK_TW` | 5 | default | core (`:84`) |
| `BANK_EVT_REG` | 1 | default | core (`:85`) |
| `STORE_MERGE_EN` | 0 | default | core (`:86`); must be 0, the core stops elaboration at 1 (`gabbro_core.sv:578-580`) |
| `NARROW_EN` | 0 | 1 | core (`:87`) |
| `GABBRO_PERF_CNT` | 0 | 1 in the board Makefile, 0 in the macro's own default | core; also `PERF_INFO.built` (`:89`, `:543`) |
| `HAS_MON` | 0 | 0 | core (`:91`) |
| `MON_ACLK_MHZ` | `GABBRO_ACLK_MHZ` (100) | default | core (`:92`) |
| `MON_UNIT_ID` | `8'h20` | default | core (`:93`) |
| `MON_AGENT_RD` / `_WR` / `_CORE` | `16'h0010` / `16'h0011` / `16'h0012` | default | core (`:94-96`) |
| `DFI_CMD_FIFO_DEPTH` | 4 | default | core (`:97`) |
| `DFI_WD_FIFO_DEPTH` | 16 | default | core (`:98`) |
| `DFI_RD_FIFO_DEPTH` | 4 | default | core (`:99`) |
| `DIR_BATCH_MAX` | `GABBRO_DIR_BATCH_MAX` (255) | default | core port `sched_wr_batch_max_i` (`:100`, `:719`) |
| `FIXED_TIMINGS` | 0 | 0 | core (`:101`) |
| `T_RCD` .. `T_RFC` (13) | 3, 3, 5, 6, 5, 2, 6, 2, 4, 8, 1, 624, 27 | default | core (`:102-106`) |
| `CSR_ADDR_W` | 12 | 12 (`APB_ADDR_WIDTH`) | `s_cpuif_addr` width (`:122`, `:136`) |
| `GEAR_RATIO` | `$clog2(DFI_RATE)`, 0 at `DFI_RATE` 1 | default (2) | core `gear_i` (`:126`, `:790`) |

: Table 4.2: `gabbro_top_geared` parameters, defaults and board values

The `T_*` order is `T_RCD, T_RP, T_RAS, T_RC, T_WR, T_RTP, T_FAW, T_RRD,
T_WTR, T_RTW, T_CCD, T_REFI, T_RFC`. The board values of `NARROW_EN` and
`GABBRO_PERF_CNT` come from
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_harness.sv:90-91`,
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/rtl/gabbro_char_top.sv:71-72`
and
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/build-gabbro/Makefile:48`
(repo-relative).

Five core parameters have no counterpart on the top and therefore always
take the core default in any build through this top: `SCHED_CORE`
(BANK_PICK), `FAST_REARM_SPAN` (`GABBRO_FAST_REARM_SPAN`, 1), `STORE_QUEUES`
(0), `LANE_AGED` (0) and `PRE_COURTESY_AGED` (0)
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:77-78,93,115-116`;
`:656-703`).

The derived widths are at `:109-126`. With the top defaults (which are the
Genesys2 geometry) they evaluate as follows.

| Name | Expression | Value |
|---|---|---|
| `DW`, `DFI_DATA_WIDTH` | `DRAM_BEAT_WIDTH * DFI_RATE` = 64 * 4 | 256 |
| `CSW`, `DFI_STRB_WIDTH` | `DW / 8` | 32 |
| `HSW` | `HOST_AXI_DATA_WIDTH / 8` | 16 at the top default, 32 on the board |
| `DFI_EN_WIDTH`, `DFI_VALID_WIDTH` | `DFI_RATE` | 4 |
| `DFI_ADDR_BUS_W` | `ROW_WIDTH * DFI_RATE` = 15 * 4 | 60 |
| `DFI_BANK_BUS_W` | `$clog2(NUM_BANKS) * DFI_RATE` = 3 * 4 | 12 |
| `DFI_CTRL_BUS_W` | `DFI_RATE` | 4 |
| `DFI_CS_BUS_W` | `NUM_RANKS * DFI_RATE` | 4 |
| `PHW` | `$clog2(DFI_RATE)`, 1 at `DFI_RATE` 1 | 2 |
| `GEAR_RATIO` | `$clog2(DFI_RATE)`, 0 at `DFI_RATE` 1 | 2 |
| `BL_SHIFT_TOP` | `$clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH)` = `$clog2(2)` (`:243-244`) | 1 |
| `BL_PHASES_TOP` | `DRAM_BL >> BL_SHIFT_TOP` = 8 >> 1 (`:245`) | 4 |
| `RD_EN_CYC_TOP` | `(BL_PHASES_TOP + DFI_RATE - 1) / DFI_RATE` = 7 / 4 (`:246`) | 1 |

: Table 4.3: Derived widths and localparams of the top

## Ports

### Clocks, reset and status

| Port | Dir | Width | Description |
|---|---|---|---|
| `aclk` | in | 1 | Controller clock: CSR block, converters, every core plane but the DFI pin side (`:128`) |
| `aresetn` | in | 1 | Active-low reset for `aclk`; asynchronous assert, synchronized inside the top (`:129`, `:320-331`) |
| `dfi_clk` | in | 1 | DFI clock, to the core; the board ties it to `aclk` (`:130`) |
| `dfi_rstn` | in | 1 | Active-low reset for `dfi_clk`; synchronized inside the top (`:131`, `:333-344`) |
| `init_done_o` | out | 1 | DDR3 init sequence complete; also `STATUS.init_done` (`:147`, `:511`) |
| `refi_reload_i` | in | 1 | Test input: reload the tREFI countdown (memory-controllers MC-025). Tie 0 in a product (`:149-150`, `:747`) |
| `mon_irq_o` | out | 1 | One pulse per Ocelus error record landed (`:153`) |

: Table 4.4: Clock, reset and status ports

### Register interface (PeakRDL cpuif)

The CSR port is the PeakRDL "passthrough" CPU interface, not APB or
AXI4-Lite (`:133-145`). A bus shim outside the top converts to it; on the
board that is `apb4_to_peakrdl`
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:623-647`,
repo-relative).

| Port | Dir | Width | Description |
|---|---|---|---|
| `s_cpuif_req` | in | 1 | Request strobe |
| `s_cpuif_req_is_wr` | in | 1 | 1 = write |
| `s_cpuif_addr` | in | `CSR_ADDR_W` (12) | Byte address |
| `s_cpuif_wr_data` | in | 32 | Write data |
| `s_cpuif_wr_biten` | in | 32 | Per-bit write enable |
| `s_cpuif_req_stall_wr` | out | 1 | Write stall |
| `s_cpuif_req_stall_rd` | out | 1 | Read stall |
| `s_cpuif_rd_ack` | out | 1 | Read acknowledge |
| `s_cpuif_rd_err` | out | 1 | Read error |
| `s_cpuif_rd_data` | out | 32 | Read data |
| `s_cpuif_wr_ack` | out | 1 | Write acknowledge |
| `s_cpuif_wr_err` | out | 1 | Write error |

: Table 4.5: PeakRDL CPU interface ports

### Ocelus packet writer (AXI4-Lite master)

The `m_axil_mon_*` master writes Ocelus packets to memory when `HAS_MON` is
1; at `HAS_MON` 0 it idles (`:152-164`). It has no AR or R channel. The
board build has `HAS_MON` 0 and ties the port to an accept-and-OKAY stub
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:649-661,707-718`).

| Port | Dir | Width | Description |
|---|---|---|---|
| `m_axil_mon_awvalid` / `awready` | out / in | 1 / 1 | Write address handshake |
| `m_axil_mon_awaddr` | out | 32 | Packet address |
| `m_axil_mon_awprot` | out | 3 | Protection |
| `m_axil_mon_wvalid` / `wready` | out / in | 1 / 1 | Write data handshake |
| `m_axil_mon_wdata` | out | 64 | Packet word |
| `m_axil_mon_wstrb` | out | 8 | Byte strobes |
| `m_axil_mon_bvalid` / `bready` | in / out | 1 / 1 | Response handshake |
| `m_axil_mon_bresp` | in | 2 | Response |

: Table 4.6: Ocelus AXI4-Lite master ports

### Host AXI4 slave

A full AXI4 slave at `HOST_AXI_DATA_WIDTH` (`:166-191`).
`IW = AXI_ID_WIDTH`, `AW = AXI_ADDR_WIDTH`, `UW = AXI_USER_WIDTH`,
`HDW = HOST_AXI_DATA_WIDTH`, `HSW = HDW/8`.

| Channel | Signals (width) |
|---|---|
| AW | `awid` (IW), `awaddr` (AW), `awlen` (8), `awsize` (3), `awburst` (2), `awlock` (1), `awcache` (4), `awprot` (3), `awqos` (4), `awregion` (4), `awuser` (UW), `awvalid`, `awready` |
| W | `wdata` (HDW), `wstrb` (HSW), `wlast`, `wuser` (UW), `wvalid`, `wready` |
| B | `bid` (IW), `bresp` (2), `buser` (UW), `bvalid`, `bready` |
| AR | `arid` (IW), `araddr` (AW), `arlen` (8), `arsize` (3), `arburst` (2), `arlock` (1), `arcache` (4), `arprot` (3), `arqos` (4), `arregion` (4), `aruser` (UW), `arvalid`, `arready` |
| R | `rid` (IW), `rdata` (HDW), `rresp` (2), `rlast`, `ruser` (UW), `rvalid`, `rready` |

: Table 4.7: Host AXI4 slave ports (all prefixed `s_axi_`)

### DFI 3.1 pin bus

The DFI bus passes straight from the core (`:193-218`, `:885-909`). The
"Genesys2" column is the width at the top defaults.

| Port | Dir | Width | Genesys2 | Board connection |
|---|---|---|---|---|
| `dfi_address_o` | out | `ROW_WIDTH * DFI_RATE` | 60 | PHY |
| `dfi_bank_o` | out | `$clog2(NUM_BANKS) * DFI_RATE` | 12 | PHY |
| `dfi_cas_n_o`, `dfi_ras_n_o`, `dfi_we_n_o` | out | `DFI_RATE` each | 4 | PHY |
| `dfi_cs_n_o`, `dfi_odt_o` | out | `NUM_RANKS * DFI_RATE` each | 4 | PHY |
| `dfi_cke_o` | out | `NUM_RANKS * DFI_RATE` | 4 | PHY; the init sequencer's CKE, an `aclk`-domain level (`:201`) |
| `dfi_reset_n_o` | out | 1 | 1 | PHY; DDR3 RESET#, an `aclk`-domain level (`:202`) |
| `dfi_wrdata_o` | out | `DW` | 256 | PHY |
| `dfi_wrdata_en_o` | out | `DFI_RATE` | 4 | PHY |
| `dfi_wrdata_mask_o` | out | `DW/8` | 32 | PHY |
| `dfi_rddata_en_o` | out | `DFI_RATE` | 4 | PHY |
| `dfi_wrdata_cs_n_o`, `dfi_rddata_cs_n_o` | out | `NUM_RANKS * DFI_RATE` each | 4 | open: constant 0 in the core, and the board PHY has no port for them |
| `dfi_rddata_i` | in | `DW` | 256 | PHY |
| `dfi_rddata_valid_i` | in | `DFI_RATE` | 4 | PHY |
| `dfi_init_start_o` | out | 1 | 1 | PHY |
| `dfi_init_complete_i` | in | 1 | 1 | PHY |
| `dfi_phylvl_req_cs_n_o` | out | `NUM_CS` | 1 | open |
| `dfi_phylvl_ack_cs_n_i` | in | `NUM_CS` | 1 | tied high (idle) |
| `dfi_phy_wrlvl_cs_n_o` | out | `NUM_CS` | 1 | open |
| `dfi_wrlvl_strobe_o` | out | 1 | 1 | open |
| `dfi_prime_dq_i` | in | 1 | 1 | tied 0; `dfi_clk` domain (`:218`) |

: Table 4.8: DFI 3.1 pin-bus ports

The board column is from
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:763-793`
(repo-relative). On the Genesys2 the controller's DFI 3.1 write-leveling
handshake has no PHY partner; leveling there is the PHY's own, driven
through the harness registers
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:783-792`).
The write-leveling block itself is in
Chapter 12.

## Reset synchronization

### Figure 4.2: gabbro_top_geared reset synchronizers on the Genesys2 board build: one reset_sync per clock

![gabbro_top_geared reset synchronizers on the Genesys2 board build: one reset_sync per clock](../assets/graphviz/22_gabbro_top_reset_sync.png)

**Source:** [22_gabbro_top_reset_sync.dot](../assets/graphviz/22_gabbro_top_reset_sync.dot)

Two columns, one per reset input. Each input asserts its synchronizer's three flops asynchronously, so an assert passes at once; the release walks through the three flops and so leaves synchronous to that column's clock. The bar lists what each synchronized reset drives inside the top. On the board build `aclk` and `dfi_clk` are the same clock, so the two outputs release together; on a split-clock build each releases in its own domain.

`aresetn` and `dfi_rstn` are treated as asynchronous-assert inputs of
unknown deassert quality (`:312-319`). Each goes through one `reset_sync`
with the same settings:

| Parameter | Value | `reset_sync` default | Meaning |
|---|---|---|---|
| `N` | 3 | 3 | Synchronizer stages |
| `KEEP_ATTRS` | 1 | 1 | Keep the vendor synchronizer attributes |
| `IN_ACTIVE_LOW` | 1 | 1 | Input is active low |
| `OUT_ACTIVE_LOW` | 1 | 1 | Output is active low |
| `ASYNC_ASSERT` | 1 | 1 | Asynchronous assert, synchronous deassert |
| `REPLICATED_OUT` | 1 | 0 | The output register may be replicated, because it resets a whole domain |

: Table 4.9: `reset_sync` settings (`:320-344`; defaults at `rtl/cdc/reset_sync.sv:242-250`, repo-relative)

`gabbro_core` uses `aresetn` and `dfi_rstn` as given and leaves the
synchronization to the top
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:47-48`).
granite's top has no such pair; this is a gabbro addition. On the board
both synchronizers are clocked by the same net and fed the same reset
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:689-692`).

## AXI data-width gearing

### Figure 4.3: gabbro_top_geared AXI width gearing on the Genesys2 board build: the direct wires are built, the converters are not

![gabbro_top_geared AXI width gearing on the Genesys2 board build: the direct wires are built, the converters are not](../assets/graphviz/23_gabbro_top_width_gearing.png)

**Source:** [23_gabbro_top_width_gearing.dot](../assets/graphviz/23_gabbro_top_width_gearing.dot)

The two centre columns are what the board builds: the host write channels and the host read channels are assigned net for net to the core-side `c_*` channels (generate `g_direct`), so nothing here is registered and the host port is combinational into the core, first registered at the axi4-plane's intake skids. The two dashed blocks at the sides are the converters of the other generate branch, `g_conv`, built only when the host width differs from 256; the top's own default (host width 128) builds them, and then they stand in the place of the direct wires. The note gives the width rule.

### The width rule

Four localparams compute the larger and smaller of the host width and `DW`
and their ratio; `W_OK` requires the smaller to be at least 8 bits, the
larger to be a multiple of it, and the ratio to be a power of two
(`:226-230`). When `W_OK` is false a generate branch raises an
elaboration-time `$error` (`:231-236`).

### When the converters are built

| Condition | Generate block | What is built |
|---|---|---|
| `HOST_AXI_DATA_WIDTH == DW` | `g_direct` | No converter. Every host AXI signal is assigned to the matching core-side `c_*` net (`:350-369`) |
| `HOST_AXI_DATA_WIDTH != DW` | `g_conv` | `u_wr_conv` (`axi4_dwidth_converter_wr`) on AW / W / B and `u_rd_conv` (`axi4_dwidth_converter_rd`) on AR / R (`:370-480`) |

: Table 4.10: Converter generate selection

The Genesys2 board build takes `g_direct`: its host port is 256 bits and
`DW = 64 * 4 = 256`
(`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_macro.sv:69,669`;
`projects/fpga-systems/Genesys2/mem-ctrl-ip/gabbro/rtl/gabbro_char_harness.sv:80-85`).
The converters are therefore not in the board netlist. The top's own
default is different: `HOST_AXI_DATA_WIDTH` 128 against `DW` 256 takes
`g_conv`, so a build that leaves every parameter at its default does build
both converters (`:25-26`, `:48`).

### Converter parameters

Both converters are instantiated with the same five parameters, and every
other parameter at the converter's own default.

| Parameter | `u_wr_conv` | `u_rd_conv` | Converter default |
|---|---|---|---|
| `S_AXI_DATA_WIDTH` | `HOST_AXI_DATA_WIDTH` | `HOST_AXI_DATA_WIDTH` | 32 |
| `M_AXI_DATA_WIDTH` | `DW` | `DW` | 128 |
| `AXI_ID_WIDTH` | `IW` | `IW` | 8 |
| `AXI_ADDR_WIDTH` | `AW` | `AW` | 32 |
| `AXI_USER_WIDTH` | `AXI_USER_WIDTH` | `AXI_USER_WIDTH` | 1 |
| `SKID_DEPTH_AW` / `_W` / `_B` | default | n/a | 2 / 4 / 2 |
| `SKID_DEPTH_AR` / `_R` | n/a | default | 4 / 4 |
| `R_INTERLEAVE` | n/a | default | 1 |

: Table 4.11: AXI data-width converter parameters

Sources: `:371-377`, `:430-436`; converter defaults at
`projects/components/utility-ip/converters/rtl/axi4_dwidth_converter_wr.sv:43-52`
and
`projects/components/utility-ip/converters/rtl/axi4_dwidth_converter_rd.sv:58-75`
(repo-relative). The converters are documented with the converters
component, not in the common MAS.

## The CSR block

### Instance

`u_csr` is `gabbro_csr`, generated by PeakRDL from
`perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl` into
`perf-efficient-ip/gabbro-ddr3-lpddr3/regs/generated/rtl/gabbro_csr.sv`
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/filelists/top/gabbro_csr.f:1-4`).
It is clocked by `aclk`, reset by `~w_aresetn`, and exchanges `hwif_in` /
`hwif_out` structs of type `gabbro_csr_pkg::gabbro_csr__in_t` / `__out_t`
with the glue (`:279-280`, `:585-602`). The full register map is
Chapter 16.

Every hardware-readable field of the block is consumed by the top and every
hardware-writable field is driven by it: a scan of the generated package's
95 `__out_t` field types and 65 `__in_t` field types against the top finds
none unreferenced.

### CSR fields to the core

All configuration is read from `hwif_out` by field name and wired
combinationally to a core input (`:709-822`), directly except where the
"Through" column names glue described below.

| Group | CSR field | Core input | Through |
|---|---|---|---|
| Page policy | `REFRESH_TUNING.page_policy_or` | `page_policy_i` | the page-policy decode (`:605-612`, `:710`) |
| | `PAGE_POLICY_CFG.policy_mode` | `page_mode_i` | direct (`:711`) |
| | `PAGE_TIMEOUT_CFG.tr_init` | `page_tr_init_i` | direct (`:712`) |
| Scheduler | `SCHED_POLICY.order_mode` | `sched_order_mode_i` | direct (`:713`) |
| | `SCHED_POLICY.row_sel` | `sched_row_sel_i` | direct (`:714`) |
| | `SCHED_POLICY.col_sel` | `sched_col_sel_i` | direct (`:715`) |
| | `SCHED_POLICY.access_pref` | `sched_access_pref_i` | direct (`:716`) |
| | `SCHED_POLICY.dir_mode` | `sched_rd_prio_en_i` | direct (`:721`) |
| | `SCHED_POLICY.prio_sub` | `sched_prio_sub_i` | direct (`:724`) |
| | `SCHED_POLICY.qos_en` | `sched_qos_en_i` | direct (`:725`) |
| | `SCHED_POLICY.age_thresh` | `sched_age_thresh_i` | direct (`:726`); the store's pool-age threshold, reset 4 |
| | `SCHED_POLICY.dual_issue` | `dual_issue_en_i` | direct (`:785`) |
| | `SCHED_WR_WM.wr_high_wm`, `.wr_low_wm` | `sched_wr_high_wm_i`, `sched_wr_low_wm_i` | direct (`:717`, `:720`) |
| | none: constant `8'(DIR_BATCH_MAX)` | `sched_wr_batch_max_i` | constant (`:719`) |
| | `SCHED_DIR_RP.wr_starve`, `.wr_burst` | `sched_wr_starve_i`, `sched_wr_burst_i` | direct (`:722-723`) |
| Address map | `ADDR_MAP.bank_lsb`, `.hash_en`, `.hash_seed` | `bank_lsb_i`, `hash_en_i`, `hash_seed_i` | direct (`:728-730`) |
| JEDEC timings | `TIMINGS_RC_RCD_RP_RAS.tRCD`, `.tRP`, `.tRAS`, `.tRC` | `t_rcd_i`, `t_rp_i`, `t_ras_i`, `t_rc_i` | direct (`:732-735`) |
| | `TIMINGS_CL_CWL_WR.tWR` | `t_wr_i` | direct (`:736`) |
| | `TIMINGS_RTP_RTW.tRTP` | `t_rtp_i` | direct (`:737`) |
| | `TIMINGS_RP_AP.tRP_AP_RD`, `.tRP_AP_WR` | `t_rp_ap_rd_i`, `t_rp_ap_wr_i` | direct (`:738-739`) |
| | `TIMINGS_RRD_FAW_WTR_CCD.tFAW`, `.tRRD`, `.tWTR`, `.tCCD` | `t_faw_i`, `t_rrd_i`, `t_wtr_i`, `t_ccd_i` | direct (`:740-742`, `:744`) |
| | `TIMINGS_RTP_RTW.tRTW` | `t_rtw_i` | the tRTW floor (`:622-633`, `:743`) |
| Refresh | `TIMINGS_RFC_REFI.tREFI`, `.tRFC` | `t_refi_i`, `t_rfc_i` | direct (`:746`, `:748`) |
| | `PHY_TIMING.refresh_burst` | `refresh_burst_i` | direct (`:749`) |
| | `REF_CTRL.postpone_limit`, `.pullin_limit` | `ref_postpone_i`, `ref_pullin_i` | direct (`:750-751`) |
| | `REF_CTRL.elastic_en`, `.pullin_idle_streak`, `.postpone_demand_streak` | `ref_elastic_en_i`, `ref_pullin_idle_streak_i`, `ref_postpone_demand_streak_i` | direct (`:752-754`) |
| | `REF_CTRL.tcr_en`, `.trefi_derate` | `ref_tcr_en_i`, `ref_trefi_derate_i` | direct (`:755-756`) |
| | none: the top port `refi_reload_i` | `refi_reload_i` | port to port (`:747`) |
| Init | `INIT_TIMING0.t_init_wait`, `.t_dll_wait` | `t_init_wait_i`, `t_dll_wait_i` | direct (`:765-766`) |
| | `INIT_TIMING1.t_mrd_wait` | `t_mrd_wait_i` | direct (`:767`) |
| | `INIT_TIMING2.t_xpr_wait`, `.t_zqinit_wait` | `t_xpr_wait_i`, `t_zqinit_wait_i` | direct (`:768-769`) |
| | `MR0.VAL` .. `MR3.VAL` | `mr0_i` .. `mr3_i` | direct (`:770-773`) |
| | `CTRL.init_force_restart` | `init_restart_i` | direct (`:774`); a single-pulse field |
| DFI framing | `DFI_PHASE.rd_phase`, `.wr_phase`, `.row_phase` | `rd_phase_i`, `wr_phase_i`, `row_phase_i` | the phase clamp (`:641-651`, `:782-784`) |
| | `DFI_PHASE.bl` | `bl_i` | direct (`:791`) |
| | `PHY_TIMING.t_phy_wrlat`, `.t_rddata_en` | `t_phy_wrlat_i`, `t_rddata_en_i` | direct (`:786-787`); both also feed the tRTW floor |
| | `PHY_TIMING.t_phy_wrdata` | `t_phy_wrdata_i` | direct (`:788`) |
| | `PHY_TIMING.odt_static` | `odt_static_i` | direct (`:789`) |
| | none: constant `2'(GEAR_RATIO)` | `gear_i` | constant (`:790`) |
| ZQ calibration | `ZQ_CFG.zq_enable`, `.t_zqcs`, `.placement`, `.overdue_max` | `zq_en_i`, `t_zqcs_i`, `zq_placement_i`, `zq_overdue_max_i` | direct (`:793`, `:795-797`) |
| | `ZQ_INTERVAL.zq_interval` | `zq_interval_i` | direct (`:794`) |
| Write leveling | `WRLVL_CFG.wrlvl_strobe`, `.wrlvl_cs_sel` | `wrlvl_strobe_i`, `wrlvl_cs_sel_i` | direct (`:803-804`); `wrlvl_strobe` is a single-pulse field |
| | `WRLVL_TIMING0.t_wldqsen`, `.t_wlmrd` | `t_wldqsen_i`, `t_wlmrd_i` | direct (`:805-806`) |
| | `WRLVL_TIMING1.t_wlmrd_max`, `.t_wlo` | `t_wlmrd_max_i`, `t_wlo_i` | direct (`:807-808`) |
| | `WRLVL_TIMING2.t_wloe` | `t_wloe_i` | direct (`:809`) |
| Performance counters | `PERF_CTRL.snap` | `perf_snap_i` | direct (`:818`); a single-pulse field |
| | `PERF_QDEPTH_CFG.wr_thresh`, `.rd_thresh` | `perf_qd_wr_thresh_i`, `perf_qd_rd_thresh_i` | direct (`:819-820`) |
| Ocelus | `MON_CTRL`, `MON_CORE_EV`, `MON_LATENCY_THRESH`, `MON_ROUTE`, `MON_BASE_ADDR`, `MON_LIMIT_ADDR`, `MON_WATERMARK`, `MON_ERR_BASE_ADDR`, `MON_ERR_LIMIT_ADDR` | `mon_cfg_i` | packed into the struct `w_mon_cfg` (`:486-507`, `:826`) |

: Table 4.12: CSR field to core port wiring

The single-pulse property of `CTRL.init_force_restart`,
`WRLVL_CFG.wrlvl_strobe` and `PERF_CTRL.snap` is declared in the register
source (`perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:84,439,731`):
the field value is a one-cycle pulse after a write of 1.

### Page policy decode

### Figure 4.4: gabbro_top_geared configuration decode on the Genesys2 board build: page-policy override, tRTW floor, DFI phase clamp

![gabbro_top_geared configuration decode on the Genesys2 board build: page-policy override, tRTW floor, DFI phase clamp](../assets/graphviz/24_gabbro_top_cfg_glue.png)

**Source:** [24_gabbro_top_cfg_glue.dot](../assets/graphviz/24_gabbro_top_cfg_glue.dot)

This figure covers this section and the next two, "The tRTW floor" and "The phase clamp": the three pieces of logic the top places between the CSR block's stored fields and the core's configuration ports. One column each, all combinational; the fields at the top are flops inside `u_csr` and the ports at the bar are levels the core's own registers read. Every other configuration field passes from `hwif_out` to the core unchanged (Table 4.12) and is not drawn.

`REFRESH_TUNING.page_policy_or` 1 selects `PAGE_POLICY_OPEN`, 2 selects
`PAGE_POLICY_CLOSE`, and any other value selects the build default
`PAGE_POLICY_BUILD_DEFAULT`, which is `PAGE_POLICY_OPEN` (`:605-612`).

### The tRTW floor

The top raises the programmed tRTW to a floor so that a read's data has
left the DQ bus before a write's data starts (`:614-633`):

- `RD_EN_CYC_TOP` is one read's DQ occupancy in DFI cycles, 1 on the
  Genesys2 geometry (Table 4.3). It uses the same derivation as the core's
  `RD_EN_CYC_CORE`, counting DFI phases per burst, not device beats
  (`:238-246`);
- `w_t_rtw_floor_raw = t_rddata_en + RD_EN_CYC_TOP`, computed in 9 bits
  (`:623`);
- the floor is `w_t_rtw_floor_raw - t_phy_wrlat`, clamped to 0 when
  `t_phy_wrlat` is at or above the raw value and to 255 when the difference
  exceeds 255 (`:624-629`);
- `t_rtw_i = max(TIMINGS_RTP_RTW.tRTW, floor)` (`:630-632`).

With the register reset values `t_rddata_en` 6 and `t_phy_wrlat` 1
(`perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:255-256`) the
floor is 6 + 1 - 1 = 6 controller cycles. The floor applies only to the CSR
path: under `FIXED_TIMINGS` 1 the core ignores `t_rtw_i` and uses `T_RTW`
(`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:423`).

### The phase clamp

`DFI_PHASE.rd_phase`, `wr_phase` and `row_phase` are 2-bit fields
(`perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:216,218,229`).
The top widens each to 3 bits, clamps it to `PHMAX = DFI_RATE - 1`, and
truncates to the core's `PHW` bits (`:641-651`). A build at a `DFI_RATE`
below 4 therefore takes an out-of-range value as its last phase and never
wraps it to a lower phase (`:635-640`). At `DFI_RATE` 4 the clamp passes
every value through unchanged.

### Core status to the CSR

`hwif_in` is cleared to zero and then the live fields are assigned
(`:509-583`).

| CSR field(s) | Source |
|---|---|
| `STATUS.init_done` | `init_done_o` (`:511`) |
| `TIMINGS_CL_CWL_WR.CL`, `.CWL`, `.bl_dec` | the mode-register shadow's decode `cl_o`, `cwl_o`, `bl_o`, the first two zero-extended to 8 bits (`:513-515`, `:775-777`) |
| `ZQ_STATUS.zqcs_total`, `.zq_busy`, `.zq_overdue` | `zq_total_o`, `zq_busy_o`, `zq_overdue_o` (`:517-519`) |
| `ZQ_OBS_INTERVAL.zq_interval_cnt` | `zq_interval_cnt_o` (`:520`) |
| `WRLVL_STATUS0.wrlvl_attempts`, `.wrlvl_flips` | `wrlvl_attempts_o`, `wrlvl_flips_o` (`:522-523`) |
| `WRLVL_STATUS1.wrlvl_result`, `.wrlvl_result_valid`, `.wrlvl_timeout`, `.wrlvl_ever_done`, `.wrlvl_state` | the write-leveling status outputs of the same names (`:524-528`) |
| `WRLVL_STATUS1.mr_wr`, `.wrlvl_en` | the mode-register shadow's `mr_wr_o` (write recovery) and `wrlvl_en_o` (MR1 bit 7) (`:529-530`, `:778-779`) |
| `REF_STATUS.ref_pending`, `.drain_remaining`, `.pullin_credit`, `.refi_cnt` | `ref_pending_o`, `obs_ref_drain_remaining_o`, `obs_ref_pullin_credit_o`, `obs_ref_refi_cnt_o` (`:532-535`) |
| `REF_STATS_REF`, `REF_STATS_POSTPONE`, `REF_STATS_PULLIN` | `obs_ref_grants_total_o`, `obs_ref_postpone_events_o`, `obs_ref_pullin_events_o` (`:536-538`) |
| `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE` | `stat_wr_merge_o`, `stat_rd_merge_o`; always 0, the core ties both (`:540-541`; `gabbro_core.sv:786-787`) |
| `PERF_INFO.built` | constant `GABBRO_PERF_CNT` (`:543`) |
| `PERF_CYCLES_LO/HI`, `PERF_CMD_{RD, RDA, WR, WRA, ACT, PRE}`, `PERF_ROW_{HIT, EMPTY, CONFLICT}`, `PERF_AR_STALL`, `PERF_RDQ_OCC_SUM_LO/HI`, `PERF_RDQ_OCC_MAX`, `PERF_RD_LAT_SUM_LO/HI`, `PERF_RD_LAT_CNT` | `perf_stat_o`; the three 48-bit counters are split 32 / 16 (`:544-561`); all 0 at `GABBRO_PERF_CNT` 0 |
| `PERF_AGE_RET`, `PERF_AGE_RET_OOO`, `PERF_AGE_RET_TIE`, `PERF_AGE_CYC_ANY0`, `PERF_AGE_CYC_MULTI0`, `PERF_AGE_HEADS0_MAX`, `PERF_AGE_RET_NONE0`, `PERF_AGE_RET_H2_0`, `PERF_AGE_CYC_H2_0` | `perf_age_stat_o`, the pool-age counters (`:562-570`); all 0 at `GABBRO_PERF_CNT` 0 |
| `PERF_QDEPTH_WR_MAX`, `PERF_QDEPTH_RD_MAX`, `PERF_QDEPTH_WR_OVER`, `PERF_QDEPTH_RD_OVER` | `perf_age_stat_o` fields `wq_depth_max`, `rq_depth_max`, `wq_over`, `rq_over`, the bank-queue-depth counters (`:571-574`); all 0 at `GABBRO_PERF_CNT` 0 |
| `MON_ERR_STATUS.REC_COUNT`, `.DROPPED`; `MON_RD_STATS.ERRORS`, `.COMPLETIONS`; `MON_WR_STATS.ERRORS`, `.COMPLETIONS`; `MON_CORE_STATS.ERRORS` | `mon_stat_o` (`:576-582`) |

: Table 4.13: Core status into the CSR block

Three read-only fields are constants of the register block itself and are
not driven by the top: `DFI_PHASE.gear_ratio` (2),
`PHY_TIMING.memtype` (0) and `SCHED_WR_WM.wr_batch_max` (255)
(`perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:220,257,527`).
See the open questions.

## The `gabbro_core` instance

`u_core` is the only core instance (`:656-910`). Table 4.14 lists every
parameter it receives.

| Core parameter | Value passed | Genesys2 board value |
|---|---|---|
| `AXI_ID_WIDTH` | `IW` | 8 |
| `AXI_ADDR_WIDTH` | `AW` | 32 |
| `UW` | `AXI_USER_WIDTH` | 8 |
| `NUM_RANKS`, `NUM_CS`, `NUM_BANKS` | same name | 1, 1, 8 |
| `ROW_WIDTH`, `COL_WIDTH` | same name | 15, 10 |
| `DFI_RATE` | same name | 4 |
| `DRAM_BEAT_WIDTH`, `DRAM_DEVICE_WIDTH`, `DRAM_BL` | same name | 64, 32, 8 |
| `NUM_ENTRIES` | same name | 16 |
| `RD_RET_DEPTH`, `CMD_DELAY`, `AGE_WIDTH` | same name | 32, 0, 16 |
| `STORE_BACKEND`, `DUAL_ISSUE`, `BANK_FIFO_DEPTH`, `HEAD2_EN` | same name | 1, 1, 0, 1 |
| `DFI_CDC_EN` | same name | 0 |
| `HAS_SNARF`, `INTAKE_FIFO_DEPTH`, `AXI_SKID_DEPTH`, `SHARED_ADDR_MAP` | same name | 0, 0, 2, 0 |
| `HAS_PAGE_POLICY`, `BANK_CAP_MIXED`, `HAS_AGE`, `PP_TIMEOUT_CLOSE` | same name | 1, 6, 1, 1 |
| `BANK_TW`, `BANK_EVT_REG` | same name | 5, 1 |
| `STORE_MERGE_EN`, `NARROW_EN` | same name | 0, 1 |
| `GABBRO_PERF_CNT`, `HAS_MON` | same name | 1 (board Makefile), 0 |
| `MON_ACLK_MHZ`, `MON_UNIT_ID`, `MON_AGENT_RD/WR/CORE` | same name | 100, `8'h20`, `16'h0010/11/12` |
| `DFI_CMD_FIFO_DEPTH`, `DFI_WD_FIFO_DEPTH`, `DFI_RD_FIFO_DEPTH` | same name | 4, 16, 4 |
| `FIXED_TIMINGS`, `T_RCD` .. `T_RFC` | same name | 0, Table 4.2 defaults |

: Table 4.14: Parameters passed to `gabbro_core` (`:656-703`)

The core's `DW` (`DRAM_BEAT_WIDTH * DFI_RATE`,
`perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:180-181`)
equals the top's `DW` by construction. The core-side AXI4 nets `c_*`
connect to the core's `s_axi_*` slave (`:840-884`), the DFI pins pass
straight through (`:885-909`), and the Ocelus master and `mon_irq_o`
connect port to port (`:826-839`).

## Open questions and stale comments

- **Constant read-only fields do not follow the build parameters.**
  `DFI_PHASE.gear_ratio` is a register-block constant 2 and
  `SCHED_WR_WM.wr_batch_max` a constant 255
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:220,527`),
  while the values the core actually receives are the top parameters
  `GEAR_RATIO` and `DIR_BATCH_MAX` (`:719`, `:790`). The top's comment says
  `SCHED_WR_WM.wr_batch_max` "reads the package value" (`:29-30`, `:718`).
  A build that overrides `DFI_RATE` or `DIR_BATCH_MAX` would read back a
  value that differs from what the core runs with. granite's top drives
  its `gear_ratio` field from the parameter; gabbro's does not. No build in
  the repo overrides either parameter.
- **`dfi_reset_n_o` and `dfi_cke_o` are `aclk`-domain levels on the DFI
  bus** (`:201-202`;
  `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:42-46`).
  The top's default is a split-clock build (`DFI_CDC_EN` 1, `:74`), and in
  that build neither signal is synchronized to `dfi_clk`. The core's header
  leaves this to the integrator ("quasi-static levels"). The board has one
  clock, so the case is not exercised.
- **The top default builds the width converters, the board does not.**
  `HOST_AXI_DATA_WIDTH` defaults to 128 against `DW` 256 (`:48`), so the
  default configuration differs structurally from the only board build
  (256, direct). Whether 128 is a deliberate default is not stated beyond
  "half the Genesys2 DFI word" (`:26`).
- **Stale section comment.** The comment "store combining telemetry"
  (`:817`) heads the performance-counter ports (`:818-822`); the store
  combining outputs are the two lines after them (`:823-824`).
- **No top parameter for `LANE_AGED`, `PRE_COURTESY_AGED`,
  `FAST_REARM_SPAN` or `SCHED_CORE`.** They can be changed only by editing
  the core's defaults or instantiating `gabbro_core` directly. For the two
  pool-age knobs this matches the ported intent (both 0), but the top's
  `HAS_AGE` comment (`:82`) does not mention that the two companion knobs
  are not reachable.
- **Reset values of the PHY alignment fields are placeholders.** The top
  wires `DFI_PHASE.rd_phase` / `wr_phase` and `PHY_TIMING.t_phy_wrlat` /
  `t_rddata_en` straight to the core, and the register source states their
  resets are placeholders, not derived for the Genesys2 PHY
  (`perf-efficient-ip/gabbro-ddr3-lpddr3/regs/gabbro_csr.rdl:207-210,237-242`).
  The host must program them before traffic; the tRTW floor follows
  whatever is programmed.

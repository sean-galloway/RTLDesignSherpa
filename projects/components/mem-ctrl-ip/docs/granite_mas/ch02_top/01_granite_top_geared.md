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

# The Top, `granite_top_geared`

`granite_top_geared` wraps the controller core with the register block and,
when the host width differs from the core width, a pair of AXI4 width
converters. Line numbers in this chapter are of commit ae51a748f with the
fixes of 2026-12-27, the scheduler settings file of 2026-12-28 and the scheduler
convergence of 2026-12-28 (memory-controllers MC-063) applied; a bare
`:NNN` is a line of
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv`.

## Block diagram

### Figure 4.1: granite_top_geared on the Nexys A7 board SKU

![granite_top_geared on the Nexys A7 board SKU](../assets/graphviz/21_granite_top_geared.png)

**Source:** [21_granite_top_geared.dot](../assets/graphviz/21_granite_top_geared.dot)

The figure has five columns, one per port group: the Ocelus packet writer,
the register port, the host write channels, the host read channels, and the
clocks, resets and pins. The register column runs from the CPU interface
through the CSR block and the combinational config decode into the core. The
core's status returns up the left column, through the combinational status
assembly into the CSR block's read-only fields (`hwif_in`). The two small
dashed boxes name what the two return lanes carry: the status nets, and, at
the left edge, the Ocelus packets, which go from the core straight to the
top's pins. The two host columns pass
through the width converters, which are dashed because the board does not
build them: at host width 64 equal to the core width 64 the `g_direct`
branch wires the host port to the core.

The only registers in the top itself are the CSR block's field flops (and
the converters' skids when they are built). The host AXI4 ports are
therefore combinational into the core on the board and are first flopped at
the axi4-plane's skids. The clocks and resets are used as given: the top
holds no reset synchronizer, and the DFI pin bus comes straight from the
core.

## Purpose

`granite_top_geared` is the integration top of the granite controller. It
holds three things and nothing else
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:7-22`):

- an optional pair of AXI4 data-width converters between a host AXI4 slave
  of free width (`HOST_AXI_DATA_WIDTH`) and the core, which runs at its
  natural width `DW = DRAM_BEAT_WIDTH * DFI_RATE`
  (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:94`);
- the PeakRDL-generated register block `granite_csr`, with the glue that
  turns its fields into the core's configuration ports and returns the
  core's status into its read-only fields
  (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:364-513`);
- the controller core `granite_core`
  (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:516-742`),
  described in [Chapter 5](../ch03_core/01_granite_core.md).

The top has one clock domain of its own, `aclk`. The CSR block and both
converters run on `aclk` with reset `aresetn`
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:258-259,317-318,462-463`).
`dfi_clk` / `dfi_rstn` pass straight to the core
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:568-569`).
The top drives no DFI CKE, `dram_clk_disable`, `ctrlupd` or `phyupd`
signal; the board macro ties those
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_macro.sv:667-671`,
repo-relative).

## Parameters

The top's parameters mirror the core's and are passed through unchanged,
with four exceptions: `HOST_AXI_DATA_WIDTH` and `CSR_ADDR_W` are the top's
own, `DIR_BATCH_MAX` becomes a constant on a core port rather than a core
parameter, and `GEAR_RATIO` becomes a constant on `gear_i`. The full meaning
of every pass-through parameter is in
[Chapter 5, "Parameters"](../ch03_core/01_granite_core.md). The table below
lists each parameter's top default and what the Nexys A7 board build passes
(traced in [Chapter 16](../ch09_configuration/01_builds.md)).

| Parameter | Top default | Board build (1:2, default) | Where it goes |
|---|---|---|---|
| `HOST_AXI_DATA_WIDTH` | 128 | 64 | converter slave width or direct (`:33`) |
| `AXI_USER_WIDTH` | 8 | 8 (not overridden) | core `UW` (`:34`, `:519`) |
| `AXI_ID_WIDTH` | 8 | 8 | core (`:37`) |
| `AXI_ADDR_WIDTH` | 32 | 32 | core (`:38`) |
| `NUM_RANKS` | 1 | 1 | core (`:39`) |
| `NUM_BANKS` | 8 | 8 | core (`:40`) |
| `ROW_WIDTH` | 14 | 13 | core (`:41`) |
| `COL_WIDTH` | 10 | 10 | core (`:42`) |
| `DFI_RATE` | 2 | 2 | core (`:43`) |
| `DRAM_BEAT_WIDTH` | 64 | 32 | core (`:44`) |
| `DRAM_DEVICE_WIDTH` | `DRAM_BEAT_WIDTH` | 16 | core (`:45`) |
| `DRAM_BL` | 8 | 4 | core, and the tRTW floor (`:46`, `:497`) |
| `NUM_ENTRIES` | `CFG_NUM_ENTRIES` (8; 16 until 2026-12-29 (memory-controllers MC-065)) | 8 | core (`:47`) |
| `HAS_LPDDR2` | 1 | 0 | core (`:48`) |
| `DFI_CDC_EN` | 1 | 0 | core (`:49`) |
| `HAS_SNARF` | 0 | 0 | core (`:51`); must be 0: the core stops elaboration at 1 (`granite_core.sv:487-489`) |
| `INTAKE_FIFO_DEPTH` | 0 | 0 | core (`:52`); the core no longer connects it to any block (`granite_core.sv:87` is its only use) |
| `AXI_SKID_DEPTH` | 2 | 2 | core (`:53`) |
| `SHARED_ADDR_MAP` | 0 | 0 | core (`:54`); must be 0: the core stops elaboration at 1 (`granite_core.sv:487-489`) |
| `HAS_PAGE_POLICY` | `CFG_HAS_PAGE_POLICY` (1) | 1 | core (`:56`) |
| `BANK_CAP_MIXED` | 6 | 6 | core (`:57`) |
| `HAS_AGE` | 1 | 1 | core (`:58`); store pool age, memory-controllers MC-058 |
| `PP_TIMEOUT_CLOSE` | `CFG_PP_TIMEOUT_CLOSE` (1) | 1 | core (`:59`) |
| `BANK_TW` | `CFG_BANK_TW` (5) | 5 | core (`:60`) |
| `BANK_EVT_REG` | `CFG_BANK_EVT_REG` (1) | 1 (not overridden) | core (`:61`) |
| `STORE_MERGE_EN` | 0 | 0 | core (`:62`); must be 0: the core stops elaboration at 1 (`granite_core.sv:487-489`) |
| `NARROW_EN` | 0 | 0 | core (`:63`) |
| `GRANITE_PERF_CNT` | 0 | 0 | core; also `PERF_INFO.built` (`:65`, `:415`) |
| `HAS_MON` | 0 | 0 | core (`:67`) |
| `MON_ACLK_MHZ` | 100 | 75 (100 at the 100 MHz point) | core (`:68`) |
| `MON_UNIT_ID` | `8'h20` | `8'h20` (not overridden) | core (`:69`) |
| `MON_AGENT_RD` / `_WR` / `_CORE` | `16'h0010` / `16'h0011` / `16'h0012` | same (not overridden) | core (`:70-72`) |
| `DFI_CMD_FIFO_DEPTH` | 4 | 4 | core (`:73`) |
| `DFI_WD_FIFO_DEPTH` | 16 | 16 | core (`:74`) |
| `DFI_RD_FIFO_DEPTH` | 4 | 4 | core (`:75-76`) |
| `STORE_BACKEND` | 1 | 1 | core (`:77`) |
| `STORE_QUEUES` | 0 | 0 | core `STORE_QUEUES`, the store's `NUM_QUEUES`: 0 = one queue per bank (`:78`) |
| `DUAL_ISSUE` | `CFG_DUAL_ISSUE` (1) | 1 | core (`:79`) |
| `DIR_BATCH_MAX` | `GRANITE_DIR_BATCH_MAX` (255) | 255 | core port `sched_wr_batch_max_i` (`:80`, `:582`) |
| `BANK_FIFO_DEPTH` | 0 | 0 | core (`:81`) |
| `HEAD2_EN` | 1 | 1 | core (`:82`) |
| `FIXED_TIMINGS` | 0 | 1 (`GRANITE_FIXED_TIMINGS=0` builds the registers) | core |
| `T_RCD` .. `T_RP_AP_WR` (14) | 2, 2, 4, 5, 3, 1, 4, 1, 3, 21, 1, 10, 1, 2 | derived for the build clock by `build-perf/host/granite_fixed_timings.py` | core |
| `RD_RET_DEPTH` | 32 | 64 | core (`:89`) |
| `CMD_DELAY` | 0 | 0 (not overridden) | core (`:90`) |
| `AGE_WIDTH` | 16 | 16 (not overridden) | core (`:91`) |
| `CSR_ADDR_W` | 12 | 12 | `s_cpuif_addr` width (`:107`) |
| `GEAR_RATIO` | `$clog2(DFI_RATE)`, 0 at `DFI_RATE` 1 | 1 | core `gear_i`, `DFI_PHASE.gear_ratio` (`:115`, `:405`, `:635`) |

: Table 4.1: `granite_top_geared` parameters, defaults and board values

The six scheduler defaults in Table 4.1 (`NUM_ENTRIES`, `HAS_PAGE_POLICY`, `PP_TIMEOUT_CLOSE`, `BANK_TW`, `BANK_EVT_REG`, `DUAL_ISSUE`) are not literals in the top. They come from granite's scheduler settings file, `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_sched_cfg.svh`, which is included at the head of the parameter lists of `granite_core` (`granite_core.sv:31-32`) and `granite_top_geared` (`granite_top_geared.sv:30-31`). It declares 57 `CFG_*` constants (29 before memory-controllers MC-063), the same names in the same order as every other controller's file. It is the perf-efficient class reference: gabbro's and diorite's files are compared against it, and `common-ip/dv/tests/macro/test_mc_sched_cfg_alignment.py` holds that a differing value carries a `DRIFT` comment and that the scheduler register resets equal the file's values; granite, the reference, has no drift. Who sets what across the controllers is in the shared scheduler chapter, section ["Which controller sets what"](../../shared_mas/ch_scheduler_plane/01_scheduler_plane.md) (Tables 8.2a to 8.2e of the common-ip MAS).

Line numbers in Table 4.1 are in
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv`. The
`T_*` order is `T_RCD, T_RP, T_RAS, T_RC, T_WR, T_RTP, T_FAW, T_RRD, T_WTR,
T_RTW, T_CCD, T_RFC, T_RP_AP_RD, T_RP_AP_WR`. The derived bus widths `DW`, `CSW = DW/8`,
`HSW = HOST_AXI_DATA_WIDTH/8`, `DFI_DATA_WIDTH = DW`, `DFI_STRB_WIDTH = DW/8`,
`DFI_EN_WIDTH = DFI_VALID_WIDTH = DFI_RATE`, `DFI_ADDR_BUS_W = ROW_WIDTH *
DFI_RATE`, `DFI_BANK_BUS_W = $clog2(NUM_BANKS) * DFI_RATE`,
`DFI_CTRL_BUS_W = DFI_RATE`, `DFI_CS_BUS_W = NUM_RANKS * DFI_RATE` and
`PHW = $clog2(DFI_RATE)` (1 at `DFI_RATE` 1) are at
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:94-108`.
At the board's 1:2 build they evaluate to `DW` 64, DFI address 26 bits,
bank 6, control and chip select 2 each, `PHW` 1.

## Ports

### Clocks, reset and status

| Port | Dir | Width | Description |
|---|---|---|---|
| `aclk` | in | 1 | Controller clock: CSR, converters, every core plane but the DFI pin side |
| `aresetn` | in | 1 | Active-low reset for `aclk`; the CSR block sees `~aresetn` (`:463`) |
| `dfi_clk` | in | 1 | DFI clock, to the core only; tied to `aclk` on the board |
| `dfi_rstn` | in | 1 | Active-low reset for `dfi_clk` |
| `init_done_o` | out | 1 | Init plane done; also `STATUS.init_done` (`:404`) |
| `refi_reload_i` | in | 1 | One-cycle `aclk` pulse: reload the tREFI countdown (memory-controllers MC-025). Tie 0 in a product (`:135-140`) |
| `mon_irq_o` | out | 1 | One pulse per Ocelus error record landed (`:143`) |

: Table 4.2: Clock, reset and status ports

Line numbers: `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:117-143`.

### Register interface (PeakRDL cpuif)

The CSR port is the PeakRDL "passthrough" CPU interface, not APB or
AXI-Lite (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:119-131`).
A bus shim outside the top converts to it; on the board that is
`apb4_to_peakrdl`
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_macro.sv:641-665`,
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

: Table 4.3: PeakRDL CPU interface ports

### Ocelus packet writer (AXI4-Lite master)

The `m_axil_mon_*` master writes Ocelus packets to memory when `HAS_MON` is
1; at `HAS_MON` 0 it idles
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:142-154`).
It has no AR or R channel.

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

: Table 4.4: Ocelus AXI4-Lite master ports

### Host AXI4 slave

A full AXI4 slave at `HOST_AXI_DATA_WIDTH`
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:155-180`).
`IW = AXI_ID_WIDTH`, `AW = AXI_ADDR_WIDTH`, `UW = AXI_USER_WIDTH`,
`HDW = HOST_AXI_DATA_WIDTH`, `HSW = HDW/8`.

| Channel | Signals (width) |
|---|---|
| AW | `awid` (IW), `awaddr` (AW), `awlen` (8), `awsize` (3), `awburst` (2), `awlock` (1), `awcache` (4), `awprot` (3), `awqos` (4), `awregion` (4), `awuser` (UW), `awvalid`, `awready` |
| W | `wdata` (HDW), `wstrb` (HSW), `wlast`, `wuser` (UW), `wvalid`, `wready` |
| B | `bid` (IW), `bresp` (2), `buser` (UW), `bvalid`, `bready` |
| AR | `arid` (IW), `araddr` (AW), `arlen` (8), `arsize` (3), `arburst` (2), `arlock` (1), `arcache` (4), `arprot` (3), `arqos` (4), `arregion` (4), `aruser` (UW), `arvalid`, `arready` |
| R | `rid` (IW), `rdata` (HDW), `rresp` (2), `rlast`, `ruser` (UW), `rvalid`, `rready` |

: Table 4.5: Host AXI4 slave ports (all prefixed `s_axi_`)

### DFI 2.1 pin bus

The DFI bus passes straight from the core
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:182-194`, `:727-741`).
Widths are per Table 4.1's derived widths; the board values are for the 1:2
build.

| Port | Dir | Width | Board width |
|---|---|---|---|
| `dfi_address_o` | out | `ROW_WIDTH * DFI_RATE` | 26 |
| `dfi_bank_o` | out | `$clog2(NUM_BANKS) * DFI_RATE` | 6 |
| `dfi_cas_n_o`, `dfi_ras_n_o`, `dfi_we_n_o` | out | `DFI_RATE` each | 2 |
| `dfi_cs_n_o`, `dfi_odt_o` | out | `NUM_RANKS * DFI_RATE` each | 2 |
| `dfi_wrdata_o` | out | `DW` | 64 |
| `dfi_wrdata_en_o` | out | `DFI_RATE` | 2 |
| `dfi_wrdata_mask_o` | out | `DW/8` | 8 |
| `dfi_rddata_en_o` | out | `DFI_RATE` | 2 |
| `dfi_rddata_i` | in | `DW` | 64 |
| `dfi_rddata_valid_i` | in | `DFI_RATE` | 2 |
| `dfi_init_start_o` | out | 1 | 1 |
| `dfi_init_complete_i` | in | 1 | 1 |

: Table 4.6: DFI 2.1 pin-bus ports

## AXI data-width gearing

### The width rule

An `initial` assertion requires the host width and `DW` to differ by a
power-of-two ratio in either direction, and stops elaboration with
`$fatal` otherwise
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:201-208`).

### When the converters are built

| Condition | Generate block | What is built |
|---|---|---|
| `HOST_AXI_DATA_WIDTH == DW` | `g_direct` | No converter. Every host AXI signal is assigned to the matching core-side `c_*` net (`:232-249`) |
| `HOST_AXI_DATA_WIDTH != DW` | `g_conv` | `u_wr_conv` (`axi4_dwidth_converter_wr`) on AW/W/B and `u_rd_conv` (`axi4_dwidth_converter_rd`) on AR/R (`:250-360`) |

: Table 4.7: Converter generate selection

Every Nexys A7 board build takes `g_direct`: the 1:2 build has a 64-bit host
port and `DW = 32 * 2 = 64`; the 1:4 builds have a 128-bit host port and
`DW = 32 * 4 = 128`
(`projects/fpga-systems/NexysA7/mem-ctrl-ip-ddr2/targets/granite/rtl/granite_char_top.sv:209-229`,
repo-relative).
The converters are therefore not in the board netlist. The top's own
defaults (`HOST_AXI_DATA_WIDTH` 128, `DW = 64 * 2 = 128`) also take
`g_direct`. The converters are built only when an integrator sets a host
width different from `DW`.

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

: Table 4.8: AXI data-width converter parameters

Sources: `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:252-256,310-314`;
converter defaults at
`projects/components/utility-ip/converters/rtl/axi4_dwidth_converter_wr.sv:43-52`
and `projects/components/utility-ip/converters/rtl/axi4_dwidth_converter_rd.sv:58-75`
(repo-relative). `RASM_DEPTH` and `RASM_MAX_OUTSTANDING` on the read
converter are unused, kept only for elaboration compatibility
(`projects/components/utility-ip/converters/rtl/axi4_dwidth_converter_rd.sv:68-71`).
The converters themselves are documented with the converters component,
not in the common MAS.

## The CSR block

### Figure 4.2: CSR glue of granite_top_geared, config decode down and status assembly back

![CSR glue of granite_top_geared, config decode down and status assembly back](../assets/graphviz/22_granite_top_csr_glue.png)

**Source:** [22_granite_top_csr_glue.dot](../assets/graphviz/22_granite_top_csr_glue.dot)

The CSR block spans the top of the figure; each edge below it is a group of
`hwif_out` fields. Most fields are wired straight to a core port. Three
groups pass through combinational decode first: the memory type pick, the
page policy decode and the tRTW floor; the monitor fields are packed into
one struct that is used only at `HAS_MON` 1. The left column is the return:
core status is assembled combinationally into `hwif_in`. Nothing in this
glue is registered; the only flops are the CSR fields above it and the
planes inside the core below it.

### Instance

`u_csr` is `granite_csr`, generated by PeakRDL from
`perf-efficient-ip/granite-ddr2-lpddr2/regs/granite_csr.rdl` into
`perf-efficient-ip/granite-ddr2-lpddr2/regs/generated/rtl/granite_csr.sv`
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/filelists/top/granite_csr.f:2-3`).
It is clocked by `aclk`, reset by `~aresetn`, and exchanges `hwif_in` /
`hwif_out` structs of type `granite_csr_pkg::granite_csr__in_t` /
`__out_t` with the glue
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:364-365,461-478`).
The full register map is [Chapter 15](../ch08_registers/01_csr_map.md).

### CSR fields to the core, by group

All configuration is read from `hwif_out` by field name and wired
combinationally to a core input
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:570-669`).

| Group | Registers | Core inputs |
|---|---|---|
| Memory type | `PHY_TIMING.memtype` (0 = DDR2, 1 = LPDDR2, `:484-485`) | `memtype_i` |
| Page policy | `REFRESH_TUNING.page_policy_or` (see "Page policy decode" below), `PAGE_POLICY_CFG.policy_mode`, `PAGE_TIMEOUT_CFG.tr_init` | `page_policy_i`, `page_mode_i`, `page_tr_init_i` |
| Scheduler | `SCHED_POLICY.{order_mode, row_sel, col_sel, access_pref, dir_mode, prio_sub, qos_en, age_thresh, dual_issue, fast_rd_release, fast_rearm_span}`, `SCHED_WR_WM.{wr_high_wm, wr_low_wm}`, `SCHED_DIR_RP.{wr_starve, wr_burst}` | `sched_*_i`, `dual_issue_en_i`, `fast_rd_en_i`, `fast_rearm_span_i` (`:630-632`; the last two are new with MC-063) |
| Direction batch cap | none: the constant `DIR_BATCH_MAX` (`:582`) | `sched_wr_batch_max_i` |
| Address map | `ADDR_MAP.{bank_lsb, hash_en, hash_seed}` | `bank_lsb_i`, `hash_en_i`, `hash_seed_i` |
| JEDEC timings | `TIMINGS_RC_RCD_RP_RAS`, `TIMINGS_RP_AP`, `TIMINGS_CL_CWL_WR.tWR`, `TIMINGS_RTP_RTW.tRTP`, `TIMINGS_RRD_FAW_WTR_CCD`, `TIMINGS_RFC_REFI` | `t_rcd_i` .. `t_rfc_i` |
| tRTW | `TIMINGS_RTP_RTW.tRTW` through the floor (see "The tRTW floor" below) | `t_rtw_i` |
| Refresh | `PHY_TIMING.refresh_burst`; per-bank refresh windows tied `'0` (`:612-613`) | `refresh_burst_i`, `ref_trefi_pb_i`, `ref_trfc_pb_i` |
| Init | `INIT_TIMING0.{t_init_wait, t_dll_wait}`, `INIT_TIMING1.{t_mrd_wait, t_rp_wait, t_rfc_wait}`, `MR0`..`MR3`, `LP_MR1_OP`..`LP_MR3_OP`, `CTRL.init_force_restart` | `t_*_wait_i`, `mr*_i`, `lp_mr*_op_i`, `init_restart_i` |
| DFI phase and PHY | `DFI_PHASE.{rd_phase, wr_phase, row_phase}` (low `PHW` bits), `DFI_PHASE.bl`, `PHY_TIMING.{t_phy_wrlat, t_rddata_en}`; `gear_i` = constant `GEAR_RATIO` (`:635`) | `rd_phase_i`, `wr_phase_i`, `row_phase_i`, `bl_i`, `t_phy_wrlat_i`, `t_rddata_en_i`, `gear_i` |
| Training (LPDDR2) | `CAL_CTRL.{zq_en, zq_defer_en, zq_overdue_max, cal_start, cal_abort}`, `CAL_ZQ_INTERVAL`, `CAL_ZQ_TIMING.{t_zqcs, t_zqcl}`, `CAL_TRAIN_TIMING.{t_mrr, t_readout}` | `zq_*_i`, `t_zqc*_i`, `cal_start_i`, `cal_abort_i`, `t_mrr_i`, `t_readout_i` |
| Performance counters | `PERF_CTRL.snap`, `PERF_QDEPTH_CFG.{wr_thresh, rd_thresh}` (`:662-664`) | `perf_snap_i`, `perf_qd_wr_thresh_i`, `perf_qd_rd_thresh_i` |
| Ocelus | `MON_CTRL`, `MON_CORE_EV`, `MON_LATENCY_THRESH`, `MON_ROUTE`, `MON_BASE_ADDR`, `MON_LIMIT_ADDR`, `MON_WATERMARK`, `MON_ERR_BASE_ADDR`, `MON_ERR_LIMIT_ADDR`, packed into `w_mon_cfg` (`:378-399`) | `mon_cfg_i` |

: Table 4.9: CSR-to-core wiring by group

`CAL_CTRL.cal_start` and `cal_abort` are single-pulse fields: the field
value is a one-cycle pulse after a write of 1
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:647-651`).
The core outputs `cl_o`, `cwl_o` and `bl_o` are left open
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:637-639`).

### Page policy decode

`REFRESH_TUNING.page_policy_or` 1 selects `PAGE_POLICY_OPEN`, 2 selects
`PAGE_POLICY_CLOSE`, any other value the build default
`PAGE_POLICY_BUILD_DEFAULT`, which is `PAGE_POLICY_OPEN`
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:487-494`).

### The tRTW floor

The top raises the programmed tRTW to a floor so that a read's data has left
the DQ bus before a write's data starts (pumice BUG-014)
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:496-513`):

- `RD_EN_CYC_TOP = ceil(DRAM_BL / DFI_RATE)` (2 on the 1:2 board build);
- `w_t_rtw_floor_raw = t_rddata_en + RD_EN_CYC_TOP`, a 9-bit sum (`:500`,
  `:503`);
- `w_t_rtw_floor = w_t_rtw_floor_raw - t_phy_wrlat`, clamped to 0 through 255:
  0 when `t_phy_wrlat` is equal to or larger than the sum, 255 when the
  difference is above 255, the difference otherwise (`:504-509`);
- `t_rtw_i = max(TIMINGS_RTP_RTW.tRTW, w_t_rtw_floor)` (`:511-513`).

So a `t_phy_wrlat` above the read window leaves the programmed tRTW in
force; it does not lengthen the read-to-write gap. gabbro's top forms its
floor the same way.

The floor applies only to the CSR path. Under `FIXED_TIMINGS` = 1 the core
ignores `t_rtw_i` and uses `T_RTW`
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:604`;
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:339`).

### Core status to the CSR

`hwif_in` is cleared to zero and then the live fields are assigned
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:401-459`).
Any field not listed reads 0; that covers the command-history, stall and
page statistics that the granite core does not export
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:16-18,458`).

| CSR field(s) | Source |
|---|---|
| `STATUS.init_done` | `init_done_o` |
| `DFI_PHASE.gear_ratio` | constant `GEAR_RATIO` (read-only, build-driven) |
| `CAL_STATUS.{zq_busy, cal_busy, cal_done, cal_err, zq_overdue, zqcs_total}` | training plane status (`:406-411`); `cal_busy` is the core's `cal_busy_o` (`:656`), high while a DQ calibration runs |
| `CAL_MRR32_DATA[b]`, `CAL_MRR40_DATA[b]`, `b < DW/32` | `mrr32_data_o`, `mrr40_data_o` in 32-bit slices |
| `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE` | `stat_wr_merge_o`, `stat_rd_merge_o`; both are tied to 0 in the core (`granite_core.sv:697-698`): the single axi4-plane builds no combining, so the two registers always read 0 |
| `PERF_INFO.built` | constant `GRANITE_PERF_CNT` |
| `PERF_CYCLES_LO/HI`, `PERF_CMD_{RD, RDA, WR, WRA, ACT, PRE}`, `PERF_ROW_{HIT, EMPTY, CONFLICT}`, `PERF_AR_STALL`, `PERF_RDQ_OCC_SUM_LO/HI`, `PERF_RDQ_OCC_MAX`, `PERF_RD_LAT_SUM_LO/HI`, `PERF_RD_LAT_CNT` | `perf_stat_o` (all 0 at `GRANITE_PERF_CNT` 0) |
| `PERF_AGE_RET`, `PERF_AGE_RET_OOO`, `PERF_AGE_RET_TIE`, `PERF_AGE_CYC_ANY0`, `PERF_AGE_CYC_MULTI0`, `PERF_AGE_HEADS0_MAX`, `PERF_AGE_RET_NONE0`, `PERF_AGE_RET_H2_0`, `PERF_AGE_CYC_H2_0` | `perf_age_stat_o` (`:434-442`, `:666`; all 0 at `GRANITE_PERF_CNT` 0) |
| `PERF_QDEPTH_WR_MAX`, `PERF_QDEPTH_RD_MAX`, `PERF_QDEPTH_WR_OVER`, `PERF_QDEPTH_RD_OVER` | `perf_age_stat_o` queue-depth fields (`:443-446`; all 0 at `GRANITE_PERF_CNT` 0) |
| `MON_ERR_STATUS.{REC_COUNT, DROPPED}`, `MON_RD_STATS`, `MON_WR_STATS`, `MON_CORE_STATS.ERRORS` | `mon_stat_o` |

: Table 4.10: Core status into the CSR block

## The `granite_core` instance

`u_core` is the only core instance
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:516-742`).
Every parameter it receives is listed in Table 4.11 with the expression the
top passes. Parameters of `granite_core` that the top does not pass take the
core default: `FAST_REARM_SPAN` (`CFG_FAST_REARM_SPAN` = 1)
and every derived parameter
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:53,145-171`).
The pick core and the two age options of the row lane are not parameters of
`granite_core` since MC-063: the core binds them from the settings
`CFG_SCHED_CORE` (BANK_PICK), `CFG_LANE_AGED` (0) and `CFG_PRE_COURTESY_AGED`
(0), so the top cannot override them.
The core's `DW` (`DRAM_BEAT_WIDTH * DFI_RATE`,
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:154-155`)
equals the top's `DW` by construction.

| Core parameter | Value passed | Board value (1:2) |
|---|---|---|
| `AXI_ID_WIDTH` | `IW` | 8 |
| `AXI_ADDR_WIDTH` | `AW` | 32 |
| `UW` | `AXI_USER_WIDTH` | 8 |
| `NUM_RANKS`, `NUM_BANKS` | same name | 1, 8 |
| `ROW_WIDTH`, `COL_WIDTH` | same name | 13, 10 |
| `DFI_RATE` | same name | 2 |
| `DRAM_BEAT_WIDTH`, `DRAM_DEVICE_WIDTH`, `DRAM_BL` | same name | 32, 16, 4 |
| `NUM_ENTRIES` | same name | 8 |
| `RD_RET_DEPTH`, `CMD_DELAY`, `AGE_WIDTH` | same name | 64, 0, 16 |
| `HAS_LPDDR2`, `DFI_CDC_EN` | same name | 0, 0 |
| `HAS_SNARF`, `INTAKE_FIFO_DEPTH`, `AXI_SKID_DEPTH`, `SHARED_ADDR_MAP` | same name | 0, 0, 2, 0 (`HAS_SNARF` and `SHARED_ADDR_MAP` must be 0; `INTAKE_FIFO_DEPTH` is unused in the core) |
| `HAS_PAGE_POLICY`, `BANK_TW`, `BANK_EVT_REG` | same name | 1, 5, 1 |
| `STORE_MERGE_EN`, `NARROW_EN` | same name | 0, 0 (`STORE_MERGE_EN` must be 0) |
| `GRANITE_PERF_CNT`, `HAS_MON` | same name | 0, 0 |
| `MON_ACLK_MHZ`, `MON_UNIT_ID`, `MON_AGENT_RD/WR/CORE` | same name | 75, `8'h20`, `16'h0010/11/12` |
| `BANK_CAP_MIXED`, `HAS_AGE`, `PP_TIMEOUT_CLOSE` | same name | 6, 1, 1 |
| `DFI_CMD_FIFO_DEPTH`, `DFI_WD_FIFO_DEPTH`, `DFI_RD_FIFO_DEPTH` | same name | 4, 16, 4 |
| `STORE_BACKEND`, `DUAL_ISSUE`, `BANK_FIFO_DEPTH`, `HEAD2_EN` | same name | 1, 1, 0, 1 |
| `FIXED_TIMINGS`, `T_RCD` .. `T_RFC` | same name | 0, Table 4.1 defaults |

: Table 4.11: Parameters passed to `granite_core`

Source: `perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:517-564`.
The core-side AXI4 nets `c_*` connect to the core's `s_axi_*` slave, the DFI
pins pass straight through, and the Ocelus master and `mon_irq_o` connect
port to port
(`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv:671-741`).

## Open questions found in this file

These are suspected defects or stale statements in
`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_top_geared.sv`,
recorded here for a ruling; none is changed by this document.

- **`MON_ACLK_MHZ` default is 100, the granite clock constant is 75.** The
  top's default is 100 (`:68`) while `GRANITE_ACLK_MHZ` is 75
  (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv:147`).
  The board passes the right value explicitly; an integrator who relies on
  the default at 75 MHz gets Ocelus timeouts scaled for 100 MHz.
- **`STATUS.power_state` and `STATUS.init_step_dbg` are not driven.**
  `hwif_in` is cleared and only `STATUS.init_done` is assigned in the STATUS
  register (`:401-404`), so the two fields read 0 at all times.
- **No reset synchronizer.** `aresetn` and `dfi_rstn` go to the CSR block,
  the converters and the core as given (`:258-259`, `:317-318`, `:463`,
  `:566-569`). The integrator must supply resets whose release is
  synchronous to their clocks.
- **Stale comment.** The tRTW floor comment names another controller's top
  as its origin (`:496`); the header at `:16-18` and the comment at `:458`
  describe telemetry the core "does not export" without listing the
  `PERF_AGE_*` and `PERF_QDEPTH_*` fields that it now does (`:434-446`).

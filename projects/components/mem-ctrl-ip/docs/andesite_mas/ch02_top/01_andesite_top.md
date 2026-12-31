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


# The Tops: `andesite_top` and `andesite_top_geared`

andesite has two wrappers above the core, both added on 2026-12-29.
`andesite_top_geared` presents a host AXI4 port of any power-of-two width
and holds `andesite_top`. `andesite_top` holds the register block, the
register block's reset synchronizer and `andesite_core`. Neither wrapper is
on the request path with logic of its own, except the optional width
converters.

Both exist in simulation and lint only. `andesite_top` is the device under
test of three files of the top suite. `andesite_top_geared` has been linted
and has never been simulated (ISSUE-041; see "Open questions").

## `andesite_top_geared`

### Figure 2.1: andesite_top_geared: a host AXI4 port of HOST_AXI_DATA_WIDTH bits in front of andesite_top

![andesite_top_geared: a host AXI4 port of HOST_AXI_DATA_WIDTH bits in front of andesite_top](../assets/graphviz/03_andesite_top_geared.png)

**Source:** [03_andesite_top_geared.dot](../assets/graphviz/03_andesite_top_geared.dot)

Figure 2.1 shows the two builds of the wrapper
(`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_top_geared.sv`). The
host port is `HOST_AXI_DATA_WIDTH` bits wide (default 128, `:53`). The
core-side AXI4 is DW bits, `DRAM_BEAT_WIDTH * DFI_RATE` (`:77`), which is
also 128 at the defaults.

- When the two widths are equal, `g_direct` assigns the host nets to the
  core-side nets and no converter is built (`:219-239`). The defaults build
  this branch.
- Otherwise `g_conv` builds `axi4_dwidth_converter_wr` (`u_wr_conv`,
  `:242-248`) and `axi4_dwidth_converter_rd` (`u_rd_conv`, `:303-309`)
  between the host port and the core-side nets (`:240-355`).
- A width ratio that is not a power of two is an `$error` at elaboration,
  `g_bad_width` (`:186-195`).
- A geometry other than 16 flat banks and 4 bank groups is an `$error` at
  elaboration, `g_bad_geo` (`:179-181`). The same guard is in `andesite_top`
  and `andesite_core` (memory-controllers BUG-026).

`andesite_top` is instantiated as `u_core` (`:359-384`). The register port,
`refi_reload_i`, `init_done_o`, the DFI 4.0 pins and the leveling and
training pins pass straight through. The wrapper has no monitor port:
`andesite_core` builds no `mc_ocelus_plane` (`:32-36`).

The header text at `:19-21` says the core requires one AXI burst per DRAM
burst and that the converter produces that geometry. That describes the
controller before the single axi4-plane: `mc_axi4_plane` splits bursts
itself. The comment is stale.

## `andesite_top`

### Figure 2.2: andesite_top: the register block, its decode glue and its reset synchronizer around andesite_core

![andesite_top: the register block, its decode glue and its reset synchronizer around andesite_core](../assets/graphviz/02_andesite_top_csr.png)

**Source:** [02_andesite_top_csr.dot](../assets/graphviz/02_andesite_top_csr.dot)

Figure 2.2 shows `andesite_top` (`andesite_top.sv`, 691 lines).

### Parameters and ports

`andesite_top` repeats the core's build parameters (`:48-87`) and passes
them down (`:388-411`). The list opens with the include of the scheduler
settings file `andesite_sched_cfg.svh` (`:49-50`), as the core's and the
geared top's do (`andesite_top_geared.sv:45-46`); the default of
`NUM_ENTRIES` in all three modules is its `CFG_NUM_ENTRIES`, 16. Two core
parameters are **not** exposed: `REC_MAX_BURSTS` and `REC_FAIR_AGE`. A
build through `andesite_top` always gets the core defaults, 255 and
`CFG_REC_FAIR_AGE` = 2048 (`andesite_core.sv:87-88`).

The ports (`:89-172`) are the two clocks and resets, the register port
`s_cpuif_*` (a PeakRDL passthrough interface, address width `CSR_ADDR_W` =
12, `:87`), `init_done_o`, the test input `refi_reload_i`, the DW-bit AXI4
slave port, the DFI 4.0 pins and the per-chip-select leveling and training
pins. There is no monitor port. The top exports `dfi_odt_o`
(`NUM_RANKS` bits, `:148`) and drives the core's `odt_static_i` from
`PHY_TIMING.odt_static` (`:614`; `andesite_top_geared.sv:153`, `:464`
pass the pin through; BUG-031, closed).

### Reset synchronizer

`andesite_top` has one `reset_sync`, `u_reset_sync_aclk`, with `N` = 3
(`:232-243`). Its output `w_aresetn` resets only the register block, as
`~w_aresetn` (`:326`). The core takes the raw `aresetn` and `dfi_rstn`
(`:414-416`) and synchronizes each itself (`andesite_core.sv:433-456`). The
register block and the core therefore leave reset through two separate
3-flop synchronizers of the same input on the same clock (`:20-24`).
scoria's top is different: it has both synchronizers and gives the core the
synchronized resets.

### The register block and its glue

`andesite_csr` is instantiated as `u_csr` (`:324-341`). Every configuration
port of the core is driven by name from `hwif_out`, directly or through the
glue (`:417-615`). The glue is combinational:

| Glue | What it does | Line |
|---|---|---|
| Memory type | `PHY_TIMING.memtype` bit to the `memtype_e` value: 0 is DDR4, 1 is LPDDR4 | `:344` |
| Page policy | `REFRESH_TUNING.page_policy_or` to `page_policy_e`: 1 open, 2 close, anything else the build default, which is the open-page policy | `:348-355` |
| tRTW floor | raises `TIMINGS_RTP_RTW.tRTW` to `t_rddata_en` + the read window - `t_phy_wrlat`, computed one bit wider and clamped to 0 and 255; the read window is `RD_EN_CYC_TOP` = (`DRAM_BL` + `DFI_RATE` - 1) / `DFI_RATE` | `:183`, `:360-371` |
| Phase clamp | clamps `DFI_PHASE.rd_phase` and `wr_phase` to `DFI_RATE - 1` | `:375-383` |
| Gear | the build constant `GEAR_RATIO` = log2(`DFI_RATE`) drives the core's `gear_i` and the read-only field `DFI_PHASE.gear_ratio` | `:186`, `:254`, `:614` |

: Table 2.1: Combinational glue in andesite_top

The phase clamp has no effect downstream today: `mc_dfi_4p0_plane` does not
read `rd_phase_i` or `wr_phase_i`
(`common-ip/rtl/macro/mc_dfi_4p0_plane.sv:417-418`; MC-066, open).

Status travels the other way (`:248-322`). `hwif_in` is first set to all
zeros (`'{default: '0}`, `:249`) and the connected fields are then
assigned. Every status field of andesite's map is assigned; the register
chapter lists them.

`andesite_top` drives all 37 run-time scheduler inputs of the core from the
scheduler register block (`:431-433`, `:435-468`), and returns all 22
training-status outputs of the core into `WRLVL_STATUS0` / `1`,
`RDLVL_STATUS0` / `1` and `CATRN_STATUS0` / `1` (`:261-284`, `:555-562`,
`:576-582`, `:595-601`). The register chapter gives the fields.

Two things `andesite_top` states in its header and does not do:

- **It does not wait for the PHY.** The DDR4 init sequence starts out of
  reset. `dfi_init_complete_i` goes to the core and is synchronized and
  dropped inside `mc_dfi_4p0_plane` (`:29-32`; MC-066, open).
- **LPDDR4 is an init error.** `PHY_TIMING.memtype` = 1 selects
  `MEMTYPE_LPDDR4`; the init sequencer builds the DDR4 branch only, so
  `STATUS.init_error` sets and `STATUS.init_done` stays 0 (`:25-28`;
  `common-ip/rtl/fub/mc_xddr4_init_sequencer.sv:154-157`). The top cell
  `lpddr4_memtype_is_an_init_error` checks it.

## Open questions

- `andesite_top_geared` has been linted (0 errors) and has no test: no
  simulation has run through either of its branches (ISSUE-041, open).
- `andesite_top` does not expose `REC_MAX_BURSTS` or `REC_FAIR_AGE`. Whether
  a build should be able to set them is not recorded.
- The register block and the core leave reset through separate
  synchronizers. The header says they release on the same `aclk` edge; no
  test or proof checks that.
- The stale header comment in `andesite_top_geared.sv` is listed in the
  last chapter.

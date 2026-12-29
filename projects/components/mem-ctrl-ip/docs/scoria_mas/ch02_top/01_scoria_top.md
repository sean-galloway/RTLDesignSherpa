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


# The Tops: `scoria_top` and `scoria_top_geared`

scoria has two wrappers above the core. `scoria_top_geared` is the top of a
build: it presents a host AXI4 port of any power-of-two width and holds
`scoria_top`. `scoria_top` holds the register block, the two reset
synchronizers and `scoria_core`. Neither wrapper is on the request path with
logic of its own, except the optional width converters.

## `scoria_top_geared`

### Figure 4.1: scoria_top_geared: a host AXI4 port of HOST_AXI_DATA_WIDTH bits in front of scoria_top

![scoria_top_geared: a host AXI4 port of HOST_AXI_DATA_WIDTH bits in front of scoria_top](../assets/graphviz/21_scoria_top_geared.png)

**Source:** [21_scoria_top_geared.dot](../assets/graphviz/21_scoria_top_geared.dot)

Figure 4.1 shows the two builds of the wrapper
(`research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top_geared.sv`). The host
port is `HOST_AXI_DATA_WIDTH` bits wide (default 128, `:80`). The core-side
AXI4 is DW bits, `DRAM_BEAT_WIDTH * DFI_RATE`.

- When the two widths are equal, `g_direct` assigns the host nets to the
  core-side nets and no converter is built (`:281-299`).
- Otherwise `g_conv` builds `axi4_dwidth_converter_wr` (`u_wr_conv`,
  `:302-310`) and `axi4_dwidth_converter_rd` (`u_rd_conv`, `:365-371`)
  between the host port and the core-side nets (`:300-417`).
- A width ratio that is not a power of two is a `$fatal` at elaboration
  (`:250-257`).

`scoria_top` is instantiated as `u_core` (`:421-469`). The register port,
`refi_reload_i`, the monitor port and the DFI pins pass straight through.

The Genesys2 rig sets `HOST_AXI_DATA_WIDTH` to 256, the DFI word of its
build, so the rig builds `g_direct` and no converter (see "Configuration,
builds and verification").

Three comments in this file describe the controller before the single-plane
build and are stale: the header text at `:25-29` (one AXI burst per DRAM
burst), the "return ring" comment at `:97`, and the mention of a burst
chopper at `:246`. The axi4-plane splits bursts itself and scoria builds the
return FIFO, not the ring.

## `scoria_top`

### Figure 4.2: scoria_top: the register block, its decode glue and the reset synchronizers around scoria_core

![scoria_top: the register block, its decode glue and the reset synchronizers around scoria_core](../assets/graphviz/22_scoria_top_csr_glue.png)

**Source:** [22_scoria_top_csr_glue.dot](../assets/graphviz/22_scoria_top_csr_glue.dot)

Figure 4.2 shows `scoria_top` (`scoria_top.sv`, 757 lines).

### Parameters and ports

`scoria_top` repeats the core's build parameters (`:33-102`) and passes them
down. The list opens with the include of the scheduler settings file
`scoria_sched_cfg.svh` (`:33-34`), as the core's and the geared top's do
(`scoria_top_geared.sv:68-69`); the defaults of `NUM_ENTRIES`, `DUAL_ISSUE`,
`FAST_RD_RELEASE`, `RESTART_QUIESCE`, `RUNTIME_PICK_MODES` and
`ROW_HIT_HELD` in all three modules are its `CFG_*` values (16, 1, 1, 1,
1, 1). The last two were the literal 1 until memory-controllers MC-063
(`scoria_top.sv:55`, `:61`; `scoria_top_geared.sv:103`, `:109`); the
values are unchanged. Two core parameters are **not** exposed: `REC_MAX_BURSTS` and
`REC_FAIR_AGE`. A build through `scoria_top` always gets the core defaults,
255 and 2048 (`scoria_core.sv:124-125`).

The ports (`:104-189`) are the two clocks and resets, the register port
`s_cpuif_*` (a PeakRDL passthrough interface, address width `CSR_ADDR_W` =
12), the DW-bit AXI4 slave port, the DFI 3.1 pins, the monitor port
`m_axil_mon_*`, `refi_reload_i` and `init_done_o`.

### Reset synchronizers

Each clock domain has its own `reset_sync` with `N` = 3:
`u_reset_sync_aclk` (`:246-257`) and `u_reset_sync_dfi_clk` (`:259-270`).
The synchronized resets `w_aresetn` and `w_dfi_rstn` go to the core. The
register block is reset by `~w_aresetn` (`:406-423`).

### The register block and its glue

`scoria_csr` is instantiated as `u_csr` (`:406-423`). Every configuration
port of the core is driven by name from `hwif_out`, directly or through the
glue (`:525-685`). The glue is combinational:

| Glue | What it does | Line |
|---|---|---|
| Monitor configuration | packs the `MON_*` fields into `mc_mon_cfg_t` | `:275-296` |
| Memory type | `PHY_TIMING.memtype` bit to the `memtype_e` value | `:426` |
| Page policy | `PAGE_POLICY_CFG.policy_mode` to `page_policy_e`; the build default is the open-page policy | `:430-437` |
| tRTW floor | raises `tRTW` to the floor the PHY read window needs for the build geometry | `:193-196`, `:442-453` |
| Phase clamp | clamps the DFI phase fields to `DFI_RATE - 1` | `:457-467` |
| Gear | the build constant `GEAR_RATIO` = log2(`DFI_RATE`) drives the core's `gear_i` and the read-only field `DFI_PHASE.gear_ratio` (since 2026-12-28; the field was read / write and drove `gear_i`) | `:197-199`, `:307-308`, `:684` |
| Per-bank counts | `f_bcnt` packs the store's per-bank counts, four banks per register | `:299-301` |

: Table 4.1: Combinational glue in scoria_top

Status travels the other way (`:303-404`). `hwif_in` is first set to all
zeros (`'{default:'0}`) and the connected fields are then assigned. A status
field that `scoria_top` does not assign therefore reads 0. The CSR chapter
lists those fields.

One core output is left open: `obs_ref_grants_total_o` (`:631`).

Since memory-controllers MC-063 `scoria_top` drives eleven more core ports
from the register block (`:541`, `:563-572`): `fast_rearm_span_i` from
`SCHED_POLICY.fast_rearm_span`; `sched_rd_prio_en_i` from
`SCHED_POLICY.dir_mode` and `sched_wr_starve_i`, `sched_wr_burst_i` from
`SCHED_DIR_RP` (the three ports were `bank_rd_prio_i`, `bank_wr_starve_i`,
`bank_wr_burst_i`, driven from `SCHED_KNOBS.bank_rd_prio` and
`SCHED_BANK_DIR`); and the seven `dir_*_i` ports of the adaptive read /
write switch from `SCHED_DIR_ADAPT` and `SCHED_DIR_STARVE`, which were
constants inside the core. The register chapter gives the fields.

## Open questions

- `scoria_top` does not expose `REC_MAX_BURSTS` or `REC_FAIR_AGE`. Whether a
  board build should be able to set them is not recorded.
- The stale header comments in `scoria_top_geared.sv` are listed in the last
  chapter.

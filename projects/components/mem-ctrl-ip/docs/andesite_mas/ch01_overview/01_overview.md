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

# Overview

andesite is the DDR4 controller of the research line. It takes AXI4 bursts
on one slave port and drives a DDR4 PHY through a DFI 4.0 pin bus. It is
built from the family's common planes. The DDR4-specific blocks (the power-up
sequence, seven mode registers, fine-granularity refresh, ZQ, write and read
leveling, CA and write-DQ training, and the DDR4 command encoding) are
common-ip blocks named `mc_xddr4_*`, which andesite instantiates; they are
described in shared chapters. What stays in andesite's own tree is the
wrappers (`andesite_scheduler_plane`, `andesite_core`, `andesite_top`,
`andesite_top_geared`), the register block `andesite_csr`, and the
page-policy counters.

andesite runs in simulation only. Its outermost wrapper is
`andesite_top_geared` over `andesite_top` (the register block and the core)
over `andesite_core`
(`research-ip/andesite-ddr4-lpddr4/rtl/top/`). Configuration reaches the core
as ports, driven from the register block by field name.

## Block diagram

### Figure 3.1: andesite: the register block and andesite_core, the four planes on the request path with DDR4 init, refresh, ZQ and training

![andesite: the register block and andesite_core, the four planes on the request path with DDR4 init, refresh, ZQ and training](../assets/graphviz/01_andesite_top.png)

**Source:** [01_andesite_top.dot](../assets/graphviz/01_andesite_top.dot)

Figure 3.1 reads top to bottom.

1. **The axi4-plane**, `mc_axi4_plane`, takes the host's AW, W and AR. It
   splits each burst at DRAM page boundaries into records, maps the address
   to rank and a flat 4-bit bank index `{BG[1:0], BA[1:0]}`, row and column,
   pads partial DRAM bursts on the write side, and returns B and R to the
   host.
2. **The storage-plane**, `mc_store_cam`, holds one CAM entry per record
   and the write data. It shows the scheduler an exact head record per bank
   and direction.
3. **The scheduler plane**, `andesite_scheduler_plane`, picks one DDR
   command per cycle. Inside it the common scheduler core does the pick and
   the timing; the common-ip init sequencer, mode register, refresh control
   and ZQ control feed it requests. A stand-in inside the common core
   handles the DDR4 bank group.
4. **The DFI 4.0 plane**, `mc_dfi_4p0_plane`, carries the command, the
   write data and the read data across the clock boundary to `dfi_clk` and
   formats the DDR4 pins with `mc_xddr4_dfi_cmd_formatter`.

The **training plane**, `mc_xddr4_training_plane`, sits beside the request
path. It sends its MRS and MPC commands through the scheduler plane and
drives the DFI leveling pins through synchronizers. The **register block**,
`andesite_csr`, is in `andesite_top`; its fields drive the core's
configuration ports and its status fields come back from the core.

## Every block andesite builds

Lines are `andesite_core.sv` unless stated.

| Block | Module and instance | Where it comes from | Chapter |
|---|---|---|---|
| Host-width wrapper | `axi4_dwidth_converter_wr` / `_rd` `u_wr_conv`, `u_rd_conv`, only when `HOST_AXI_DATA_WIDTH` differs from the core's data width (`andesite_top_geared.sv:240-355`) | `rtl/amba` | The Tops |
| Register block | `andesite_csr` `u_csr` (`andesite_top.sv:324-341`) | andesite (PeakRDL) | The Tops; The CSR Map |
| Register-block reset synchronizer | `reset_sync` `u_reset_sync_aclk` (`andesite_top.sv:232-243`) | `rtl/common` | The Tops |
| Core reset synchronizers | `reset_sync` `u_reset_sync`, `u_reset_sync_dfi` (`:433-456`) | `rtl/common` | The Core |
| axi4-plane | `mc_axi4_plane` `u_axi_plane` (`:565-681`) | common-ip | `mc_axi4_plane` as andesite builds it; the shared chapter |
| Storage-plane | `mc_store_cam` `u_store` (`:689-793`) | common-ip | `mc_store_cam` as andesite builds it; the shared chapter |
| Scheduler plane | `andesite_scheduler_plane` `u_sched_plane` (`:832-1042`) | andesite | The scheduler plane |
| - init sequencer | `mc_xddr4_init_sequencer` `u_init` (`andesite_scheduler_plane.sv:397-446`) | common-ip | shared chapter on init and refresh |
| - mode register | `mc_xddr4_mode_register` `u_mode_reg` (`:451-477`) | common-ip | shared chapter on init and refresh |
| - refresh control | `mc_xddr4_refresh_ctrl` `u_refresh` (`:479-517`) | common-ip | shared chapter on init and refresh |
| - ZQ control | `mc_xddr4_zq_ctrl` `u_zq` (`:519-539`) | common-ip | shared chapter on init and refresh |
| - page-policy counters | `andesite_page_policy` `u_page_policy` (`:541-569`) | andesite | The scheduler plane |
| - common scheduler core | `mc_scheduler_plane` `u_core` (`:574-880`) | common-ip | The scheduler plane; the shared chapter |
| - command-history checker | `andesite_cmd_history_checker` `g_cmd_history.u_cmd_history` (only when `CMD_HISTORY_EN != 0`, `:887-909`) | andesite | The scheduler plane |
| Training plane | `mc_xddr4_training_plane` `u_train_plane` (`:1047-1119`) | common-ip | The training plane; the shared chapter |
| DFI 4.0 plane | `mc_dfi_4p0_plane` `u_dfi_plane` (`:1133-1203`) | common-ip | The DFI 4.0 plane; the shared chapter |
| - command formatter | `mc_xddr4_dfi_cmd_formatter` `u_formatter`, inside `mc_dfi_4p0_cmd_path` (`mc_dfi_4p0_cmd_path.sv:160-187`) | common-ip | The DFI 4.0 plane; the shared chapter |

: Table 3.1: Blocks built by andesite

## What andesite does not build

- **No aggregation CAM, no narrow pack, no read return ring.** andesite
  passes `AGG_DEPTH` 0, `NARROW_EN` 0 and `RD_RETURN_RING` 0 to the
  axi4-plane (`andesite_core.sv:580-582`).
- **No performance-counter block and no bus monitors.** The stall and page
  counters are plain outputs of the core, carried by registers
  (the CSR map chapter). The wrappers have no monitor port.
- **No row lane.** `mc_dfi_4p0_plane` issues one command per DFI cycle;
  `CFG_DUAL_ISSUE` is 0 and `SCHED_POLICY.dual_issue` has no effect
  (MC-066, open).
- **A static ODT window, no per-command ODT, and no data bus inversion.**
  `dfi_odt_o` is `PHY_TIMING.odt_static` gated by init done, built inside the
  DFI plane (`mc_dfi_4p0_plane.sv:389-415`, moved there from `andesite_core`
  on 2026-12-30; BUG-031, closed); it is high from
  init done whatever the command, and `andesite_odt_ctrl.sv` is still not
  instantiated. DBI is not supported, the init MRS masks MR5 bits 12:11 and
  the plane's DBI enables are tied to 0 (`andesite_scheduler_plane.sv:387-395`;
  `andesite_core.sv:1170-1171`; BUG-028).
- **No LPDDR4.** The directory name says LPDDR4; the init sequencer builds
  the DDR4 branch only and an LPDDR4 memory type raises `init_err`.
- **Six blocks in `rtl/fub/` that nothing instantiates.** They are listed
  in the DFI 4.0 plane chapter, section "Blocks in `rtl/fub/` that nothing
  instantiates".

## A request through andesite

A write: the host's AW is split into records by the axi4-plane; each record
takes one entry in the write CAM of the store, and its W beats, padded to
whole DRAM bursts, go into the store's write-data pool. The store shows the
record as the write head of its bank. The scheduler core opens the row if
needed, then issues one WR per DRAM burst and tells the store which slot it
committed. The store streams that burst's data to the DFI plane, which
serializes it onto `dfi_wrdata_o` at the PHY's write latency. When the last
burst of the last record of an AW has committed, the store sends one
write-done to the axi4-plane, which returns B.

A read: the AR becomes records in the read CAM. For each RD the scheduler
core issues, the store hands the axi4-plane one return entry (id, the beats
to keep, last). The DFI plane captures the read data and returns it across
the clock boundary in issue order; the axi4-plane's return FIFO pairs each
burst with its entry and drives R.

## Not built and not verified

Stated plainly, from the 2026-12-29 audit and tracker (the last chapter has
the ids):

- the DDR4 DFI plane has no row lane and discards the PHY's init-complete,
  lost-beat and read-busy signals (MC-066);
- LPDDR4 does not initialise; read leveling and CA training are present
  as blocks and the host must start them; DBI is unsupported;
- no FULL-level test, no formal proof, no synthesis, no timing run and no
  board has been run; the mode-register resets are a simulation design point
  (DDR4-1600, 200 MHz controller clock), not a board value.

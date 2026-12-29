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
built from the family's common planes plus andesite's own blocks for the
parts DDR4 does differently: the power-up sequence, seven mode registers,
fine-granularity refresh, the bank-group pin, write and read leveling, and
the DDR4 command encoding.

andesite runs in simulation only. Its top is `andesite_core`
(`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv`). Every
configuration value is a port of that module: there is no CSR block.

## Block diagram

### Figure 3.1: andesite_core: the four planes on the request path, with init, refresh, ZQ and training

![andesite_core: the four planes on the request path, with init, refresh, ZQ and training](../assets/graphviz/01_andesite_top.png)

**Source:** [01_andesite_top.dot](../assets/graphviz/01_andesite_top.dot)

Figure 3.1 reads top to bottom.

1. **The axi4-plane**, `mc_axi4_plane`, takes the host's AW, W and AR. It
   splits each burst at DRAM page boundaries into records, maps the address
   to rank, bank, row and column, pads partial DRAM bursts on the write
   side, and returns B and R to the host.
2. **The storage-plane**, `mc_store_cam`, holds one CAM entry per record
   and the write data. It shows the scheduler an exact head record per bank
   and direction.
3. **The scheduler plane**, `andesite_scheduler_plane`, picks one DDR
   command per cycle. Inside it the common scheduler core does the pick and
   the timing; andesite's own init sequencer, mode register, refresh
   control and ZQ control feed it requests. A stand-in inside the common
   core handles the DDR4 bank group.
4. **The DFI 4.0 plane**, `mc_dfi_4p0_plane`, carries the command, the
   write data and the read data across the clock boundary to `dfi_clk` and
   formats the DDR4 pins.

The **training plane**, `andesite_training_plane`, sits beside the request
path. It sends its MRS and MPC commands through the scheduler plane and
drives the DFI leveling pins through synchronizers.

## Every block andesite builds

| Block | Module and instance | Where it comes from | Chapter |
|---|---|---|---|
| Reset synchronizers | `reset_sync` `u_reset_sync`, `u_reset_sync_dfi` (`andesite_core.sv:336-359`) | `rtl/common` | The Core |
| axi4-plane | `mc_axi4_plane` `u_axi_plane` (`:468-586`) | common-ip | `mc_axi4_plane` as andesite builds it; the shared chapter |
| Storage-plane | `mc_store_cam` `u_store` (`:594-698`) | common-ip | `mc_store_cam` as andesite builds it; the shared chapter |
| Scheduler plane | `andesite_scheduler_plane` `u_sched_plane` (`:710-902`) | andesite | The scheduler plane |
| - init sequencer | `andesite_init_sequencer` `u_init` | andesite | The scheduler plane |
| - mode register | `andesite_mode_register` `u_mode_reg` | andesite | The scheduler plane |
| - refresh control | `andesite_refresh_ctrl` `u_refresh` | andesite | The scheduler plane |
| - ZQ control | `andesite_zq_ctrl` `u_zq`, with `andesite_zq_mpc_lpddr4` `u_mpc` | andesite | The scheduler plane |
| - page-policy counters | `andesite_page_policy` `u_page_policy` | andesite | The scheduler plane |
| - common scheduler core | `mc_scheduler_plane` `u_core` | common-ip | The scheduler plane |
| - command-history checker | `andesite_cmd_history_checker` (only when `CMD_HISTORY_EN != 0`) | andesite | The scheduler plane |
| Training plane | `andesite_training_plane` `u_train_plane` (`:907-979`) | andesite | The training plane |
| - write leveling | `andesite_wrlvl_ifc` `u_wrlvl` | andesite | The training plane |
| - read leveling | `andesite_rdlvl_ifc` `u_rdlvl` | andesite | The training plane |
| - CA / write-DQ training | `andesite_ca_train_ifc` `u_ca_train` | andesite | The training plane |
| - training shell | `mc_training_shell` `u_shell` | common-ip | The training plane |
| DFI 4.0 plane | `mc_dfi_4p0_plane` `u_dfi_plane` (`:992-1060`) | common-ip | The DFI 4.0 plane |
| - command formatter | `andesite_dfi_cmd_formatter` `u_formatter`, inside `mc_dfi_4p0_cmd_path` | andesite | The DFI 4.0 plane |

: Table 3.1: Blocks built by `andesite_core`

## What andesite does not build

- **No CSR block and no wrapper.** `andesite_core` is the top. Its header
  says the CSR block is a follow-up (`andesite_core.sv:37-38`), and
  `research-ip/andesite-ddr4-lpddr4/regs/generated/` holds no generated
  file.
- **No aggregation CAM, no narrow pack, no read return ring.** andesite
  passes `AGG_DEPTH` 0, `NARROW_EN` 0 and `RD_RETURN_RING` 0 to the
  axi4-plane (`:485-487`).
- **No performance-counter block and no bus monitors.** The stall and page
  counters are plain outputs of the core.
- **Six blocks in `rtl/fub/` that no module instantiates.** They are listed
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

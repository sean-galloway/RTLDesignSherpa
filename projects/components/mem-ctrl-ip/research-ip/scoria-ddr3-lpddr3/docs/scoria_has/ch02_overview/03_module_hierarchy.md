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

# Module Hierarchy

## Hierarchy

Scoria is pumice's composition with the DDR3 children gabbro wires. Every
module below except the three scoria tops, `scoria_pkg` and the `scoria_csr`
description is common-ip. Scoria owns the tops, the package, the RDL and the
parameter choices, as pumice does.

```
SoC level
+-- scoria_top_geared                 <- optional host-width wrapper
    +-- scoria_top                    <- scoria_csr (PeakRDL) + scoria_core
        +-- scoria_csr
        +-- scoria_core
            +-- mc_axi4_plane         <- host AXI, address map, return ring
            |   +-- mc_wr_splitter, mc_axi_burst_chopper
            |   +-- mc_wr_intake, mc_rd_intake      (each with mc_addr_mapper)
            |   +-- mc_rd_return_ring
            +-- mc_storage_plane      <- pooled CAM store
            |   +-- mc_wr_data_cam, mc_rd_cmd_cam
            +-- mc_xddr3_init_sequencer   <- core level, as gabbro
            +-- mc_xddr3_mode_register    <- core level, as gabbro
            +-- mc_xddr3_refresh_ctrl     <- core level, as gabbro
            +-- mc_scheduler_plane    <- HAS_INIT_SEQUENCER 0, HAS_MODE_REGISTER 0,
            |   |                        HAS_REFRESH_CTRL 0, HAS_ZQ 1
            |   +-- mc_page_policy
            |   +-- mc_bank_timers (mc_bank_timer per rank, bank), mc_global_timers
            |   +-- mc_cmd_arb_frfcfs (+ mc_row_lane)   SCHED_CORE = FRFCFS, default
            |   |   or mc_cmd_arb_bank                  SCHED_CORE = BANK_PICK
            |   +-- command FIFO to the DFI plane
            +-- mc_xddr3_training_plane
            |   +-- mc_xddr3_zq_ctrl      (ZQCS on the scheduler's ZQ port)
            |   +-- mc_xddr3_wrlvl_ifc    (DFI v3.1 leveling pins)
            |   +-- mc_training_shell
            +-- mc_rowhammer_guard    <- Planned (MC-040), build option
            +-- mc_dfi_3p1_plane
            |   +-- mc_dfi_cdc
            |   +-- mc_dfi_3p1_cmd_path (mc_xddr3_dfi_cmd_formatter; a second one for the row lane)
            |   +-- mc_dfi_wr_serializer, mc_dfi_rd_aligner
            +-- mc_ocelus_plane       <- HAS_MON build option (default 0)
```

## What TASK-010 changed

| Before TASK-010 | Now (working tree) | Evidence |
|---------------------------------------------------|--------------------------------------------|---------------|
| `scoria_scheduler_plane` wrapped `mc_scheduler_plane` with the init, mode-register and refresh children and `scoria_page_policy` | the DDR3 children at core level and `mc_scheduler_plane` instantiated directly, with `HAS_INIT_SEQUENCER`, `HAS_MODE_REGISTER` and `HAS_REFRESH_CTRL` 0 and `HAS_ZQ` 1, as `gabbro_core.sv:991-1141` | `scoria_core.sv:810-1145`, the parameters at `:937-941`; the wrapper is deleted |
| `scoria_page_policy` | common `mc_page_policy`, built inside the plane (`HAS_PAGE_POLICY` default 1, `mc_scheduler_plane.sv:112`) | `scoria_page_policy` deleted |
| pick core fixed by the wrapper | `SCHED_CORE` parameter: FR-FCFS default, BANK_PICK selectable, as `pumice_core.sv:66` | `scoria_core.sv:102` |
| no Ocelus plane | `mc_ocelus_plane` under `HAS_MON` (default 0) | `scoria_core.sv:1354-1446` |
| `scoria_cmd_arbiter`, `scoria_addr_mapper`, `scoria_powerdown_ctrl`, `scoria_dfi_signal_pack` in `rtl/fub`, none instantiated | deleted, with their `.f` files, tests and the `formal/scoria/cmd_arbiter` and `addr_mapper` proofs | `rtl/fub/` is empty |
| `scoria_top` had no `dfi_cke_o` | CKE presented on the DFI command interface, as `gabbro_core.sv:345`, `:498` | `scoria_core.sv:517`; `scoria_top.sv:152` |
| DFI `dfi_odt` never asserted (the formatter's ODT is constant 0) | static ODT after init, `odt_static_i & init_done`, ORed with the plane's ODT, as `gabbro_core.sv:1466-1488` | `scoria_core.sv:1302-1323` |
| no DFI 3.1 write-data offset | gabbro's `tphy_wrdata` delay line, `PHY_TIMING.t_phy_wrdata` | `scoria_core.sv:1325-1348` |
| `scoria_core` synchronized its own resets | one `reset_sync` per clock domain in `scoria_top`; the core uses its resets as given | `scoria_top.sv:223-247` |

: What TASK-010 changed in scoria

## Plane groupings

| Plane / block | Owner | Microarchitecture |
|--------------------------------|----------------------------|------------------------------------|
| `mc_axi4_plane` | common-ip | common MAS chapter 2 |
| `mc_storage_plane` | common-ip | common MAS chapter 3 |
| `mc_scheduler_plane` | common-ip | common MAS chapter 4 |
| `mc_xddr3_*` init, mode register, refresh | common-ip (from scoria via gabbro TASK-001) | scoria MAS (this family member is their origin) |
| `mc_xddr3_training_plane` | common-ip | scoria MAS; shell in common MAS chapter 5 |
| `mc_dfi_3p1_plane` | common-ip | common MAS chapter 8 |
| `mc_ocelus_plane` | common-ip | common MAS chapter 11 |
| `scoria_core`, tops, `scoria_csr` | scoria | scoria MAS |

: Plane ownership

## Memtype-conditional logic

Memtype (`MEMTYPE_DDR3` or `MEMTYPE_LPDDR3`, the family `memtype_e`) is a
runtime CSR (`PHY_TIMING.memtype`). The memtype branches live in the DDR3
init sequencer and mode register (MR decode differs), the command formatter
(DDR3 RAS/CAS/WE pins against the LPDDR3 CA bus), the refresh controller's
`REFpb` mode (LPDDR3 only), and the training plane (write leveling is DDR3
only). The Genesys 2 target is DDR3; LPDDR3 has no board and its paths are
simulation-only.

## Clock-domain crossings

One datapath crossing, inside `mc_dfi_3p1_plane` (`mc_dfi_cdc`, async gaxi
FIFOs; `mc_dfi_3p1_plane.sv:269`). Everything above it runs on `aclk`,
everything below on `dfi_clk`. The write-leveling prime-DQ sample and
`RESET#` / CKE are quasi-static levels across the boundary; gabbro documents
the same treatment (`gabbro_core.sv:39-43`) and scoria's header repeats it
(`scoria_core.sv:56-58`). Scoria takes gabbro's `DFI_CDC_EN` option
(`scoria_core.sv:143`): the default 1 builds the crossing; 0 builds one clock
with synchronous FIFOs for a board where `aclk` and `dfi_clk` are one net,
which is how the Genesys 2 harness builds it (`scoria_char_macro.sv`, the
`DFI_CDC_EN (1'b0)` override). With the crossing compiled out the static-ODT
level is one register instead of a synchronizer (`scoria_core.sv:1308-1322`).

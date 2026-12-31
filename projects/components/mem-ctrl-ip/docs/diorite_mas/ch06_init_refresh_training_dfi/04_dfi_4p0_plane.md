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

# DFI: `mc_dfi_4p0_plane` and the Core's DFI-Side Stages as diorite wires them

## Purpose

The DFI plane takes the scheduler's DDR command word and the store's write data
on `aclk`, crosses them to `dfi_clk`, encodes the command onto the DDR4 pins,
serializes the write data into DFI words, and aligns and returns the read data.
It is the last plane of the controller. The plane
(`common-ip/rtl/macro/mc_dfi_4p0_plane.sv`) is shared with andesite and is
documented, with its command path, the DDR4 pin encoder and every port, in the
shared chapter
[`mc_dfi_4p0_plane`: the DFI 4.0 plane](../../shared_mas/ch_dfi_4p0_plane/01_dfi_4p0_plane.md);
its Table DC.1 lists the settings of diorite and andesite side by side. This
chapter shows how `diorite_core` instantiates it, the static ODT window the
plane carries, and the two things the core adds beside it: the write-data
offset and the DFI pass-through.

## The DFI plane in diorite

### Figure 13.1: mc_dfi_4p0_plane in diorite_core: command word and write data in on aclk, DFI 4.0 pins out on dfi_clk, read data back

![mc_dfi_4p0_plane in diorite_core](../assets/graphviz/67_diorite_dfi_plane.png)

**Source:** [67_diorite_dfi_plane.dot](../assets/graphviz/67_diorite_dfi_plane.dot)

Read the centre column top to bottom: the DDR command word enters the crossing
FIFO, leaves it into the command path and the DDR4 pin encoder, and reaches the
DFI command pins. The left column is the write data: the store's data at
commit crosses and is serialized, passes the core's write-data offset stage
and reaches the DFI write pins. The right column, in green, is the
read return: the read pins are sampled, aligned and pushed back across the
crossing. The plane configuration at the top (init done, CKE, parity enable,
gear ratio, phases, tphy_wrlat, trddata_en) is sideband.

`u_dfi_plane` is at `diorite_core.sv:1346-1422`:

| Parameter | Value in diorite | Note |
|---|---|---|
| `NUM_RANKS`, `NUM_BANKS`, `NUM_BG`, `ROW_WIDTH`, `COL_WIDTH`, `ADDR_WIDTH` | 1, 16, 4, 15, 10, 18 | |
| `DFI_RATE`, `DRAM_BEAT_WIDTH`, `DFI_DATA_WIDTH` | 4, 64, 256 | one DFI word per burst |
| `CMD_FIFO_DEPTH` | `DFI_CMD_FIFO_EFF` = 32 | the parameter 8 is raised to 32 on a crossing build (`:1339-1340`) |
| `WD_FIFO_DEPTH` | `DFI_WD_FIFO_EFF` = 16 | the parameter 16 already covers `CMD_DELAY_EFF` + 1 + `BURST_WORDS` = 9 (`:1336-1338`) |
| `RD_FIFO_DEPTH` | `DFI_RD_FIFO_EFF` = 32 | `RD_RET_DEPTH` x `BURST_WORDS` on a crossing build (`:1334-1335`) |
| `RD_MAX_OUTSTANDING` | `RD_RET_DEPTH` = 32 | |
| `RD_EN_CYC`, `BL_WORDS` | `RD_EN_CYC_CORE` = 1 | one read's DQ occupancy in DFI cycles |
| `DFI_CDC_EN` | 1 | the crossing is built even though the two clocks are one at the design point |

: Table 13.1: `mc_dfi_4p0_plane` parameters as diorite sets them

| Port | Connection |
|---|---|
| `ctl_clk`, `ctl_rstn`, `dfi_clk`, `dfi_rstn` | `aclk`, `aresetn`, `dfi_clk`, `dfi_rstn` as they arrive from the top |
| `cmd_valid_i`, `cmd_ready_o`, `cmd_data_i` | the scheduler's command word (`w_cmd_v`, `w_cmd_rdy`, `w_cmd_data`) |
| `wd_valid_i`, `wd_ready_o`, `wd_data_i`, `wd_strb_i` | the store's write data at commit (`w_cm_*`) |
| `wd_dbi_i`, `rd_dbi_o`, `rd_dbi_en_i`, `wr_dbi_en_i` | tied 0 or open: DBI is not supported (BUG-028, `:1373-1387`) |
| `init_busy_i` | not `init_done_o` |
| `cke_i` | the init sequencer's CKE, an `aclk` level, registered onto `dfi_clk` inside the plane (one flop, ISSUE-035) |
| `parity_en_i` | `w_parity_en` from the init sequencer (0: parity is off, `csr_parity_en` tied 0) |
| `gear_i`, `rd_phase_i`, `wr_phase_i`, `t_phy_wrlat_i`, `t_rddata_en_i` | the CSR values from the top; `rd_phase` and `wr_phase` have no effect on the DDR4 command path (MC-066) |
| read return | the plane's `rd_dfi_ret_*` handshake to the axi4-plane's return ring (Figure 6.1) |
| DFI pins | `dfi_*` as in Table 4.5, through the stages below |

: Table 13.2: `u_dfi_plane` connections

## The DDR4 command encoding

The plane's command path drives one DDR4 command per `dfi_clk` cycle on a single
pin vector, through the shared pin encoder `mc_xddr4_dfi_cmd_formatter`
(shared-chapter Table DC.2). The encoding as corrected on 2026-12-30:

| Command | `ACT_n` | `RAS_n` / A16 | `CAS_n` / A15 | `WE_n` / A14 | Note |
|---|---|---|---|---|---|
| ACT | 0 | row A16 | row A15 | row A14 | with ACT_n low the three pins are row address bits; diorite's rows are 15 bits (A14..A0), so A16 and A15 are driven 0 and A14 is the row's top bit. The whole row is also on `dfi_address` (BUG-025) |
| MRS | 1 | 0 | 0 | 0 | BUG-024 |
| REF | 1 | 0 | 0 | 1 | BUG-024 |
| idle | | | | | DESELECT (`CS_n` high), not NOP (BUG-025) |

: Table 13.3: DDR4 command pins as the formatter drives them (`mc_xddr4_dfi_cmd_formatter.sv:46-52`, `:107-175`)

CA parity, when enabled, is the even parity over every pin once: `ACT_n`,
`RAS_n`, `CAS_n`, `WE_n` (counted once each, whatever they carry) and the
address pins (`mc_xddr4_dfi_cmd_formatter.sv:207-212`); diorite never enables
it.

## Static ODT

### Figure 13.2: static ODT window in mc_dfi_4p0_plane: one level, gated by init done, onto every rank, synchronized to dfi_clk

![static ODT window in mc_dfi_4p0_plane](../assets/graphviz/68_diorite_dfi_static_odt.png)

**Source:** [68_diorite_dfi_static_odt.dot](../assets/graphviz/68_diorite_dfi_static_odt.dot)

The DFI 4.0 plane drives `dfi_odt_o` (shared chapter, Table DC.7). Until
2026-12-30 this window was built in `diorite_core`; the Micro Architect ruled
it into the plane (BUG-031) and the core now only wires `odt_static_i`
(`PHY_TIMING.odt_static`, reset 1) and `dfi_odt_o`
(`diorite_core.sv:1383`, `:1408`). In the plane: `w_odt_on_src =
odt_static_i & init_done_i` (`mc_dfi_4p0_plane.sv:399`), through a three-flop
`cdc_synchronizer` (`u_odt_sync`, `g_odt_sync`, `DFI_CDC_EN` 1) into
`dfi_clk`, or through one reset flop on a one-clock build (`g_odt_reg`), and
replicated onto every rank (`mc_dfi_4p0_plane.sv:389-415`). Behaviour is
unchanged. The plane's test is
`common-ip/dv/tests/macro/test_mc_dfi_4p0_plane.py` (8 cells). ODT is low through power-up and the init MRS
chain, high from init done, and low again when a restart drops `init_done`.
ODT is static: it does not follow the write and read commands. The
termination values the DRAM applies are set by the mode registers (`RTT_NOM`,
`RTT_WR`, `RTT_PARK`; all three reset to off).

## Write-data offset

### Figure 13.3: diorite_core write-data offset stage: data and mask trail the write enable by 0 to 3 dfi_clk cycles

![diorite_core write-data offset stage](../assets/graphviz/69_diorite_dfi_wrdata_offset.png)

**Source:** [69_diorite_dfi_wrdata_offset.dot](../assets/graphviz/69_diorite_dfi_wrdata_offset.dot)

DFI's `tphy_wrdata` is the delay between the write-enable and the write data.
The core takes the plane's write data and mask and passes them through a delay
line of `T_PHY_WRDATA_MAX` = 3 stages (`r_wrdata_dly[3]`, `r_wrmask_dly[3]`, no
reset: only cycles an enable marked are consumed), with the tap chosen by
`PHY_TIMING.t_phy_wrdata` (0 to 3, reset 0): tap 0 is the plane's output
unregistered, tap n is stage n - 1. `dfi_wrdata_en_o` is not delayed
(`diorite_core.sv:1428-1451`). The write command to write-enable delay,
`PHY_TIMING.t_phy_wrlat`, is the plane's own.

## Pass-through and tie-offs

`dfi_init_start_o` is the plane's; `dfi_init_complete_i` is accepted and read by
no block (MC-066). The leveling pins belong to the training plane (Chapter 12).
`dfi_rddata_dbi_i` is accepted and unused. `dfi_wrdata_cs_o` and
`dfi_rddata_cs_o` are the plane's.

## Clock crossing (ISSUE-035)

At the design point `aclk` and `dfi_clk` are one clock. When they are two, the
signals the plane reads from the `aclk` domain without a synchronizer are,
as reported by the review and recorded in ISSUE-035: CKE (one flop onto
`dfi_clk`, no second stage), `dfi_reset_n_o` (an `aclk` flop level taken straight
out), and the quasi-static controls read raw in `dfi_clk` (the parity enable,
the memory type, the gear ratio, the PHY delay fields). The static ODT window
above and the training plane's request path have their own synchronizers. With
the two clocks phase-aligned from one clock generator these are synchronous
paths; as two unrelated clocks they are not. No CDC tool was run and no board
XDC exists.

## Open questions and stale comments

- ISSUE-035 as above: whether the DDR4 boards run `aclk` and `dfi_clk`
  phase-aligned decides whether CKE and RESET_n need two-flop synchronizers.
- The plane has no read-busy output, no lost-beat output and no row lane
  (MC-066).
- The static ODT is one level; dynamic ODT per command is not built.

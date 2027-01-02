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

# The DFI 4.0 Plane, `mc_dfi_4p0_plane`

`mc_dfi_4p0_plane` (`common-ip/rtl/macro/mc_dfi_4p0_plane.sv`) is the
family's DFI 4.0 plane. It lives in common-ip and is built by the two DDR4
controllers, andesite and diorite. It is described once, with its block
diagrams, its command path, its latencies and its tables of what each
controller sets, in the shared chapter
[`mc_dfi_4p0_plane`: DFI 4.0 Plane](../../shared_mas/ch_dfi_4p0_plane/01_dfi_4p0_plane.md),
including the DDR4 pin encoder `mc_xddr4_dfi_cmd_formatter`. `andesite_core`
builds the plane as `u_dfi_plane`
(`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:1133-1203`).
This chapter keeps only what is andesite's.

### Figure 11.1: mc_dfi_4p0_plane in andesite_core: the clock crossing, the command path, the write serializer and the read aligner

![mc_dfi_4p0_plane in andesite_core: the clock crossing, the command path, the write serializer and the read aligner](../assets/graphviz/80_andesite_dfi_plane.png)

**Source:** [80_andesite_dfi_plane.dot](../assets/graphviz/80_andesite_dfi_plane.dot)

## Parameters andesite passes

| Parameter | Value | Lines (`andesite_core.sv`) |
|---|---|---|
| `NUM_RANKS`, `NUM_BANKS`, `NUM_BG`, `ROW_WIDTH`, `COL_WIDTH`, `ADDR_WIDTH` | the core's parameters; `NUM_BANKS` 16, `NUM_BG` 4 | `:1134-1139` |
| `DFI_RATE`, `DRAM_BEAT_WIDTH`, `DFI_DATA_WIDTH` | the core's parameters; 2, 64, 128 at the defaults | `:1140-1142` |
| `RD_EN_CYC`, `BL_WORDS` | `RD_EN_CYC_CORE`; 4 at the defaults | `:1143-1144` |
| `RD_MAX_OUTSTANDING` | `RD_RET_DEPTH`; 32 | `:1145` |
| `RD_FIFO_DEPTH` | `RD_RET_DEPTH * BURST_WORDS`; 128 at the defaults | `:1146` |
| `WD_FIFO_DEPTH` | 32 | `:1147` |
| `DFI_CDC_EN` | not passed: the module default, 1 (`mc_dfi_4p0_plane.sv:63`) | |

: Table 11.1: `u_dfi_plane` parameters in andesite_core

## The DDR4 command encoding

The command pins are driven by `mc_xddr4_dfi_cmd_formatter` (`u_formatter`
in `mc_dfi_4p0_cmd_path`, `common-ip/rtl/fub/mc_dfi_4p0_cmd_path.sv:160-187`),
which moved to common-ip on 2026-12-29 and whose encoding was corrected the
same day (BUG-024, BUG-025). The truth table is the JESD79-4 command table
(the formatter's header, `mc_xddr4_dfi_cmd_formatter.sv:18-58`); the
RTL is `:120-182`, and every pin is registered once (`:185-216`).

| Opcode | `ACT_n` | `RAS_n` | `CAS_n` | `WE_n` | `A10` / address | Chip select |
|---|---|---|---|---|---|---|
| idle (`OP_NOP`) and any op with no DDR4 encoding (`OP_MPC`, `OP_REFPB`, self-refresh, power-down) | 1 | 1 | 1 | 1 | | DESELECT: `CS_n` high |
| `OP_ACT` | 0 | row A16 | row A15 | row A14 | row on `dfi_address` | low |
| `OP_RD`, `OP_RDA` | 1 | 1 | 0 | 1 | A10 = 0 / 1 | low |
| `OP_WR`, `OP_WRA` | 1 | 1 | 0 | 0 | A10 = 0 / 1 | low |
| `OP_MRS` | 1 | 0 | 0 | 0 | MR image | low |
| `OP_REF` | 1 | 0 | 0 | 1 | | low |
| `OP_PRE`, `OP_PREA` | 1 | 0 | 1 | 0 | A10 = 0 / 1 | low |
| `OP_ZQCS`, `OP_ZQCL` | 1 | 1 | 1 | 0 | A10 = 0 / 1 | low |

: Table 11.2: DDR4 pin levels per opcode as the formatter encodes them (`mc_xddr4_dfi_cmd_formatter.sv:120-182`); the command pins read in the order ACT_n RAS_n CAS_n WE_n, so MRS is 1000 and REF is 1001

Three rules of the table, each the fix of a defect that every checker of the
time decoded with the same wrong table:

- **`ACT_n` is low for ACT and for nothing else** (`:32-37`, BUG-024).
  With `ACT_n` low a DDR4 device reads `RAS_n`, `CAS_n` and `WE_n` as row
  address bits A16, A15 and A14. Until the fix MRS was driven 0000 and REF
  0001, which a device decodes as an ACTIVATE.
- **ACT carries the row twice** (`:39-48`, BUG-025): A16, A15, A14 on
  `RAS_n`, `CAS_n`, `WE_n`, and the whole row on `dfi_address`. Row bits the
  part does not have arrive as 0. Command-address parity counts every pin
  once, so `dfi_address[16:14]`, which are not pins, are left out of the XOR.
- **Idle is DESELECT**, not NOP (`:50-53`, BUG-025): `OP_NOP` and every op
  without a DDR4 encoding leave `CS_n` high.

The previous revision of this book (command table of 2026-12-28) showed MRS as
`ACT_n` low, `RAS_n` 0, `CAS_n` 0, `WE_n` 0 and REF as 0001; that was the
defect, not the standard. The generated kmap table under
`research-ip/andesite-ddr4-lpddr4/docs/kmaps/generated/01_ddr4_command_table.md`
still shows the old rows (the last chapter says what to run).

Bank index on the pins: the command path puts the 4-bit flat bank index on
`dfi_bank_o` and the group, derived by the scheduler's stand-in, on
`dfi_bg_o`; a PHY takes BA from `dfi_bank_o[1:0]`
(`andesite_core.sv:30-44`).

## Facts of the plane as andesite uses it

- **One command phase.** The command pins are single-phase although
  `DFI_RATE` is 2: one command per `dfi_clk` cycle, no row lane (MC-066).
  `DFI_PHASE.rd_phase` and `wr_phase` reach the plane and are unused there
  (`mc_dfi_4p0_plane.sv:417-418`).
- **`dfi_cke_o`.** `cke_i` is an `aclk` level from the init sequencer; one
  `dfi_clk` flop captures it with no synchronizer
  (`mc_dfi_4p0_plane.sv:379-385`; ISSUE-035).
- **`dfi_init_complete_i`.** It crosses to `aclk` through `u_cdc` and the
  result is dropped (`mc_dfi_4p0_plane.sv:179`, `:251`, `:417`); the init
  sequencer does not wait for the PHY (MC-066).
- **DBI.** The serializer is built with DBI support, its DBI input is tied
  to 0 and the read DBI output is open (`andesite_core.sv:1158`, `:1163`);
  both enable inputs are tied to 0 whatever MR5 holds (`:1170-1171`,
  BUG-028).
- **ODT is in the plane.** `mc_dfi_4p0_plane` drives `dfi_odt_o`
  (`mc_dfi_4p0_plane.sv:151`): `w_odt_on_src = odt_static_i & init_done_i`
  (`:399`), a three-flop `cdc_synchronizer` `u_odt_sync` into `dfi_clk`
  (`:401-406`; the plane is built crossing here, `DFI_CDC_EN` at its default
  1), and `dfi_odt_o = {NUM_RANKS{w_odt_on}}` (`:415`). `andesite_core` only
  wires `odt_static_i` and `dfi_odt_o` (`andesite_core.sv:1172`, `:1197`).
  The window moved from `andesite_core` into the plane on 2026-12-30 by the
  Micro Architect's ruling (BUG-031); behaviour is unchanged. It is a
  window, high from init done whatever the command, not a per-command policy:
  no RTT_WR or RTT_NOM switching around a write. `dfi_wrdata_cs_o` and
  `dfi_rddata_cs_o` are tied to 0 (`mc_dfi_4p0_plane.sv:372-373`).
- **Testbench.** The top testbench widens the single-phase pins to the
  multi-phase bus of its PHY model
  (`research-ip/andesite-ddr4-lpddr4/dv/tb/andesite_core_tb.sv`).

## Blocks in `rtl/fub/` that nothing instantiates

Five andesite source files under
`research-ip/andesite-ddr4-lpddr4/rtl/fub/` define modules that no module
in `mem-ctrl-ip` instantiates. They are named here once so that a reader
does not look for them in the design.

| File | Note |
|---|---|
| `andesite_dfi_signal_pack.sv` | |
| `andesite_powerdown_ctrl.sv` | andesite has no power-down control in the built design |
| `andesite_odt_ctrl.sv` | The per-rank ODT policy form; the pin is driven by the static ODT window in `mc_dfi_4p0_plane.sv:389-415` instead (BUG-031) |
| `andesite_addr_mapper.sv` | Compiled by `andesite_core.f`; the address map in use is the common `mc_addr_mapper` inside the axi4-plane |
| `andesite_smoke.sv` | |

: Table 11.3: andesite blocks that are not instantiated

`andesite_cmd_arbiter.sv` was the sixth; it moved to `rtl/fub/archive/` on
2027-01-02 (ISSUE-037). The common pick core replaced it.

The andesite blocks that are instantiated are the scheduler plane, the
page-policy counters, the command-history checker (optional), the core, the
two tops and the register block. Every other DDR4 block andesite runs is a
common-ip `mc_xddr4_*` module.

## Open questions

The open items of this chapter are collected in the last chapter.

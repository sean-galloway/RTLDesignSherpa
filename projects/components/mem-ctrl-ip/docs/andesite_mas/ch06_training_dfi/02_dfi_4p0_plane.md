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
family's DFI 4.0 plane. It lives in common-ip; andesite is its only user
today, and it instantiates one andesite block, the command formatter.
`andesite_core` builds it as `u_dfi_plane` (`andesite_core.sv:993-1061`).

The plane does three things: it carries the command word, the write data
and the read data between `aclk` and `dfi_clk`; it turns the command word
into DDR4 pin levels; and it places the write data and the read enable on
the DFI bus at the latencies the PHY asks for.

### Figure 11.1: mc_dfi_4p0_plane in andesite_core: the clock crossing, the command path, the write serializer and the read aligner

![mc_dfi_4p0_plane in andesite_core: the clock crossing, the command path, the write serializer and the read aligner](../assets/graphviz/80_andesite_dfi_plane.png)

**Source:** [80_andesite_dfi_plane.dot](../assets/graphviz/80_andesite_dfi_plane.dot)

## Parameters andesite passes

| Parameter | Value | Lines |
|---|---|---|
| `NUM_RANKS`, `NUM_BANKS`, `NUM_BG`, `ROW_WIDTH`, `COL_WIDTH`, `ADDR_WIDTH` | the core's parameters | `:994-999` |
| `DFI_RATE`, `DRAM_BEAT_WIDTH`, `DFI_DATA_WIDTH` | the core's parameters; 2, 64, 128 at the defaults | `:1000-1002` |
| `RD_EN_CYC`, `BL_WORDS` | `RD_EN_CYC_CORE`; 4 at the defaults | `:1003-1004` |
| `RD_MAX_OUTSTANDING` | `RD_RET_DEPTH`; 32 | `:1005` |
| `RD_FIFO_DEPTH` | `RD_RET_DEPTH * BURST_WORDS`; 128 at the defaults | `:1006` |
| `WD_FIFO_DEPTH` | 32 | `:1007` |
| `DFI_CDC_EN` | not passed: the module default, 1 (`mc_dfi_4p0_plane.sv:60`) | |

: Table 11.1: `u_dfi_plane` parameters in andesite_core

## Blocks inside the plane

| Instance | Module | Lines in `mc_dfi_4p0_plane.sv` | What it does |
|---|---|---|---|
| `u_cdc` | `mc_dfi_cdc` | `:221-260` | Asynchronous FIFOs between `aclk` and `dfi_clk`: command, write data, write token, read data, and the init-start and init-complete tokens (`common-ip/rtl/fub/mc_dfi_cdc.sv:128-312`) |
| `u_cmd_path` | `mc_dfi_4p0_cmd_path` | `:268-298` | Unpacks the command word, routes the address, formats the pins |
| `u_wr` | `mc_dfi_wr_serializer`, `HAS_DBI` 1 | `:304-322` | Places the write data, mask and enable at the write latency |
| `u_rd` | `mc_dfi_rd_aligner`, `HAS_CAL_CAPTURE` 0 | `:328-360` | Drives the read enable, captures the read data, returns the beats |
| CKE flop | one `dfi_clk` flop | `:373-379` | `dfi_cke_o` follows `cke_i` |

: Table 11.2: Blocks inside `mc_dfi_4p0_plane`

`dfi_wrdata_cs_o` and `dfi_rddata_cs_o` are tied to 0 (`:365-366`). The
plane's unused list holds the issuing rank, `init_done_i`, `rd_phase_i`,
`wr_phase_i`, the command path's CKE output and the synchronized
init-complete (`:382-383`).

## The command path and andesite's formatter

### Figure 11.2: mc_dfi_4p0_cmd_path and andesite_dfi_cmd_formatter: unpack, route the address, encode the DDR4 pins, register them

![mc_dfi_4p0_cmd_path and andesite_dfi_cmd_formatter](../assets/graphviz/81_andesite_dfi_cmd_path.png)

**Source:** [81_andesite_dfi_cmd_path.dot](../assets/graphviz/81_andesite_dfi_cmd_path.dot)

`mc_dfi_4p0_cmd_path` (`common-ip/rtl/fub/mc_dfi_4p0_cmd_path.sv`) unpacks
the word `{ap, col, row, bg, bank, rank, op}` (`:99`), selects what goes on
the address pins for each opcode (`:132-158`), and instantiates
`andesite_dfi_cmd_formatter` as `u_formatter` (`:160-187`). It also raises
the read-fire and write-fire strobes for the aligner and the serializer
(`:191-201`).

`andesite_dfi_cmd_formatter`
(`research-ip/andesite-ddr4-lpddr4/rtl/fub/andesite_dfi_cmd_formatter.sv`)
encodes the opcode into pin levels (`:69-114`) and registers every pin once
(`:117-150`).

| Opcode | `act_n` | `ras_n` | `cas_n` | `we_n` |
|---|---|---|---|---|
| `OP_ACT` | 0 | 1 | 1 | 1 |
| `OP_RD`, `OP_RDA` | 1 | 1 | 0 | 1 |
| `OP_WR`, `OP_WRA` | 1 | 1 | 0 | 0 |
| `OP_MRS` | 0 | 0 | 0 | 0 |
| `OP_REF` | 0 | 0 | 0 | 1 |
| `OP_PRE`, `OP_PREA` | 1 | 0 | 1 | 0 |
| `OP_ZQCS`, `OP_ZQCL` | 1 | 1 | 1 | 0 |
| any other, including `OP_MPC` and `OP_REFPB` | 1 | 1 | 1 | 1 |

: Table 11.3: Pin levels per opcode, as the RTL encodes them (`andesite_dfi_cmd_formatter.sv:76-106`)

The chip select of the addressed rank is low whenever the memory type is
DDR4, and every chip select is high for any other memory type
(`:108-113`). The registered address is the row for `OP_ACT` and the
column value otherwise (`:140`); a parity bit over the command and address
is produced when parity is enabled (`:145-148`).

Table 11.3 is the RTL as it stands. The rows for `OP_MRS` and `OP_REF`
drive `act_n` low; this is raised in the last chapter.

## Facts of the plane as andesite uses it

- **One command phase.** The command pins are single-phase although
  `DFI_RATE` is 2. The top testbench widens them to the multi-phase bus of
  its PHY model (`research-ip/andesite-ddr4-lpddr4/dv/tb/andesite_core_tb.sv:262-302`).
- **`dfi_cke_o`.** `cke_i` is an `aclk` signal from the init sequencer; it
  is captured by one `dfi_clk` flop with no synchronizer
  (`mc_dfi_4p0_plane.sv:373-379`).
- **`dfi_init_complete_i`.** It crosses to `aclk` through `u_cdc` and the
  result is not used; the init sequencer does not wait for it.
- **Write DBI.** The serializer is built with DBI support and its DBI
  input is tied to 0 (`andesite_core.sv:1018`); the read DBI output is
  open (`:1023`).
- **Phase placement.** `rd_phase_i` and `wr_phase_i` reach the plane and
  are unused there.

## Blocks in `rtl/fub/` that nothing instantiates

Six andesite source files under
`research-ip/andesite-ddr4-lpddr4/rtl/fub/` define modules that no module
in `mem-ctrl-ip` instantiates. They are named here once so that a reader
does not look for them in the design.

| File | Note |
|---|---|
| `andesite_cmd_arbiter.sv` | The common scheduler core does the pick |
| `andesite_dfi_signal_pack.sv` | |
| `andesite_powerdown_ctrl.sv` | andesite has no power-down control in the built design |
| `andesite_odt_ctrl.sv` | andesite drives no ODT pin |
| `andesite_addr_mapper.sv` | Compiled by `andesite_core.f`; the address map in use is the common `mc_addr_mapper` inside the axi4-plane |
| `andesite_smoke.sv` | |

: Table 11.4: andesite blocks that are not instantiated

The andesite blocks that are instantiated are: the init sequencer, the
mode register, the refresh control, the ZQ control and its MPC child, the
page-policy counters, the command-history checker (optional), the three
training interfaces, and the DFI command formatter.

## Open questions

The open items of this chapter are collected in the last chapter.

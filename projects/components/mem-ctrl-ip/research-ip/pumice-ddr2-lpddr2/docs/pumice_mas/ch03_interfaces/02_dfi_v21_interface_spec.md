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

# DFI v2.1 Master Protocol

> This chapter is the wire-level contract of the controller's DFI 2.1 master
> face -- what's driven, what's tied, what's sampled, what's deferred.
>
> The interface is implemented by `mc_dfi_2p1_plane` (section 2.4):
> `mc_dfi_cmd_path` (around `mc_xddr2_cmd_formatter`) drives the
> command bus, `mc_dfi_wr_serializer` drives write data,
> `mc_dfi_rd_aligner` captures read data, and `mc_dfi_cdc` holds the FIFOs
> between `aclk` and `dfi_clk` (an asynchronous crossing, or synchronous FIFOs
> when `DFI_CDC_EN` = 0).

---

## DFI Spec Reference

Canonical: the DFI 2.1 specification (Denali cleartext copy at
`/home/seang/github/cold_storage/MemorySpecs/`). The controller covers the
subset of DFI 2.1 sub-interfaces needed for DDR2/LPDDR2 operation; higher-version
sub-interfaces are not driven.

## Sub-Interface Support Summary

| Sub-Interface       | Direction        | Supported? | Notes                                                 |
|---------------------|------------------|------------|-------------------------------------------------------|
| Command             | Controller -> PHY | Yes        | Per-phase; columns on `rd_phase` / `wr_phase`, every other command on `row_phase` |
| Write-Data          | Controller -> PHY | Yes        | `dfi_wrdata` presented at `t_phy_wrlat` after WR fire |
| Read-Data           | PHY -> Controller | Yes        | `dfi_rddata_en` at `t_rddata_en` after RD fire; captured on `dfi_rddata_valid` |
| Status (init)       | Both             | Yes        | `dfi_init_start` / `dfi_init_complete` only           |
| Update              | Both             | No         | `ctrlupd_*` / `phyupd_*` not driven in v1             |
| Training            | Both             | No         | PHY-side (`a7ddrphy` self-trains at startup)          |
| Frequency Change    | Both             | No         | No use case                                           |
| Low-Power           | Controller -> PHY | No         | No PHY-side low-power coordination                    |
| Error / CRC         | -                | No         | Not used in DDR2/LPDDR2 here                          |

## Clock and CDC

The DFI pin bus is driven in the `dfi_clk` domain. `mc_dfi_cdc` inside
`mc_dfi_2p1_plane` carries the command, write-data and read-data streams and
the init handshake between `aclk` and `dfi_clk`:

- **`DFI_CDC_EN` = 1** (the `pumice_top` default): asynchronous gaxi FIFOs with
  Gray pointers, for a PHY clock unrelated to `aclk`.
- **`DFI_CDC_EN` = 0**: `aclk` and `dfi_clk` are one clock and the FIFOs are
  synchronous, with no synchroniser latency. The Nexys A7 build ties
  `dfi_clk` to the controller clock and builds this form.

The datapath unit is the whole DFI word, so one FIFO word is one `dfi_clk`
cycle and the path is bubble-free at rate. `pumice_core` sizes the FIFOs:

| FIFO | Depth | Why |
|---|---|---|
| Command | `DFI_CMD_FIFO_DEPTH` (32) | Absorbs the command release line |
| Write data | 32 | Write data is staged `CMD_DELAY` cycles ahead of its command |
| Read data | `RD_RET_DEPTH * BURST_WORDS` | `dfi_rddata_valid` cannot be back-pressured, so the FIFO covers every read the return FIFO can hold in flight |
| Aligner outstanding reads | `RD_RET_DEPTH` | Same bound |

: Table 3.2.1: DFI plane FIFO depths

`a7ddrphy` handles any further gearing to the DRAM clock.

## Command Sub-Interface

### Phase Topology

The command bus is `per-phase x DFI_RATE` wide. `dfi_address_o` is
`ROW_WIDTH * DFI_RATE`, `dfi_bank_o` is `$clog2(NUM_BANKS) * DFI_RATE`, and each
control strobe (`dfi_cas_n_o` / `dfi_ras_n_o` / `dfi_we_n_o`) is
`1 * DFI_RATE`. `mc_dfi_cmd_path` places a READ on `DFI_PHASE.rd_phase`, a
WRITE on `DFI_PHASE.wr_phase` and every other command (ACT, PRE, PREA, REF,
MRS / MRW / MRR) on `DFI_PHASE.row_phase`, and drives NOP-equivalent idle on
the other phases.

**Dual-issue row lane (`DUAL_ISSUE` builds).** The command word can carry a
second command, an ACT or a PRE, beside a column. `mc_dfi_cmd_path` drives it
on `row_phase` of the same DFI word. It runs only on DDR2, with `row_phase`
different from both column phases, one column command per DFI word, and
`SCHED_POLICY.dual_issue` set.

**Sub-word framing.** When one DRAM burst is shorter than one DFI word
(`BL_PUMICE < DFI_RATE`, for example BL4 on x16 at a 1:4 rate), one DFI word
carries `N_SUBCMD = DFI_RATE / BL_PUMICE` column commands, `BL_PUMICE` phases
apart. The values follow the build's gear (`DFI_RATE`, reported read-only by
`DFI_PHASE.gear_ratio`) and the runtime `DFI_PHASE.bl`. At the board point (`DFI_RATE` 2, BL4, x16, 32-bit beat)
`BL_PUMICE` = 2 and `N_SUBCMD` = 1.

### Chip-Select and ODT

`dfi_cs_n_o` and `dfi_odt_o` are each `NUM_RANKS * DFI_RATE` wide (rank inner,
phase outer, as the `DFI_CS_BUS_W = NUM_RANKS * DFI_RATE` packing implies). The
formatter drives the addressed rank's CS_n active for a single-rank command;
init-time REF broadcasts. ODT is driven inside `mc_xddr2_cmd_formatter` /
`mc_xddr2_mode_register` -- there is no standalone `odt_ctrl` block.

### DDR2 vs LPDDR2 Encoding

For `memtype_i = DDR2`, commands use the classic `ras/cas/we/cs` strobe
encoding. For `memtype_i = LPDDR2`, `mc_xddr2_cmd_formatter` takes the memtype branch
and emits bit-exact JESD209-2F CA-bus commands (Table 60): the 10-bit CA bus
over 2 edges packed as a flat 20-bit word on `dfi_address`, with `ras/cas/we`
idle. See `docs/uarch/LPDDR2_CA_ENCODING.md`.

## Write-Data Sub-Interface

`mc_dfi_wr_serializer` presents `dfi_wrdata` / `dfi_wrdata_en` /
`dfi_wrdata_mask` exactly `t_phy_wrlat` `dfi_clk` cycles after the `wr_fire`
strobe from the command path. The write burst arrives from the write record
store as whole DFI words `{last, strb, data}`, ahead of its command: the
scheduler's release line holds every command `CMD_DELAY` cycles so a WRITE's
data is already in the FIFO when the WRITE reaches the pins
([§7.1](../ch07_timing/01_ideal_cadence.md)). The serializer splits each word
into the per-phase data, enable and mask.

`dfi_wrdata_en_o` is `DFI_RATE` wide (one enable per phase). A mask bit of 1
means "do not write this byte" per DFI convention; the mask payload carried from
the CAM is aligned to that convention.

## Read-Data Sub-Interface

`mc_dfi_rd_aligner` drives `dfi_rddata_en_o` (`DFI_RATE` wide) exactly
`t_rddata_en` `dfi_clk` cycles after the `rd_fire` strobe, then captures
`dfi_rddata_i` when `dfi_rddata_valid_i` asserts, packing whole DFI words
(`{last, resp, data}`) into the read FIFO for the crossing back to `aclk`.

### Read-Data Error Handling

`dfi_rddata` carries no error bit in DFI 2.1, and the aligner sets `resp` to
OKAY on every word (`mc_dfi_rd_aligner`), so a read never returns SLVERR from
the DFI side. A missing read shows up as a hang of the return FIFO, and a
beat that arrives with no tracked read raises the plane's `rd_beat_lost`
event (visible to the Ocelus core monitor on a `HAS_MON` build). On the board
`t_rddata_en` is a runtime CSR, the harness adds its own read-data delay, and
`rd_phase` = 0 is correct for `a7ddrphy`.

## Status / Init Sub-Interface

`dfi_init_start_o` and `dfi_init_complete_i` are the only status signals.
`mc_xddr2_init_sequencer` (in `mc_init_plane`) leaves reset, raises
`dfi_init_start`, waits for `dfi_init_complete` from the PHY, then walks the
JEDEC init chain on the init-timing CSRs
([§5.1](../ch05_programming/01_initialization.md)). The handshake crosses in
`mc_dfi_cdc`. The Nexys A7 build ties `dfi_init_complete` high.

## Pin Tie-Offs

| Pin                                    | Tie-off (when applicable)                  |
|----------------------------------------|--------------------------------------------|
| `dfi_ras_n_o` / `dfi_cas_n_o` / `dfi_we_n_o` | Idle in LPDDR2 (command rides the CA bus on `dfi_address`) |
| Update / frequency / low-power buses   | Not present / not driven                   |

## Open Questions / Future Work

- **DFI error / update.** `ctrlupd_*` / `phyupd_*` and a `dfi_error` input are
  not wired in v1; a later revision could add quiet-point update handshaking and
  route read errors to an IRQ.
- **Per-rank CS width form.** The controller produces the flat
  `NUM_RANKS * DFI_RATE` vector form; a PHY expecting a different packing needs a
  thin wrapper at the boundary.
- **DFI 3+ migration.** When the DDR3-LPDDR3 family controller arrives, the
  sub-interface set grows substantially. Swap `mc_dfi_2p1_plane` and add a
  dedicated DFI section in that MAS; keep this one DDR2/LPDDR2-scoped.

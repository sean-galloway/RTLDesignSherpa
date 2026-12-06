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

# MC-037: BC4 on the Fly

**Status:** **Planned (MC-037)**, and **under review**: on-the-fly BC4 saves
I/O power on narrow beats and buys no bandwidth. Kept open pending the Micro
Architect's call on whether to keep it as a power mode or replace it with a
scheduler mode that can move MB/s.

## What DDR3 offers

MR0 `BL = 01` makes every RD and WR choose its burst with A12: A12 = 1 is BL8,
A12 = 0 is BC4 (burst chop: four beats transferred, the other four not driven
on writes and ignored on reads). Fixed BC4 (`BL = 10`) halves every burst.

**Why it is under review.** With on-the-fly BC4 the turnarounds keep their BL8
values: write-to-read is CWL + 4 + tWTR and read-to-write is RL + tCCD + 2 - WL,
exactly as for BL8, and tCCD stays 4 nCK. Only fixed BC4 shortens them. So an
OTF BC4 column occupies the command and data bus for the same time as a BL8
column (JESD79-3, from memory; the specification is not in the repository's
spec folder and must be checked before implementation). The saving is the
four untransferred beats' I/O energy.

## A hazard that exists today

`mc_xddr3_dfi_cmd_formatter` never drives A12 (Chapter 2.12), so if MR0 were
programmed with `BL = 01` every column command would be BC4 while the
controller framed BL8. **Until this mode lands, `MR0.BL` must stay `00`.** A
cheap guard, independent of whether MC-037 proceeds: refuse or flag `BL = 01`
in `mc_xddr3_mode_register` (it already decodes the field, `:135-150`) or in
the host's MR derivation.

## Hook and data path

| Stage | Change | Where |
|-----------|---------------------------|------------------------------------------|
| AXI split | a per-descriptor `bc4` bit, set when the burst covers at most half a BL8 and the half is aligned | `mc_wr_splitter` / `mc_axi_burst_chopper` in `mc_axi4_plane` |
| store | `bc4` carried in the entry and presented with the schedulable vectors (FR-FCFS) or the head record (BANK_PICK) | `mc_storage_plane`; head records on the FIFO store |
| pick cores | pass the bit through to the column payload; **no pick change** | both cores, same parameter |
| command word | one more bit in `CMD_W1` (`mc_scheduler_plane.sv:1202`) and in the DFI plane's `CMD_DW` | scheduler FIFO, `mc_dfi_cdc` |
| formatter | `A12 = !bc4` on RD / RDA / WR / WRA when OTF is enabled; `A12 = 1` otherwise | `mc_xddr3_dfi_cmd_formatter.sv:155-189` |
| write data | mask the unused half of the burst | `mc_dfi_wr_serializer` |
| read data | accept four beats into the slot, return only the requested half | `mc_dfi_rd_aligner`, `mc_rd_return_ring` |

: Table 3.2.1: MC-037 changes by stage

The maintenance extra field (`cmd_extra_o`) is not reused for `bc4`: it is
zero on every demand command by construction
(`r_cmd_extra <= w_maint_grant ? maint_extra_i : '0`,
`mc_cmd_arb_frfcfs.sv:2476`).

## Parameters and CSRs (proposed)

- Build parameter `HAS_BC4_OTF` (default 0) on the planes that carry the bit;
  with 0 the command word is unchanged and pumice / granite are bit-identical.
- CSR field `BC4_OTF_EN` (reset 0), qualified by `MR0.BL == 01`.
- `mc_xddr3_mode_register` already decodes MR0 OTF; no change there.
- Telemetry: BC4 columns issued, by direction.

## Both cores

Neither core changes its pick. FR-FCFS reads `bc4` with the entry; BANK_PICK
with the head record. Because the turnaround timers keep their BL8 values,
`mc_global_timers` needs no BC4 term.

## Done when

The Micro Architect's decision first (keep as a power mode, or replace). If
kept: the power saving estimated from the beats not driven, the MB/s shown
unchanged on the Genesys2 cells, a directed sim showing A12 = 0 only on
`bc4` entries, and pumice / granite bit-identical.

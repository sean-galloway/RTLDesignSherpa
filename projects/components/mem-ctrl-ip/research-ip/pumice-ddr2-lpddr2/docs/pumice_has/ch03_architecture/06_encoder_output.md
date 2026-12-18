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

# Command Formatter and Command Path

Two common-ip modules in the DFI plane translate the scheduler's abstract command into DFI wire signals: `mc_xddr2_cmd_formatter` (memtype-specific encoding and phase placement, with flopped outputs) and `mc_dfi_cmd_path`, which pops the command FIFO, instantiates the formatter (one per packed sub-command), and drives the phase-packed bus to the PHY directly. There is no separate output-packing stage; the earlier `dfi_signal_pack` register stage was removed on 2026-10-11.

## `mc_xddr2_cmd_formatter`

### Purpose

Translate the scheduler's chosen `dram_op_e` plus `(rank, bank, row, col)` into the multi-phase DFI v2.1 control bus. RTL: `common-ip/rtl/fub/mc_xddr2_cmd_formatter.sv`. It is the only place where DDR2 and LPDDR2 differ at the wire plane, and its outputs are strict-flopped.

### Input

The command arrives on `cmd_valid_i` / `cmd_ready_o` (always ready) with `cmd_op_i` (`dram_op_e`), `cmd_rank_i`, `cmd_bank_i`, `cmd_row_i`, `cmd_col_i`, `cmd_len_i`, `cmd_mrr_i` (MRR vs MRW select on the LPDDR2 `OP_MRS` CA word), and the runtime phase-placement knobs `rd_phase_i` / `wr_phase_i`.

### Multi-Phase Output

For `DFI_RATE = N`, every control signal is packed as N phases side by side on the bus (`dfi_address_o`, `dfi_bank_o`, `dfi_cas_n_o`, `dfi_ras_n_o`, `dfi_we_n_o`, `dfi_cs_n_o`, `dfi_odt_o`). The decoded command is placed on its target phase and the other phases emit selected/deselected NOP. The target phase is:

- `rd_phase_i` for `OP_RD` / `OP_RDA`,
- `wr_phase_i` for `OP_WR` / `OP_WRA`,
- phase 0 for everything else (ACT/PRE/REF/MRS have no data-phase contract).

The R/W phase knobs match the PHY's rdphase/wrphase contract (e.g. a7ddrphy DDR2 CL3 nphases=2). Defaults of 0/0 preserve the legacy "everything on phase 0" behavior. `cs_n` is per-rank: `cs_n[r]=0` selects rank `r`; all-ones is a deselected NOP.

### DDR2 Encoding

Combinational truth table per JESD79-2 Table 49:

| op   | cs_n | ras_n | cas_n | we_n | bank | addr           |
|------|------|-------|-------|------|------|----------------|
| NOP  | sel  | 1     | 1     | 1    | -    | -              |
| ACT  | sel  | 0     | 1     | 1    | BA   | row            |
| RD   | sel  | 1     | 0     | 1    | BA   | col (A10=0)    |
| RDA  | sel  | 1     | 0     | 1    | BA   | col + (1<<10)  |
| WR   | sel  | 1     | 0     | 0    | BA   | col            |
| WRA  | sel  | 1     | 0     | 0    | BA   | col + (1<<10)  |
| PRE  | sel  | 0     | 1     | 0    | BA   | A10=0          |
| PREA | sel  | 0     | 1     | 0    | -    | (1<<10)        |
| REF  | sel  | 0     | 0     | 1    | -    | -              |
| MRS  | sel  | 0     | 0     | 0    | MR   | MR data        |

The auto-precharge / all-bank bit is A10. MRS data rides `cmd_row_i` (ROW_WIDTH), not `cmd_col_i` — MR0 = `0x533` needs bit 10, which a 10-bit column field would truncate.

### LPDDR2 Encoding (bit-exact CA bus)

For LPDDR2 the command rides the multiplexed 10-bit CA bus over 2 edges, packed as a flat 20-bit word carried on `dfi_address` (low bits); `ras_n`/`cas_n`/`we_n` stay idle and `cs_n` asserts for the target rank. The two CA edges are already inside the word, so there is no per-DFI-phase command placement.

The CA word is built **bit-exact to JESD209-2F Table 60**, matching the DV BFM's `lpddr_ca` encoder. Layout: `w_lpddr2_ca[i] = CA{i}` rising edge (i = 0..9), `w_lpddr2_ca[10+i] = CA{i}` falling edge. Encoded commands include ACT, RD/RDA, WR/WRA, PRE, PREA, REF (all-bank), REFPB (per-bank), MRW, and MRR; NOP/Deselect drives CA0r..CA3r high. Column bit C0 is implied 0 and never transmitted; the auto-precharge flag lands on CA0f. The transcription reference is `docs/uarch/LPDDR2_CA_ENCODING.md`.

For MRW, `MA0..MA5` map to `CA4r..CA9r`, `MA6/MA7` to `CA0f/CA1f`, and `OP0..OP7` to `CA2f..CA9f`. The init sequencer supplies the full MR index by packing `{MA[5:0], OP[7:0]}` into the ROW field, so MR10/MR63 are reachable.

MRR rides the same `OP_MRS` branch as a mode: `cmd_mrr_i` drives CA3r (`1` for MRR, `0` for MRW), so MRR is MRW with CA3r inverted, bit-exact to JESD209-2F §5.12 — the MA select field packing is unchanged and the OP field is don't-care-zero for MRR. LPDDR2 has no ZQCS/ZQCL opcodes, so those stay on the default NOP branch: ZQ calibration is pure MRW (see `09_training.md`).

> Note: the module's top-of-file header comment still carries a stale "LPDDR2 (TODO)" line from an earlier revision. The body implements the full bit-exact CA encoding above; LPDDR2 reads and writes are functional and pass the sim suite.

### Idle Defaults

When not issuing, every phase is driven to its deselected idle: `cs_n=1, ras_n=1, cas_n=1, we_n=1, bank=0, address=0, odt=0` (DFI v2.1 Table 2 defaults). ODT is owned by this module (there is no standalone `odt_ctrl` block), and it is never asserted: the formatter drives `odt = 0` on every phase, issuing or idle (`mc_xddr2_cmd_formatter.sv:140`). DDR2 ODT is therefore off.

---

## `mc_dfi_cmd_path`

### Purpose

The DFI-clock command path. RTL: `common-ip/rtl/fub/mc_dfi_cmd_path.sv`. It pops the abstract command stream from the CDC command FIFO, unpacks `{op, rank, bank, row, col, ap, mrr}`, drives the formatter, and emits the `wr_fire` / `rd_fire` strobes that the write serializer and read aligner use to place their data phases.

### Behavior

- The formatter's outputs are already registered, so the command path adds no pipeline stage of its own. When one DFI word packs `N_SUBCMD > 1` JEDEC bursts, the path instantiates one formatter per sub-command and merges their phase buses combinationally (address/bank OR, active-low controls AND) before the PHY.
- Bus widths are `DFI_*_WIDTH * DFI_RATE`, so the multi-phase content leaves the formatter in its final layout. The internal `DW = DRAM_BEAT_WIDTH * DFI_RATE` write and read words are split across phases by `mc_dfi_wr_serializer` and `mc_dfi_rd_aligner`.
- `dfi_dram_clk_disable` is not driven by the controller; clock-disable and power-down are documented TODOs (Ch 3.5).
- With `CMD_HISTORY_EN != 0` the path also builds `mc_cmd_history_checker` on the DFI wires (simulation only).

### Multi-Cycle Commands

LPDDR2's 2-edge CA command is not split here. The 20-bit CA word is already packed onto `dfi_address` by `mc_xddr2_cmd_formatter`; the PHY splits it into two DRAM cycles per DFI v2.1.

### Verification

The RTL output round-trips against the DFI BFM: the DDR2 truth table against the JESD79-2 reference, and the LPDDR2 CA bus against the shared `lpddr_ca` encoder/decoder (the same layout the RTL encodes).

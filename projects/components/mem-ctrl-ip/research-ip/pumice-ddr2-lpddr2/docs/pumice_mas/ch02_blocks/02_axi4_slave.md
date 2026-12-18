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

> **Status (2026-12-17): pumice builds the record intakes.** Since memory-controllers MC-043 (2026-12-12) `pumice_core` instantiates `mc_axi4_rec_plane`, whose intakes are `mc_rec_wr_intake` and `mc_rec_rd_intake`. The per-burst intakes `mc_wr_intake` / `mc_rd_intake`, the write splitter and the burst chopper of `mc_axi4_plane` are not built by pumice (granite, gabbro and scoria keep them; their microarchitecture is in [common_mas mc_axi4_plane](../../../../../common-ip/docs/common_mas/ch02_axi4_plane/01_mc_axi4_plane.md)).

# AXI4 Slave + Record Intakes (`mc_rec_wr_intake` / `mc_rec_rd_intake`)

**Modules:** `mc_rec_wr_intake`, `mc_rec_rd_intake`, each wrapping the repo's
`axi4_slave_wr` / `axi4_slave_rd` and a `mc_rec_page_split`
**Location:** `common-ip/rtl/fub/mc_rec_wr_intake.sv`,
`common-ip/rtl/fub/mc_rec_rd_intake.sv`, `common-ip/rtl/fub/mc_rec_page_split.sv`
**Category:** FUB (intakes)
**Parent:** `mc_axi4_rec_plane` (`u_rec_plane.u_wr_intake`, `u_rec_plane.u_rd_intake`)
**Status:** Implemented, built by pumice

---

## Purpose

The intakes take the host's AXI4 transactions whole and turn each one into
**records**: one record per page chunk the transaction touches, where a page
chunk is the address span over which the address map's `(bank, row)` is
constant under the runtime `ADDR_MAP.bank_lsb`. A record is one CAM entry in
the record store; it issues `left` DRAM bursts in column order. There is no
splitter or chopper in front of the intakes: the split is the intake's own
split stage, and its arithmetic is `mc_rec_page_split`.

- `mc_rec_wr_intake` emits write records (`mc_rec_pkg::mc_rec_wr_t`), passes
  the host's W beats through unpadded in AW order, and returns one B per AW.
- `mc_rec_rd_intake` emits read records (`mc_rec_pkg::mc_rec_rd_t`) and drives
  the R channel from the record store's read return (`mc_rec_rd_return`).

Both are FSM-free: a remainder-valid bit, beat counters and error flags.

## Parameters as bound in pumice

`mc_axi4_rec_plane` binds both intakes at `common-ip/rtl/macro/mc_axi4_rec_plane.sv:434`
(write) and `:657` (read). The plane's own values come from `pumice_core`
(`rtl/top/pumice_core.sv:832`).

| Parameter | Value in pumice | Source |
|-----------|-----------------|--------|
| `AXI_ID_WIDTH` / `AXI_ADDR_WIDTH` | `IW` / `AW` (8 / 32 by default) | `pumice_core` `AXI_ID_WIDTH`, `AXI_ADDR_WIDTH` |
| `AXI_DATA_WIDTH` | `DW` = `DFI_DATA_WIDTH` | one AXI beat is one DFI word |
| `AXI_BEATS_PER_BURST` | `BURST_WORDS` | AXI beats per DRAM burst: 1 on the Nexys A7 SKU (32-bit beat over an x16 device, `DFI_RATE` 2, BL4), 2 at BL8 (`ddr2_char_top.sv:240-260`) |
| `MAX_BURSTS` | `REC_MAX_BURSTS` = 255 | record length cap; a longer transfer is cut into more records |
| `HAS_ADDR_MAP` | 1 | each intake owns an `mc_addr_mapper` |
| `RET_FRAMED` (read) | 1 | the return arrives framed by `mc_rec_rd_return` |
| `HAS_MLAST` (read) | `AGG_DEPTH > 0` (0 in pumice's default) | member-boundary mask from the aggregation CAM |
| `SKID_DEPTH_AW` / `_W` / `_B` | 2 / 4 / 2 | module defaults, not overridden |
| `SKID_DEPTH_AR` / `_R` | 2 / 4 | module defaults, not overridden |
| `WINFO_DEPTH` (write) | 4 | module default |
| `OUTST_W` | 8 | in-flight AW / AR counter width (module default) |

: Table 2.2.1: Record-intake parameters as bound in pumice

## Split stage and `mc_rec_page_split`

Each intake presents the **first** record of a transaction straight from the
AXI skid head. If the transaction crosses a chunk end, the remainder
`{addr, beats, id, qos}` is latched (`r_rm_*`) and presents the next record the
following cycle. The skid pops with the first record; while the remainder
is valid the next transaction waits at the skid head. One record per cycle
per direction.

`mc_rec_page_split` (`common-ip/rtl/fub/mc_rec_page_split.sv`) is purely
combinational. For the next requested beat `addr_i` and the beats still to
cover `rem_i` it returns:

| Output | Meaning |
|--------|---------|
| `burst_addr_o` | the record's first DRAM burst, burst-aligned (`:161`; BUG-010 was a beat-aligned column that straddled two bursts) |
| `skip_o` | index of the first requested beat in that burst |
| `keep_o` | index of the last requested beat in the record's last burst |
| `left_o` | DRAM bursts the record covers (`:163`) |
| `beats_o` | requested beats in the record |
| `last_o` | the record ends the transaction (`:148`) |
| `nrec_o` | chunks spanned to the end of the transaction (no intake reads it) |

: Table 2.2.2: `mc_rec_page_split` outputs

The chunk is `2^min(bank_lsb, COL_WIDTH)` device words (`bank_lsb` is clamped
to `COL_WIDTH`, `:91`); with `bank_lsb == COL_WIDTH` (row-major) the chunk is
the page. Every shift by `bank_lsb` is a constant slice per legal position
under a one-hot select (`:109`). With `MAX_BURSTS` below the natural maximum
the record also ends after `MAX_BURSTS` bursts (`g_cap`, `:140`), so a record
ends at its chunk end or at the cap, whichever is first. Software keeps
`log2(DRAM burst words) <= bank_lsb`, so a DRAM burst never spans two chunks;
below that the outputs are undefined (module notes).

The record's burst-aligned address is decoded by the intake's own
`mc_addr_mapper` (`u_addr_mapper`, `mc_rec_wr_intake.sv:337`,
`mc_rec_rd_intake.sv:337`); see [ch02/03](03_addr_mapper.md).

## The record

| Field | Write (`mc_rec_wr_t`) | Read (`mc_rec_rd_t`) |
|-------|-----------------------|----------------------|
| `bank`, `row` | the chunk's bank and row, constant for the record's life | same |
| `col` | column of the first burst, burst-aligned | same |
| `id`, `qos` | the AW's AXI id and AxQOS | the AR's |
| `left` | DRAM bursts covered, 1..`MAX_BURSTS` | same |
| `skip` | beats of the first burst before the request (written with strobe 0) | beats of the first burst before the request (dropped on R) |
| `keep` | index of the last requested beat of the last burst (later beats strobe 0) | index of the last kept beat (later beats dropped) |
| `first` / `last` | first record of the AW (takes the B entry) / last record (record count final) | -- |
| `rlast` | -- | the record holds the AR's last beat |

: Table 2.2.3: Record fields (`common-ip/rtl/includes/mc_rec_pkg.sv`)

The package fields are padded (bank 4, row 18, col 14, id 16, left 9, beat
index 4 bits); each block uses the low bits its own parameters name.

## `mc_rec_wr_intake`

Structure, in flow order:

1. **`axi4_slave_wr` (`u_slave_wr`, `:200`)** -- AW / W / B skids.
2. **Split stage + `mc_rec_page_split` + `mc_addr_mapper`** -- the record on
   `rec_o`. `rec_valid_o` also needs a free W-info entry for an AW's first
   record (`:366`).
3. **W-info FIFO (`u_winfo_fifo`, `:261`)** -- a `gaxi_fifo_sync`, depth
   `WINFO_DEPTH`, `{err, len}` per AW in AW order, pushed with the AW's first
   record (or by an error AW).
4. **W path** -- a good AW's `len + 1` beats pass straight to `wd_*`
   (`:454`, `:457`); `WLAST` is not read. The write CAM counts the beats by
   each record's window and writes the zero-strobe padding itself. A beat
   moves only once its AW's W-info entry is in. An error AW's beats are
   drained and dropped.
5. **B** -- the write CAM's completion (`done_*`, one per AW, AW order, after
   the AW's last record drained) goes straight to B (`:421`). An error AW is
   answered SLVERR once its W is drained and every earlier AW has had its B
   (`:411`, the `r_out` count of AWs pushed whose B has not left, `:434`).

`fub_awready` pops the skid when the AW's first record is pushed (the
remainder is latched by then) or when an error AW's B fires (`:417`).

## `mc_rec_rd_intake`

1. **`axi4_slave_rd` (`u_slave_rd`, `:224`)** -- AR / R skids. With
   `HAS_MLAST` the skid's user field also carries the aggregation CAM's
   member mask.
2. **Split stage + `mc_rec_page_split` + `mc_addr_mapper`** -- the record on
   `rec_o` (`:364`); `rec_mlast_o` carries the mask on the AR's first record
   (`:369`).
3. **R path** -- with `RET_FRAMED = 1` (pumice) every returned beat is forwarded
   and RLAST is the return's own `ret_rlast_i` (`:443`, `:454`); the beat
   window was already applied by `mc_rec_rd_return`.
4. **Error R** -- FIXED and WRAP ARs get no record; once every earlier AR has
   returned its RLAST (`r_out == 0`, `:419`), the intake answers `len + 1`
   SLVERR beats under the AR's id. `r_out` counts one RLAST per AR, or one per
   member when the AR carries a member mask (`:431`).

## Timing

- Combinational from the skid head to `rec_o` (split arithmetic and address
  map); the record is registered one level up, in `mc_axi4_rec_plane`'s
  record register (two deep on the write side, one on the read side), which
  adds one cycle from an AR / AW to its first record in a CAM
  (`mc_axi4_rec_plane.sv:500-547`, `:640-655`).
- One record per cycle per direction. A transaction that spans `n` chunks
  keeps the next transaction waiting at the skid head for `n - 1` cycles
  after its own first record.

## Notes

- **Burst types.** Only INCR is mapped; FIXED and WRAP are answered SLVERR
  (`dbg_aw_slverr_o` / `dbg_ar_slverr_o` pulse). The write intake's
  `dbg_aw_slverr_o` is the core's `w_ev_aw_ragged` ocelus event
  (`rtl/top/pumice_core.sv:947`).
- **Narrow transfers are not supported.** Neither intake reads AxSIZE: an INCR
  narrower than the bus is treated as full width. The per-burst plane put
  `mc_axi4_narrow_pack` in front; the record plane has no narrow pack, and
  `pumice_core` raises an elaboration `$error` for `NARROW_EN = 1`
  (`rtl/top/pumice_core.sv:616`). A host must issue full-width INCR.
- **Sub-beat starts** align down to the beat; WSTRB carries the bytes.
- **AxLEN.** Every legal AxLEN works, AxLEN 0 included: `skip` / `keep` tell
  the store which beats of the first / last burst are padding.
- No outstanding-count parameters per id. Writes are bounded by the write
  CAM's free records and its B release queue, reads by the read CAM's free
  records; both stall the AXI channel by holding the record's ready low.
- The intakes also carry a shared-mapper option (`HAS_ADDR_MAP = 0`, the
  `map_*` ports); pumice does not use it.

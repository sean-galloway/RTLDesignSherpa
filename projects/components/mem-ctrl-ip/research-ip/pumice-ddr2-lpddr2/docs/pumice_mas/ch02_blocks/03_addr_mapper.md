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

> **Status (2026-12-17): this block lives in common-ip.** The RTL is `mc_addr_mapper`. In pumice it is instantiated once inside each record intake of `mc_axi4_rec_plane` (`u_rec_plane.u_wr_intake.g_map.u_addr_mapper`, `u_rec_plane.u_rd_intake.g_map.u_addr_mapper`) since memory-controllers MC-043; the per-burst intakes of `mc_axi4_plane` that held it before are not built by pumice. This chapter keeps pumice's provenance and measured history.

# Address Mapper (`mc_addr_mapper`)

**Module:** `mc_addr_mapper.sv`
**Location:** `common-ip/rtl/fub/`
**Category:** FUB (combinational; no clock)
**Parent:** `mc_rec_wr_intake` / `mc_rec_rd_intake` (one instance each, `HAS_ADDR_MAP = 1`)
**Status:** Implemented

> **Rearchitected:** the SWAG described a three-scheme decoder
> (ROW_MAJOR / BANK_INTERLEAVE / XOR_HASH) selected by a runtime `scheme_active_i`
> mux. That is retired. The live `mc_addr_mapper` has **one** placement knob —
> `bank_lsb_i` — that slides the bank field through the (byte-stripped) column
> region, plus an optional bank XOR-hash. The classic schemes are now just
> settings of `bank_lsb`. There is no scheme selector, no `SYNTH_*` param, and
> no un-synthesized-scheme tie-off.

---

## Purpose

`mc_addr_mapper` decodes a flat `AXI_ADDR_WIDTH`-bit address into the DRAM-plane
`(rank, bank, row, col)` tuple. It is **pure combinational** — no clock, no flop,
no FSM. The output is valid the same cycle as the input. One instance sits in
each record intake and decodes the record's burst-aligned first address
(`mc_rec_page_split` `burst_addr_o`; `common-ip/rtl/fub/mc_rec_wr_intake.sv:337`,
`mc_rec_rd_intake.sv:337`), so the record CAMs store the decoded tuple rather
than the raw AXI address. A record never changes bank or row (the intake cuts
it at the chunk end), so one decode per record is enough; the CAM steps the
column per burst.

The mapper is driven entirely from the `ADDR_MAP` CSR register (see
[`rtl/macro/pumice_csr.rdl`](../../../rtl/macro/pumice_csr.rdl)) via three runtime
inputs; there are no per-scheme build parameters.

## Parameters

| Parameter           | Default | Purpose                                              |
|---------------------|---------|------------------------------------------------------|
| `AXI_ADDR_WIDTH`    | 32      | Flat AXI byte-address width                           |
| `NUM_RANKS`         | 1       | 1, 2, or 4 (rank field width `KW`)                   |
| `NUM_BANKS`         | 8       | 4 or 8 (bank field width `BW = $clog2(NUM_BANKS)`)   |
| `ROW_WIDTH`         | 14      | Row field width `RW`                                 |
| `COL_WIDTH`         | 10      | Column field width `CW`                              |
| `BYTE_OFFSET_WIDTH` | 3       | `log2(device word bytes)`; low bits stripped to word addr. pumice binds `$clog2(DRAM_DEVICE_WIDTH / 8)` (`rtl/top/pumice_core.sv:333`): 1 for the board's x16 device |
| `BG_WIDTH` / `HAS_BG` | 1 / 0 | Bank-group field (andesite delta); 0 in pumice, so `bg_o` is `'0` and the DDR2 layout is unchanged |

## Interface

| Signal        | Direction | Width                    | Description                                        |
|---------------|-----------|--------------------------|----------------------------------------------------|
| `axi_addr_i`  | input     | `AXI_ADDR_WIDTH`         | Flat AXI byte address                              |
| `bank_lsb_i`  | input     | 5                        | Bank-field LSB in the word address (`ADDR_MAP.bank_lsb`) |
| `hash_en_i`   | input     | 1                        | Enable the bank XOR-hash (`ADDR_MAP.hash_en`)      |
| `hash_seed_i` | input     | 8                        | XOR-hash seed (`ADDR_MAP.hash_seed`)               |
| `rank_o`      | output    | `$clog2(max(NR,2))`      | Decoded rank                                       |
| `bank_o`      | output    | `$clog2(NUM_BANKS)`      | Decoded bank                                       |
| `bg_o`        | output    | `BG_WIDTH`               | Decoded bank group; `'0` with `HAS_BG = 0` (unconnected in the record intakes) |
| `row_o`       | output    | `ROW_WIDTH`              | Decoded row                                        |
| `col_o`       | output    | `COL_WIDTH`              | Decoded column                                     |

## The single-knob layout

The address is first stripped of its byte offset to a **word address**:

```
w_word = axi_addr_i[AXI_ADDR_WIDTH-1 : BYTE_OFFSET_WIDTH]   (zero-extended to 32b)
```

The bank field is `BW` bits wide and sits at bit position `bank_lsb` inside the
word address. The column is split **around** the bank into a low part below it
and a high part above it; the row and rank stack above the whole column region at
**invariant** positions:

```
word address (low → high):
  [ col_lo(bank_lsb) | bank(BW) | col_hi(CW - bank_lsb) | row(RW) | rank(KW) ]

  col = { col_hi, col_lo }
  row LSB is always at bit CW + BW      (only the bank slides; the column
                                         auto-splits around it)
```

### Field extraction

The RTL clamps `bank_lsb` to `[0, COL_WIDTH]` first (`w_blsb`), so `col_hi`'s
width `CW - bank_lsb` never goes negative and the row/rank slices stay legal.
The fields are, over 32-bit intermediates:

```
col_lo = w_word & ((1 << bank_lsb) - 1)
bank   = (w_word >> bank_lsb) & ((1 << BW) - 1)
col_hi = (w_word >> (bank_lsb + BW)) & ((1 << (CW - bank_lsb)) - 1)
row    = (w_word >> (CW + BW)) & ((1 << RW) - 1)
rank   = (w_word >> (CW + BW + RW)) & ((1 << KW) - 1)   // 0 when NUM_RANKS == 1
col    = col_lo | (col_hi << bank_lsb)
```

Row and rank sit above the whole column-and-bank field, so their slices are
constant shifts. Column and bank move with `bank_lsb`; since memory-controllers
MC-006 (2026-11-07) neither is a variable shift. The RTL lays the word out once
per legal `bank_lsb` position (`COL_WIDTH + 1` of them, `g_pos`), where every
shift and mask is a constant, and a one-hot decode of the clamped CSR selects
one layout with an AND-OR per output bit. The result is bit-identical to the
shift form above for every `bank_lsb` in `[0, COL_WIDTH]`;
`formal/mc_common/mc_addr_mapper` proves it against the old expression. The
record intakes' `mc_rec_page_split` uses the same one-hot pattern for its chunk
arithmetic.

## The classic schemes are just `bank_lsb` settings

| Legacy scheme          | Equivalent setting                                             |
|------------------------|----------------------------------------------------------------|
| ROW_MAJOR              | `bank_lsb == COL_WIDTH` — bank sits **above** the whole column |
| max BANK_INTERLEAVE    | `bank_lsb == log2(DRAM_BL)` — minimal `col_lo`, so a burst's column walk stays inside one bank while consecutive lines round-robin banks |
| partial interleave     | any `bank_lsb` in between                                      |
| XOR_HASH               | `hash_en == 1`, folded on top of **any** placement above       |

The default `ADDR_MAP.bank_lsb = 0x0A = COL_WIDTH` is therefore ROW_MAJOR.
Software is expected to keep `log2(DRAM_BL) <= bank_lsb <= COL_WIDTH` so a
DRAM burst's column walk never crosses a bank boundary; the RTL clamp enforces
the upper edge. (`DRAM_BL`, not `BL/DFI_RATE` — the mapper indexes device
words, so a burst spans `DRAM_BL` columns here. Both older formulas were
wrong, in opposite directions; pumice BUG-022. The measurement was pumice's
`minimum_bank_lsb_is_measured` FUB test, which is no longer in the pumice
tree; andesite carries the same measurement in
`andesite-ddr4-lpddr4/dv/tests/fub/test_andesite_addr_mapper.py`.)

## Bank XOR-hash

When `hash_en_i` is set, each bank bit is XOR-folded with two row slices and the
seed (a `genvar` loop of width `BW`):

```
bank_hashed[i] = bank_raw[i] ^ row[i] ^ row[MID] ^ hash_seed[i]
  where MID = (i + BW < ROW_WIDTH) ? (i + BW) : (ROW_WIDTH - 1)   // clamped
w_bank = hash_en ? bank_hashed : bank_raw
```

This is the identical fold to the legacy XOR_HASH scheme and defeats
power-of-two-stride hot-banking. `hash_seed_i` is runtime-modifiable, so a
bring-up engineer can change the hash without rebuilding.

## Mirror to the DV address model

This RTL is the bit-exact mirror of the DV-side address model; both must produce
identical `(rank, bank, row, col)` for the same input and the same
`bank_lsb`/`hash_en`/`hash_seed`. The mirror eliminates the class of bugs where
the BFM decodes one way and the controller decodes another. The RTL side is
covered by `formal/mc_common/mc_addr_mapper` (the one-hot slice form against
the shift form) and by the record-intake tests
(`common-ip/dv/tests/fub/test_mc_rec_wr_intake.py`,
`test_mc_rec_rd_intake.py`), which run the intakes across several `bank_lsb`
maps and, at the full level, a hashed map.

## Timing

Purely combinational. The address side is one AND-OR level per output bit
behind the one-hot position decode (the decode is on the quasi-static
`bank_lsb` side), followed by the hash XOR fold and its select. In pumice the
mapper output is not timed into a CAM directly: the intake's record is
registered in `mc_axi4_rec_plane`'s record register before the CAM insert
(`common-ip/rtl/macro/mc_axi4_rec_plane.sv:500-547`, `:640-655`).

## Notes / flags

- `bank_lsb_i` is 5 bits wide, matching `ADDR_MAP.bank_lsb[4:0]`.
- `rank_o` width uses `$clog2(NUM_RANKS > 1 ? NUM_RANKS : 2)` so a single-rank
  build still has a legal 1-bit port; `rank_o` is tied to `'0` when
  `NUM_RANKS == 1`.
- The bank-group field exists only behind `HAS_BG` (andesite); pumice builds
  `HAS_BG = 0`. There is no `scheme_active_i` and no CSR `pslverr` path for
  unsupported schemes; those SWAG concepts are gone.
- The XOR hash keeps a chunk's bank constant (the raw bank and the row are
  both constant across a chunk), so the record intakes' chunk split holds with
  `hash_en` set.

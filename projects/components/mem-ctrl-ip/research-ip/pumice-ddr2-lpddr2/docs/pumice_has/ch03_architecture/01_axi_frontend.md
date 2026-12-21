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

# AXI4 Frontend

The AXI4 frontend is the host-facing boundary of the pumice controller. Since memory-controllers MC-043 (2026-12-10; closed 2026-12-15) it is the common record plane, `mc_axi4_rec_plane`, instantiated in `pumice_core` as `u_rec_plane` (`rtl/top/pumice_core.sv:832`) on the controller clock (`aclk`). It terminates the host AXI4 channels, turns each AR and AW into records, holds the records and the write data, presents the per-bank head records to the scheduler, and frames the read data back onto R. The design is in [mc_record_store.md](../../../../../common-ip/docs/mc_record_store.md) and the plane in [`common_mas` chapter 12](../../../../../common-ip/docs/common_mas/ch12_rec_plane/01_mc_axi4_rec_plane.md).

History: until 2026-10-09 this was the pumice-local `pumice_axi4_plane`; from then until MC-043 it was the common `mc_axi4_plane` (burst splitter and chopper, one CAM entry per DRAM burst) feeding `mc_storage_plane`. Granite moved to the record plane in MC-045 (2026-12-15) and back on 2026-12-18 (959490acf): granite and gabbro run `mc_axi4_plane` with the per-bank FIFO store (`mc_bank_fifo_store`), scoria runs `mc_axi4_plane` with `mc_storage_plane`. The record plane is pumice's alone.

## What the record plane does

- **Intakes** (`mc_rec_wr_intake`, `mc_rec_rd_intake`): AXI4 slave termination (`axi4_slave_wr` / `axi4_slave_rd`), the page split (`mc_rec_page_split`) and the address map (`mc_addr_mapper`). An INCR transfer is cut where the mapped (bank, row) changes: every `2^min(bank_lsb, COL_WIDTH)` device words, which is the DRAM page when the map is row-major. Each piece becomes one record, holding a burst-aligned starting column, the count of DRAM bursts (at most `REC_MAX_BURSTS` = 255 per record), and the first and last requested beat inside its first and last burst (so a start that is not aligned to a DRAM burst is handled; memory-controllers BUG-010).
- **FIXED and WRAP bursts** get no record. A write is answered SLVERR on B after its W beats are drained; a read is answered with `ARLEN + 1` SLVERR beats once every earlier read has returned.
- **Narrow transfers** are not supported: `NARROW_EN` must be 0 and a narrow INCR is treated as full width.
- **Record CAMs** (`mc_rec_wr_cam`, `mc_rec_rd_cam`): `NUM_ENTRIES` records per direction (default 16). The write CAM's data sits in a pool of `N_SRAM_SLOTS` burst slots (default `= NUM_ENTRIES`), taken from a free list and reclaimed out of order as bursts drain to the DFI plane.
- **Head records** (`mc_bank_head_records`, one per direction): the exact oldest and next record of each bank, the row-hit lookup lane (`CAM_LOOKUP`) and the per-bank record counts (`SCHED_BANK_CNT_RD0..3`, `SCHED_BANK_CNT_WR0..3`).
- **Ordering.** A same-ID issue gate holds a read record until every older record of its ID has issued, so reads of one ID return in AR order. Reads of different IDs may interleave on R at DRAM-burst granularity. Writes return one B per AW, in AW order, from a release queue of `2 x NUM_ENTRIES`; an AW's B leaves after its last record has drained.
- **Read return** (`mc_rec_rd_return`): a plain FIFO in issue order, `RD_RET_DEPTH` bursts deep (default 32). The plane frames each burst with its AR's ID, beat window and RLAST.
- **No combining.** There is no snarf (read-from-write forwarding), no write merge and no read merge. With `AGG_DEPTH > 0` the aggregation CAM (`mc_agg_wr`, `mc_agg_rd`, MC-044) gathers consecutive same-ID sub-burst transactions into one record; each AW still gets its own B and each AR its own RLAST. MC-044 is deferred and `AGG_DEPTH` defaults to 0.

Pumice instantiates the plane with `AXI_BEATS_PER_BURST = BURST_WORDS`, so one AXI beat equals one DFI word, and `COL_STRIDE = (BURST_WORDS x DW/8) >> BYTE_OFFSET_WIDTH` device words per burst. Sub-DFI-word bursts are expanded downstream in `mc_dfi_2p1_plane`.

## What pumice configures

### Address mapping (`mc_addr_mapper`)

Each intake instantiates the common `mc_addr_mapper` (`common-ip/rtl/fub/mc_addr_mapper.sv`). There is no pumice-local mapper. The mapping knobs are runtime CSRs in `ADDR_MAP`:

| Field | Width | Role |
|-------|-------|------|
| `ADDR_MAP.bank_lsb` | 5 | Bank-field LSB in the byte-offset-stripped word address (reset `0x0A`) |
| `ADDR_MAP.hash_en`  | 1 | Enable bank XOR-hash (reset 0) |
| `ADDR_MAP.hash_seed`| 8 | XOR-hash seed (reset 0) |

#### Mapping function (single knob: `bank_lsb`)

There is no scheme selector. `ADDR_MAP.bank_lsb` places the bank field within the byte-offset-stripped word address (`word = axi_addr >> BYTE_OFFSET_WIDTH`). The column splits around the bank; row and rank stack above the column region and their positions are invariant:

```
word address, low -> high:
[ col_lo(bank_lsb) | bank(BW) | col_hi(CW - bank_lsb) | row(RW) | rank(KW) ]
col = { col_hi, col_lo }
row LSB is always at CW + BW (invariant; only the bank slides)
```

The RTL clamps `bank_lsb` to `[0, COL_WIDTH]`. The rank field is decoded but the record plane discards it (single rank, Ch 2.1).

#### Classic schemes as `bank_lsb` settings

| Effect              | Setting                                    | Notes                                              |
|---------------------|--------------------------------------------|----------------------------------------------------|
| `ROW_MAJOR`         | `bank_lsb == COL_WIDTH`                     | Bank above the whole column; the reset (`0x0A`) with the default `COL_WIDTH = 10` |
| max `BANK_INTERLEAVE` | `bank_lsb == log2(DRAM_BL)`              | Minimal `col_lo` keeps a DRAM burst inside one bank |
| partial interleave  | any value in between                       | Column splits around the bank                       |

Software keeps `log2(DRAM_BL) <= bank_lsb <= COL_WIDTH` so a DRAM burst's column walk stays inside one bank (pumice BUG-022). A smaller `bank_lsb` also makes the page chunk smaller, so a long transfer becomes more records.

#### Optional bank XOR-hash

When `hash_en` is set, the bank index is XOR-folded with row bits and the seed:

```
bank[i] ^= row[i] ^ row[i + BW] ^ hash_seed[i]
```

The mid-slice index is clamped so it never runs past `ROW_WIDTH`.

### AXI gearing wrapper (`pumice_top_geared`)

`pumice_top_geared` (`rtl/top/pumice_top_geared.sv`) lets the host AXI data width (`HOST_AXI_DATA_WIDTH`, default 128) differ from the core width `DW`. It inserts the repository's formally verified converters (`axi4_dwidth_converter_wr` / `_rd`) in front of `pumice_top`; when `HOST_AXI_DATA_WIDTH == DW` they are bypassed by generate. The wrapper requires a power-of-two ratio between the two widths. It forwards every `pumice_top` parameter, including `AGG_DEPTH` and `RD_ISS_PIPE`.

### Observed status registers

- `STATUS.init_done`: initialization complete.
- `SCHED_BANK_CNT_RD0..3`, `SCHED_BANK_CNT_WR0..3`: records allocated per bank.
- `STORE_STATS_MERGE`, `STORE_STATS_RD_MERGE`: with `AGG_DEPTH > 0`, the AWs and ARs that joined an aggregation entry; 0 otherwise.
- `PERF_AR_STALL`, `PERF_RDQ_OCC_*`, `PERF_RD_LAT_*` (with `PUMICE_PERF_CNT = 1`): AR stall cycles, read occupancy and AR-to-first-R latency (Ch 6.3).

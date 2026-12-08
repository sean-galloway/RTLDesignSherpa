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

> **Common-ip block.** The RTL is `mc_bank_head_records` inside `mc_storage_plane`; its microarchitecture is owned by [common_mas chapter 3, `mc_bank_head_records`](../../../../../common-ip/docs/common_mas/ch03_storage_plane/01_mc_storage_plane.md). This page records how pumice builds it and what was measured on pumice (TASK-063).

# Head-Record CAM Store (`mc_bank_head_records` on the pooled CAM)

**Module:** `mc_bank_head_records.sv` (two instances, `u_wr_heads` and `u_rd_heads`)
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parent:** `mc_storage_plane`
**Status:** Implemented; built in full by pumice's `HEAD_REC_STORE = 1` configuration

## Purpose

The head records are the storage-to-scheduler contract that BANK_PICK (`mc_cmd_arb_bank`) picks from: per bank and direction, the oldest schedulable entry (`head`) and the one behind it (`head2`), registered as `mc_head_rec_t` (vld, slot, behind_empty, behind_same_row, age_exceed, hit). The record carries no row and no column; BANK_PICK looks the command payload up by slot. Pumice's default build (the per-entry arbiter) instantiates the records too but reads nothing from them: its pick and its open-row demand both use the per-entry vectors.

With `HEAD_REC_STORE = 1` the pooled CAM store becomes the **head-record CAM store**: BANK_PICK runs on it, and the records gain the CAM-side features below. The store is the configuration the Micro Architect set as the target of pumice TASK-063: one scheduler implementation, BANK_PICK, using the CAM wherever it buys performance.

### Figure 2.2: The head-record CAM store (`mc_bank_head_records` on a pooled CAM)

![The head-record CAM store](../assets/graphviz/17_head_rec_store.png)

**Source:** [17_head_rec_store.dot](../assets/graphviz/17_head_rec_store.dot) (derived from the common MAS figure, kept in step)

## What pumice builds

| `pumice_core` parameter | Store parameter | With `HEAD_REC_STORE = 1` | Default build |
|---|---|---|---|
| `HEAD_REC_EXACT` (1) | `HEAD_EXACT` | exact records when `BANK_CAM_DEPTH = 0` and `HEAD_HIT_FIRST = 0`; the board configuration sets 0 (lagged) | 0 |
| `CAM_LOOKUP` (`MC_LU_ROW_HIT`) | `CAM_LOOKUP` | the row-hit lookup lane | `'0` |
| (none) | `BANK_CNT` | 1: the per-bank counts, on `SCHED_BANK_CNT_RD0..3` / `SCHED_BANK_CNT_WR0..3` | 0 (the CSRs read 0) |
| `BANK_CAM_DEPTH` (0) | `BANK_CAM_DEPTH` | > 0: the per-bank CAM store, lagged records | 0 |
| `HEAD_HIT_FIRST` (0) | `HIT_FIRST` | rank (hit, then age) in each bank; forces lagged records | 0 |

: Head-record CAM store parameters in pumice_core

`pumice_core` derives `HR_EXACT = HEAD_REC_STORE && HEAD_REC_EXACT && BANK_CAM_DEPTH == 0 && !HEAD_HIT_FIRST` and `HR_LOOKUP = HEAD_REC_STORE ? CAM_LOOKUP : '0` (`rtl/top/pumice_core.sv:528-547`). With `HEAD_REC_STORE = 0` every one of them is off and the records are bit for bit those of the default build.

## Exact or lagged records

**Lagged** (`HEAD_EXACT = 0`): the records are registered from this cycle's CAM flops, so they lag a push or a pop by one cycle and BANK_PICK's pop shadow covers it. **Exact** (`HEAD_EXACT = 1`, scoria TASK-013): the CAMs report their next-edge events (`mc_store_ev_t`: insert, pop, resync, alloc, free) and the records register the post-edge state. The exact form puts the scheduler's fire, the CAM pop and the record's next state in one cycle. On the Nexys A7 at 75 MHz its first form was 19 levels and -1.13 ns; after the late-pop restructure (every term but the pop formed from flops once per entry) two builds of the same RTL still landed at +0.002 and -0.835 ns, which is placement noise, not closure. The board configuration therefore runs the lagged records (`HEAD_REC_EXACT = 0`).

| Bitstream (75 MHz, 0.2 ns budget) | What | WNS ns | LUT / FF |
|---|---|---|---|
| fr38 | the per-entry arbiter (reference) | +0.037 | 44,392 / 34,714 |
| hrcam | exact records, first form | -1.130 | 55,941 / 37,922 |
| hrcam3 | exact, late-pop restructure | -0.286 | 48,508 / 37,901 |
| hrcam6 | lagged records | +0.410 | 53,707 / 38,156 |
| hrcam7 / hrcam8 | lagged, per-entry rank, adaptive switch | +0.226 / +0.251 | 47,444 / 38,145 |
| hrcam10 | lagged, adaptive switch with the owner's close | +0.361 | 47,680 / 38,161 |
| hrcam13 | hrcam10 + lane re-take + alloc-aware `behind_same_row` | +0.386 | 50,050 / 38,152 |

: Head-record CAM store timing and area on the Nexys A7 (pumice TASK-063)

The per-entry rank (each entry ranked once, within its own bank, then one-hot selected per bank) replaced a per-bank re-rank that replicated the 16 x 16 popcounts eight times, about 5 k LUT on this build, with the same records bit for bit.

## The row-hit lookup lane

`MC_LU_ROW_HIT` is, per bank, the oldest candidate whose row is the registered open row, anywhere in the CAM. It ranks on a held per-slot hit (`r_lu_hit`): the direct compare and 16 x 16 older-hit matrix was the 75 MHz cone (-0.29 ns), and the held hit closed it. The lane shows its pick only while it is still a hit, so it is one cycle behind the head's `hit` for a newly opened row. On the lagged store each bank ranks its oldest (A) and second-oldest (B) held hit, and the late CAM pop picks B when it takes A's slot, so the lane is right the cycle after a lane column fires (pumice TASK-063 tweak 1). In the `bank_mix` cell (board geometry) the lane supplies 92-127 of 384 columns. BANK_PICK's consumer is [ch02/26](26_cmd_arb_bank.md).

## `behind_same_row` and the allocation edge

With lookups built, a lagged record's `behind_same_row` also counts the entry the CAM allocates at this edge (tweak 3). Without it a burst's last column, inserted the cycle the column ahead of it fires, read "nothing behind" and took the auto-precharge, re-opening the row for one column: windows random reads split 92 rows against the per-entry arbiter's 31; with it, 62.

## Per-bank counts (`SCHED_BANK_CNT_*`)

`BANK_CNT` keeps, per bank and CAM, the allocated entries (a write from AW admission to eviction, a read from insert to issue) and pumice exposes them read-only at 0x1B0-0x1BC (read CAM) and 0x1C0-0x1CC (write CAM), four 8-bit lanes per register ([ch04/02](../ch04_apb_config/02_csr_map.md)). They are debug only: no scheduler term reads them, because the write-pressure term they would refine is off by measurement.

## Verification

- `common-ip/dv/tests/fub/test_mc_bank_head_records.py`: lookup cells on the pooled and per-bank CAM stores, four mutants killed.
- `common-ip/dv/tests/macro/test_mc_head_rec_store.py` (the `mc_head_rec_store` macro bench, both CAMs and both record instances): the exact records cycle for cycle against a per-bank re-rank.
- `formal/mc_common/mc_head_rec_store`: prove, bmc and cover pass.
- Pumice: `test_pumice_core_head_rec` (pooled, per-bank CAM, no lookups, `bank_mix`), `test_pumice_core_b_order[head_rec]`, `test_pumice_top_bank_cnt[store0/1]` (counts read by name).
- Mutation: with the lane's pop select removed, the `bank_mix` cells hang on both lagged builds.

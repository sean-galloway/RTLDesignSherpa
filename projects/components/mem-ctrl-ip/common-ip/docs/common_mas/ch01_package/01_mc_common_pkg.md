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

# Chapter 1: `mc_common_pkg` — the family package

`mc_common_pkg` is the single source of family-shared types for the memory-controller IPs: the research rocks (pumice DDR2/LPDDR2, scoria DDR3/LPDDR3, andesite DDR4/LPDDR4) and the products (granite DDR2/LPDDR2, gabbro DDR3/LPDDR3). The package was extracted on 2026-10-10 during the Phase 2 common-IP reorganization (`includes/mc_common_pkg.sv:17-18`). Its encodings are the family encodings; the design authority is family doc 01 ([01_mem_ctrl_pkg.md](../../01_mem_ctrl_pkg.md)). The plane-stack context is in the family HAS ([common_has_index.md](../../common_has/common_has_index.md)); this chapter documents only the package contents and the rock-side boundary.

## 1.1 Package role

`mc_common_pkg` holds the types that were previously duplicated, near-identically, across `pumice_pkg`, `scoria_pkg`, and `andesite_pkg` (`includes/mc_common_pkg.sv:19-23`). It is imported directly by every common plane and shared FUB in `common-ip/rtl/` (for example, `macro/mc_axi4_plane.sv:209`, `macro/mc_axi4_rec_plane.sv:64`, `macro/mc_scheduler_plane.sv:26`, `fub/mc_cmd_arb_frfcfs.sv:63`, `fub/mc_addr_mapper.sv:55`) and by the product cores (`perf-efficient-ip/granite-ddr2-lpddr2/rtl/top/granite_core.sv:38`, `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/top/gabbro_core.sv:53`). The package contains no CSR definitions and no build-time knobs of its own; besides types and functions it carries only package parameters: the `mc_scheduler_plane` `SCHED_CORE` select values, the head-record field widths (`includes/mc_common_pkg.sv:136-140`, `:205`), the CAM lookup kinds (`:225-226`) and the record-store extension bit indices `MC_HX_*` (`:249-257`). It is meant to be imported with `::*` at module scope. The record store's own types live in a second package, `mc_rec_pkg` (section 1.8), kept apart so that the blocks which do not build the record store do not carry it in their compile closure.

## 1.2 `memtype_e`

`memtype_e` is a 3-bit packed enum (`includes/mc_common_pkg.sv:41-48`) whose encoding is owned by family doc 01 Table 1.0. Bit [2] is the LP axis; bits [1:0] form a generation field.

| `memtype_e` | Member | `memtype_e[1:0]` | `memtype_e[2]` LP |
|---|---|---|---|
| 3'b000 | MEMTYPE_DDR2 | 2'b00 (generation 2) | 0 |
| 3'b001 | MEMTYPE_DDR3 | 2'b01 (generation 3) | 0 |
| 3'b010 | MEMTYPE_DDR4 | 2'b10 (generation 4) | 0 |
| 3'b100 | MEMTYPE_LPDDR2 | 2'b00 | 1 |
| 3'b101 | MEMTYPE_LPDDR3 | 2'b01 | 1 |
| 3'b110 | MEMTYPE_LPDDR4 | 2'b10 | 1 |
| 3'b011, 3'b111 | reserved | 2'b11 (generation 5, basalt) | — |

The reserved codes (`3'b011` and `3'b111`) are illegal and must decode as an error rather than alias to a legal member (`includes/mc_common_pkg.sv:36-39`).

## 1.3 Shared type inventory

The package exports the following enums, struct, and helper functions. Every item is used by at least one common plane or FUB, except `mc_mon_cfg_t` and `mc_mon_stat_t`, which only the rock cores carry.

| Symbol | Kind | File:line | Notes |
|---|---|---|---|
| `memtype_e` | enum | `includes/mc_common_pkg.sv:41-48` | 3-bit, six legal members, two reserved codes |
| `dram_op_e` | enum | `includes/mc_common_pkg.sv:59-78` | 5-bit superset of legacy 4-bit op tables; `OP_MPC = 5'h10` is the LPDDR4 addition |
| `bank_state_e` | enum | `includes/mc_common_pkg.sv:84-92` | bank-machine state |
| `page_policy_e` | enum | `includes/mc_common_pkg.sv:101-105` | open/close plus reserved; pumice's `PAGE_POLICY_HAPPY_HYBRID` (2'h2) was retired 2026-08-25 |
| `decoded_addr_t` | packed struct | `includes/mc_common_pkg.sv:114-119` | rank/bank/row/col, padded to 4/4/18/14 bits |
| `MC_SCHED_FRFCFS`, `MC_SCHED_BANK_PICK` | parameters | `includes/mc_common_pkg.sv:136-137` | `mc_scheduler_plane` `SCHED_CORE` values (0 = `mc_cmd_arb_frfcfs`, 1 = `mc_cmd_arb_bank`) |
| `MC_HEAD_ROW_W`, `MC_HEAD_SLOT_W` | parameters | `includes/mc_common_pkg.sv:139-140` | head-record field widths: row compare 18 bits (event struct only), slot 8 bits (`NUM_ENTRIES` <= 256) |
| `mc_head_rec_t` | packed struct | `includes/mc_common_pkg.sv:142-184` | storage-to-scheduler per-bank head record (the plane contract); 17 bits, no row or column (section 1.3.1) |
| `MC_HEAD_BANK_W` | parameter | `includes/mc_common_pkg.sv:205` | bank field of `mc_store_ev_t` (`NUM_BANKS` <= 16) |
| `MC_LU_ROW_HIT`, `MC_LU_N` | parameters | `includes/mc_common_pkg.sv:225-226` | CAM lookup kinds: lane index of the per-bank oldest row hit (0) and the lane count (1) |
| `MC_HX_MORE`, `MC_HX_MORE2`, `MC_HX_COLOK`, `MC_HX_GSOON`, `MC_HX_OLDEST`, `MC_HX_W` | parameters | `includes/mc_common_pkg.sv:249-257` | record-store per-slot extension bits (section 1.3.4) |
| `mc_store_ev_t` | packed struct | `includes/mc_common_pkg.sv:259-274` | a pooled CAM's next-edge events (insert, pop, resync, alloc, free) for the head-record CAM store |
| `mc_sched_knobs_t` | packed struct | `includes/mc_common_pkg.sv:285-310` | pick-core policy knobs as runtime values (`RUNTIME_POLICY_KNOBS` research builds) |
| `mc_event_e` | enum | `includes/mc_common_pkg.sv:320-336` | 8-bit Ocelus CORE event codes raised by `mc_monlite` |
| `mc_mon_cfg_t`, `mc_mon_stat_t` | packed structs | `includes/mc_common_pkg.sv:340-371` | `mc_ocelus_plane` configuration and status as the rock cores carry them |
| `mc_perf_stat_t` | packed struct | `includes/mc_common_pkg.sv:379-395` | `mc_perf_counters` snapped shadows at the default widths (section 1.3.5) |
| `mc_pick_evt_t` | packed struct | `includes/mc_common_pkg.sv:402-412` | the command the scheduler fired, at its pick (`mc_scheduler_plane` `pick_evt_o`; section 1.3.5) |
| `is_column_op` | function | `includes/mc_common_pkg.sv:421` | true for RD/RDA/WR/WRA |
| `is_write_op` | function | `includes/mc_common_pkg.sv:425` | true for WR/WRA |
| `is_read_op` | function | `includes/mc_common_pkg.sv:429` | true for RD/RDA |
| `is_refresh_op` | function | `includes/mc_common_pkg.sv:433` | true for REF/REFPB |
| `has_auto_pre` | function | `includes/mc_common_pkg.sv:437` | true for RDA/WRA |
| `is_zq_op` | function | `includes/mc_common_pkg.sv:441` | true for ZQCS/ZQCL |

### 1.3.1 `mc_head_rec_t`: the per-bank head record

The record is what the storage plane hands the scheduler plane for each bank and each direction: the bank's oldest schedulable entry (`head`) and the one behind it (`head2`), and, when the store is a CAM, one more record per CAM lookup kind (section 1.3.3). The record store (`mc_axi4_rec_plane`, chapter 12) adds four record-extension bits in the low end of the struct; every other build drives them 0 and they are pruned. The record's index is its bank, so it carries no bank. It carries no row and no column either: since pumice TASK-051 (2026-10-24) the pick core looks the command payload up by slot from the backend's slot fields, so the record's copies were read by nothing and were removed in pumice TASK-063, together with `MC_HEAD_COL_W` (`includes/mc_common_pkg.sv:142-184`).

| Field | Width | Meaning |
|---|---|---|
| `vld` | 1 | a schedulable entry exists |
| `slot` | `MC_HEAD_SLOT_W` (8) | the entry's slot: the commit / issue handle and the payload lookup index |
| `behind_empty` | 1 | no younger schedulable entry of this bank stands behind this one |
| `behind_same_row` | 1 | a younger entry of this bank on the same row exists, schedulable or still pending (a write whose data has not landed); a last-of-row column may carry auto-precharge only when this is 0 |
| `age_exceed` | 1 | the backend's aging flag (`sched_age_thresh`) |
| `hit` | 1 | row hit against the scheduler's registered row image as of the cycle the record was formed (one cycle stale by contract; the consumer ANDs it with the live safe bits) |
| `gated` | 1 | record store only: a same-id-gated read (the read record CAM's same-id gate is closed); a row candidate, never a column |
| `more` | 1 | record store only: the record has bursts after its next one (left > 1) |
| `more2` | 1 | record store only: and after the one behind that (left > 2); the pick core decides its record lock a cycle ahead on it |
| `gsoon` | 1 | record store only: a gated read whose gate opens soon (the read CAM's `r_gsoon`); a decode hint, never the authority at the fire |

: mc_head_rec_t fields (17 bits)

The four record-store bits are each the record's post-edge value, exact like the rest of an exact record, so the pick core reads them from the record and no slot-indexed CAM lookup sits on its fire cone (memory-controllers MC-043, `includes/mc_common_pkg.sv:166-183`).

### 1.3.2 `mc_store_ev_t`: a CAM's next-edge events

A pooled CAM (`mc_rd_cmd_cam`, `mc_wr_data_cam`) reports what its next clock edge does to its entries, so that `mc_bank_head_records` can register the records of the post-edge state (`HEAD_EXACT`, no one-cycle lag) and keep the per-bank allocated-entry counts (`BANK_CNT`). Every field is a CAM handshake or a flop, and the CAM drives the struct whether anything reads it or not; an unread struct is pruned (`includes/mc_common_pkg.sv:186-205`, struct at `:259-274`). The record store extends it as `mc_rec_pkg::mc_rec_ev_t` with a `step` event (section 1.8).

| Field group | Meaning |
|---|---|
| `ins`, `ins_slot`, `ins_bank`, `ins_row` | a slot becomes schedulable (read: the allocating insert; write: the last data beat of a non-merge fill). It is the youngest schedulable entry of its bank, or the CAM reports `rsync` instead |
| `pop`, `pop_slot` | a schedulable slot leaves the schedulable set (read issue, write commit); at most one per cycle per CAM |
| `rsync`, `rsync_bank` | the candidacy of a bank changed in a way the records do not model (a write merge's first or last beat, a merge-built write CAM's out-of-age fill); the records show that bank invalid for one cycle and rebuild |
| `alloc`, `alloc_slot`, `alloc_bank`, `alloc_row` | an entry is allocated; counted by `BANK_CNT`, and `alloc_row` also feeds `behind_same_row` (a write allocates pending at AW time) |
| `free`, `free_bank` | an entry is released (the count) |

: mc_store_ev_t field groups

The column field `ins_col` was removed with the record's column (pumice TASK-063).

### 1.3.3 CAM lookup kinds (`MC_LU_*`)

A CAM-based store (the pooled CAM store or the per-bank CAM store) can answer questions the age-ordered head records cannot. Each question is a lookup kind: a registered per-bank `mc_head_rec_t` lane formed in `mc_bank_head_records` from the CAM's per-entry flops and carried store to `mc_storage_plane` to `mc_scheduler_plane` to `mc_cmd_arb_bank` as one packed array `mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0]` (lane k = kind k). The `CAM_LOOKUP` parameter of those blocks is a bit mask over the kinds; only the kinds whose bit is set are built. A new kind is a new index here, its formation in `mc_bank_head_records` and its consumer in `mc_cmd_arb_bank`; no port or other path changes. The per-bank FIFO store (`mc_bank_fifo_store`, the gabbro build) has no CAM to look up and `$error`s on a non-zero mask (`includes/mc_common_pkg.sv:207-226`).

| Kind | Index | Lane content | Consumer |
|---|---|---|---|
| `MC_LU_ROW_HIT` | 0 | the bank's oldest candidate on the bank's open row (the registered row image), ranked on a held per-slot hit | BANK_PICK takes it when the bank's head is neither a row hit nor age-exceeded: FR-FCFS inside the bank (common MAS chapter 4) |

: CAM lookup kinds

### 1.3.4 Record-store extension bits (`MC_HX_*`)

The record store keeps, per CAM slot, a small vector of facts about the record in that slot, on `rd_slot_x` / `wr_slot_x` (`MC_HX_W` = 5 bits). They are package parameters only, with no type, so nothing reads them unless a record build does (`includes/mc_common_pkg.sv:228-257`). The scheduler plane's streak cap reads `COLOK` per slot; the pick core reads the same facts from the head record's `gated` / `more` / `more2` / `gsoon` fields instead (section 1.3.1).

| Bit | Index | Meaning |
|---|---|---|
| `MC_HX_MORE` | 0 | the record has bursts after its next one (left > 1) |
| `MC_HX_MORE2` | 1 | and after the one behind that (left > 2): the pick core decides its record lock a cycle ahead on it |
| `MC_HX_COLOK` | 2 | a column candidate (the read CAM's same-id gate is open); a record without it is a row candidate only |
| `MC_HX_GSOON` | 3 | a gated read whose gate opens soon: its predecessor, the ungated older record of its id, had at most 3 bursts left a cycle ago. A decode hint only; `COLOK` stays the authority at the fire |
| `MC_HX_OLDEST` | 4 | the oldest live read record of the CAM: the pick core's within-class tie-break (first-come among equals) |

: Record-store extension bits

### 1.3.5 `mc_perf_stat_t` and `mc_pick_evt_t`

`mc_perf_stat_t` carries the snapped shadows a product core hands to its `PERF_*` CSRs, at `mc_perf_counters`' default widths (48-bit cycle, occupancy-sum and latency-sum counters, 32-bit event counters, a 16-bit occupancy maximum). A core built without its `<PRODUCT>_PERF_CNT` parameter drives it `'0` (`includes/mc_common_pkg.sv:373-395`, memory-controllers MC-042). Its fields are `cycles`, `cmd_rd`, `cmd_rda`, `cmd_wr`, `cmd_wra`, `cmd_act`, `cmd_pre`, `row_hit`, `row_empty`, `row_conflict`, `ar_stall`, `rdq_occ_sum`, `rdq_occ_max`, `rd_lat_sum` and `rd_lat_cnt`.

`mc_pick_evt_t` is the command the scheduler fired, at its pick: the main lane's accept into the release FIFO (`vld`, `op`, `ap`, `bank`, `row`) and the row lane beside it (`act2`, `pre2`, `bank2`, `row2`). `mc_scheduler_plane` drives it on `pick_evt_o`. An observer that classifies against the pick core's state (the row-outcome counters of `mc_perf_counters`) reads this rather than the release FIFO's output, which trails the pick by the release delay (`includes/mc_common_pkg.sv:397-412`, MC-042 review HIGH-1).

### `dram_op_e` encoding

`dram_op_e` is widened to 5 bits so that `OP_MPC` exists once in the family (`includes/mc_common_pkg.sv:21-23`). Values `5'h00` through `5'h0F` are identical to every rock's legacy 4-bit table (`includes/mc_common_pkg.sv:56-57`); the wire-level translation per memtype lives in each rock's DFI command formatter.

| Value | Member | Meaning |
|---|---|---|
| 5'h00 | OP_NOP | no operation |
| 5'h01 | OP_ACT | activate |
| 5'h02 | OP_RD | read |
| 5'h03 | OP_RDA | read with auto-precharge |
| 5'h04 | OP_WR | write |
| 5'h05 | OP_WRA | write with auto-precharge |
| 5'h06 | OP_PRE | precharge |
| 5'h07 | OP_PREA | precharge all banks |
| 5'h08 | OP_REF | all-bank refresh |
| 5'h09 | OP_REFPB | per-bank refresh |
| 5'h0A | OP_MRS | mode register set |
| 5'h0B | OP_ZQCS | ZQ calibration short |
| 5'h0C | OP_ZQCL | ZQ calibration long |
| 5'h0D | OP_SREFE | self-refresh entry |
| 5'h0E | OP_SREFX | self-refresh exit |
| 5'h0F | OP_DPDE | deep-power-down entry |
| 5'h10 | OP_MPC | LPDDR4 multipurpose command; CA-bus encoding per the andesite kmap book |

### `decoded_addr_t` field layout

| Field | Width | Notes |
|---|---|---|
| `rank` | 4 bits | pad to 4; actual width is `$clog2(NUM_RANKS)` |
| `bank` | 4 bits | pad to 4; DDR3 uses 3 |
| `row` | 18 bits | pad to 18; MT41J256M16 uses 15 |
| `col` | 14 bits | pad to 14; MT41J256M16 uses 10 |

## 1.4 Helper-function implementation constraint

Each helper returns a single-line expression (`includes/mc_common_pkg.sv:416-419`). The RTL comment records that multi-line return expressions break yosys' frontend, which is why pumice's formal flow historically had to sv2v-flatten wrappers that imported its package.

## 1.5 What stays rock-side

The three rock packages still exist, but their contents are now thin.

| Rock package | Remaining content | File |
|---|---|---|
| `scoria_pkg` | import/export shim for `mc_common_pkg`, plus the Genesys2 board-point parameters (`SCORIA_G2_*`, scoria TASK-010) | `research-ip/scoria-ddr3-lpddr3/rtl/includes/scoria_pkg.sv:29-52` |
| `andesite_pkg` | import/export shim for `mc_common_pkg` only | `research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_pkg.sv:30-34` |
| `pumice_pkg` | import/export shim plus `addr_map_scheme_e` and `odt_rule_e` | `research-ip/pumice-ddr2-lpddr2/rtl/includes/pumice_pkg.sv:28-61` |

The two product packages, `granite_pkg` and `gabbro_pkg`, are not shims: each is the single place its SKU's structural choices live (store depths, scheduler and AXI knobs, board geometry; `perf-efficient-ip/granite-ddr2-lpddr2/rtl/includes/granite_pkg.sv:16-154`, `perf-efficient-ip/gabbro-ddr3-lpddr3/rtl/includes/gabbro_pkg.sv:24-114`). Neither re-exports `mc_common_pkg`; the product cores import both packages (`granite_core.sv:38-39`, `gabbro_core.sv:53-54`).

`addr_map_scheme_e` is retained only because retired macro/OLD modules still reference the type in regression sentinels (`pumice_pkg.sv:36-47`). `odt_rule_e` is pumice-specific ODT rule select (`pumice_pkg.sv:49-59`).

### Legacy CSR widening argument

The rocks' `PHY_TIMING.memtype` CSR field stays 1-bit wide for Phase 2, with per-rock legacy values (`includes/mc_common_pkg.sv:25-27`; [mc_common_pkg_knobs.md](../../mc_common_pkg_knobs.md)). Pumice maps 0→`MEMTYPE_DDR2` and 1→`MEMTYPE_LPDDR2` at `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top.sv:372-373` (the `w_memtype` declaration sits earlier, at `:181`, because the CSR hookup reads it first: pumice BUG-038). Scoria maps 0→`MEMTYPE_DDR3` and 1→`MEMTYPE_LPDDR3` at `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top.sv:418-419`. Andesite's CSR rebuild is a follow-up: `andesite_core.sv` currently takes `memtype_i` as a top-level port (`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:91`) and no `andesite_top.sv` exists yet, so the legacy cast site is not yet in RTL.

The same config block in pumice and scoria also carries a page-policy cast warning: `REFRESH_TUNING.page_policy_or` uses a software encoding while `page_policy_e` uses OPEN=0/CLOSE=1. The RTL comment records that the old raw cast made software-OPEN run CLOSE and software-CLOSE run HYBRID, corrupting the open_page/reorder config axis (issue #42). Both tops now decode the field explicitly: 1 = OPEN, 2 = CLOSE, 0 and 3 = the build default `PAGE_POLICY_OPEN` (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top.sv:374-388`, `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top.sv:421-429`). Note that `mc_common_pkg::page_policy_e` retired the HYBRID member in favor of `PAGE_POLICY_RSVD = 2'h3` (`includes/mc_common_pkg.sv:97-105`).

## 1.6 Migration plan reference

The migration that created `mc_common_pkg` is the Phase 2 migration deferred in family doc 01 ([01_mem_ctrl_pkg.md](../../01_mem_ctrl_pkg.md)). The conditions were: execute once, when andesite RTL bring-up starts, with both shipping controllers moving together. The knob inventory ([mc_common_pkg_knobs.md](../../mc_common_pkg_knobs.md)) records what moved, what stayed, the legacy-CSR ruling, and the width-change consequences expected during adoption (e.g., `dram_op_e` re-width 4→5 and `memtype_e` re-width 1→3).

## 1.7 Open question: do the rocks import `mc_common_pkg` directly?

Not the rocks. As of the Phase 2 extraction, common planes and FUBs import `mc_common_pkg::*` directly, and so do the product cores (section 1.5), but rock RTL still imports its own rock package (`pumice_pkg::*`, `scoria_pkg::*`, or `andesite_pkg::*`). Each rock package in turn `import`s and `export`s `mc_common_pkg::*` (`research-ip/scoria-ddr3-lpddr3/rtl/includes/scoria_pkg.sv:31-32`, `research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_pkg.sv:32-33`, `research-ip/pumice-ddr2-lpddr2/rtl/includes/pumice_pkg.sv:30-31`). Therefore `mc_common_pkg` exports every family-shared symbol the rocks need, but the rocks do not source it directly. `pumice_pkg` additionally exports pumice-only symbols (`addr_map_scheme_e`, `odt_rule_e`) that the common package does not and should not carry.

This is a stable, intentional shim: it leaves rock `import` statements untouched while making the common package the single source of family-shared encodings.

## 1.8 `mc_rec_pkg`: the record store's types

`mc_rec_pkg` holds the types of the record store (memory-controllers MC-043; design note [mc_record_store.md](../../mc_record_store.md)). A record is one CAM entry holding the part of one AR (or AW) that falls in one page chunk. The package imports `mc_common_pkg` and is separate from it on purpose: every block that does not build the record store compiles `mc_common_pkg`, and a record type there would put each of them in the record store's compile closure (`includes/mc_rec_pkg.sv:7-20`). Fields are padded like `decoded_addr_t`; a block uses the low bits its own parameters name.

| Symbol | Value / width | Notes |
|---|---|---|
| `MC_REC_BANK_W` | 4 (`MC_HEAD_BANK_W`) | `NUM_BANKS` <= 16 |
| `MC_REC_ROW_W` | 18 (`MC_HEAD_ROW_W`) | |
| `MC_REC_COL_W` | 14 | as `decoded_addr_t.col` |
| `MC_REC_ID_W` | 16 | `AXI_ID_WIDTH` <= 16 |
| `MC_REC_LEFT_W` | 9 | bursts in a record, 1..256; 256 needs nine bits |
| `MC_REC_BEAT_W` | 4 | a beat index inside one DRAM burst, `AXI_BEATS_PER_BURST` <= 16 |

: mc_rec_pkg parameters (`includes/mc_rec_pkg.sv:28-37`)

| Type | Fields | Meaning |
|---|---|---|
| `mc_rec_rd_t` | `bank`, `row`, `col`, `id`, `qos`, `left`, `skip`, `keep`, `rlast` | the read record as the intake presents it at insert, one per page chunk of an AR, in AR order. `col` is the first burst's burst-aligned column (the CAM steps it per issue); `left` is DRAM bursts, 1..256; `skip` the AXI beats of the first burst before the request (dropped on R); `keep` the index of the last requested beat of the last burst; `rlast` marks the record holding the AR's last beat (`includes/mc_rec_pkg.sv:39-71`) |
| `mc_rec_ev_t` | `base` (`mc_store_ev_t`), `step`, `step_slot`, `step_bank` | the record store's events. `step` is a burst issued from a record that stays (it has more bursts): no pop, head and head2 do not move. A burst issue is exactly one of `step` and `base.pop` (`includes/mc_rec_pkg.sv:73-86`) |
| `mc_rec_wr_t` | `bank`, `row`, `col`, `id`, `qos`, `left`, `skip`, `keep`, `first`, `last` | the write record, one per page chunk of an AW, in AW order; every record of an earlier AW before any of a later one. `skip` / `keep` beats are written with strobe 0; `first` takes the AW's B release-queue entry, `last` makes the entry's record count final. The record's W stream position is not carried: the write CAM assigns it at insert (`includes/mc_rec_pkg.sv:88-133`) |

: mc_rec_pkg types

On the write side `base.rsync` is raised where the read side never raises it: a write record can run out of filled W data mid-record, so its burst issues as `step`, it leaves the schedulable set for pending, and that step carries `rsync` on its bank. It is not reported as a pop, which would drop it from the older records' `behind_same_row` while it is still pending on that row (`includes/mc_rec_pkg.sv:112-121`).

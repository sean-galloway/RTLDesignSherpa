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

`mc_common_pkg` is the single source of family-shared types for the memory-controller research IPs (pumice DDR2/LPDDR2, scoria DDR3/LPDDR3, andesite DDR4/LPDDR4). The package was extracted on 2026-10-10 during the Phase 2 common-IP reorganization (`includes/mc_common_pkg.sv:17-18`). Its encodings are the family encodings; the design authority is family doc 01 ([01_mem_ctrl_pkg.md](../../01_mem_ctrl_pkg.md)). The plane-stack context is in the family HAS ([common_has_index.md](../../common_has/common_has_index.md)); this chapter documents only the package contents and the rock-side boundary.

## 1.1 Package role

`mc_common_pkg` holds the types that were previously duplicated, near-identically, across `pumice_pkg`, `scoria_pkg`, and `andesite_pkg` (`includes/mc_common_pkg.sv:19-23`). It is imported directly by every common plane and shared FUB in `common-ip/rtl/` (for example, `macro/mc_axi4_plane.sv:204`, `macro/mc_scheduler_plane.sv:26`, `fub/mc_cmd_arb_frfcfs.sv:63`, `fub/mc_addr_mapper.sv:55`). The package contains no CSR definitions and no build-time knobs of its own; besides types and functions it carries only the `mc_scheduler_plane` `SCHED_CORE` select values and the head-record field widths as package parameters (`includes/mc_common_pkg.sv:135-141`). It is meant to be imported with `::*` at module scope.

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
| `MC_SCHED_FRFCFS`, `MC_SCHED_BANK_PICK` | parameters | `includes/mc_common_pkg.sv:135-137` | `mc_scheduler_plane` `SCHED_CORE` values (0 = `mc_cmd_arb_frfcfs`, 1 = `mc_cmd_arb_bank`) |
| `MC_HEAD_ROW_W`, `MC_HEAD_SLOT_W` | parameters | `includes/mc_common_pkg.sv:139-140` | head-record field widths: row compare 18 bits (event struct only), slot 8 bits (`NUM_ENTRIES` <= 256) |
| `mc_head_rec_t` | packed struct | `includes/mc_common_pkg.sv:142-167` | storage-to-scheduler per-bank head record (the plane contract); 13 bits, no row or column (section 1.3.1) |
| `MC_HEAD_BANK_W` | parameter | `includes/mc_common_pkg.sv:188` | bank field of `mc_store_ev_t` (`NUM_BANKS` <= 16) |
| `MC_LU_ROW_HIT`, `MC_LU_N` | parameters | `includes/mc_common_pkg.sv:208-209` | CAM lookup kinds: lane index of the per-bank oldest row hit (0) and the lane count (1) |
| `mc_store_ev_t` | packed struct | `includes/mc_common_pkg.sv:211-226` | a pooled CAM's next-edge events (insert, pop, resync, alloc, free) for the head-record CAM store |
| `mc_sched_knobs_t` | packed struct | `includes/mc_common_pkg.sv:237-262` | pick-core policy knobs as runtime values (`RUNTIME_POLICY_KNOBS` research builds) |
| `mc_event_e` | enum | `includes/mc_common_pkg.sv:272-288` | 8-bit Ocelus CORE event codes raised by `mc_monlite` |
| `mc_mon_cfg_t`, `mc_mon_stat_t` | packed structs | `includes/mc_common_pkg.sv:292-323` | `mc_ocelus_plane` configuration and status as the rock cores carry them |
| `is_column_op` | function | `includes/mc_common_pkg.sv:332` | true for RD/RDA/WR/WRA |
| `is_write_op` | function | `includes/mc_common_pkg.sv:336` | true for WR/WRA |
| `is_read_op` | function | `includes/mc_common_pkg.sv:340` | true for RD/RDA |
| `is_refresh_op` | function | `includes/mc_common_pkg.sv:344` | true for REF/REFPB |
| `has_auto_pre` | function | `includes/mc_common_pkg.sv:348` | true for RDA/WRA |
| `is_zq_op` | function | `includes/mc_common_pkg.sv:352` | true for ZQCS/ZQCL |

### 1.3.1 `mc_head_rec_t`: the per-bank head record

The record is what the storage plane hands the scheduler plane for each bank and each direction: the bank's oldest schedulable entry (`head`) and the one behind it (`head2`), and, when the store is a CAM, one more record per CAM lookup kind (section 1.3.3). The record's index is its bank, so it carries no bank. It carries no row and no column either: since pumice TASK-051 (2026-10-24) the pick core looks the command payload up by slot from the backend's slot fields, so the record's copies were read by nothing and were removed in pumice TASK-063, together with `MC_HEAD_COL_W` (`includes/mc_common_pkg.sv:142-167`).

| Field | Width | Meaning |
|---|---|---|
| `vld` | 1 | a schedulable entry exists |
| `slot` | `MC_HEAD_SLOT_W` (8) | the entry's slot: the commit / issue handle and the payload lookup index |
| `behind_empty` | 1 | no younger schedulable entry of this bank stands behind this one |
| `behind_same_row` | 1 | a younger entry of this bank on the same row exists, schedulable or still pending (a write whose data has not landed); a last-of-row column may carry auto-precharge only when this is 0 |
| `age_exceed` | 1 | the backend's aging flag (`sched_age_thresh`) |
| `hit` | 1 | row hit against the scheduler's registered row image as of the cycle the record was formed (one cycle stale by contract; the consumer ANDs it with the live safe bits) |

: mc_head_rec_t fields (13 bits)

### 1.3.2 `mc_store_ev_t`: a CAM's next-edge events

A pooled CAM (`mc_rd_cmd_cam`, `mc_wr_data_cam`) reports what its next clock edge does to its entries, so that `mc_bank_head_records` can register the records of the post-edge state (`HEAD_EXACT`, no one-cycle lag) and keep the per-bank allocated-entry counts (`BANK_CNT`). Every field is a CAM handshake or a flop, and the CAM drives the struct whether anything reads it or not; an unread struct is pruned (`includes/mc_common_pkg.sv:169-226`).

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

A CAM-based store (the pooled CAM store or the per-bank CAM store) can answer questions the age-ordered head records cannot. Each question is a lookup kind: a registered per-bank `mc_head_rec_t` lane formed in `mc_bank_head_records` from the CAM's per-entry flops and carried store to `mc_storage_plane` to `mc_scheduler_plane` to `mc_cmd_arb_bank` as one packed array `mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0]` (lane k = kind k). The `CAM_LOOKUP` parameter of those blocks is a bit mask over the kinds; only the kinds whose bit is set are built. A new kind is a new index here, its formation in `mc_bank_head_records` and its consumer in `mc_cmd_arb_bank`; no port or other path changes. The per-bank FIFO store (`mc_bank_fifo_store`) has no CAM to look up and `$error`s on a non-zero mask (`includes/mc_common_pkg.sv:190-209`).

| Kind | Index | Lane content | Consumer |
|---|---|---|---|
| `MC_LU_ROW_HIT` | 0 | the bank's oldest candidate on the bank's open row (the registered row image), ranked on a held per-slot hit | BANK_PICK takes it when the bank's head is neither a row hit nor age-exceeded: FR-FCFS inside the bank (common MAS chapter 4) |

: CAM lookup kinds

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

Each helper returns a single-line expression (`includes/mc_common_pkg.sv:236-238`). The RTL comment records that multi-line return expressions break yosys' frontend, which is why pumice's formal flow historically had to sv2v-flatten wrappers that imported its package.

## 1.5 What stays rock-side

The three rock packages still exist, but their contents are now thin.

| Rock package | Remaining content | File |
|---|---|---|
| `scoria_pkg` | import/export shim for `mc_common_pkg` only | `research-ip/scoria-ddr3-lpddr3/rtl/includes/scoria_pkg.sv:29-33` |
| `andesite_pkg` | import/export shim for `mc_common_pkg` only | `research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_pkg.sv:30-34` |
| `pumice_pkg` | import/export shim plus `addr_map_scheme_e` and `odt_rule_e` | `research-ip/pumice-ddr2-lpddr2/rtl/includes/pumice_pkg.sv:28-61` |

`addr_map_scheme_e` is retained only because retired macro/OLD modules still reference the type in regression sentinels (`pumice_pkg.sv:36-40`). `odt_rule_e` is pumice-specific ODT rule select (`pumice_pkg.sv:49-59`).

### Legacy CSR widening argument

The rocks' `PHY_TIMING.memtype` CSR field stays 1-bit wide for Phase 2, with per-rock legacy values (`includes/mc_common_pkg.sv:25-27`; [mc_common_pkg_knobs.md](../../mc_common_pkg_knobs.md)). Pumice maps 0→`MEMTYPE_DDR2` and 1→`MEMTYPE_LPDDR2` at `research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top.sv:269-277`. Scoria maps 0→`MEMTYPE_DDR3` and 1→`MEMTYPE_LPDDR3` at `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top.sv:242-250`. Andesite's CSR rebuild is a follow-up: `andesite_core.sv` currently takes `memtype_i` as a top-level port (`research-ip/andesite-ddr4-lpddr4/rtl/top/andesite_core.sv:90-91`) and no `andesite_top.sv` exists yet, so the legacy cast site is not yet in RTL.

The same config block in pumice and scoria also carries a page-policy cast warning: `REFRESH_TUNING.page_policy_or` uses a software encoding while `page_policy_e` uses OPEN=0/CLOSE=1. The RTL comment records that the old raw cast made software-OPEN run CLOSE and software-CLOSE run HYBRID, corrupting the open_page/reorder config axis (`research-ip/pumice-ddr2-lpddr2/rtl/top/pumice_top.sv:278-282`, `research-ip/scoria-ddr3-lpddr3/rtl/top/scoria_top.sv:251-255`; issue #42). Note that `mc_common_pkg::page_policy_e` retired the HYBRID member in favor of `PAGE_POLICY_RSVD = 2'h3` (`includes/mc_common_pkg.sv:97-105`).

## 1.6 Migration plan reference

The migration that created `mc_common_pkg` is the Phase 2 migration deferred in family doc 01 ([01_mem_ctrl_pkg.md](../../01_mem_ctrl_pkg.md)). The conditions were: execute once, when andesite RTL bring-up starts, with both shipping controllers moving together. The knob inventory ([mc_common_pkg_knobs.md](../../mc_common_pkg_knobs.md)) records what moved, what stayed, the legacy-CSR ruling, and the width-change consequences expected during adoption (e.g., `dram_op_e` re-width 4→5 and `memtype_e` re-width 1→3).

## 1.7 Open question: do the rocks import `mc_common_pkg` directly?

No. As of the Phase 2 extraction, common planes and FUBs import `mc_common_pkg::*` directly, but rock RTL still imports its own rock package (`pumice_pkg::*`, `scoria_pkg::*`, or `andesite_pkg::*`). Each rock package in turn `import`s and `export`s `mc_common_pkg::*` (`research-ip/scoria-ddr3-lpddr3/rtl/includes/scoria_pkg.sv:31-32`, `research-ip/andesite-ddr4-lpddr4/rtl/includes/andesite_pkg.sv:32-33`, `research-ip/pumice-ddr2-lpddr2/rtl/includes/pumice_pkg.sv:30-31`). Therefore `mc_common_pkg` exports every family-shared symbol the rocks need, but the rocks do not source it directly. `pumice_pkg` additionally exports pumice-only symbols (`addr_map_scheme_e`, `odt_rule_e`) that the common package does not and should not carry.

This is a stable, intentional shim: it leaves rock `import` statements untouched while making the common package the single source of family-shared encodings.

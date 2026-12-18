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

> **Common-ip block.** The RTL is `mc_bank_head_records`, instantiated twice inside `mc_axi4_rec_plane` (the record store, memory-controllers MC-043). The design record is `common-ip/docs/mc_record_store.md` (section 4, head records on records; section 14, the MC-049 stages). This page records how pumice builds it and what was measured on pumice.

# Head Records on the Record Store (`mc_bank_head_records`)

**Module:** `mc_bank_head_records.sv` (two instances, `u_wr_heads` and `u_rd_heads`)
**Location:** `common-ip/rtl/fub/`
**Category:** FUB
**Parent:** `mc_axi4_rec_plane` (`u_core.u_rec_plane`, `pumice_core.sv:832-858`)
**Status:** Implemented; the only head-record configuration pumice builds since MC-043 (2026-12-10)

## Purpose

The head records are the storage-to-scheduler contract that BANK_PICK (`mc_cmd_arb_bank`, [ch02/26](26_cmd_arb_bank.md)) picks from. Per bank and direction the block registers the oldest schedulable record (`head`) and the one behind it (`head2`) as `mc_head_rec_t` (`mc_common_pkg.sv:142-184`): `vld`, `slot`, `behind_empty`, `behind_same_row`, `age_exceed`, `hit`, and the four per-record facts the record store added, `gated`, `more`, `more2` and `gsoon`. The record carries no row and no column; the pick core reads the command payload by slot.

On the record store an entry is a **record**: the part of one AR or AW that falls in one page chunk, issuing one DRAM burst per column and stepped in place until its last burst. Pumice holds 16 records per direction (`NUM_ENTRIES`). Every record-store feature of this block is built unconditionally in pumice: `pumice_core` stops elaboration if a parameter asks for the retired lagged or per-bank stores (`pumice_core.sv:603-622`).

### Figure 2.1: Head records on the record store (`mc_bank_head_records`, one direction)

![Head records on the record store](../assets/graphviz/17_head_rec_store.png)

**Source:** [17_head_rec_store.dot](../assets/graphviz/17_head_rec_store.dot)

## What pumice builds

| Store parameter | `u_wr_heads` | `u_rd_heads` | Source of the value |
|---|---|---|---|
| `HEAD_EXACT` | 1 | 1 | fixed in `mc_axi4_rec_plane.sv:874-957` |
| `RECORD` | 1 | 1 | fixed in the rec plane |
| `CAM_LOOKUP` | `MC_LU_ROW_HIT` | `MC_LU_ROW_HIT` | `pumice_core` `HR_LOOKUP` (`pumice_core.sv:853`) |
| `BANK_CNT` | 1 | 1 | `pumice_core.sv:854` |
| `LEFT_FLAGS` | 1 | 0 (default) | rec plane |
| `ISS_FROM_BANK` | 1 | 1 | `pumice_core.sv:855` |
| `ISS_OH_REG` | 1 | 1 | rec plane `HR_ISS_OH` (default 1) AND `ISS_FROM_BANK` |
| `GS_HIT_REG` | 0 (default) | 1 | rec plane `HR_GS_REG` (default 1) |
| `BANK_CAM_DEPTH`, `HIT_FIRST` | 0 | 0 | defaults; `HEAD_EXACT` with either set is an elaboration `$error` (`g_bad_exact`) |

: Table 2.25.1: Head-record parameters as pumice builds them

## Exact records with a STEP event

The record CAMs report what their next edge does (`mc_store_ev_t`: insert, pop, resync, alloc, free, plus the record store's STEP), and the records register the post-edge state, so a pop and the record's next state land in one cycle. The rules, from the module header (`mc_bank_head_records.sv:46-66`):

| Event at the edge | Effect on the bank's records |
|---|---|
| pop of `head` | `head` takes rank 1, `head2` takes rank 2 |
| pop of `head2` | `head2` takes rank 2 |
| pop deeper | records unchanged (count only) |
| insert | `head` if the bank is empty after the pop, `head2` if it holds one, else nothing |
| STEP (a non-last burst issued) | the record stays where it is; only its remaining burst count drops |
| resync on a bank, or a streak-block change | every record of the affected bank(s) shows `vld` 0 for one cycle |

: Table 2.25.2: Exact record update rules

The issue arrives as one strobe (`iss_i`) and is split inside the block by the entry's own flops: its last burst pops, any other burst STEPs. With `ISS_FROM_BANK` the issuing entry is taken from the pick core's winner bank (`iss_bank_i`, driven from `mc_cmd_arb_bank` `cand_bank_o`) and this block's own records (the core's candidate rule: the row-hit lane record when the core took the lane, else the head), not decoded from a slot number. `step_slot_i` is then only checked against it; the rec plane carries a simulation assertion that the derived read entry equals the issued slot.

## The record fields

| Field | Meaning on the record store |
|---|---|
| `behind_same_row` | the record's own remaining bursts after the edge exceed one, OR a younger live or pending record of the same bank and row exists, OR the intake record register (`pins_*`, write side `r_aw_rec`) or the one behind it (`pins1_*`, `r_aw_rec1`) is for that row. Close-on-drain can therefore put auto-precharge only on a record's last burst, and only with nothing behind it. |
| `gated` | the read record's same-id gate is shut after the edge (the read CAM's column permission); a gated record is still a row candidate (ACT or PRE). Writes tie it open. |
| `more` / `more2` | the record has bursts after its next one / after the one behind that (`MC_HX_MORE`, `MC_HX_MORE2`) |
| `gsoon` | read only: the gate opens next cycle (the predecessor's last burst is issuing), guarded by the predecessors being row hits. With `GS_HIT_REG` the guard reads a registered hit or `sch_opening_i` (the pick core's `rd_opening_o`: an ACT of that slot fired in the last two cycles) instead of this cycle's row image. |
| `hit`, `age_exceed` | as before: the row compare against the bank timers' registered open row, and the CAM's age flag, one cycle stale by contract |

: Table 2.25.3: Record fields read by the pick core

## The row-hit lookup lane

`MC_LU_ROW_HIT` is, per bank, the oldest record whose row is the registered open row (`lu_o`). On the record store the lane ranks **column** candidates only (`sch_col_ok_i`: the read CAM's same-id gate), and with `HEAD_EXACT` the popped slot is excluded at the edge, so the lane is exact; the pick core needs no lane re-take (its `r_shadow_lu` is constant 0 on an exact store). BANK_PICK's use of the lane is in [ch02/26](26_cmd_arb_bank.md).

## MC-049: stages inside record formation

MC-049 (closed 2026-12-15) added registers inside record formation for 75 MHz timing margin, all as rec-plane parameters that default on and are cycle-exact or hint-only:

- `HR_ISS_OH` drives `ISS_OH_REG`: the issuing entry is decoded from two registered per-entry flags loaded with the records (`r_hoh`, "entry is its bank's head"; `r_loh`, "entry is its bank's lane record") and published as `iss_oh_o` for the read CAM's issue precomputes. Exact.
- `HR_GS_REG` drives `GS_HIT_REG` on `u_rd_heads` (the gate-soon guard above). A hint: a guard a cycle late can cost a cycle, never a wrong command.
- `HR_INS_TOT` is a read-CAM change (`mc_rec_rd_cam` `TOT_SPLIT`) recorded in the same item; it is not a parameter of this block.

## Streak block

The MC-037 streak block from `mc_scheduler_plane` (`blk_i`, `blk_act_i`, `blk_chg_i`, `blk_chg_bank_i`, all registered) is applied here: a blocked record is not a candidate for the head or the lane, an insert during an active batch is blocked, and a mask change resyncs only the banks named in the per-bank change mask. The plane's own mask block (`mc_sched_blk_mask`) is a pass-through in this build (`APPLY = !HEAD_EXACT = 0`). The streak cap itself is described in [ch02/26](26_cmd_arb_bank.md).

## Per-bank counts (`SCHED_BANK_CNT_*`)

`BANK_CNT` keeps, per bank and CAM, the allocated records (a write from AW admission to eviction, a read from insert to issue). Pumice exposes them read-only at 0x1B0-0x1BC (read) and 0x1C0-0x1CC (write), four 8-bit lanes per register ([ch04/02](../ch04_apb_config/02_csr_map.md)); `pumice_core.sv:803-806` packs them onto `stat_bank_cnt_{wr,rd}_o`. They are debug only: no scheduler term reads them.

## Verification

- `common-ip/dv/tests/fub/test_mc_bank_head_records.py` and `test_mc_rec_head_records.py`: the record and lookup rules at the block.
- `common-ip/dv/tests/macro/test_mc_head_rec_store.py`: the exact records cycle for cycle against a per-bank re-rank.
- Formal `formal/mc_common/mc_head_rec_store` and `formal/mc_common/mc_axi4_rec_plane`.
- Pumice: `test_pumice_core_streak_lane.py` (the streak block reaches the lane), `test_pumice_core_rec_gate.py`, `test_pumice_core_rec_cap.py`, `test_pumice_core_b_order.py`, `test_pumice_core_elab_guards.py` (the retired store parameters are elaboration errors).

## History: the lagged head-record CAM store (TASK-063, before MC-043)

From 2026-12-08 to MC-043 pumice's default was BANK_PICK on the pooled CAM store with **lagged** records (`HEAD_REC_EXACT = 0`): records registered from this cycle's CAM flops, one cycle behind a push or pop, covered by the pick core's pop shadow and a lane re-take. The exact records were not taken then because the first exact form did not close 75 MHz on the Nexys A7. The record store made the exact form the only one. The TASK-063 builds, kept for the record:

| Bitstream (75 MHz, 0.2 ns budget) | What | WNS ns | LUT / FF |
|---|---|---|---|
| fr38 | the per-entry arbiter (reference) | +0.037 | 44,392 / 34,714 |
| hrcam | exact records, first form | -1.130 | 55,941 / 37,922 |
| hrcam3 | exact, late-pop restructure | -0.286 | 48,508 / 37,901 |
| hrcam6 | lagged records | +0.410 | 53,707 / 38,156 |
| hrcam7 / hrcam8 | lagged, per-entry rank, adaptive switch | +0.226 / +0.251 | 47,444 / 38,145 |
| hrcam10 | lagged, adaptive switch with the owner's close | +0.361 | 47,680 / 38,161 |
| hrcam13 | hrcam10 + lane re-take + alloc-aware `behind_same_row` | +0.386 | 50,050 / 38,152 |

: Table 2.25.4: Head-record CAM store timing and area on the Nexys A7 (pumice TASK-063)

The per-entry rank (each entry ranked once, within its own bank, then one-hot selected per bank) replaced a per-bank re-rank that replicated the 16 x 16 popcounts eight times, about 5 k LUT on this build, with the same records bit for bit.

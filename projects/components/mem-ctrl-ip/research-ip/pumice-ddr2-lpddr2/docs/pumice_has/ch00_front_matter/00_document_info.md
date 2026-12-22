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

# Document Information

## DDR2 / LPDDR2 Family Controller Hardware Architecture Specification

**Document Number:** DDR2-LPDDR2-HAS-001
**Version:** 1.2
**Status:** Draft - reconciled with rearchitected RTL
**Classification:** Open Source - MIT License

---

## Document Purpose

This Hardware Architecture Specification (HAS) provides a high-level architectural overview of the DDR2 / LPDDR2 unified memory controller family. It describes the system-level design, external interfaces, characterization parameters, and integration requirements without detailing internal implementation specifics.

**Target Audience:**

- System architects evaluating the controller for SoC integration
- Hardware engineers planning RTL implementation
- Verification engineers planning system-level testing
- Software engineers developing low-level memory configuration

**Companion Documents:**

- DDR2/LPDDR2 Family Controller Pre-Architecture Spec (`../pre-aspec.md`) — bullet-form architecture rationale
- DDR2/LPDDR2 Paging and Refresh Notes (`../paging-refresh-notes.md`) — research-derived parameter sources

---

## Revision History

| Version | Date       | Author       | Notes                                                            |
|---------|------------|--------------|------------------------------------------------------------------|
| 0.1     | 2026-06-13 | RTL Design Sherpa | First sketch — module decomposition                         |
| 0.2     | 2026-06-14 | RTL Design Sherpa | Top-level interface port list (§2.4), FUB SWAG (§2.5), family-wide config-bit registry (§5.4), multi-rank support across §2 / §3.3 / §3.4 / §3.6 / §5.2 / §6.3 |
| 0.3     | 2026-07-07 | RTL Design Sherpa | Narrow-device (x16) support: distinguish DRAM beat vs physical device word (`DRAM_DEVICE_WIDTH`); device-word column granularity + burst-length scaling; `DFI_PHASE` (rd/wr phase) CSR. Fixes on-silicon DDR2 read failure (Nexys A7 x16 bring-up). |
| 0.4     | 2026-07-12 | RTL Design Sherpa | Full reconciliation with the rearchitected RTL: three-plane core (`pumice_axi4_plane` / `pumice_scheduler_plane` / `pumice_dfi_plane`); FSM-free `bank_timer`; de-FSM'd CAMs; single `ADDR_MAP.bank_lsb` address knob (scheme selector retired); fully-functional LPDDR2 (bit-exact JESD209-2F CA + JEDEC MR init); host-width `pumice_top_geared` gearing; block/hierarchy diagrams regenerated. |
| 0.5     | 2026-09-xx | RTL Design Sherpa | (No revision-history row was recorded when v0.5 was cut; its content is whatever the 2026-07-22 build captured. Noted rather than reconstructed.) |
| 0.6     | 2026-09-26 | RTL Design Sherpa | Paging modes 6/7 (`rbl_static`/`rbl_dyn`) RETIRED and the `pumice_rbl_table` FUB removed — measured on silicon on a workload built to suit them, the mechanism worked (thrash 100% -> 57.8%) and still lost: mode 6 -26% bandwidth, mode 7 bit-identical to plain open page. `PAGE_RBL_CFG` @ 0x07C left a documented HOLE, not reused. Newly documented: the bank timers' advisory lookahead (`safe_*_la_o`), the arbiter's in-flight shadow and FINAL-STAGE timing authority, and the TASK-006 stall counters + `REF_STATS_REF_BUSY`, none of which appeared in any prior revision. |
| 0.7     | 2026-09-26 | RTL Design Sherpa | **Page-policy characterization; the default change is RECOMMENDED but BLOCKED (BUG-003).** Mode 3 (`fixed_open`) with `tr_init = 2` measured strictly dominant over open page on the board at txn_scale=1000: +41.2% `col_major_interleaved_bl4`, +8.6..11.6% `col_major`, exactly flat on `incremental`/`row_major`, no scenario regressing, zero integrity failures. The RDL resets were changed to mode 3 / TR=2 and REVERTED the same day: the component gate caught a read-return-ring assertion ("DFI return beat with NO ticket in flight") at `rd_gap >= 8`, proven by controlled A/B to be caused by the new reset -- a short timeout fires inside a read's DFI return latency and precharges under an in-flight read (BUG-003, P1). The mechanism finding stands regardless: auto-precharge costs 4.9x the activations and 2x the read latency on identical traffic (160,006 vs 32,400 ACT) because it is uncancellable, whereas a background precharge gated on bank idle is implicitly cancellable. Mode 4 (`adapt_time`) documented as SUBSUMED by mode 3 -- its TR decays to `tr_min` and it equals `fixed_open(tr_min)` exactly at three different floors -- and `policy_scope=0`'s "per-bank TR" documented as a fiction (`r_mc` is one global counter). Mode 5 (`adapt_access`) documented as unproven and mis-plumbed. Two CSR traps now documented: `tr_init = 0` DISABLES the timeout, and `PAGE_ADAPT_CFG.check_interval = 0` gates the entire mode-4 adjustment off -- which is why mode 4 measured inert on every campaign before this one. |
| 0.8     | 2026-09-27 | RTL Design Sherpa | **BUG-003 FIXED and the adaptive paging modes REMOVED.** BUG-003 root-caused in `pumice_cmd_arbiter.sv`: `cmd_valid_o` was `r_pick_valid` with no `w_out_safe` term, so a pick the arbiter's own final safety gate had REJECTED was still pushed to the cmd FIFO and executed by the DRAM -- while `w_fire_out` (which does carry the term) withheld `evt_*`, so the bank timers, the guard chains and the CAM retire all recorded a command the DRAM had already run. That produced BOTH an illegal column op to a just-closed bank AND, because the CAM entry was never retired, a second issue of the same read -- the "extra read" chased for weeks as a DV read-return modelling defect. One line; `w_fire_out == cmd_valid_o && cmd_ready_i` now holds by construction. Measured at the scheduler plane on the board operating point with the fix reverted: 470 pushes, 10 with `w_out_safe` low, 9 illegal column ops, plus a leaked PRE in `static_close`; with the fix, 0 and 0. Paging modes 4 (`adapt_time`) and 5 (`adapt_access`) RETIRED with `pumice_row_pred_table.sv` and the `PAGE_ADAPT_CFG` register (TASK-014): mode 4 was measured to BE `fixed_open(tr_min)`, mode 5 drove auto-precharge at 4.9x the activations and was removed as a decision rather than a measurement. `policy_scope`, `tr_min`/`tr_max`/`tr_step` and the hybrid counter fields are RESERVED at their original bit positions; 0x078 is left a hole, and the generated register maps were diffed to prove it -- 81 -> 80 registers, ZERO moved. Modes 4..7 fall through to the build default, a contract now regressed by `test_page_predictor` and the scheduler matrix. New verification: 12 named DRAM operating points shared by the scheduler and top TBs; a JEDEC command-stream checker with armed-rule counts; a 12-config x 7-mode x 8-pattern scheduler matrix (672 arms, 1.38M requests, 3.15M commands checked); and the FIRST check of the DDR2 init sequence's JEDEC legality at any level (TASK-016, P1) -- command order plus a differential proof that the sequencer honours its own wait registers. |
| 0.9     | 2026-10-08 | RTL Design Sherpa | **LPDDR2 training plane landed and documented (Ch 3.9).** The core gains its fourth plane, `pumice_training_plane` (`rtl/macro/pumice_training_plane.sv`), instantiated in `pumice_core` between the scheduler and DFI planes: `pumice_zq_ctrl` raises periodic ZQ calibration as maintenance traffic (LPDDR2 has no ZQCS/ZQCL command -- both are MRW to MR10, OP = 0x56 / 0xAB, with Mode-C defer-under-demand and overdue-escalation-to-ZQCL in the FUB), and `pumice_lp_cal` runs the one-shot DQ-calibration sequence (digital drift compensation: MRR to MR32 pattern A, capture, tMRR, MRR to MR40 pattern B, capture, with readout timeout and sticky done/err). MRR rides the existing `OP_MRS` opcode as a new 1-bit `cmd_mrr` flag -- `dram_op_e` is not widened -- through a +1-bit scheduler cmd FIFO word `{mrr, ap, col, row, bank, rank, op}` to the formatter's MRR CA word (JESD209-2F §5.12, CA3r=H), and the DFI read aligner gains a cal-capture sideband (`cal_expect`/`cal_data`/`cal_valid`). The arbiter gains one maintenance client on a `trn_cmd_*` channel at priority init > refresh > trn > demand, granted only with all banks idle, nothing row-affecting in flight, and tRFC elapsed; the post-grant hold (`cal_busy`) is folded into `w_out_safe`, never the pick cone, per the BUG-003 fire==valid discipline (`w_fire_out == cmd_valid_o && cmd_ready_i` by construction). New CSRs at 0x0A0-0x0F0 (`CAL_CTRL`, `CAL_ZQ_INTERVAL`, `CAL_ZQ_TIMING`, `CAL_TRAIN_TIMING`, `CAL_MRR32_DATA`, `CAL_MRR40_DATA`, `CAL_STATUS`); DDR2 builds inert (no ZQ pin, no MRR). Both FUBs plus the formatter/aligner/scheduler paths are FUB- and macro-tested; `pumice_core_tb_top` ties the training inputs off (datapath/paging TB, not calibration). |
| 1.1 | 2026-10-20 | RTL Design Sherpa | Block diagrams redrawn to the repo element key (v3): class fills, double-bordered registered blocks, green return paths and a generated key under each figure. No technical content changed. |
| 1.2 | 2026-10-20 | RTL Design Sherpa | Section (h2) headings now open a new page, the pipeline default. No technical content changed. Updated 2026-12-05 at the same revision: the acronym table in the Definitions and Abbreviations section is now a full list of the book's abbreviations, and the Micro Architect is named as such. Updated 2026-12-17 at the same revision: every chapter synced to the record-store RTL (MC-043, MC-049; BANK_PICK the only pick core), the CSR map regenerated from the RDL with the unread fields marked, and the block and hierarchy diagrams redrawn; earlier measurements are labelled with their date and build. Same day, to c0d1128fd: the DQ calibration is granted (BUG-015), demand waits for `init_done` on every build (BUG-016), `CAL_CTRL.cal_start` / `cal_abort` are single-pulse (BUG-017), `DFI_PHASE.gear_ratio` is read-only and `SCHED_POLICY.dual_issue` resets 1 (CSR reset ruling), and the open issues cite BUG-018, ISSUE-023 and MC-050. Updated 2026-12-21 at the same revision: restart only when idle is a usage contract (BUG-018), LPDDR2 maintenance closes the rows itself and keeps the ZQ hold quiet (ISSUE-023), and the calibration MRR meets its spacing and raises `dfi_rddata_en` (BUG-019, BUG-021). |

---

## Scope of This Document

This HAS describes a single parameterized memory controller covering DDR2 and LPDDR2. It defines:

- External interfaces (AXI4 slave, DFI v2.1 master, APB CSR slave)
- Module-level decomposition and behavioral specification
- Build-time and run-time configuration parameters
- Initialization, power-state, and refresh policies
- Verification strategy and characterization plan

It does not define:

- Bit-level pin assignments (the SystemVerilog port list in `rtl/top/pumice_top.sv` is the canonical wire-level source)
- Detailed timing diagrams (deferred to v0.3)
- Verilog package skeletons or RTL stubs
- Floorplan or layout guidance

---

## Out of Scope

The following features are explicitly out of scope for this version of the controller and will be addressed in higher-generation family controllers or future revisions:

- Inline ECC
- DFI training, frequency-change, and low-power sub-interfaces
- AXI exclusive access semantics
- Bank groups (not present in DDR2 / LPDDR2)
- Command/Address parity, CRC, Data Bus Inversion (not present in DDR2 / LPDDR2)

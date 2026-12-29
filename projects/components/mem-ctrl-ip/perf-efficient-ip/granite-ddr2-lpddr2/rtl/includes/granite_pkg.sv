// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: granite_pkg
// Purpose: granite (DDR2/LPDDR2 product, v2) SKU parameters. A product is
//          a configuration of the common-ip stack (common_has ch5.2) - this
//          package holds the SKU's structural choices (scheduler settings: granite_sched_cfg.svh);
//          config/product_config.md records the reasoning and the values
//          that are not yet decided.
//
// Documentation: perf-efficient-ip/granite-ddr2-lpddr2/config/product_config.md

package granite_pkg;

    // ------------------------------------------------------------------
    // Storage plane, lite configuration (ch5.2 v2 default)
    // N-deep in-order seam (N=8, matching pumice's NUM_ENTRIES): the entry
    // store allocates in-order, so the seam behaves as an N-deep FIFO per
    // direction, while the scheduler's pick machinery argmaxes over the
    // schedulable-entry vectors exactly as it does at any depth. Storage
    // "off" shrinks toward one, never reaches zero -- and at 8 the seam
    // hides the read round-trip latency (~5 outstanding needed to sustain
    // the port at BL8; 8 gives margin).
    // 16 since 2026-11-16 (memory-controllers MC-015 / MC-017, Micro Architect: THE FPGA
    // SKU IS THE CONFIGURATION): eight slots at the store's nine-cycle slot
    // turnaround cap the writes at 8/9 of a command per cycle (686 of 781 MB/s);
    // sixteen puts the writes level with the reads on the board (+913 LUT,
    // closes 100 MHz under the 0.2 ns budget).
    // 8 again since 2026-12-29 (memory-controllers MC-065, ruled by the Micro
    // Architect): board 830.1 to 795.3 MB/s at 100 MHz, controller 32,859.2 to
    // 29,700.6 um2 in ASAP7. The settings file's CFG_NUM_ENTRIES is the value
    // the build uses; this constant follows it.
    // ------------------------------------------------------------------
    parameter int GRANITE_SEAM_N          = 8;
    parameter int GRANITE_ENTRY_STORE_DEPTH = 8;

    // ------------------------------------------------------------------
    // Write-data staging at the SKU minimum (ch5.2: never zero). Sized by
    // the product burst profile, not the research sweep. BL4 x16 default;
    // re-derive at board bring-up.
    // ------------------------------------------------------------------
    parameter int GRANITE_WR_DATA_BUF_WORDS = 16;

    // ------------------------------------------------------------------
    // Direction batch cap: column fires in one direction before the pick
    // must hand the bus to the other while it is waiting (mc_cmd_arb_bank
    // dir_batch_max_i; read back as SCHED_WR_WM.wr_batch_max). 255, the
    // field maximum, measured 2026-10-30 on the char proxy (hybrid page mode,
    // MB/s total, wr/rd balanced within 6%): cap 64 / 128 / 255 ->
    // conc_banks 485 / 526 / 549, conc_rows 491 / 525 / 549, concurrent
    // col_major 310 / 321 / 326, mixed 295 flat. Uncapped (0, how it was
    // wired until then) reached 571 / 564 only because a direction that
    // never ran dry was never made to yield: concurrent col_major split
    // 166 / 345 and the cap-on runs went 2048 reads, then 2048 writes.
    // ------------------------------------------------------------------
    //
    // 255 again with the per-bank FIFO store restored (2026-12-18, the Micro
    // Architect reverting MC-045 on granite): the FIFO store's measured value.
    // Under the record store (2026-12-15..18) it was 0, because the adaptive
    // direction switch bounded a hold there; granite does not build that switch.
    parameter int GRANITE_DIR_BATCH_MAX = 255;

    // ------------------------------------------------------------------
    // Fast read release (mc_scheduler_plane FAST_RD_RELEASE): a command
    // skips the CMD_DELAY write-data lead while no write is in the line,
    // entered after the line has idled CMD_DELAY + the largest programmed
    // spacing. On the char proxy the unloaded page-hit read was 26 cycles
    // AR->R of which 7 were that lead (2026-10-31, granite TASK-003).
    // ------------------------------------------------------------------
    // (the value lives in granite_sched_cfg.svh: CFG_FAST_RD_RELEASE)
    // The fast release's span re-arm (memory-controllers BUG-009): the release
    // re-arms once every spacing an earlier delayed command started has expired
    // at the DFI, not after the line idles max(CSR) + CMD_DELAY. ON by default
    // (the Micro Architect, 2026-12-09). 0 = the idle-run rule.
    // (the value lives in granite_sched_cfg.svh: CFG_FAST_REARM_SPAN)

    // Read-return head bypass (mc_rd_return_ring RET_BYPASS): the next beat
    // in AR order goes from the DFI return straight into the ring's output
    // skid, skipping the BRAM write -> ready -> read round trip (3 -> 1).
    parameter bit GRANITE_RD_RET_BYPASS = 1'b1;

    // Read-return fall-through (mc_rd_return_ring RET_FALLTHRU): a bypass
    // beat that finds the ring's output skid empty is presented on the drain
    // port in its own cycle (DFI return -> R one cycle sooner). And the store
    // head bypass (mc_bank_fifo_store HEAD_BYPASS): a read entering an empty
    // bank queue is that bank's head record a cycle sooner. The board read
    // floor split (2026-10-31, granite TASK-003): push -> pick 4, return -> R 2.
    parameter bit GRANITE_RD_RET_FALLTHRU = 1'b1;
    parameter bit GRANITE_STORE_HEAD_BYPASS = 1'b1;
    // DFI command fall-through (mc_dfi_cdc CMD_FALLTHRU, same-clock form): a
    // command that finds the DFI plane's cmd FIFO empty goes to the command
    // path in its own cycle (scheduler -> DFI pins 2 -> 1).
    parameter bit GRANITE_DFI_CMD_FALLTHRU = 1'b1;
    // Store AR direct placement (mc_bank_fifo_store AR_DIRECT): an AR that
    // finds the AR hold empty goes into its bank queue in the push cycle.
    parameter bit GRANITE_STORE_AR_DIRECT = 1'b1;
    // Read intake AR decode stage (mc_rd_intake AR_STAGE_REG): the ADDR_MAP
    // decode lands in a register before the store's read-merge search and
    // the ring's shadow alloc see it; one cycle of AR latency. Tied to
    // STORE_MERGE_EN until 2026-11-01; independent now, so a merge-off build
    // changes only the merge (granite TASK-003).
    parameter bit GRANITE_RD_AR_STAGE_REG = 1'b1;
    // Return-ring shadow marking from a register (mc_rd_return_ring
    // MERGE_MARK_REG). Inert with STORE_MERGE_EN = 0: no read is a shadow.
    // Also tied to STORE_MERGE_EN until 2026-11-01.
    parameter bit GRANITE_RD_MERGE_MARK_REG = 1'b1;
    // Store registered pop (mc_bank_fifo_store POP_REG): a commit / issue pops
    // its bank FIFO a cycle late from a register, behind a logical queue view,
    // so the scheduler's fire cone ends at that register (timing only).
    parameter bit GRANITE_STORE_POP_REG = 1'b0;
    // Direction ownership of the banks (mc_cmd_arb_bank DIR_OWNS_ROWS /
    // DIR_HOLD_IDLE): the direction holding the bus may close the other
    // direction's row, and keeps the bus while it has a queued head for up to
    // DIR_HOLD_IDLE idle cycles, instead of turning the bus round every row
    // in a mixed load (granite TASK-003, 2026-11-01).
    // Both moved to granite_sched_cfg.svh on 2026-12-28; granite_core passes
    // them to the scheduler plane from there (CFG_DIR_OWNS_ROWS,
    // CFG_DIR_HOLD_IDLE).
    // (the value lives in granite_sched_cfg.svh: CFG_DIR_OWNS_ROWS)
    // (the value lives in granite_sched_cfg.svh: CFG_DIR_HOLD_IDLE)
    // Read-priority direction register (mc_cmd_arb_bank HAS_RD_PRIO,
    // memory-controllers MC-024): built in, selected at run time by
    // SCHED_POLICY.dir_mode (reset 0, the symmetric register -- the Micro Architect's
    // 2026-11-24 rule that power-up is the most generic setting), tuned by
    // SCHED_DIR_RP (wr_starve 512 / wr_burst 128 at reset).
    // (the value lives in granite_sched_cfg.svh: CFG_HAS_RD_PRIO)
    // Close-page sibling hold (memory-controllers MC-034's AP_SIBLING_HOLD on the
    // pick core; the Micro Architect's head-pair queues, 2026-12-18): a close-page
    // auto-precharge is withheld while the bank queue's second entry (head2) is
    // the same row as the column firing (the queue's stored same-row-behind
    // bit), or the other direction's head hits that row. Without it every burst
    // under close page carried AP and the next burst to the row paid ACT + tRCD
    // (board sku75gfifo: close_page 0.340x pumice, bank_interleave 0.774x).
    // (the value lives in granite_sched_cfg.svh: CFG_BANK_AP_SIBLING_HOLD)

    // ------------------------------------------------------------------
    // RAS plane: ABSENT in this SKU (true bypass, reserved CSR decode
    // only). Expressed as omission - no transform pair is instantiated -
    // not as a parameter.
    // ------------------------------------------------------------------

    // ------------------------------------------------------------------
    // Frequency plan. Every timer CSR is an mc_clk cycle count derived
    // from these - a frequency change invalidates the whole CSR set
    // (common HAS frequency warning). Granite A7 plan: 75 MHz sys / 300 MT/s
    // DDR2-300. Define GRANITE_SYS_66 selects 66.67 MHz / DDR2-266 fallback.
    // ------------------------------------------------------------------
    parameter int GRANITE_ACLK_MHZ = 75;   // Granite A7 sys clock (mc_clk)
    parameter int GRANITE_DFI_MHZ  = 300;  // DFI/DRAM data rate (2x sys_clk)

    // Training clients: the LPDDR2 set lives in common-ip
    // (mc_lpddr2_zq_ctrl, mc_lpddr2_dq_cal) and is composed by
    // mc_training_plane. DDR2 has no ZQ/DQ-cal maintenance requirement.

endpackage : granite_pkg

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: gabbro_pkg
// Purpose: gabbro (DDR3 product, v3) SKU parameters. gabbro is granite's
//          composition (the DDR2 product) moved onto the DDR3 stack: the same
//          record store (mc_axi4_rec_plane, memory-controllers MC-046; the
//          FIFO store before), BANK_PICK scheduler and Ocelus plane, with
//          the DDR3 init / refresh / ZQ + write-leveling / DFI 3.1 blocks that
//          scoria proved (promoted to common-ip as mc_xddr3_*). This package is
//          the single place the SKU's structural choices live.
//
//          The scheduler / store / AXI knobs below are CARRIED FROM GRANITE:
//          their values and the measurements quoted beside them were taken on
//          the DDR2 SKU (granite_pkg) and have not been re-measured on DDR3.
//          The board geometry and clock plan are the Genesys2 scoria board's
//          (projects/fpga-systems/Genesys2/mem-ctrl-ip/scoria/rtl/
//          scoria_char_harness.sv / scoria_char_macro.sv).
//
// Documentation: product-ip/gabbro-ddr3-lpddr3/config/product_config.md

package gabbro_pkg;

    // ------------------------------------------------------------------
    // Board geometry: Genesys2, 2 x MT41J256M16 (4 Gb x16: 8 banks, 32K
    // rows, 1K columns) side by side = a 32-bit DDR3 bus, LiteDRAM k7ddrphy
    // (nphases 4), BL8. Values as scoria_char_harness sets them.
    // ------------------------------------------------------------------
    parameter int GABBRO_NUM_RANKS         = 1;
    parameter int GABBRO_NUM_BANKS         = 8;
    parameter int GABBRO_ROW_WIDTH         = 15;   // 32K rows (A0-A14)
    parameter int GABBRO_COL_WIDTH         = 10;   // 1K columns
    parameter int GABBRO_DFI_RATE          = 4;    // = k7ddrphy nphases; must match the PHY
    // DFI data PER PHASE, which is TWICE the DQ width on DDR3 (a phase
    // carries two transfers): 64 over the 32-bit bus. DRAM_DEVICE_WIDTH is
    // the DQ bus itself. One DFI word = 4 x 64 = 256 bits = one BL8 burst.
    parameter int GABBRO_DRAM_BEAT_WIDTH   = 64;
    parameter int GABBRO_DRAM_DEVICE_WIDTH = 32;
    parameter int GABBRO_DRAM_BL           = 8;    // JEDEC MR0 BL8; one BL per controller instance

    // ------------------------------------------------------------------
    // Frequency plan (the Genesys2 board): 100 MHz sys (mc_clk = the
    // controller clock, and the DFI clock -- the board drives aclk and
    // dfi_clk from one net) / 400 MHz sys4x (DRAM CK), DDR3-800. Every timer
    // CSR is an mc_clk cycle count derived from these; a frequency change
    // invalidates the whole CSR set (common HAS frequency warning). The
    // 80 MHz board build (320 MHz CK) runs on the same resets: each is also
    // safe there (gabbro_csr.rdl header).
    // ------------------------------------------------------------------
    parameter int GABBRO_ACLK_MHZ = 100;
    parameter int GABBRO_DFI_MHZ  = 400;   // DRAM CK (sys4x); 800 MT/s on DQ

    // ------------------------------------------------------------------
    // Storage: the record store's pool, 16 records per direction (MC-043 Q3;
    // was the per-bank FIFO store seam, granite_pkg GRANITE_SEAM_N = 16).
    // GABBRO_ENTRY_STORE_DEPTH / GABBRO_WR_DATA_BUF_WORDS and the store /
    // return-ring knobs below belonged to the retired FIFO store and
    // mc_axi4_plane (MC-046) and are unread; kept as granite_pkg keeps its.
    // ------------------------------------------------------------------
    parameter int GABBRO_SEAM_N             = 16;
    parameter int GABBRO_ENTRY_STORE_DEPTH  = 8;

    // Write-data staging at the SKU minimum (ch5.2: never zero). Carried from
    // granite; re-derive at gabbro board bring-up (one DFI word per burst
    // here, BURST_WORDS = 1).
    parameter int GABBRO_WR_DATA_BUF_WORDS  = 16;

    // Direction batch cap (granite_pkg GRANITE_DIR_BATCH_MAX). 0 (no cap)
    // since the record store (memory-controllers MC-046, as granite MC-045):
    // the adaptive direction switch (DIR_ADAPT) bounds a hold by the other
    // side's starvation (SCHED_DIR_STARVE, 512 cycles) and its own drought.
    // Was 255, carried from granite's FIFO store.
    parameter int GABBRO_DIR_BATCH_MAX      = 0;

    // ------------------------------------------------------------------
    // Latency knobs, all carried from granite (granite TASK-003 measured them
    // on DDR2). See granite_pkg for each one's measurement.
    // ------------------------------------------------------------------
    // mc_scheduler_plane FAST_RD_RELEASE, as granite. (rd_ret_busy_o from
    // mc_dfi_3p1_plane is wired as on granite; BANK_PICK reads it only under
    // REF_WAIT_RD_RETURN, which is off.)
    parameter bit GABBRO_FAST_RD_RELEASE    = 1'b1;
    // The fast release's span re-arm (memory-controllers BUG-009): the release
    // re-arms once every spacing an earlier delayed command started has expired
    // at the DFI, not after the line idles max(CSR) + CMD_DELAY. ON by default
    // (the Micro Architect, 2026-12-08; basalt TASK-005 found the idle-run
    // rule's lockout here). 0 = the idle-run rule.
    parameter bit GABBRO_FAST_REARM_SPAN = 1'b1;
    parameter bit GABBRO_RD_RET_BYPASS      = 1'b1;  // mc_rd_return_ring RET_BYPASS
    parameter bit GABBRO_RD_RET_FALLTHRU    = 1'b1;  // mc_rd_return_ring RET_FALLTHRU
    parameter bit GABBRO_STORE_HEAD_BYPASS  = 1'b1;  // mc_bank_fifo_store HEAD_BYPASS
    // mc_dfi_cdc CMD_FALLTHRU (same-clock builds only; inert with the crossing on)
    parameter bit GABBRO_DFI_CMD_FALLTHRU   = 1'b1;
    parameter bit GABBRO_STORE_AR_DIRECT    = 1'b1;  // mc_bank_fifo_store AR_DIRECT
    parameter bit GABBRO_RD_AR_STAGE_REG    = 1'b1;  // mc_rd_intake AR_STAGE_REG
    // mc_rd_return_ring MERGE_MARK_REG (inert with STORE_MERGE_EN = 0)
    parameter bit GABBRO_RD_MERGE_MARK_REG  = 1'b1;
    parameter bit GABBRO_STORE_POP_REG      = 1'b0;  // mc_bank_fifo_store POP_REG
    // the FIFO store's direction lock (unread since MC-046: the record store
    // runs DIR_ADAPT, as granite)
    parameter bit GABBRO_SCHED_DIR_OWNS_ROWS = 1'b1; // mc_cmd_arb_bank DIR_OWNS_ROWS
    parameter int GABBRO_SCHED_DIR_HOLD_IDLE = 8;    // mc_cmd_arb_bank DIR_HOLD_IDLE
    parameter bit GABBRO_SCHED_RD_PRIO      = 1'b1;  // mc_cmd_arb_bank HAS_RD_PRIO (MC-024)

    // ------------------------------------------------------------------
    // Not configurable on gabbro (expressed here so the reasons have a home):
    //   - memtype: DDR3 only (mc_common_pkg MEMTYPE_DDR3). LPDDR3 is out of
    //     scope; gabbro_core has no memtype port.
    //   - DUAL_ISSUE is a gabbro_core / gabbro_top_geared PARAMETER (1 = the
    //     FPGA SKU, as granite), not a package value: the pick core's row lane
    //     rides mc_dfi_3p1_plane's second formatter (gabbro TASK-001). Runtime
    //     enable SCHED_POLICY.dual_issue; DFI_PHASE.row_phase places it and
    //     every other row command, and must be off rd_phase and wr_phase
    //     (board: rd 2, wr 3 -> row 0 or 1; 0 = the single-issue placement).
    //   - RAS plane: ABSENT (expressed as omission, as on granite).
    //   - LPDDR2 maintenance / DQ calibration: ABSENT. DDR3 training is ZQ
    //     (ZQCS through the scheduler's ZQ port) + write leveling
    //     (mc_xddr3_training_plane); the scheduler's maint_* port is tied off.
    // ------------------------------------------------------------------

endpackage : gabbro_pkg

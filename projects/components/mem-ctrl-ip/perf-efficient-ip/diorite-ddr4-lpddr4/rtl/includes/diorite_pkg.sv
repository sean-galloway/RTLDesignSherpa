// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: diorite_pkg
// Purpose: diorite (perf-efficient class, DDR4 / LPDDR4) SKU parameters.
//          diorite is gabbro's composition (itself granite's) moved onto the
//          DDR4 stack: the same axi4-plane, per-bank FIFO store, BANK_PICK
//          scheduler and Ocelus plane, with the DDR4 init / mode-register /
//          refresh / ZQ / training blocks and the DFI 4.0 plane that andesite
//          proved (moved to common-ip as mc_xddr4_* / mc_dfi_4p0_plane,
//          memory-controllers MC-066 step 1). This package is the single place
//          the SKU's structural choices live.
//
//          The store / AXI knobs below are CARRIED FROM GABBRO: their values
//          and the measurements behind them were taken on DDR2 / DDR3 and
//          have not been measured on DDR4. diorite has no board yet; the
//          geometry and clock plan are a SIM design point, chosen to be one a
//          board could have (below), not a measured one.
//
// Documentation: perf-efficient-ip/diorite-ddr4-lpddr4/config/product_config.md

package diorite_pkg;

    // ------------------------------------------------------------------
    // Design point (simulation; no board): a 32-bit DDR4 bus of four x8
    // 4 Gb devices (JESD79-4: 4 bank groups x 4 banks = 16 banks, 32K rows
    // A0-A14, 1K columns), DDR4-1600, BL8, a 1:4 DFI (nphases 4, the
    // FPGA-PHY gear).
    //
    // Bank groups are FOLDED into the bank index: NUM_BANKS 16 is the flat
    // index {BG[1:0], BA[1:0]} (bank[3:2] = BG, bank[1:0] = BA), which is what
    // mc_scheduler_plane's bank-group stand-in assumes (cmd_bg = the bank's
    // upper bits). The axi4-plane maps 4 bank bits (HAS_BG 0): see
    // diorite_core for why the plane's own BG field is not used.
    // ------------------------------------------------------------------
    parameter int DIORITE_NUM_RANKS         = 1;
    parameter int DIORITE_NUM_BANKS         = 16;   // 4 BG x 4 BA, flat
    parameter int DIORITE_NUM_BG            = 4;
    parameter int DIORITE_ROW_WIDTH         = 15;   // 32K rows (A0-A14)
    parameter int DIORITE_COL_WIDTH         = 10;   // 1K columns
    parameter int DIORITE_ADDR_WIDTH        = 18;   // DDR4 A0-A17 on the DFI address
    parameter int DIORITE_DFI_RATE          = 4;    // = the PHY's nphases; must match it
    // DFI data PER PHASE = twice the DQ width (a phase carries two transfers):
    // 64 over the 32-bit bus. One DFI word = 4 x 64 = 256 bits = one BL8 burst.
    parameter int DIORITE_DRAM_BEAT_WIDTH   = 64;
    parameter int DIORITE_DRAM_DEVICE_WIDTH = 32;
    parameter int DIORITE_DRAM_BL           = 8;    // JEDEC MR0 BL8

    // ------------------------------------------------------------------
    // Frequency plan (the sim point): 200 MHz mc_clk (aclk = dfi_clk) /
    // 800 MHz DRAM CK, DDR4-1600. Every timer CSR is an mc_clk cycle count
    // derived from these (diorite_csr.rdl resets).
    // ------------------------------------------------------------------
    parameter int DIORITE_ACLK_MHZ = 200;
    parameter int DIORITE_DFI_MHZ  = 800;   // DRAM CK; 1600 MT/s on DQ

    // ------------------------------------------------------------------
    // Storage: the per-bank FIFO store. A pool of 16 per direction
    // (CFG_NUM_ENTRIES, diorite_sched_cfg.svh) with 8-deep bank queues
    // (BANK_FIFO_DEPTH 8, the core's parameter), gabbro's MC-065 point. A
    // 16-bank device has twice gabbro's queues on the same pool; not
    // measured on DDR4 (MC-065: to be priced in the model first).
    // ------------------------------------------------------------------
    parameter int DIORITE_SEAM_N            = 16;

    // Write-data staging at the SKU minimum, carried from gabbro (one DFI
    // word per burst here too, BURST_WORDS = 1).
    parameter int DIORITE_WR_DATA_BUF_WORDS = 16;

    // Direction batch cap (gabbro_pkg GABBRO_DIR_BATCH_MAX).
    parameter int DIORITE_DIR_BATCH_MAX     = 255;

    // ------------------------------------------------------------------
    // Latency knobs, all carried from gabbro (granite TASK-003 measured them
    // on DDR2). The scheduler settings live in diorite_sched_cfg.svh.
    // ------------------------------------------------------------------
    parameter bit DIORITE_RD_RET_BYPASS     = 1'b1;  // mc_rd_return_ring RET_BYPASS
    parameter bit DIORITE_RD_RET_FALLTHRU   = 1'b1;  // mc_rd_return_ring RET_FALLTHRU
    parameter bit DIORITE_STORE_HEAD_BYPASS = 1'b1;  // mc_bank_fifo_store HEAD_BYPASS
    parameter bit DIORITE_STORE_AR_DIRECT   = 1'b1;  // mc_bank_fifo_store AR_DIRECT
    parameter bit DIORITE_STORE_POP_REG     = 1'b0;  // mc_bank_fifo_store POP_REG

    // ------------------------------------------------------------------
    // Not configurable on diorite (expressed here so the reasons have a home):
    //   - memtype: the core takes a family memtype_e (MEMTYPE_DDR4 or
    //     MEMTYPE_LPDDR4) and carries it to every block, as andesite does; only
    //     the DDR4 branch is built (mc_xddr4_init_sequencer latches init_err
    //     on any other memtype). LPDDR4 is carried, not implemented.
    //   - DUAL_ISSUE: 0 (diorite_sched_cfg.svh CFG_DUAL_ISSUE DRIFT):
    //     mc_dfi_4p0_plane has no row-lane formatter.
    //   - RAS plane: ABSENT (expressed as omission, as on granite / gabbro).
    //   - read leveling and CA training (mc_xddr4_training_plane): built, held
    //     off (no CSR yet, memory-controllers MC-066). Write leveling is live.
    // ------------------------------------------------------------------

endpackage : diorite_pkg

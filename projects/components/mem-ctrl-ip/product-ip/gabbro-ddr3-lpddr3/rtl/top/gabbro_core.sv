// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: gabbro_core
// Purpose: gabbro (DDR3 v3 product) controller core. granite_core's
//          composition moved onto the DDR3 stack (the reference wiring for
//          every DDR3 piece is scoria_scheduler_plane / scoria_core):
//            1. mc_axi4_rec_plane        (the record store: host AXI -> one CAM
//                                         record per page chunk of an AR / AW,
//                                         exact head records, FIFO read return;
//                                         memory-controllers MC-043 / MC-046) = granite
//               behind mc_axi4_narrow_pack (NARROW_EN; R_PER_ID, since the
//                                         record return interleaves ids)
//            2. mc_xddr3_init_sequencer (JESD79-3 power-up: RESET#, CKE,
//               + mc_xddr3_mode_register  tXPR, MR2/3/1/0, ZQCL, tDLLK/tZQinit;
//                                         MR shadow)
//            3. mc_xddr3_refresh_ctrl    (elastic DDR3 refresh, outside the
//                                         scheduler plane, as scoria wires it)
//            4. mc_scheduler_plane       (BANK_PICK with the record lock, the
//                                         adaptive direction switch and the
//                                         MC-037 streak cap; external init and
//                                         refresh, HAS_ZQ = 1)                = granite knobs
//            5. mc_xddr3_training_plane  (ZQCS scheduling + write leveling)
//            6. mc_dfi_3p1_plane         (DFI 3.1 datapath + write-leveling CDC)
//            7. mc_ocelus_plane          (Ocelus port monitors + events)     = granite
//          No mc_storage_plane, no mc_ras_plane. DDR3 only (no memtype port).
//          DUAL_ISSUE builds the pick core's row lane (granite's): a demand
//          ACT / PRE to another bank in the same DFI word as a column, driven
//          by mc_dfi_3p1_plane's second formatter on row_phase_i. CSR/timer
//          ports are simple inputs, driven by gabbro_csr in gabbro_top_geared.
//
//          The record store is not a parameter (the Micro Architect,
//          2026-12-09: "All IP will move to this uarch once proven out");
//          MC-046 moved gabbro the way MC-045 moved granite.
//          Retired by MC-046 (kept on the parameter list so instantiations
//          elaborate; a value that asks for the retired path is an
//          elaboration $error): STORE_BACKEND, BANK_FIFO_DEPTH, HEAD2_EN,
//          BANK_CAP_MIXED, HAS_AGE, STORE_MERGE_EN, HAS_SNARF,
//          INTAKE_FIFO_DEPTH, AXI_SKID_DEPTH, SHARED_ADDR_MAP, SCHED_CORE.
//          NARROW_EN stays: gabbro's 32-byte DFI word makes the half-burst
//          host traffic narrow (16-byte beats), so the narrow pack is kept in
//          front of the record plane, in its per-id R form.
//
// Parameters (defaults = the Genesys2 board, gabbro_pkg):
//   - AXI_ID_WIDTH / AXI_ADDR_WIDTH: host AXI id / address widths (8 / 32)
//   - NUM_RANKS 1, NUM_CS = NUM_RANKS, NUM_BANKS 8, ROW_WIDTH 15, COL_WIDTH 10
//   - DFI_RATE 4 (must equal the PHY's nphases), DRAM_BEAT_WIDTH 64 (DFI data
//     per phase), DRAM_DEVICE_WIDTH 32 (the DQ bus), DRAM_BL 8
//   - NUM_ENTRIES (records per direction) / N_SRAM_SLOTS / RD_RET_DEPTH /
//     REC_MAX_BURSTS / REC_FAIR_AGE: the record store, granite's values
//   - scheduler, DFI and Ocelus knobs: as granite_core, values in gabbro_pkg
//   - FIXED_TIMINGS + T_*: compile-time JEDEC timings in mc_clk cycles
// Notes:
//   - dfi_reset_n_o and dfi_cke_o are aclk-domain levels (the init
//     sequencer's latches), presented on the DFI command interface like
//     scoria_core's dfi_reset_n_o. They move only during init. On the board
//     aclk and dfi_clk are one net; a split-clock integration must treat them
//     as quasi-static levels.
//   - aresetn / dfi_rstn are used as given (granite_core's convention); the
//     top synchronizes them.
//
// Documentation: product-ip/gabbro-ddr3-lpddr3/config/product_config.md
`timescale 1ns / 1ps

`include "reset_defs.svh"

module gabbro_core
    import mc_common_pkg::*;
    import gabbro_pkg::*;
#(
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int NUM_RANKS      = GABBRO_NUM_RANKS,
    // One CS_n per rank; its own parameter because the DFI v3.1 leveling
    // handshake is per CS (scoria_core).
    parameter int NUM_CS         = NUM_RANKS,
    parameter int NUM_BANKS      = GABBRO_NUM_BANKS,
    parameter int ROW_WIDTH      = GABBRO_ROW_WIDTH,
    parameter int COL_WIDTH      = GABBRO_COL_WIDTH,
    parameter int DFI_RATE       = GABBRO_DFI_RATE,
    parameter int DRAM_BEAT_WIDTH   = GABBRO_DRAM_BEAT_WIDTH,
    parameter int DRAM_DEVICE_WIDTH = GABBRO_DRAM_DEVICE_WIDTH,
    parameter int DRAM_BL           = GABBRO_DRAM_BL,
    parameter int NUM_ENTRIES    = GABBRO_SEAM_N,  // records per direction (MC-043 Q3: 16)
    parameter int N_SRAM_SLOTS   = NUM_ENTRIES,    // write-data burst slots (MC-043 NQ5: 16)
    // Bursts one record may hold (the read same-id gate's counter width; a
    // longer AXI burst splits at the intake). pumice_core's / granite's value.
    parameter int REC_MAX_BURSTS = 255,
    // The streak cap's age gate: a batch starts only when another id's
    // non-gated record has waited this many cycles (pumice / granite).
    parameter int REC_FAIR_AGE   = 2048,
    parameter int RD_RET_DEPTH   = 32,    // read bursts in flight, issue to R (the return FIFO), power of 2
    parameter int CMD_DELAY      = 0,
    parameter int AGE_WIDTH      = 16,
    // RETIRED (MC-046): the record store's pick core is BANK_PICK, nothing else.
    parameter int SCHED_CORE     = mc_common_pkg::MC_SCHED_BANK_PICK,
    parameter bit FAST_REARM_SPAN = GABBRO_FAST_REARM_SPAN, // the fast release's span re-arm (BUG-009; gabbro's default 1 = the span rule, 0 = the idle-run rule)
    // DUAL_ISSUE (gabbro TASK-001; granite's MC-014 lane on DDR3): the pick
    // core's row lane -- a demand ACT / PRE to another bank in the same DFI
    // word as a column, on DFI_PHASE.row_phase. Runtime enable
    // SCHED_POLICY.dual_issue; the lane runs only with row_phase off both
    // column phases and one column command per DFI word (granite's gate; no
    // memtype term, gabbro is DDR3 only). 0 = single issue, bit-identical
    // to the pre-lane core. 1 = the FPGA SKU, as granite.
    parameter bit DUAL_ISSUE     = 1'b1,
    // RETIRED (MC-046, the record store): the per-bank FIFO store and the
    // entry store are gone; these keep their old SKU values legal (1 / 0 / 1)
    // so every harness and tb top elaborates unchanged, and refuse the rest.
    parameter int STORE_BACKEND  = 1,
    parameter int BANK_FIFO_DEPTH = 0,
    parameter bit HEAD2_EN        = 1'b1,
    // 0 = aclk and dfi_clk are one clock (the Genesys2 board): no DFI crossing, synchronous FIFOs
    parameter bit DFI_CDC_EN     = 1'b1,
    // RETIRED with mc_axi4_plane (MC-046): only these values are legal.
    parameter bit HAS_SNARF        = 1'b0,
    parameter int INTAKE_FIFO_DEPTH = 0,
    parameter int AXI_SKID_DEPTH   = 2,
    parameter bit SHARED_ADDR_MAP  = 1'b0,
    // Scheduler / DFI knobs, granite defaults:
    parameter bit HAS_PAGE_POLICY   = 1'b1,
    parameter int BANK_CAP_MIXED    = 6,    // RETIRED (FIFO store; unread)
    parameter bit HAS_AGE           = 1'b0, // RETIRED (FIFO store): 0 only
    parameter bit PP_TIMEOUT_CLOSE  = 1'b1,
    // per-bank timer width: 5 covers the DDR3 T_* below (tRC 6, tWR 5 at 100 MHz); a CSR
    // value above 31 arms mc_bank_timers' out-of-range guard (never enforced short, ISSUE-010)
    parameter int BANK_TW           = 5,
    parameter bit BANK_EVT_REG      = 1'b1,
    parameter bit STORE_MERGE_EN    = 1'b0, // RETIRED: no combining on records (spec section 8): 0 only
    // mc_axi4_narrow_pack in front of the record plane (narrow INCR: the
    // half-burst families' 16-byte beats on the 32-byte word), in its per-id
    // R form (R_PER_ID: the record return interleaves ids). The board builds
    // set 1 (gabbro_char_macro); 0 = full-width host traffic only.
    parameter bit NARROW_EN         = 1'b0,
    // Performance counters (mc_perf_counters; Micro Architect 2026-12-09):
    // 1 builds them and drives perf_stat_o, the PERF_* CSRs. 0 (default) = no
    // counter logic, perf_stat_o reads 0, the core bit-identical to before.
    parameter bit GABBRO_PERF_CNT   = 1'b0,
    // Ocelus observability (mc_ocelus_plane)
    parameter bit HAS_MON           = 1'b0,
    parameter int MON_ACLK_MHZ      = GABBRO_ACLK_MHZ,
    parameter logic [7:0]  MON_UNIT_ID   = 8'h20,
    parameter logic [15:0] MON_AGENT_RD  = 16'h0010,
    parameter logic [15:0] MON_AGENT_WR  = 16'h0011,
    parameter logic [15:0] MON_AGENT_CORE = 16'h0012,
    parameter int DFI_CMD_FIFO_DEPTH = 4,   // as granite (crossing builds raise it to 32 below)
    // as granite (crossing builds raise it to the lead + a burst below)
    parameter int DFI_WD_FIFO_DEPTH  = 16,
    // same-clock builds only; with the crossing on it is RD_RET_DEPTH x BURST_WORDS
    parameter int DFI_RD_FIFO_DEPTH  = 4,
    // Compile-time JEDEC timings (granite's FIXED_TIMINGS mux). 1 = the
    // scheduler compares against the T_* constants and the TIMINGS CSRs are
    // ignored; 0 = the CSR inputs (default). The T_* defaults are the
    // Genesys2 part (MT41J256M16, DDR3-1600 bin run at DDR3-800) at the
    // 100 MHz board clock, 4 CK per mc cycle, every ns minimum rounded up with
    // the (1 - 1/4) mc-cycle phase margin pumice_device.ddr2_timings_mc_cycles
    // uses; command-to-command for tWR / tWTR (WL 5 + BL/2 4 + the JEDEC term).
    // Each is also safe on the 80 MHz build (a count derived at 10 ns is
    // longer at 12.5 ns); T_REFI, a maximum, is the 80 MHz count (624).
    // T_RTW is the PHY read window floor (t_rddata_en 6 + RD_EN_CYC 1, +1
    // margin, on the scoria board point's t_rddata_en). T_FAW: 50 ns (2 KB
    // page, DDR3-800 bin) -> 6. NOT board-validated: FIXED_TIMINGS stays 0 until
    // the gabbro board point derives and measures them.
    parameter bit FIXED_TIMINGS  = 1'b0,
    parameter int T_RCD  = 3,   parameter int T_RP  = 3,  parameter int T_RAS = 5,
    parameter int T_RC   = 6,   parameter int T_WR  = 5,  parameter int T_RTP = 2,
    parameter int T_FAW  = 6,   parameter int T_RRD = 2,  parameter int T_WTR = 4,
    parameter int T_RTW  = 8,   parameter int T_CCD = 1,
    parameter int T_REFI = 624, parameter int T_RFC = 27,

    parameter int BYTE_OFFSET_WIDTH = $clog2(DRAM_DEVICE_WIDTH / 8),
    parameter int BL_SHIFT   = (DRAM_BEAT_WIDTH > DRAM_DEVICE_WIDTH)
                             ? $clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH) : 0,
    parameter int BL_PUMICE  = DRAM_BL >> BL_SHIFT,

    parameter int BURST_WORDS = (BL_PUMICE >= DFI_RATE) ? (BL_PUMICE / DFI_RATE) : 1,
    parameter int N_SUBCMD    = (DFI_RATE > BL_PUMICE) ? (DFI_RATE / BL_PUMICE) : 1,
    parameter int SUB_COL_STRIDE = DRAM_BL,
    parameter int SUB_PHASE_STRIDE = (N_SUBCMD > 1) ? (DFI_RATE / N_SUBCMD) : 1,
    // Read-enable window in DFI cycles = one read's DQ occupancy: the burst
    // in DFI-phase beats (BL_PUMICE: a phase carries DRAM_BEAT_WIDTH, i.e.
    // DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH device beats) over the phases per
    // cycle. On the Genesys2 k7ddrphy (64 b per phase on a 32-bit DQ, 1:4) a
    // BL8 is 4 phases, ONE cycle. scoria_core's ceil(DRAM_BL / DFI_RATE)
    // equals this only when a phase carries one device beat (scoria's sim
    // geometry); here it gives 2, and the second, empty, cycle's rddata_valid
    // would be captured as the next read's data (mc_dfi_rd_aligner mints a
    // capture credit per enabled cycle). Set explicitly, as scoria TASK-004.
    parameter int RD_EN_CYC_CORE = (BL_PUMICE + DFI_RATE - 1) / DFI_RATE,

    parameter int DFI_DATA_WIDTH = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DW  = DFI_DATA_WIDTH,
    parameter int SW  = DW / 8,
    parameter int IW  = AXI_ID_WIDTH,
    parameter int AW  = AXI_ADDR_WIDTH,
    parameter int UW  = 1,
    parameter int RKW = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1,
    parameter int BKW = $clog2(NUM_BANKS),
    parameter int PHW = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 1,
    parameter int N_LU = NUM_BANKS,
    parameter int DFI_STRB_WIDTH = DW / 8,
    parameter int DFI_EN_WIDTH   = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int DFI_ADDR_BUS_W = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W = BKW * DFI_RATE,
    parameter int DFI_CTRL_BUS_W = 1 * DFI_RATE,
    parameter int DFI_CS_BUS_W   = NUM_RANKS * DFI_RATE
) (
    input  logic                       aclk,
    input  logic                       aresetn,
    input  logic                       dfi_clk,
    input  logic                       dfi_rstn,

    // ---- scheduler / page policy config (ports; gabbro_csr drives them in gabbro_top_geared) ----
    input  page_policy_e               page_policy_i,
    input  logic [2:0]                 page_mode_i,
    input  logic [7:0]                 page_tr_init_i,
    input  logic [1:0]                 sched_order_mode_i,
    input  logic [1:0]                 sched_row_sel_i,
    input  logic [1:0]                 sched_col_sel_i,
    input  logic [1:0]                 sched_access_pref_i,
    input  logic [7:0]                 sched_wr_high_wm_i,
    input  logic [7:0]                 sched_wr_batch_max_i,
    input  logic [7:0]                 sched_wr_low_wm_i,
    input  logic                       sched_rd_prio_en_i,  // SCHED_POLICY.dir_mode (MC-024)
    input  logic [11:0]                sched_wr_starve_i,   // SCHED_DIR_RP.wr_starve
    input  logic [7:0]                 sched_wr_burst_i,    // SCHED_DIR_RP.wr_burst
    input  logic [1:0]                 sched_prio_sub_i,
    input  logic                       sched_qos_en_i,
    input  logic [7:0]                 sched_age_thresh_i,
    // MC-037 streak cap (SCHED_FAIR_CFG; always built on records, ruled Q6)
    input  wire logic                  fair_en_i      = 1'b1,
    input  wire logic [7:0]            fair_cap_i     = 8'd32,
    // the adaptive read / write switch (SCHED_DIR_ADAPT / SCHED_DIR_STARVE,
    // pumice TASK-063); defaults = the CSR resets, pumice's measured values
    input  wire logic                  dir_adapt_en_i = 1'b1,
    input  wire logic [5:0]            dir_wr_hi_i    = 6'd0,
    input  wire logic [5:0]            dir_wr_lo_i    = 6'd4,
    input  wire logic [7:0]            dir_idle_i     = 8'd32,
    input  wire logic [11:0]           dir_starve_i   = 12'd512,
    input  wire logic [3:0]            dir_close_i    = 4'd0,
    input  wire logic                  dir_close_excl_i = 1'b0,

    // ---- address map ----
    input  logic [4:0]                 bank_lsb_i,
    input  logic                       hash_en_i,
    input  logic [7:0]                 hash_seed_i,

    // ---- JEDEC timings (mc_clk cycles; FIXED_TIMINGS overrides) ----
    input  logic [7:0]                 t_rcd_i, t_rp_i, t_ras_i, t_rc_i, t_wr_i, t_rtp_i,
    // the self-close's tRP per path (TIMINGS_RP_AP, MC-020)
    input  logic [7:0]                 t_rp_ap_rd_i, t_rp_ap_wr_i,
    input  logic [7:0]                 t_faw_i, t_rrd_i, t_wtr_i, t_rtw_i, t_ccd_i,

    // ---- refresh: mc_xddr3_refresh_ctrl (elastic, outside the scheduler) ----
    input  logic [15:0]                t_refi_i,
    input  logic                       refi_reload_i,
    input  logic [15:0]                t_rfc_i,
    input  logic [3:0]                 refresh_burst_i,
    input  logic [3:0]                 ref_postpone_i,      // postpone credit limit (0 = strict)
    input  logic [3:0]                 ref_pullin_i,        // pull-in credit limit (0 = off)
    input  logic                       ref_elastic_en_i,    // Mode A: demand-aware elastic refresh
    input  logic [7:0]                 ref_pullin_idle_streak_i,
    input  logic [6:0]                 ref_postpone_demand_streak_i,
    input  logic                       ref_tcr_en_i,        // Mode B: tREFI derate
    input  logic [1:0]                 ref_trefi_derate_i,
    output logic [3:0]                 ref_pending_o,
    output logic [15:0]                obs_ref_refi_cnt_o,
    output logic [3:0]                 obs_ref_drain_remaining_o,
    output logic [15:0]                obs_ref_grants_total_o,
    output logic [3:0]                 obs_ref_pullin_credit_o,
    output logic [15:0]                obs_ref_postpone_events_o,
    output logic [15:0]                obs_ref_pullin_events_o,

    // ---- init: mc_xddr3_init_sequencer + mc_xddr3_mode_register ----
    // RESET#-low and post-RESET# (CKE-low) windows, 500 us
    input  logic [15:0]                t_init_wait_i,
    input  logic [15:0]                t_dll_wait_i,        // tDLLK
    input  logic [7:0]                 t_mrd_wait_i,        // MRS spacing: max(tMRD, tMOD) -- MR0 to ZQCL is tMOD (12 nCK / 15 ns)
    input  logic [15:0]                t_xpr_wait_i,        // tXPR, CKE high -> first MRS
    input  logic [15:0]                t_zqinit_wait_i,     // tZQinit
    input  logic [15:0]                mr0_i, mr1_i, mr2_i, mr3_i,
    input  logic                       init_restart_i,
    output logic [3:0]                 cl_o, cwl_o, bl_o,
    output logic [4:0]                 mr_wr_o,             // write recovery, MR0[11:9]
    output logic                       wrlvl_en_o,          // MR1[7]
    output logic                       init_done_o,

    // ---- DFI framing / PHY alignment ----
    input  logic [PHW-1:0]             rd_phase_i, wr_phase_i,
    // DFI_PHASE.row_phase: every non-column command (the row lane rides it)
    input  logic [PHW-1:0]             row_phase_i,
    input  logic                       dual_issue_en_i, // SCHED_POLICY.dual_issue
    input  logic [7:0]                 t_phy_wrlat_i, t_rddata_en_i,
    // DFI 3.1 tphy_wrdata: dfi_wrdata / dfi_wrdata_mask trail dfi_wrdata_en by
    // this many DFI cycles (0..3). 0 = the
    // DFI 2.1 contract (data with its enable). The LiteDRAM k7ddrphy wants 1.
    input  logic [1:0]                 t_phy_wrdata_i,
    // 1 = drive DFI ODT high on every rank and phase once init is done (and
    // low again from the moment a restart drops init_done): LiteDRAM's static
    // ODT, which is what makes MR1 RTT_nom / MR2 RTT_WR act. 0 = ODT held low.
    input  logic                       odt_static_i,
    input  logic [1:0]                 gear_i,
    input  logic [3:0]                 bl_i,

    // ---- ZQ calibration: mc_xddr3_training_plane -> scheduler ZQ port ----
    input  logic                       zq_en_i,
    input  logic [31:0]                zq_interval_i,
    input  logic [15:0]                t_zqcs_i,
    input  logic [1:0]                 zq_placement_i,
    input  logic [12:0]                zq_overdue_max_i,
    output logic                       zq_busy_o,
    output logic [15:0]                zq_total_o,
    output logic [31:0]                zq_interval_cnt_o,
    output logic                       zq_overdue_o,

    // ---- write leveling: mc_xddr3_training_plane ----
    input  logic                       wrlvl_strobe_i,
    input  logic [3:0]                 wrlvl_cs_sel_i,
    input  logic [15:0]                t_wldqsen_i,
    input  logic [15:0]                t_wlmrd_i,
    input  logic [15:0]                t_wlmrd_max_i,
    input  logic [15:0]                t_wlo_i,
    input  logic [15:0]                t_wloe_i,
    output logic                       wrlvl_result_valid_o,
    output logic                       wrlvl_result_o,
    output logic [15:0]                wrlvl_attempts_o,
    output logic [15:0]                wrlvl_flips_o,
    output logic                       wrlvl_timeout_o,
    output logic                       wrlvl_ever_done_o,
    output logic [2:0]                 wrlvl_state_o,

    // ---- performance counters (GABBRO_PERF_CNT; '0 and snap unread otherwise) ----
    input  logic                       perf_snap_i,     // PERF_CTRL.snap
    output mc_perf_stat_t              perf_stat_o,

    // ---- store combining telemetry (no combining on records: constant 0) ----
    output logic [31:0]                stat_wr_merge_o,
    output logic [31:0]                stat_rd_merge_o,

    // ---- Ocelus observability (HAS_MON) ----
    input  mc_mon_cfg_t    mon_cfg_i,
    output mc_mon_stat_t   mon_stat_o,
    output logic           mon_irq_o,          // one pulse per error record landed
    output logic           m_axil_mon_awvalid,
    input  logic           m_axil_mon_awready,
    output logic [31:0]    m_axil_mon_awaddr,
    output logic [2:0]     m_axil_mon_awprot,
    output logic           m_axil_mon_wvalid,
    input  logic           m_axil_mon_wready,
    output logic [63:0]    m_axil_mon_wdata,
    output logic [7:0]     m_axil_mon_wstrb,
    input  logic           m_axil_mon_bvalid,
    output logic           m_axil_mon_bready,
    input  logic [1:0]     m_axil_mon_bresp,

    // ---- host AXI4 (data width = the DFI word) ----
    input  logic [IW-1:0]  s_axi_awid,   input logic [AW-1:0] s_axi_awaddr,
    input  logic [7:0]     s_axi_awlen,  input logic [2:0]    s_axi_awsize,
    input  logic [1:0]     s_axi_awburst,input logic          s_axi_awlock,
    input  logic [3:0]     s_axi_awcache,input logic [2:0]    s_axi_awprot,
    input  logic [3:0]     s_axi_awqos,  input logic [3:0]    s_axi_awregion,
    input  logic [UW-1:0]  s_axi_awuser, input logic          s_axi_awvalid,
    output logic           s_axi_awready,
    input  logic [DW-1:0]  s_axi_wdata,  input logic [SW-1:0] s_axi_wstrb,
    input  logic           s_axi_wlast,  input logic [UW-1:0] s_axi_wuser,
    input  logic           s_axi_wvalid, output logic         s_axi_wready,
    output logic [IW-1:0]  s_axi_bid,    output logic [1:0]   s_axi_bresp,
    output logic [UW-1:0]  s_axi_buser,  output logic         s_axi_bvalid,
    input  logic           s_axi_bready,
    input  logic [IW-1:0]  s_axi_arid,   input logic [AW-1:0] s_axi_araddr,
    input  logic [7:0]     s_axi_arlen,  input logic [2:0]    s_axi_arsize,
    input  logic [1:0]     s_axi_arburst,input logic          s_axi_arlock,
    input  logic [3:0]     s_axi_arcache,input logic [2:0]    s_axi_arprot,
    input  logic [3:0]     s_axi_arqos,  input logic [3:0]    s_axi_arregion,
    input  logic [UW-1:0]  s_axi_aruser, input logic          s_axi_arvalid,
    output logic           s_axi_arready,
    output logic [IW-1:0]  s_axi_rid,    output logic [DW-1:0] s_axi_rdata,
    output logic [1:0]     s_axi_rresp,  output logic          s_axi_rlast,
    output logic [UW-1:0]  s_axi_ruser,  output logic          s_axi_rvalid,
    input  logic           s_axi_rready,

    // ---- DFI 3.1 pin bus ----
    output logic [DFI_ADDR_BUS_W-1:0]  dfi_address_o,
    output logic [DFI_BANK_BUS_W-1:0]  dfi_bank_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_cas_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_ras_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_we_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cs_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_odt_o,
    // per rank per phase; the init sequencer's CKE
    output logic [DFI_CS_BUS_W-1:0]    dfi_cke_o,
    output logic                       dfi_reset_n_o,   // DDR3 RESET#, on the DFI command interface
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    // DFI v3.1 data-phase chip selects (one rank: rank 0, constant; see scoria_core)
    output logic [DFI_CS_BUS_W-1:0]    dfi_wrdata_cs_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_rddata_cs_n_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i,
    // DFI v3.1 write-leveling handshake (per CS; crosses inside mc_dfi_3p1_plane)
    output logic [NUM_CS-1:0]          dfi_phylvl_req_cs_n_o,
    input  logic [NUM_CS-1:0]          dfi_phylvl_ack_cs_n_i,
    output logic [NUM_CS-1:0]          dfi_phy_wrlvl_cs_n_o,
    output logic                       dfi_wrlvl_strobe_o,
    input  logic                       dfi_prime_dq_i      // dfi_clk domain
);

    // DDR3 only: the memtype every block below sees (no LPDDR3 on gabbro).
    localparam memtype_e MEMTYPE = MEMTYPE_DDR3;

    localparam int PTRW = (NUM_ENTRIES > 1) ? $clog2(NUM_ENTRIES) : 1;

    // ======================================================================
    // MC-046 elaboration guards: gabbro is on the record store outright (as
    // granite, MC-045). The retired knobs keep their old SKU values legal (so
    // every harness, tb top and the basalt rig elaborate unchanged) and
    // refuse anything else.
    // ======================================================================
    generate
        if (SCHED_CORE != mc_common_pkg::MC_SCHED_BANK_PICK) begin : g_bad_core
            $error("gabbro_core: SCHED_CORE must be BANK_PICK (1): gabbro is on the record store (MC-046)");
        end
        if ((STORE_BACKEND != 1) || (BANK_FIFO_DEPTH != 0) || !HEAD2_EN || HAS_AGE) begin : g_bad_store
            $error("gabbro_core: the per-bank FIFO store and the entry store are retired (MC-046): STORE_BACKEND 1, BANK_FIFO_DEPTH 0, HEAD2_EN 1, HAS_AGE 0 are the only legal values (unread)");
        end
        if (STORE_MERGE_EN) begin : g_bad_merge
            $error("gabbro_core: STORE_MERGE_EN is not carried into the record store (MC-043 spec section 8)");
        end
        if (HAS_SNARF) begin : g_bad_snarf
            $error("gabbro_core: HAS_SNARF is not built on the record store (MC-043)");
        end
        if ((INTAKE_FIFO_DEPTH != 0) || (AXI_SKID_DEPTH != 2) || SHARED_ADDR_MAP) begin : g_bad_axi
            $error("gabbro_core: the mc_axi4_plane knobs are retired with it (MC-046): INTAKE_FIFO_DEPTH 0, AXI_SKID_DEPTH 2, SHARED_ADDR_MAP 0 (unread)");
        end
    endgenerate
    wire _unused_retired = &{1'b0, 32'(BANK_CAP_MIXED)};
    // The record store's lookup lanes: the row-hit lane (pumice_core's CAM_LOOKUP)
    localparam logic [MC_LU_N-1:0] REC_LOOKUP = MC_LU_N'(1) << MC_LU_ROW_HIT;
    // a record's column step per DRAM burst, in mapper column units (one CAM
    // burst is BURST_WORDS DFI words): 8 device beats of 4 bytes on the board
    localparam int REC_COL_STRIDE = (BURST_WORDS * (DW / 8)) >> BYTE_OFFSET_WIDTH;
    localparam int CNTW = $clog2(NUM_ENTRIES + 1);
    // the narrow pack's AR table: every AR between acceptance and its RLAST --
    // the record pool, the return FIFO's bursts in flight and the intake's
    // skid / split stage
    localparam int NARROW_DEPTH = NUM_ENTRIES + RD_RET_DEPTH + 4;

    // mc_dfi_3p1_plane command word: no MRR bit; DUAL_ISSUE adds {row_phase,
    // act, pre, bank, row} above it (the lane and the phase every row command
    // rides, carried with the command through the DFI crossing)
    localparam int CMD_DW = $bits(dram_op_e) + RKW + BKW + ROW_WIDTH + COL_WIDTH + 1
                          + (DUAL_ISSUE ? (PHW + 2 + BKW + ROW_WIDTH) : 0);

    localparam int SUBW_MAX = $clog2(N_SUBCMD + 1);
    localparam int CMD_DELAY_EFF = (CMD_DELAY == 0) ? (5 + 2 * BURST_WORDS) : CMD_DELAY;

    // JEDEC timings as the scheduler plane sees them: the CSR inputs, or the
    // T_* constants under FIXED_TIMINGS (granite_core's mux).
    logic [7:0]  w_t_rcd, w_t_rp, w_t_ras, w_t_rc, w_t_wr, w_t_rtp, w_t_faw;
    logic [7:0]  w_t_rp_ap_rd, w_t_rp_ap_wr;
    logic [7:0]  w_t_rrd, w_t_wtr, w_t_rtw, w_t_ccd_raw;
    logic [15:0] w_t_refi, w_t_rfc;
    assign w_t_rcd     = FIXED_TIMINGS ? 8'(T_RCD)   : t_rcd_i;
    assign w_t_rp      = FIXED_TIMINGS ? 8'(T_RP)    : t_rp_i;
    assign w_t_rp_ap_rd = FIXED_TIMINGS ? 8'(T_RP)   : t_rp_ap_rd_i;   // fixed: the shared tRP
    assign w_t_rp_ap_wr = FIXED_TIMINGS ? 8'(T_RP)   : t_rp_ap_wr_i;
    assign w_t_ras     = FIXED_TIMINGS ? 8'(T_RAS)   : t_ras_i;
    assign w_t_rc      = FIXED_TIMINGS ? 8'(T_RC)    : t_rc_i;
    assign w_t_wr      = FIXED_TIMINGS ? 8'(T_WR)    : t_wr_i;
    assign w_t_rtp     = FIXED_TIMINGS ? 8'(T_RTP)   : t_rtp_i;
    assign w_t_faw     = FIXED_TIMINGS ? 8'(T_FAW)   : t_faw_i;
    assign w_t_rrd     = FIXED_TIMINGS ? 8'(T_RRD)   : t_rrd_i;
    assign w_t_wtr     = FIXED_TIMINGS ? 8'(T_WTR)   : t_wtr_i;
    assign w_t_rtw     = FIXED_TIMINGS ? 8'(T_RTW)   : t_rtw_i;
    assign w_t_ccd_raw = FIXED_TIMINGS ? 8'(T_CCD)   : t_ccd_i;
    assign w_t_refi    = FIXED_TIMINGS ? 16'(T_REFI) : t_refi_i;
    assign w_t_rfc     = FIXED_TIMINGS ? 16'(T_RFC)  : t_rfc_i;

    // tCCD never below a column's DQ occupancy (load-bearing: mc_dfi_3p1_cmd_path
    // does not pace columns; see scoria_core)
    logic [7:0] w_t_ccd_eff;
    assign w_t_ccd_eff = (w_t_ccd_raw < 8'(BURST_WORDS)) ? 8'(BURST_WORDS) : w_t_ccd_raw;

    logic [3:0]          w_bl_pumice;
    logic [4:0]          w_active_rate;
    logic [SUBW_MAX-1:0] w_n_subcmd;
    logic [COL_WIDTH-1:0] w_sub_col_stride;
    logic [PHW-1:0]      w_sub_phase_stride;
    always_comb begin
        w_bl_pumice   = bl_i >> BL_SHIFT;
        w_active_rate = 5'(1) << gear_i;
        if ((w_bl_pumice != '0) && (w_active_rate > 5'(w_bl_pumice)))
            w_n_subcmd = SUBW_MAX'(w_active_rate / 5'(w_bl_pumice));
        else
            w_n_subcmd = SUBW_MAX'(1);
        w_sub_col_stride = COL_WIDTH'(bl_i);
        w_sub_phase_stride = PHW'(w_bl_pumice);
    end

    // ---- record store <-> scheduler per-slot vectors (the record CAMs) ----
    logic [NUM_ENTRIES-1:0]             w_wr_sch_v,     w_rd_sch_v;
    logic [NUM_ENTRIES*BKW-1:0]         w_wr_sch_bank,  w_rd_sch_bank;
    logic [NUM_ENTRIES*ROW_WIDTH-1:0]   w_wr_sch_row,   w_rd_sch_row;
    logic [NUM_ENTRIES*COL_WIDTH-1:0]   w_wr_sch_col,   w_rd_sch_col;
    logic [NUM_ENTRIES*NUM_ENTRIES-1:0] w_wr_sch_older, w_rd_sch_older;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_pend;  // allocated, data not landed
    logic [NUM_ENTRIES-1:0]             w_wr_sch_agex,  w_rd_sch_agex;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_old,   w_rd_sch_old;    // MC-043 age gate
    logic [NUM_ENTRIES*4-1:0]           w_wr_sch_qos,   w_rd_sch_qos;
    // the record lock's per-slot facts and the per-record ids for the streak cap
    logic [NUM_ENTRIES-1:0][MC_HX_W-1:0] w_rd_slot_x, w_wr_slot_x;
    logic [IW-1:0]                      w_rd_push_id, w_wr_push_id;
    // per-bank head records (storage -> scheduler contract), the lookup
    // lanes and per-bank counts; the scheduler's registered row image back
    mc_head_rec_t [NUM_BANKS-1:0]       w_wr_head, w_wr_head2, w_rd_head, w_rd_head2;
    mc_head_rec_t [MC_LU_N-1:0][NUM_BANKS-1:0] w_wr_lu, w_rd_lu;
    logic [NUM_BANKS-1:0][CNTW-1:0]     w_wr_bcnt, w_rd_bcnt;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0]                w_bank_row_active;
    logic [NUM_RANKS-1:0][NUM_BANKS-1:0][ROW_WIDTH-1:0] w_bank_open_row;
    // the plane's MC-037 streak-block mask, the hop bubble, the winner bank
    logic [NUM_ENTRIES-1:0]             w_wr_sch_blk, w_rd_sch_blk;
    logic                               w_sch_blk_act, w_sch_blk_chg;
    logic [NUM_BANKS-1:0]               w_sch_blk_chg_rd_bank, w_sch_blk_chg_wr_bank, w_ins_hold;
    logic [NUM_ENTRIES-1:0]             w_rd_opening;
    logic [BKW-1:0]                     w_cand_bank;
    logic                      w_wr_commit_v, w_wr_commit_rdy;
    logic                      w_wr_commit_rdy_now;
    logic [PTRW-1:0]           w_wr_commit_slot;
    logic                      w_rd_issue_v, w_rd_issue_rdy;
    logic [PTRW-1:0]           w_rd_issue_slot;

    // ---- record store wr commit-data -> DFI wrdata ----
    logic                      w_cm_v, w_cm_rdy, w_cm_last;
    logic [DW-1:0]             w_cm_data;
    logic [SW-1:0]             w_cm_strb;

    // ---- DFI rddata -> the record store's read return ----
    logic                      w_ret_v, w_ret_rdy, w_ret_last;
    logic [DW-1:0]             w_ret_data;
    logic [1:0]                w_ret_resp;
    logic                      w_rd_ret_busy;    // mc_dfi_3p1_plane read aligner busy

    // ---- scheduler cmd stream -> DFI cmd ----
    logic                      w_cmd_v, w_cmd_rdy;
    dram_op_e                  w_cmd_op;
    logic [RKW-1:0]            w_cmd_rank;
    logic [BKW-1:0]            w_cmd_bank;
    logic [ROW_WIDTH-1:0]      w_cmd_row;
    logic [COL_WIDTH-1:0]      w_cmd_col;
    logic                      w_cmd_ap;
    logic [CMD_DW-1:0]         w_cmd_data;
    // DUAL_ISSUE row lane, valid with w_cmd_v (the word's top bits)
    logic                      w_cmd2_act, w_cmd2_pre;
    logic [BKW-1:0]            w_cmd2_bank;
    logic [ROW_WIDTH-1:0]      w_cmd2_row;
    // the scheduler's fired command AT THE PICK (mc_scheduler_plane
    // pick_evt_o): the perf counters' row outcome reads it, not w_cmd_*,
    // which trail the pick by the release delay (MC-042)
    mc_pick_evt_t              w_pick_evt;
    generate if (DUAL_ISSUE) begin : g_cmd2_word
        assign w_cmd_data = {row_phase_i, w_cmd2_act, w_cmd2_pre, w_cmd2_bank, w_cmd2_row,
                             w_cmd_ap, w_cmd_col, w_cmd_row, w_cmd_bank, w_cmd_rank, w_cmd_op};
    end else begin : g_cmd1_word
        assign w_cmd_data = {w_cmd_ap, w_cmd_col, w_cmd_row, w_cmd_bank, w_cmd_rank, w_cmd_op};
        wire _unused_cmd2 = &{1'b0, w_cmd2_act, w_cmd2_pre, w_cmd2_bank, w_cmd2_row,
                              row_phase_i, dual_issue_en_i};
    end endgenerate
    // DUAL_ISSUE effective enable (granite_core's gate, less the memtype term:
    // gabbro is DDR3 only): the row phase clear of both column phases -- an
    // ACT AND-merged onto a WR phase decodes as MRS -- and one column command
    // per DFI word (a packed sub-command could land on the row phase). Static
    // CSRs. Never a combinational term of anything faster than configuration.
    logic w_dual_en;
    assign w_dual_en = DUAL_ISSUE && dual_issue_en_i
                    && (row_phase_i != rd_phase_i) && (row_phase_i != wr_phase_i)
                    && (w_n_subcmd == SUBW_MAX'(1));

    // ---- init sequencer <-> mode register / scheduler / DFI ----
    logic                      w_init_start, w_init_complete;
    logic                      w_init_cmd_v;
    dram_op_e                  w_init_cmd_op;
    logic [BKW-1:0]            w_init_cmd_bank;
    logic [ROW_WIDTH-1:0]      w_init_cmd_row;
    logic                      w_mr_seq_we;
    logic [4:0]                w_mr_seq_index;
    logic [15:0]               w_mr_seq_data;
    logic                      w_cke;
    logic                      w_wrlvl_en;
    assign wrlvl_en_o = w_wrlvl_en;
    assign dfi_cke_o  = {DFI_CS_BUS_W{w_cke}};

    // ---- refresh ctrl <-> scheduler ----
    logic                      w_ref_req, w_ref_drain, w_ref_kind, w_ref_grant;
    logic [BKW-1:0]            w_ref_bank;
    logic [3:0]                w_ref_pending;
    logic                      w_demand;
    assign ref_pending_o = w_ref_pending;

    // ---- training plane <-> scheduler ZQ port / DFI write-leveling CDC ----
    logic                      w_zq_req, w_zq_grant;
    logic [NUM_CS-1:0]         w_wl_req_cs_n, w_wl_ack_cs_n, w_wl_mode_cs_n;
    logic                      w_wl_strobe, w_wl_prime_dq;

    // ---- internal-event taps for mc_ocelus_plane (pruned at HAS_MON 0) ----
    logic                      w_ev_aw_ragged, w_ev_ret_orphan, w_ev_rd_beat_lost;
    logic                      w_ev_aw_stall, w_ev_ar_stall, w_ev_ring_full;
    logic                      w_ev_accept, w_ev_to_pre;
    dram_op_e                  w_ev_accept_op;
    logic                      w_ev_dir_flip, w_ev_dir;
    logic [1:0]                w_ev_dir_cause;
    logic [7:0]                w_ev_dir_batch;

    // No combining in the record store (spec section 8): the two merge
    // counters (STORE_STATS_MERGE / STORE_STATS_RD_MERGE) read 0.
    assign stat_wr_merge_o = '0;
    assign stat_rd_merge_o = '0;

    // ======================================================================
    // Plane 1a: narrow-transfer pack (NARROW_EN). The record plane is
    // full-width INCR only; gabbro's 32-byte DFI word makes the half-burst
    // host traffic narrow (16-byte beats). The pack rewrites a narrow INCR
    // burst into the full-width one over the same words, packs W by strobe
    // and replays R per narrow beat -- in its per-id form (R_PER_ID), since
    // the record store's return FIFO interleaves ids (R is in AR order per
    // id only). B passes through.
    // ======================================================================
    logic [IW-1:0] na_awid;   logic [AW-1:0] na_awaddr;  logic [7:0] na_awlen;  logic [2:0] na_awsize;
    logic [1:0]    na_awburst; logic na_awlock; logic [3:0] na_awcache; logic [2:0] na_awprot;
    logic [3:0]    na_awqos;  logic [3:0] na_awregion; logic [UW-1:0] na_awuser; logic na_awvalid, na_awready;
    logic [DW-1:0] na_wdata;  logic [SW-1:0] na_wstrb; logic na_wlast; logic [UW-1:0] na_wuser; logic na_wvalid, na_wready;
    logic [IW-1:0] na_bid;    logic [1:0] na_bresp; logic [UW-1:0] na_buser; logic na_bvalid, na_bready;
    logic [IW-1:0] na_arid;   logic [AW-1:0] na_araddr;  logic [7:0] na_arlen;  logic [2:0] na_arsize;
    logic [1:0]    na_arburst; logic na_arlock; logic [3:0] na_arcache; logic [2:0] na_arprot;
    logic [3:0]    na_arqos;  logic [3:0] na_arregion; logic [UW-1:0] na_aruser; logic na_arvalid, na_arready;
    logic [IW-1:0] na_rid;    logic [DW-1:0] na_rdata; logic [1:0] na_rresp; logic na_rlast; logic [UW-1:0] na_ruser; logic na_rvalid, na_rready;

    generate if (NARROW_EN) begin : g_narrow
        mc_axi4_narrow_pack #(
            .AXI_ID_WIDTH   (IW),
            .AXI_ADDR_WIDTH (AW),
            .AXI_DATA_WIDTH (DW),
            .AXI_USER_WIDTH (UW),
            .REC_DEPTH      (NARROW_DEPTH),
            .AWQ_DEPTH      (8),
            .R_PER_ID       (1'b1)
        ) u_narrow (
            .aclk        (aclk),
            .aresetn     (aresetn),
            .fub_awid    (s_axi_awid),       .fub_awaddr  (s_axi_awaddr),     .fub_awlen   (s_axi_awlen),
            .fub_awsize  (s_axi_awsize),     .fub_awburst (s_axi_awburst),    .fub_awlock  (s_axi_awlock),
            .fub_awcache (s_axi_awcache),    .fub_awprot  (s_axi_awprot),     .fub_awqos   (s_axi_awqos),
            .fub_awregion(s_axi_awregion),   .fub_awuser  (s_axi_awuser),     .fub_awvalid (s_axi_awvalid),
            .fub_awready (s_axi_awready),
            .fub_wdata   (s_axi_wdata),      .fub_wstrb   (s_axi_wstrb),      .fub_wlast   (s_axi_wlast),
            .fub_wuser   (s_axi_wuser),      .fub_wvalid  (s_axi_wvalid),     .fub_wready  (s_axi_wready),
            .fub_bid     (s_axi_bid),        .fub_bresp   (s_axi_bresp),      .fub_buser   (s_axi_buser),
            .fub_bvalid  (s_axi_bvalid),     .fub_bready  (s_axi_bready),
            .fub_arid    (s_axi_arid),       .fub_araddr  (s_axi_araddr),     .fub_arlen   (s_axi_arlen),
            .fub_arsize  (s_axi_arsize),     .fub_arburst (s_axi_arburst),    .fub_arlock  (s_axi_arlock),
            .fub_arcache (s_axi_arcache),    .fub_arprot  (s_axi_arprot),     .fub_arqos   (s_axi_arqos),
            .fub_arregion(s_axi_arregion),   .fub_aruser  (s_axi_aruser),     .fub_arvalid (s_axi_arvalid),
            .fub_arready (s_axi_arready),
            .fub_rid     (s_axi_rid),        .fub_rdata   (s_axi_rdata),      .fub_rresp   (s_axi_rresp),
            .fub_rlast   (s_axi_rlast),      .fub_ruser   (s_axi_ruser),      .fub_rvalid  (s_axi_rvalid),
            .fub_rready  (s_axi_rready),
            .m_awid      (na_awid),       .m_awaddr    (na_awaddr),     .m_awlen     (na_awlen),
            .m_awsize    (na_awsize),     .m_awburst   (na_awburst),    .m_awlock    (na_awlock),
            .m_awcache   (na_awcache),    .m_awprot    (na_awprot),     .m_awqos     (na_awqos),
            .m_awregion  (na_awregion),   .m_awuser    (na_awuser),     .m_awvalid   (na_awvalid),
            .m_awready   (na_awready),
            .m_wdata     (na_wdata),      .m_wstrb     (na_wstrb),      .m_wlast     (na_wlast),
            .m_wuser     (na_wuser),      .m_wvalid    (na_wvalid),     .m_wready    (na_wready),
            .m_bid       (na_bid),        .m_bresp     (na_bresp),      .m_buser     (na_buser),
            .m_bvalid    (na_bvalid),     .m_bready    (na_bready),
            .m_arid      (na_arid),       .m_araddr    (na_araddr),     .m_arlen     (na_arlen),
            .m_arsize    (na_arsize),     .m_arburst   (na_arburst),    .m_arlock    (na_arlock),
            .m_arcache   (na_arcache),    .m_arprot    (na_arprot),     .m_arqos     (na_arqos),
            .m_arregion  (na_arregion),   .m_aruser    (na_aruser),     .m_arvalid   (na_arvalid),
            .m_arready   (na_arready),
            .m_rid       (na_rid),        .m_rdata     (na_rdata),      .m_rresp     (na_rresp),
            .m_rlast     (na_rlast),      .m_ruser     (na_ruser),      .m_rvalid    (na_rvalid),
            .m_rready    (na_rready)
        );
    end else begin : g_no_narrow
        assign {na_awid, na_awaddr, na_awlen, na_awsize, na_awburst, na_awlock, na_awcache,
                na_awprot, na_awqos, na_awregion, na_awuser, na_awvalid} =
               {s_axi_awid, s_axi_awaddr, s_axi_awlen, s_axi_awsize, s_axi_awburst, s_axi_awlock,
                s_axi_awcache, s_axi_awprot, s_axi_awqos, s_axi_awregion, s_axi_awuser, s_axi_awvalid};
        assign s_axi_awready = na_awready;
        assign {na_wdata, na_wstrb, na_wlast, na_wuser, na_wvalid} =
               {s_axi_wdata, s_axi_wstrb, s_axi_wlast, s_axi_wuser, s_axi_wvalid};
        assign s_axi_wready = na_wready;
        assign {s_axi_bid, s_axi_bresp, s_axi_buser, s_axi_bvalid} = {na_bid, na_bresp, na_buser, na_bvalid};
        assign na_bready = s_axi_bready;
        assign {na_arid, na_araddr, na_arlen, na_arsize, na_arburst, na_arlock, na_arcache,
                na_arprot, na_arqos, na_arregion, na_aruser, na_arvalid} =
               {s_axi_arid, s_axi_araddr, s_axi_arlen, s_axi_arsize, s_axi_arburst, s_axi_arlock,
                s_axi_arcache, s_axi_arprot, s_axi_arqos, s_axi_arregion, s_axi_aruser, s_axi_arvalid};
        assign s_axi_arready = na_arready;
        assign {s_axi_rid, s_axi_rdata, s_axi_rresp, s_axi_rlast, s_axi_ruser, s_axi_rvalid} =
               {na_rid, na_rdata, na_rresp, na_rlast, na_ruser, na_rvalid};
        assign na_rready = s_axi_rready;
    end endgenerate

    // ======================================================================
    // Plane 1: the record store (memory-controllers MC-043, MC-046): host AXI
    // -> record intakes -> record CAMs -> exact head records; the read return
    // a FIFO in issue order (R interleaves ids), one B per AW in AW order per
    // id. Replaces mc_axi4_plane + mc_bank_fifo_store outright -- the same
    // common-ip plane pumice_core and granite_core build, granite's knobs.
    // ======================================================================
    mc_axi4_rec_plane #(
        .AXI_ID_WIDTH       (IW),
        .AXI_ADDR_WIDTH     (AW),
        .AXI_DATA_WIDTH     (DW),
        .AXI_USER_WIDTH     (UW),
        .NUM_RANKS          (NUM_RANKS),
        .NUM_BANKS          (NUM_BANKS),
        .ROW_WIDTH          (ROW_WIDTH),
        .COL_WIDTH          (COL_WIDTH),
        .BYTE_OFFSET_WIDTH  (BYTE_OFFSET_WIDTH),
        .AXI_BEATS_PER_BURST(BURST_WORDS),
        .COL_STRIDE         (REC_COL_STRIDE),
        .NUM_ENTRIES        (NUM_ENTRIES),
        .REC_MAX_BURSTS     (REC_MAX_BURSTS),
        .FAIR_OLD_AGE       (REC_FAIR_AGE),
        .N_SRAM_SLOTS       (N_SRAM_SLOTS),
        .RD_RET_DEPTH       (RD_RET_DEPTH),
        .AGE_WIDTH          (AGE_WIDTH),
        .CAM_LOOKUP         (REC_LOOKUP),
        .BANK_CNT           (1'b1),
        .ISS_FROM_BANK      (1'b1),               // BANK_PICK REC_LOCK drives iss_bank_i
        .AGG_DEPTH          (0)
    ) u_rec_plane (
        .aclk               (aclk),
        .aresetn            (aresetn),
        .bank_lsb_i         (bank_lsb_i),
        .hash_en_i          (hash_en_i),
        .hash_seed_i        (hash_seed_i),
        .s_axi_awid    (na_awid),    .s_axi_awaddr  (na_awaddr),  .s_axi_awlen   (na_awlen),
        .s_axi_awsize  (na_awsize),  .s_axi_awburst (na_awburst), .s_axi_awlock  (na_awlock),
        .s_axi_awcache (na_awcache), .s_axi_awprot  (na_awprot),  .s_axi_awqos   (na_awqos),
        .s_axi_awregion(na_awregion),.s_axi_awuser  (na_awuser),  .s_axi_awvalid (na_awvalid),
        .s_axi_awready (na_awready),
        .s_axi_wdata   (na_wdata),   .s_axi_wstrb   (na_wstrb),   .s_axi_wlast   (na_wlast),
        .s_axi_wuser   (na_wuser),   .s_axi_wvalid  (na_wvalid),  .s_axi_wready  (na_wready),
        .s_axi_bid     (na_bid),     .s_axi_bresp   (na_bresp),   .s_axi_buser   (na_buser),
        .s_axi_bvalid  (na_bvalid),  .s_axi_bready  (na_bready),
        .s_axi_arid    (na_arid),    .s_axi_araddr  (na_araddr),  .s_axi_arlen   (na_arlen),
        .s_axi_arsize  (na_arsize),  .s_axi_arburst (na_arburst), .s_axi_arlock  (na_arlock),
        .s_axi_arcache (na_arcache), .s_axi_arprot  (na_arprot),  .s_axi_arqos   (na_arqos),
        .s_axi_arregion(na_arregion),.s_axi_aruser  (na_aruser),  .s_axi_arvalid (na_arvalid),
        .s_axi_arready (na_arready),
        .s_axi_rid     (na_rid),     .s_axi_rdata   (na_rdata),   .s_axi_rresp   (na_rresp),
        .s_axi_rlast   (na_rlast),   .s_axi_ruser   (na_ruser),   .s_axi_rvalid  (na_rvalid),
        .s_axi_rready  (na_rready),
        // scheduler vectors
        .sched_age_thresh_i (sched_age_thresh_i),
        .wr_sch_valid_o     (w_wr_sch_v),
        .wr_sch_pend_o      (w_wr_sch_pend),
        .wr_sch_bank_o      (w_wr_sch_bank),
        .wr_sch_row_o       (w_wr_sch_row),
        .wr_sch_col_o       (w_wr_sch_col),
        .wr_sch_older_o     (w_wr_sch_older),
        .wr_sch_age_exceed_o(w_wr_sch_agex),
        .wr_sch_old_o       (w_wr_sch_old),
        .wr_sch_qos_o       (w_wr_sch_qos),
        .rd_sch_valid_o     (w_rd_sch_v),
        .rd_sch_bank_o      (w_rd_sch_bank),
        .rd_sch_row_o       (w_rd_sch_row),
        .rd_sch_col_o       (w_rd_sch_col),
        .rd_sch_older_o     (w_rd_sch_older),
        .rd_sch_age_exceed_o(w_rd_sch_agex),
        .rd_sch_old_o       (w_rd_sch_old),
        .rd_sch_qos_o       (w_rd_sch_qos),
        .rd_slot_x_o        (w_rd_slot_x),
        .wr_slot_x_o        (w_wr_slot_x),
        .rd_push_id_o       (w_rd_push_id),
        .wr_push_id_o       (w_wr_push_id),
        // per-bank head records
        .bank_row_active_i  (w_bank_row_active[0]),
        .bank_open_row_i    (w_bank_open_row[0]),
        .wr_head_o          (w_wr_head),
        .wr_head2_o         (w_wr_head2),
        .rd_head_o          (w_rd_head),
        .rd_head2_o         (w_rd_head2),
        .wr_lu_o            (w_wr_lu),
        .rd_lu_o            (w_rd_lu),
        .wr_bank_cnt_o      (w_wr_bcnt),
        .rd_bank_cnt_o      (w_rd_bcnt),
        .wr_sch_blk_i       (w_wr_sch_blk),   // MC-037 streak block, applied by the exact records
        .rd_sch_blk_i       (w_rd_sch_blk),
        .sch_blk_act_i      (w_sch_blk_act),
        .sch_blk_chg_i      (w_sch_blk_chg),
        .rd_opening_i       (w_rd_opening),
        .sch_blk_chg_rd_bank_i (w_sch_blk_chg_rd_bank),
        .sch_blk_chg_wr_bank_i (w_sch_blk_chg_wr_bank),
        .ins_hold_o         (w_ins_hold),
        .iss_bank_i         (w_cand_bank),        // the pick core's winner bank
        // scheduler -> CAMs
        .wr_commit_valid_i  (w_wr_commit_v),
        .wr_commit_slot_i   (w_wr_commit_slot),
        .wr_commit_ready_o  (w_wr_commit_rdy),
        .wr_commit_ready_now_o(w_wr_commit_rdy_now),
        .rd_issue_valid_i   (w_rd_issue_v),
        .rd_issue_slot_i    (w_rd_issue_slot),
        .rd_issue_ready_o   (w_rd_issue_rdy),
        // DFI data
        .wr_cm_rd_valid_o   (w_cm_v),
        .wr_cm_rd_ready_i   (w_cm_rdy),
        .wr_cm_rd_data_o    (w_cm_data),
        .wr_cm_rd_strb_o    (w_cm_strb),
        .wr_cm_rd_last_o    (w_cm_last),
        .rd_dfi_ret_valid_i (w_ret_v),
        .rd_dfi_ret_ready_o (w_ret_rdy),
        .rd_dfi_ret_data_i  (w_ret_data),
        .rd_dfi_ret_resp_i  (w_ret_resp),
        .rd_dfi_ret_last_i  (w_ret_last),
        // observability
        .ev_aw_stall_o      (w_ev_aw_stall),
        .ev_ar_stall_o      (w_ev_ar_stall),
        .ev_ring_full_o     (w_ev_ring_full),
        .dbg_aw_slverr_o    (w_ev_aw_ragged),  // the ragged-AW event now means "an AW answered SLVERR" (FIXED / WRAP)
        .dbg_ar_slverr_o    (),
        .dbg_ret_orphan_o   (w_ev_ret_orphan),
        .busy_o             (),
        .agg_enable_i       (1'b0),            // no aggregation CAM on gabbro (AGG_DEPTH 0)
        .agg_age_i          ('0),
        .agg_bypass_thresh_i('0),
        .agg_idle_i         ('0),
        .agg_wr_merge_o     (),
        .agg_rd_merge_o     ()
    );
    wire _unused_rec = &{1'b0, w_wr_bcnt, w_rd_bcnt};

    // ======================================================================
    // Runtime init restart: the quiesce condition (gabbro TASK-001)
    // ======================================================================
    // CTRL.init_force_restart re-runs the JEDEC sequence from RESET# with the
    // controller live. RESTART_QUIESCE (sequencer + scheduler) makes it safe:
    // init_done drops, demand stops, the scheduler closes every open bank
    // through its normal PRE path, and RESET# waits for this condition --
    //   * no bank open in the timers' image (the PREs have fired; an auto-
    //     precharge counts as open until its self-close), and
    //   * nothing a column started is still on its way: every read issued has
    //     returned its last DFI word to the AXI plane (r_rd_infl), and every
    //     write committed has handed its data to the DFI plane (r_wr_infl).
    // A read that is out on the wire when RESET# falls never returns
    // (dfi_rddata_valid stops) and the aligner waits for it forever, hence the
    // count to the RETURN, not to the issue. What is left in the command /
    // write-data FIFOs drains in the sequencer's S_DFI_INIT wait, which a
    // quiescing restart spends with RESET# still high.
    // wide enough for every read ticket / every store entry plus one, so a
    // full count can never wrap to 0 and fake a quiesce
    localparam int INFLW = $clog2(((RD_RET_DEPTH > NUM_ENTRIES) ? RD_RET_DEPTH : NUM_ENTRIES) + 1) + 1;
    logic [INFLW-1:0] r_rd_infl, r_wr_infl;
    logic             w_quiesce_done;
    `ALWAYS_FF_RST(aclk, aresetn,
        if (`RST_ASSERTED(aresetn)) begin
            r_rd_infl <= '0;
            r_wr_infl <= '0;
        end else begin
            r_rd_infl <= r_rd_infl + INFLW'(w_rd_issue_v)
                                   - INFLW'(w_ret_v && w_ret_rdy && w_ret_last);
            r_wr_infl <= r_wr_infl + INFLW'(w_wr_commit_v && w_wr_commit_rdy)
                                   - INFLW'(w_cm_v && w_cm_rdy && w_cm_last);
        end
    )
    // No rd_ret_busy term: it is the aligner's dfi_clk count, unsynchronised
    // here, and r_rd_infl (decremented only after a read's data has crossed
    // back to aclk) already covers it.
    assign w_quiesce_done = !(|w_bank_row_active[0]) && (r_rd_infl == '0)
                         && (r_wr_infl == '0);

    // ======================================================================
    // Plane 2a: DDR3 init (JESD79-3 power-up) + MR shadow, wired as
    // scoria_scheduler_plane wires them. The sequencer owns RESET# and CKE;
    // its commands inject through the scheduler plane's external-init port.
    // ======================================================================
    mc_xddr3_init_sequencer #(
        .NUM_BANKS(NUM_BANKS),
        .ROW_WIDTH(ROW_WIDTH),
        .RESTART_QUIESCE(1'b1)        // a runtime restart quiesces first (above)
    ) u_init (
        .mc_clk             (aclk),
        .mc_rst_n           (aresetn),
        .memtype_i          (MEMTYPE),
        .dram_reset_n_o     (dfi_reset_n_o),
        .cke_o              (w_cke),
        .t_init_wait_i      (t_init_wait_i),
        .t_dll_wait_i       (t_dll_wait_i),
        .t_xpr_wait_i       (t_xpr_wait_i),
        .t_zqinit_wait_i    (t_zqinit_wait_i),
        .t_mrd_wait_i       (t_mrd_wait_i),
        .t_rp_wait_i        (8'd0),    // DDR2-only wait: no init precharge on DDR3
        .t_rfc_wait_i       (8'd0),    // DDR2-only wait: no init refresh on DDR3
        .mr0_i              (mr0_i),
        .mr1_i              (mr1_i),
        .mr2_i              (mr2_i),
        .mr3_i              (mr3_i),
        .init_restart_i     (init_restart_i),
        .quiesce_done_i     (w_quiesce_done),
        .dfi_init_start_o   (w_init_start),
        .dfi_init_complete_i(w_init_complete),
        .mr_seq_we_o        (w_mr_seq_we),
        .mr_seq_index_o     (w_mr_seq_index),
        .mr_seq_data_o      (w_mr_seq_data),
        .init_cmd_valid_o   (w_init_cmd_v),
        .init_cmd_op_o      (w_init_cmd_op),
        .init_cmd_bank_o    (w_init_cmd_bank),
        .init_cmd_row_o     (w_init_cmd_row),
        .zqcl_req_o         (),        // legacy handshake; the ZQCL is an init command
        .zqcl_grant_i       (1'b0),
        .init_busy_o        (),
        .init_done_o        (init_done_o)
    );

    mc_xddr3_mode_register #(
        .NUM_RANKS(NUM_RANKS)
    ) u_mode_reg (
        .mc_clk        (aclk),
        .mc_rst_n      (aresetn),
        .memtype_i     (MEMTYPE),
        .mr_we_i       (w_mr_seq_we),
        .mr_index_i    (w_mr_seq_index),
        .mr_data_i     (w_mr_seq_data),
        .mr_rank_i     ('0),
        .mr_req_o      (),
        .mr_grant_i    (1'b0),
        .mr_req_index_o(),
        .mr_req_data_o (),
        .mr_req_rank_o (),
        .cl_o          (cl_o),
        .cwl_o         (cwl_o),
        .bl_o          (bl_o),
        .al_o          (),
        .drv_strength_o(),
        .odt_o         (),
        .wr_o          (mr_wr_o),
        .wrlvl_en_o    (w_wrlvl_en)
    );

    // ======================================================================
    // Plane 2b: elastic DDR3 refresh, outside the scheduler plane
    // (HAS_REFRESH_CTRL = 0 below), as scoria_scheduler_plane wires it.
    // ======================================================================
    // Demand = any head record in either direction: the scheduler plane's
    // own w_demand on the BANK_PICK core (its g_demand_rec), read off the
    // record store's exact head records.
    always_comb begin
        w_demand = 1'b0;
        for (int b = 0; b < NUM_BANKS; b++) begin
            if (w_wr_head[b].vld || w_rd_head[b].vld) w_demand = 1'b1;
        end
    end

    mc_xddr3_refresh_ctrl #(
        .NUM_BANKS(NUM_BANKS)
    ) u_refresh (
        .mc_clk          (aclk),
        .mc_rst_n        (aresetn),
        .t_refi_i        (w_t_refi),
        .trefi_pb_i      (16'd0),      // REFpb interval: LPDDR3 only
        .refresh_burst_i (refresh_burst_i),
        .refpb_mode_i    (1'b0),       // DDR3 is all-bank refresh
        .refi_reload_i   (refi_reload_i),
        .enable_i        (init_done_o),
        .postpone_limit_i(ref_postpone_i),
        .pullin_limit_i  (ref_pullin_i),
        .demand_i        (w_demand),
        .elastic_en_i            (ref_elastic_en_i),
        .pullin_idle_streak_i    (ref_pullin_idle_streak_i),
        .postpone_demand_streak_i(ref_postpone_demand_streak_i),
        .tcr_en_i                (ref_tcr_en_i),
        .trefi_derate_i          (ref_trefi_derate_i),
        .refresh_req_o   (w_ref_req),
        .refresh_grant_i (w_ref_grant),
        // REFpb never issues on DDR3 (refpb_mode_i = 0), so the rotor mirror
        // has nothing to count. (Were it live, this must be the PUSH-side op
        // of the grant cycle, not the FIFO head -- mc_scheduler_plane's
        // internal refresh note.)
        .grant_was_pb_i        (1'b0),
        .pending_refreshes_o   (w_ref_pending),
        .refresh_drain_active_o(w_ref_drain),
        .refresh_kind_o        (w_ref_kind),
        .refresh_bank_o        (w_ref_bank),
        .obs_refi_cnt_o        (obs_ref_refi_cnt_o),
        .obs_drain_remaining_o (obs_ref_drain_remaining_o),
        .obs_bank_rotor_o      (),     // REFpb rotor: LPDDR3 only
        .obs_grants_total_o    (obs_ref_grants_total_o),
        .obs_pullin_credit_o   (obs_ref_pullin_credit_o),
        .obs_postpone_events_o (obs_ref_postpone_events_o),
        .obs_pullin_events_o   (obs_ref_pullin_events_o)
    );

    // ======================================================================
    // Plane 2: command scheduler (external init and refresh; ZQ port on).
    // granite_core's record configuration (MC-045, pumice_core's MC-043 c31):
    // BANK_PICK on exact records, the record lock, the streak cap, the
    // adaptive direction switch, the row-hit lookup lane, the MC-034
    // head-record knobs and the close-on-drain pair. gabbro keeps its
    // read-priority register (SCHED_POLICY.dir_mode, runtime, reset 0), the
    // quiescing restart, the ZQ port and the external DDR3 init / refresh.
    // ======================================================================
    mc_scheduler_plane #(
        .HAS_PAGE_POLICY    (HAS_PAGE_POLICY),
        .PP_TIMEOUT_CLOSE   (PP_TIMEOUT_CLOSE),
        .PP_TELEMETRY       (1'b0),   // no *_STATS CSRs yet (the stat_* outputs below are open)
        .BANK_TW            (BANK_TW),
        .BANK_EVT_REG       (BANK_EVT_REG),
        .HAS_STALL_STATS    (1'b0),   // no STALL_* CSRs yet (the outputs below are open)
        .NUM_RANKS     (NUM_RANKS),
        .NUM_BANKS     (NUM_BANKS),
        .ROW_WIDTH     (ROW_WIDTH),
        .COL_WIDTH     (COL_WIDTH),
        .AXI_ID_WIDTH  (IW),
        .NUM_ENTRIES   (NUM_ENTRIES),
        .AGE_WIDTH     (AGE_WIDTH),
        .CMD_DELAY     (CMD_DELAY_EFF),
        .FAST_RD_RELEASE(GABBRO_FAST_RD_RELEASE),
        .FAST_REARM_SPAN(FAST_REARM_SPAN),
        .HAS_RD_PRIO   (GABBRO_SCHED_RD_PRIO),
        .BANK_AP_DRAIN_ARMED   (1'b1),
        // granite's / pumice_core's pair (MC-045): a drained bank
        // auto-precharges only where the page policy's predictor has armed
        // it, and the predictor also arms in page mode 0 (the host's
        // open_page preset)
        .BANK_DRAIN_CLOSE_ARMED(1'b1),
        .PP_OPEN_DRAIN_ARM     (1'b1),
        .BANK_AP_SIBLING_HOLD  (1'b1),
        .BANK_ROW_FIRE_STALE   (1'b1),
        .DIR_ADAPT     (1'b1),
        .DEMAND_PIPE   (1'b1),
        .HEAD_EXACT    (1'b1),
        .HAS_STREAK_CAP(1'b1),
        .REC_LOCK      (1'b1),
        .CAM_LOOKUP    (REC_LOOKUP),
        .RUNTIME_PICK_MODES(1'b0),
        .RESTART_QUIESCE(1'b1),       // no demand while init_done is low; close every open bank
        .HAS_ZQ        (1'b1),        // ZQCS from mc_xddr3_training_plane
        .HAS_INIT_SEQUENCER(1'b0),    // u_init / u_mode_reg above
        .HAS_MODE_REGISTER (1'b0),
        .HAS_REFRESH_CTRL  (1'b0),    // u_refresh above
        .MAINT_EXTRA_WIDTH(1),
        .CLOSE_ON_DRAIN(1'b1),
        .DUAL_ISSUE    (DUAL_ISSUE),  // the row lane (mc_dfi_3p1_plane's second formatter)
        .SCHED_CORE    (mc_common_pkg::MC_SCHED_BANK_PICK),
        .HAS_CMD_HISTORY(1'b0)
    ) u_sched_plane (
        .rd_opening_o       (w_rd_opening),   // MC-043 hop bubble
        .aclk               (aclk),
        .fair_en_i          (fair_en_i),
        .fair_cap_i         (fair_cap_i),
        .rd_push_id_i       (w_rd_push_id),
        .wr_push_id_i       (w_wr_push_id),
        .aresetn            (aresetn),
        .page_policy_i      (page_policy_i),
        .dual_issue_en_i    (w_dual_en),      // the pick core's row lane (granite MC-014)
        // FAST_RD_RELEASE always on when built (GABBRO_FAST_RD_RELEASE)
        .fast_rd_en_i       (1'b1),
        .fast_rearm_span_i  (1'b1),           // selected whenever FAST_REARM_SPAN builds it
        .memtype_i          (MEMTYPE),
        .page_mode_i        (page_mode_i),
        .page_tr_init_i     (page_tr_init_i),
        .stall_bp_o         (),
        .stall_refresh_o    (),
        .stall_turnaround_o (),
        .stall_tccd_o       (),
        .stall_actlimit_o   (),
        .stall_banktimer_o  (),
        .stall_noreq_o      (),
        .stall_zq_o         (),
        .stat_page_hit_o    (),
        .stat_row_hit_o     (),
        .stat_page_miss_o   (),
        .stat_page_empty_o  (),
        .stat_act_o         (),
        .stat_pre_o         (),
        .stat_ref_o         (),
        .stat_ref_busy_o    (),
        .t_rcd_i            (w_t_rcd),
        .t_rp_i             (w_t_rp),
        .t_rp_ap_rd_i       (w_t_rp_ap_rd),
        .t_rp_ap_wr_i       (w_t_rp_ap_wr),
        .t_ras_i            (w_t_ras),
        .t_rc_i             (w_t_rc),
        .t_wr_i             (w_t_wr),
        .t_rtp_i            (w_t_rtp),
        .t_faw_i            (w_t_faw),
        .t_rrd_i            (w_t_rrd),
        .t_wtr_i            (w_t_wtr),
        .t_rtw_i            (w_t_rtw),
        .t_ccd_i            (w_t_ccd_eff),
        .t_ccd_l_i          (8'd0),
        .t_ccd_s_i          (8'd0),
        .t_rrd_l_i          (8'd0),
        .t_rrd_s_i          (8'd0),
        // refresh CSRs: consumed by u_refresh; the plane's own copies are
        // sunk in its HAS_REFRESH_CTRL = 0 branch except tRFC (REF recovery)
        .t_refi_i           (w_t_refi),
        .refi_reload_i      (refi_reload_i),
        .t_rfc_i            (w_t_rfc),
        .refresh_burst_i    (refresh_burst_i),
        .ref_postpone_i     (4'd0),
        .ref_pullin_i       (4'd0),
        .ref_mode_i         (2'd0),
        .ref_trefi_pb_i     (16'd0),
        .ref_trfc_pb_i      (8'd0),           // REFpb recovery: LPDDR3 only
        // init CSRs: unused in external-init mode
        .t_init_wait_i      (t_init_wait_i),
        .t_dll_wait_i       (t_dll_wait_i),
        .t_mrd_wait_i       (t_mrd_wait_i),
        .t_rp_wait_i        (8'd0),
        .t_rfc_wait_i       (8'd0),
        .mr0_i              (mr0_i),
        .mr1_i              (mr1_i),
        .mr2_i              (mr2_i),
        .mr3_i              (mr3_i),
        .init_restart_i     (init_restart_i),
        .dfi_init_start_o   (),
        .dfi_init_complete_i(1'b0),
        .init_done_o        (),
        .cl_o               (),
        .cwl_o              (),
        .bl_o               (),
        .init_done_i        (init_done_o),
        .init_cmd_valid_i   (w_init_cmd_v),
        .init_cmd_op_i      (w_init_cmd_op),
        .init_cmd_bank_i    (w_init_cmd_bank),
        .init_cmd_row_i     (w_init_cmd_row),
        .refresh_req_i      (w_ref_req),
        .refresh_drain_i    (w_ref_drain),
        .refresh_kind_i     (w_ref_kind),
        .refresh_bank_i     (w_ref_bank),
        .refresh_grant_o    (w_ref_grant),
        .ap_mode_en_i       (1'b0),
        .ap_close_i         ('0),
        .timeout_pre_req_i  (1'b0),
        .timeout_pre_bank_i ('0),
        .wr_sch_valid_i     (w_wr_sch_v),
        .wr_sch_bank_i      (w_wr_sch_bank),
        .wr_sch_row_i       (w_wr_sch_row),
        .wr_sch_col_i       (w_wr_sch_col),
        .wr_sch_older_i     (w_wr_sch_older),
        .wr_sch_pend_i      (w_wr_sch_pend),
        .rd_sch_pend_i      ('0),
        .wr_sch_age_exceed_i(w_wr_sch_agex),
        .wr_sch_old_i       (w_wr_sch_old),
        .wr_sch_qos_i       (w_wr_sch_qos),
        .wr_sch_head_rel_i  (16'd0),           // the FR-FCFS core's input; unread on BANK_PICK
        .wr_head_i          (w_wr_head),
        .wr_head2_i         (w_wr_head2),
        .wr_commit_ready_i  (w_wr_commit_rdy),
        .wr_commit_ready_now_i  (w_wr_commit_rdy_now),
        .wr_commit_valid_o  (w_wr_commit_v),
        .wr_commit_slot_o   (w_wr_commit_slot),
        .rd_sch_valid_i     (w_rd_sch_v),
        .rd_sch_bank_i      (w_rd_sch_bank),
        .rd_sch_row_i       (w_rd_sch_row),
        .rd_sch_col_i       (w_rd_sch_col),
        .rd_sch_older_i     (w_rd_sch_older),
        .rd_sch_age_exceed_i(w_rd_sch_agex),
        .rd_sch_old_i       (w_rd_sch_old),
        .rd_sch_qos_i       (w_rd_sch_qos),
        .rd_sch_head_rel_i  (16'd0),
        .rd_push_bank_i     ('0),              // ROW_HIT_HELD (FR-FCFS only): unread
        .rd_push_row_i      ('0),
        .wr_push_bank_i     ('0),
        .wr_push_row_i      ('0),
        .rd_slot_x_i        (w_rd_slot_x),     // MC-043 record lock: the CAMs' per-slot facts
        .wr_slot_x_i        (w_wr_slot_x),
        .rd_head_i          (w_rd_head),
        .rd_head2_i         (w_rd_head2),
        .wr_lu_i            (w_wr_lu),
        .rd_lu_i            (w_rd_lu),
        .dir_adapt_en_i     (dir_adapt_en_i),
        .dir_wr_hi_i        (dir_wr_hi_i),
        .dir_wr_lo_i        (dir_wr_lo_i),
        .dir_idle_i         (dir_idle_i),
        .dir_starve_i       (dir_starve_i),
        .dir_close_i        (dir_close_i),
        .dir_close_excl_i   (dir_close_excl_i),
        .wr_sch_blk_o       (w_wr_sch_blk),   // MC-037 streak-block export to the exact records
        .rd_sch_blk_o       (w_rd_sch_blk),
        .sch_blk_act_o      (w_sch_blk_act),
        .sch_blk_chg_o      (w_sch_blk_chg),
        .sch_blk_chg_rd_bank_o (w_sch_blk_chg_rd_bank),
        .sch_blk_chg_wr_bank_o (w_sch_blk_chg_wr_bank),
        .ins_hold_i         (w_ins_hold),
        .rd_issue_ready_i   (w_rd_issue_rdy),
        .rd_issue_valid_o   (w_rd_issue_v),
        .rd_issue_slot_o    (w_rd_issue_slot),
        .wr_commit_cand_o   (),
        .rd_issue_cand_o    (),
        .cand_bank_o        (w_cand_bank),
        .cand_second_o      (),
        .rd_ret_busy_i      (w_rd_ret_busy),
        .sched_order_mode_i (sched_order_mode_i),
        .sched_row_sel_i    (sched_row_sel_i),
        .sched_col_sel_i    (sched_col_sel_i),
        .sched_access_pref_i(sched_access_pref_i),
        .sched_wr_high_wm_i (sched_wr_high_wm_i),
        .sched_wr_batch_max_i(sched_wr_batch_max_i),
        .sched_wr_low_wm_i  (sched_wr_low_wm_i),
        .sched_rd_prio_en_i (sched_rd_prio_en_i),
        .sched_wr_starve_i  (sched_wr_starve_i),
        .sched_wr_burst_i   (sched_wr_burst_i),
        .sched_prio_sub_i   (sched_prio_sub_i),
        .sched_qos_en_i     (sched_qos_en_i),
        .cmd_valid_o        (w_cmd_v),
        .cmd_ready_i        (w_cmd_rdy),
        .cmd_op_o           (w_cmd_op),
        .cmd_rank_o         (w_cmd_rank),
        .cmd_bank_o         (w_cmd_bank),
        .cmd_row_o          (w_cmd_row),
        .cmd_col_o          (w_cmd_col),
        .cmd_ap_o           (w_cmd_ap),
        .cmd_extra_o        (),               // MRR flag: LPDDR2 only, not in the 3p1 command word
        .cmd2_act_o         (w_cmd2_act),
        .cmd2_pre_o         (w_cmd2_pre),
        .cmd2_bank_o        (w_cmd2_bank),
        .cmd2_row_o         (w_cmd2_row),
        // LPDDR2 maintenance / calibration path: absent on DDR3 (ZQ uses zq_*)
        .maint_req_i        (1'b0),
        .maint_grant_o      (),
        .maint_op_i         (OP_NOP),
        .maint_bank_i       ('0),
        .maint_row_i        ('0),
        .maint_col_i        ('0),
        .maint_extra_i      ('0),
        .maint_busy_i       (1'b0),
        .bank_row_active_o  (w_bank_row_active),
        .bank_open_row_o    (w_bank_open_row),
        .busy_o             (),
        .cmd_accept_o       (w_ev_accept),
        .pick_evt_o         (w_pick_evt),     // the pick (PERF row outcome)
        .cmd_accept_op_o    (w_ev_accept_op),
        .dbg_dir_flip_o     (w_ev_dir_flip),
        .dbg_dir_o          (w_ev_dir),
        .dbg_dir_cause_o    (w_ev_dir_cause),
        .dbg_dir_batch_o    (w_ev_dir_batch),
        // 0 with HAS_REFRESH_CTRL = 0; the backlog is u_refresh's
        .dbg_ref_pending_o  (),
        .dbg_accept_to_pre_o(w_ev_to_pre),
        .cmd_bg_o           (),
        .zq_req_i           (w_zq_req),
        .zq_grant_o         (w_zq_grant),
        .t_zqcs_i           (t_zqcs_i)
    );

    // ======================================================================
    // Plane 2c: DDR3 training (ZQCS scheduling + write leveling)
    // ======================================================================
    mc_xddr3_training_plane #(
        .NUM_CS(NUM_CS),
        .CSW   ((NUM_CS > 1) ? $clog2(NUM_CS) : 1)
    ) u_train_plane (
        .mc_clk             (aclk),
        .mc_rst_n           (aresetn),
        .init_done_i        (init_done_o),
        .memtype_i          (MEMTYPE),
        .zq_enable_i        (zq_en_i),
        .zq_interval_i      (zq_interval_i),
        .t_zqcs_i           (t_zqcs_i),
        .zq_placement_i     (zq_placement_i),
        .zq_overdue_max_i   (zq_overdue_max_i),
        .zq_req_o           (w_zq_req),
        .zq_grant_i         (w_zq_grant),
        .zq_busy_o          (zq_busy_o),
        .zq_total_o         (zq_total_o),
        .zq_interval_cnt_o  (zq_interval_cnt_o),
        .zq_overdue_o       (zq_overdue_o),
        .wrlvl_en_i         (w_wrlvl_en),
        .wrlvl_strobe_i     (wrlvl_strobe_i),
        .wrlvl_cs_sel_i     (wrlvl_cs_sel_i),
        .t_wldqsen_i        (t_wldqsen_i),
        .t_wlmrd_i          (t_wlmrd_i),
        .t_wlmrd_max_i      (t_wlmrd_max_i),
        .t_wlo_i            (t_wlo_i),
        .t_wloe_i           (t_wloe_i),
        .dfi_phylvl_req_cs_n_o (w_wl_req_cs_n),
        .dfi_phylvl_ack_cs_n_i (w_wl_ack_cs_n),
        .dfi_phy_wrlvl_cs_n_o  (w_wl_mode_cs_n),
        .dfi_wrlvl_strobe_o    (w_wl_strobe),
        .wrlvl_prime_dq_i      (w_wl_prime_dq),
        .wrlvl_result_valid_o  (wrlvl_result_valid_o),
        .wrlvl_result_o        (wrlvl_result_o),
        .wrlvl_attempts_o      (wrlvl_attempts_o),
        .wrlvl_flips_o         (wrlvl_flips_o),
        .wrlvl_timeout_o       (wrlvl_timeout_o),
        .wrlvl_ever_done_o     (wrlvl_ever_done_o),
        .wrlvl_state_o         (wrlvl_state_o)
    );

    // ======================================================================
    // Plane 3: DFI 3.1 plane
    // ======================================================================
    // FIFO depths: granite_core's derivations, unchanged (see granite_core
    // for the measurements behind each).
    localparam int DFI_RD_FIFO_EFF = ((DFI_RD_FIFO_DEPTH > 0) && !DFI_CDC_EN)
                                   ? DFI_RD_FIFO_DEPTH : (RD_RET_DEPTH * BURST_WORDS);
    localparam int DFI_WD_FIFO_NEED = CMD_DELAY_EFF + 1 + BURST_WORDS;
    localparam int DFI_WD_FIFO_EFF  = (!DFI_CDC_EN || (DFI_WD_FIFO_DEPTH >= DFI_WD_FIFO_NEED))
                                    ? DFI_WD_FIFO_DEPTH : (1 << $clog2(DFI_WD_FIFO_NEED));
    localparam int DFI_CMD_FIFO_EFF = (!DFI_CDC_EN || (DFI_CMD_FIFO_DEPTH >= 32))
                                    ? DFI_CMD_FIFO_DEPTH : 32;

    // DFI v3.1 data-phase chip selects: one rank, so rank 0 (scoria_core).
    assign dfi_wrdata_cs_n_o = '0;
    assign dfi_rddata_cs_n_o = '0;

    // The plane's ODT (the DDR3 formatter's, constant 0) and its write data,
    // before the two gabbro DFI-side stages below.
    logic [DFI_CS_BUS_W-1:0]   w_plane_dfi_odt;
    logic [DFI_DATA_WIDTH-1:0] w_plane_dfi_wrdata;
    logic [DFI_STRB_WIDTH-1:0] w_plane_dfi_wrdata_mask;

    mc_dfi_3p1_plane #(
        .NUM_RANKS       (NUM_RANKS),
        .NUM_CS          (NUM_CS),
        .NUM_BANKS       (NUM_BANKS),
        .ROW_WIDTH       (ROW_WIDTH),
        .COL_WIDTH       (COL_WIDTH),
        .DFI_RATE        (DFI_RATE),
        .DRAM_BEAT_WIDTH (DRAM_BEAT_WIDTH),
        .DFI_BEATS_PER_BURST  (BL_PUMICE),
        .N_SUBCMD        (N_SUBCMD),
        .SUB_COL_STRIDE  (SUB_COL_STRIDE),
        .SUB_PHASE_STRIDE(SUB_PHASE_STRIDE),
        .SUBW_MAX        (SUBW_MAX),
        .BURST_WORDS     (BURST_WORDS),
        .RD_EN_CYC       (RD_EN_CYC_CORE),
        .RD_MAX_OUTSTANDING(RD_RET_DEPTH),
        .RD_FIFO_DEPTH   (DFI_RD_FIFO_EFF),
        .WD_FIFO_DEPTH   (DFI_WD_FIFO_EFF),
        .CMD_FIFO_DEPTH  (DFI_CMD_FIFO_EFF),
        .DFI_CDC_EN      (DFI_CDC_EN),
        .CMD_FALLTHRU    (GABBRO_DFI_CMD_FALLTHRU),
        .DUAL_ISSUE      (DUAL_ISSUE),
        .CMD_HISTORY_EN  (0),
        .HIST_T_RFC      (0),
        .HIST_T_RTW      (0),
        .HIST_T_WTR      (0)
    ) u_dfi_plane (
        .ctl_clk            (aclk),
        .ctl_rstn           (aresetn),
        .cmd_valid_i        (w_cmd_v),
        .cmd_ready_o        (w_cmd_rdy),
        .cmd_data_i         (w_cmd_data),
        .wd_valid_i         (w_cm_v),
        .wd_ready_o         (w_cm_rdy),
        .wd_data_i          ({w_cm_last, w_cm_strb, w_cm_data}),
        .rd_valid_o         (w_ret_v),
        .rd_ready_i         (w_ret_rdy),
        .rd_data_o          ({w_ret_last, w_ret_resp, w_ret_data}),
        .init_start_i       (w_init_start),
        .init_complete_o    (w_init_complete),
        .rd_ret_busy_o      (w_rd_ret_busy),
        .rd_beat_lost_o     (w_ev_rd_beat_lost),
        .dfi_clk            (dfi_clk),
        .dfi_rstn           (dfi_rstn),
        .memtype_i          (MEMTYPE),
        .rd_phase_i         (rd_phase_i),
        .wr_phase_i         (wr_phase_i),
        .t_phy_wrlat_i      (t_phy_wrlat_i),
        .t_rddata_en_i      (t_rddata_en_i),
        .gear_i             (gear_i),
        .n_subcmd_i         (w_n_subcmd),
        .sub_col_stride_i   (w_sub_col_stride),
        .sub_phase_stride_i (w_sub_phase_stride),
        .dfi_address_o      (dfi_address_o),
        .dfi_bank_o         (dfi_bank_o),
        .dfi_cas_n_o        (dfi_cas_n_o),
        .dfi_ras_n_o        (dfi_ras_n_o),
        .dfi_we_n_o         (dfi_we_n_o),
        .dfi_cs_n_o         (dfi_cs_n_o),
        .dfi_odt_o          (w_plane_dfi_odt),
        .dfi_wrdata_o       (w_plane_dfi_wrdata),
        .dfi_wrdata_en_o    (dfi_wrdata_en_o),
        .dfi_wrdata_mask_o  (w_plane_dfi_wrdata_mask),
        .dfi_rddata_en_o    (dfi_rddata_en_o),
        .dfi_rddata_i       (dfi_rddata_i),
        .dfi_rddata_valid_i (dfi_rddata_valid_i),
        .dfi_init_start_o   (dfi_init_start_o),
        .dfi_init_complete_i(dfi_init_complete_i),
        // write leveling: ctl_clk side from the training plane, dfi_clk side to the pins
        .wl_req_cs_n_i      (w_wl_req_cs_n),
        .wl_wrlvl_cs_n_i    (w_wl_mode_cs_n),
        .wl_strobe_i        (w_wl_strobe),
        .wl_ack_cs_n_o      (w_wl_ack_cs_n),
        .wl_prime_dq_o      (w_wl_prime_dq),
        .dfi_phylvl_req_cs_n_o (dfi_phylvl_req_cs_n_o),
        .dfi_phylvl_ack_cs_n_i (dfi_phylvl_ack_cs_n_i),
        .dfi_phy_wrlvl_cs_n_o  (dfi_phy_wrlvl_cs_n_o),
        .dfi_wrlvl_strobe_o    (dfi_wrlvl_strobe_o),
        .dfi_prime_dq_i        (dfi_prime_dq_i)
    );

    // ======================================================================
    // DFI-side stages (dfi_clk): static ODT and the write-data offset
    // ======================================================================
    // STATIC ODT. odt_static_i gated by init_done: low through the JESD79-3
    // power-up and every init MRS / ZQCL (init_done is still low), high from
    // init done, low again the cycle a runtime restart drops init_done, i.e.
    // well before the restart's quiesce and RESET#. init_done is an aclk
    // level; on a crossing build it is synchronized like the plane's other
    // ctl_clk levels, on a one-clock build one register. ORed with the
    // plane's ODT so a later per-command (dynamic) ODT keeps control.
    logic w_odt_on_src, w_odt_on;
    assign w_odt_on_src = odt_static_i & init_done_o;
    generate if (DFI_CDC_EN) begin : g_odt_sync
        cdc_synchronizer #(.WIDTH(1), .FLOP_COUNT(3)) u_odt_sync (
            .clk      (dfi_clk),
            .rst_n    (dfi_rstn),
            .async_in (w_odt_on_src),
            .sync_out (w_odt_on)
        );
    end else begin : g_odt_reg
        logic r_odt_on;
        `ALWAYS_FF_RST(dfi_clk, dfi_rstn,
            if (`RST_ASSERTED(dfi_rstn)) r_odt_on <= 1'b0;
            else                         r_odt_on <= w_odt_on_src;
        )
        assign w_odt_on = r_odt_on;
    end endgenerate
    assign dfi_odt_o = w_plane_dfi_odt | {DFI_CS_BUS_W{w_odt_on}};

    // WRITE-DATA OFFSET (DFI 3.1 tphy_wrdata). The serializer drives the
    // enable and the data in the same cycle; dfi_wrdata / dfi_wrdata_mask are
    // taken from a T_PHY_WRDATA_MAX-deep delay line, tap t_phy_wrdata_i
    // (0..3, the field's whole range). The enable is not delayed, so a burst's data lands exactly
    // t_phy_wrdata cycles after each of its enable cycles. The taps are
    // data-path flops with no reset: only cycles an enable marked are consumed
    // by the PHY. Tap 0 is the plane's output unregistered (the DFI 2.1
    // contract, every existing gabbro cell). Quasi-static, as t_phy_wrlat_i.
    localparam int T_PHY_WRDATA_MAX = 3;
    logic [DFI_DATA_WIDTH-1:0] r_wrdata_dly [T_PHY_WRDATA_MAX];
    logic [DFI_STRB_WIDTH-1:0] r_wrmask_dly [T_PHY_WRDATA_MAX];
    always_ff @(posedge dfi_clk) begin
        r_wrdata_dly[0] <= w_plane_dfi_wrdata;
        r_wrmask_dly[0] <= w_plane_dfi_wrdata_mask;
        for (int i = 1; i < T_PHY_WRDATA_MAX; i++) begin
            r_wrdata_dly[i] <= r_wrdata_dly[i-1];
            r_wrmask_dly[i] <= r_wrmask_dly[i-1];
        end
    end
    always_comb begin
        if (t_phy_wrdata_i == 2'd0) begin
            dfi_wrdata_o      = w_plane_dfi_wrdata;
            dfi_wrdata_mask_o = w_plane_dfi_wrdata_mask;
        end else begin
            dfi_wrdata_o      = r_wrdata_dly[int'(t_phy_wrdata_i) - 1];
            dfi_wrdata_mask_o = r_wrmask_dly[int'(t_phy_wrdata_i) - 1];
        end
    end

    // ======================================================================
    // Performance counters (GABBRO_PERF_CNT): mc_perf_counters
    // ======================================================================
    // Taps (all aclk, all already nets of this core):
    //   commands   the scheduler's command stream at its accept into the DFI
    //              plane (w_cmd_v && w_cmd_rdy): every command the DFI plane
    //              takes reaches the pins, one to one (N_SUBCMD 1 on gabbro);
    //              the row lane (w_cmd2_*) rides the same word. Counting here,
    //              not at the pins, keeps the counters in one clock domain
    //              whatever DFI_CDC_EN is.
    //   row class  at the PICK: the plane's pick_evt_o (the command as the
    //              pick core fires it, before the release delay), the
    //              read issue (w_rd_issue_v / slot), the bank image, the exact
    //              head records (w_rd_head) and the record CAM's rows
    //              (w_rd_sch_row), against the same command stream.
    //   AXI read   the core's s_axi_ar* / s_axi_r* (the DFI-word side of the
    //              top's width converter). R interleaves across ids on the
    //              record store (its return FIFO answers in issue order):
    //              R_PER_ID = 1, as pumice_core and granite_core.
    generate if (GABBRO_PERF_CNT) begin : g_perf
        mc_perf_counters #(
            .NUM_BANKS    (NUM_BANKS),
            .ROW_WIDTH    (ROW_WIDTH),
            .NUM_ENTRIES  (NUM_ENTRIES),
            .AXI_ID_WIDTH (IW),
            .HEAD_LAG     (1'b0),             // the record store's head records are exact
            .R_PER_ID     (1'b1),             // R interleaves ids (the record return FIFO)
            .ROW_CLASS_EN (1'b1)
        ) u_perf (
            .aclk          (aclk),
            .aresetn       (aresetn),
            .snap_i        (perf_snap_i),
            .cmd_fire_i    (w_cmd_v && w_cmd_rdy),
            .cmd_op_i      (w_cmd_op),
            .cmd_ap_i      (w_cmd_ap),
            .cmd2_act_i    (DUAL_ISSUE && w_cmd2_act),
            .cmd2_pre_i    (DUAL_ISSUE && w_cmd2_pre),
            .pick_i        (w_pick_evt),
            .rd_head_i     (w_rd_head),
            .rd_head2_i    (w_rd_head2),
            .rd_slot_row_i (w_rd_sch_row),
            .rd_issue_i    (w_rd_issue_v && w_rd_issue_rdy),
            .rd_issue_slot_i(w_rd_issue_slot),
            .bank_open_i   (w_bank_row_active[0]),
            .arvalid_i     (s_axi_arvalid),
            .arready_i     (s_axi_arready),
            .rvalid_i      (s_axi_rvalid),
            .rready_i      (s_axi_rready),
            .rlast_i       (s_axi_rlast),
            .rid_i         (s_axi_rid),
            .cycles_o      (perf_stat_o.cycles),
            .cmd_rd_o      (perf_stat_o.cmd_rd),
            .cmd_rda_o     (perf_stat_o.cmd_rda),
            .cmd_wr_o      (perf_stat_o.cmd_wr),
            .cmd_wra_o     (perf_stat_o.cmd_wra),
            .cmd_act_o     (perf_stat_o.cmd_act),
            .cmd_pre_o     (perf_stat_o.cmd_pre),
            .row_hit_o     (perf_stat_o.row_hit),
            .row_empty_o   (perf_stat_o.row_empty),
            .row_conflict_o(perf_stat_o.row_conflict),
            .ar_stall_o    (perf_stat_o.ar_stall),
            .rdq_occ_sum_o (perf_stat_o.rdq_occ_sum),
            .rdq_occ_max_o (perf_stat_o.rdq_occ_max),
            .rd_lat_sum_o  (perf_stat_o.rd_lat_sum),
            .rd_lat_cnt_o  (perf_stat_o.rd_lat_cnt)
        );
    end else begin : g_no_perf
        assign perf_stat_o = '0;
        wire _unused_perf = &{1'b0, perf_snap_i, w_pick_evt};
    end endgenerate

    // ======================================================================
    // Ocelus observability plane (HAS_MON): port monitors on s_axi_*, the
    // internal events above, everything out on m_axil_mon_*
    // ======================================================================
    mc_ocelus_plane #(
        .HAS_MON         (HAS_MON),
        .AXI_ID_WIDTH    (IW),
        .AXI_ADDR_WIDTH  (AW),
        .MON_ADDR_WIDTH  (32),
        .ACLK_MHZ        (MON_ACLK_MHZ),
        .UNIT_ID         (MON_UNIT_ID),
        .AGENT_RD        (MON_AGENT_RD),
        .AGENT_WR        (MON_AGENT_WR),
        .AGENT_CORE      (MON_AGENT_CORE)
    ) u_ocelus_plane (
        .aclk                    (aclk),
        .aresetn                 (aresetn),
        .tap_arid                (s_axi_arid),
        .tap_araddr              (s_axi_araddr),
        .tap_arlen               (s_axi_arlen),
        .tap_arvalid             (s_axi_arvalid),
        .tap_arready             (s_axi_arready),
        .tap_rid                 (s_axi_rid),
        .tap_rresp               (s_axi_rresp),
        .tap_rlast               (s_axi_rlast),
        .tap_rvalid              (s_axi_rvalid),
        .tap_rready              (s_axi_rready),
        .tap_awid                (s_axi_awid),
        .tap_awaddr              (s_axi_awaddr),
        .tap_awlen               (s_axi_awlen),
        .tap_awvalid             (s_axi_awvalid),
        .tap_awready             (s_axi_awready),
        .tap_wlast               (s_axi_wlast),
        .tap_wvalid              (s_axi_wvalid),
        .tap_wready              (s_axi_wready),
        .tap_bid                 (s_axi_bid),
        .tap_bresp               (s_axi_bresp),
        .tap_bvalid              (s_axi_bvalid),
        .tap_bready              (s_axi_bready),
        .ev_cal_err_i            (1'b0),               // no LPDDR2 DQ calibration on DDR3
        .ev_zq_overdue_i         (zq_overdue_o),
        .ev_ref_pending_i        (w_ref_pending),         // mc_xddr3_refresh_ctrl backlog
        .ev_aw_ragged_i          (w_ev_aw_ragged),
        .ev_rd_beat_lost_i       (w_ev_rd_beat_lost),
        .ev_ret_orphan_i         (w_ev_ret_orphan),
        .ev_init_done_i          (init_done_o),
        .ev_init_state_i         (5'd0),               // the DDR3 init sequencer exports no state
        .ev_dir_flip_i           (w_ev_dir_flip),
        .ev_dir_i                (w_ev_dir),
        .ev_dir_cause_i          (w_ev_dir_cause),
        .ev_dir_batch_i          (w_ev_dir_batch),
        .ev_cmd_accept_i         (w_ev_accept),
        .ev_cmd_accept_op_i      (w_ev_accept_op),
        .ev_accept_to_pre_i      (w_ev_to_pre),
        .ev_store_wr_full_i      (w_ev_aw_stall),
        .ev_store_rd_full_i      (w_ev_ar_stall),
        .ev_ring_full_i          (w_ev_ring_full),
        .cfg_rd_enable           (mon_cfg_i.rd_enable),
        .cfg_wr_enable           (mon_cfg_i.wr_enable),
        .cfg_core_enable         (mon_cfg_i.core_enable),
        .cfg_error_enable        (mon_cfg_i.error_enable),
        .cfg_compl_enable        (mon_cfg_i.compl_enable),
        .cfg_timeout_enable      (mon_cfg_i.timeout_enable),
        .cfg_threshold_enable    (mon_cfg_i.threshold_enable),
        .cfg_timeout_us          (mon_cfg_i.timeout_us),
        .cfg_freq_sel            (mon_cfg_i.freq_sel),
        .cfg_active_threshold    (mon_cfg_i.active_threshold),
        .cfg_latency_threshold   (mon_cfg_i.latency_threshold),
        .cfg_axi_pkt_mask        (mon_cfg_i.axi_pkt_mask),
        .cfg_core_ev_en          (mon_cfg_i.core_ev_en),
        .cfg_err_select          (mon_cfg_i.err_select),
        .cfg_base_addr           (mon_cfg_i.base_addr),
        .cfg_limit_addr          (mon_cfg_i.limit_addr),
        .cfg_flush_watermark     (mon_cfg_i.flush_watermark),
        .cfg_err_base_addr       (mon_cfg_i.err_base_addr),
        .cfg_err_limit_addr      (mon_cfg_i.err_limit_addr),
        .cfg_err_flush_watermark (mon_cfg_i.err_flush_watermark),
        .m_axil_awvalid          (m_axil_mon_awvalid),
        .m_axil_awready          (m_axil_mon_awready),
        .m_axil_awaddr           (m_axil_mon_awaddr),
        .m_axil_awprot           (m_axil_mon_awprot),
        .m_axil_wvalid           (m_axil_mon_wvalid),
        .m_axil_wready           (m_axil_mon_wready),
        .m_axil_wdata            (m_axil_mon_wdata),
        .m_axil_wstrb            (m_axil_mon_wstrb),
        .m_axil_bvalid           (m_axil_mon_bvalid),
        .m_axil_bready           (m_axil_mon_bready),
        .m_axil_bresp            (m_axil_mon_bresp),
        .irq_o                   (mon_irq_o),
        .err_rec_count           (mon_stat_o.err_rec_count),
        .rd_error_count          (mon_stat_o.rd_error_count),
        .wr_error_count          (mon_stat_o.wr_error_count),
        .rd_compl_count          (mon_stat_o.rd_compl_count),
        .wr_compl_count          (mon_stat_o.wr_compl_count),
        .core_error_count        (mon_stat_o.core_error_count),
        .dropped_count           (mon_stat_o.dropped_count)
    );

endmodule : gabbro_core

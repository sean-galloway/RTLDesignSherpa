// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: scoria_core
// Purpose: The rearchitected pumice DDR3/LPDDR3 controller core. Wires the
//          three planes built bottom-up this cycle:
//            1. mc_axi4_plane          (host AXI + wr/rd CAMs)
//            2. scoria_scheduler_plane (bank timers + arbiter + refresh/init)
//            3. mc_dfi_3p1_plane         (single async CDC + DFI 3.1 datapath)
//
//          Host AXI + scheduler + CAMs run on aclk; the DFI phase-packer + PHY
//          run on dfi_clk; the ONE clock crossing lives in mc_dfi_3p1_plane's
//          CDC (async gaxi FIFOs only). Internal data unit = the DFI word
//          (DFI_DATA_WIDTH); the host AXI data width is the DFI word too (an
//          external 64<->128 dwidth shim is a separate edge concern).
//
//          Config (timings / phases / policy) is delivered on ports here; a
//          by-name CSR register block is a clean-rebuild follow-up.
//
// Documentation: docs/uarch/PUMICE_DFI_PLANE_UARCH.md (+ the IFC / scheduler specs)
`timescale 1ns / 1ps

`include "reset_defs.svh"

module scoria_core
    import scoria_pkg::*;
    import mc_common_pkg::*;   // Vivado: pkg export of the family symbols is not honored; import explicitly
#(
    parameter int AXI_ID_WIDTH   = 8,
    parameter int AXI_ADDR_WIDTH = 32,
    parameter int NUM_RANKS      = 1,
    // One CS_n per rank. Its own parameter because the DFI v3.1 leveling
    // handshake is per-CS rather than per-rank; see scoria_scheduler_plane.
    parameter int NUM_CS         = NUM_RANKS,
    parameter int NUM_BANKS      = 8,
    parameter int ROW_WIDTH      = 14,
    parameter int COL_WIDTH      = 10,
    parameter int DFI_RATE       = 2,
    parameter int DRAM_BEAT_WIDTH = 64,
    // Physical DRAM device word width. When < DRAM_BEAT_WIDTH (e.g. an x16
    // device behind a 32b pumice beat) one pumice beat packs
    // DRAM_BEAT_WIDTH/DRAM_DEVICE_WIDTH physical beats. Default == beat => the
    // legacy 1:1 behaviour (no column/burst scaling).
    parameter int DRAM_DEVICE_WIDTH = DRAM_BEAT_WIDTH,
    parameter int DRAM_BL             = 8,        // burst length, JEDEC device beats (MR0)
    parameter int NUM_ENTRIES    = 8,
    parameter int N_SRAM_SLOTS   = NUM_ENTRIES,
    parameter int RD_RET_DEPTH   = 32,   // reads in flight (return ring), power of 2
    parameter int CMD_DELAY      = 0,    // command release delay (aclk); 0 = auto: 5 + 2*BURST_WORDS (WR data must lead)
    parameter int AGE_WIDTH      = 16,
    // DV knob: arm the scheduler's command-history scoreboard (JEDEC same-bank
    // sequencing audit, $fatal on violation). 0 = generate-off, zero cost.
    parameter int CMD_HISTORY_EN = 0,
    // Windows for the DFI-WIRE checker (scoria_dfi_cmd_path). Separate from the
    // scheduler's HIST_T_*: same numbers, but a TB may want the wire checker
    // armed while the scheduler one is not, or vice versa.
    parameter int HIST_T_RFC_CORE = 0,
    parameter int HIST_T_RTW_CORE = 0,
    parameter int HIST_T_WTR_CORE = 0,

    // Narrow-device derivations: scoria_addr_mapper column stride is the physical
    // device word (BYTE_OFFSET_WIDTH), and the JEDEC burst length scales down
    // to pumice DRAM beats (BL_PUMICE). Ratio 1 => BYTE_OFFSET_WIDTH=log2(beat
    // bytes) and BL_PUMICE=DRAM_BL, i.e. exactly the legacy values.
    parameter int BYTE_OFFSET_WIDTH = $clog2(DRAM_DEVICE_WIDTH / 8),
    parameter int BL_SHIFT   = (DRAM_BEAT_WIDTH > DRAM_DEVICE_WIDTH)
                             ? $clog2(DRAM_BEAT_WIDTH / DRAM_DEVICE_WIDTH) : 0,
    parameter int BL_PUMICE  = DRAM_BL >> BL_SHIFT,

    // ---- sub-DFI-word burst framing (task #146) --------------------------
    // A JEDEC burst is BL_PUMICE DRAM beats. In DFI words that is
    // BL_PUMICE/DFI_RATE. Two regimes, exactly one active for a given build:
    //   * burst >= one DFI word (legacy, incl. x64 BL8 and rate2 x16):
    //       BURST_WORDS = BL_PUMICE/DFI_RATE DFI words per burst, N_SUBCMD = 1.
    //       One AXI beat == one DFI word feeds BURST_WORDS beats/burst as today.
    //   * burst <  one DFI word (the board: gear 1:4 + x16 BL4):
    //       one DFI word holds N_SUBCMD = DFI_RATE/BL_PUMICE JEDEC bursts, so
    //       BURST_WORDS clamps to 1 (the DFI word IS the transfer unit) and the
    //       DFI plane issues N_SUBCMD consecutive-column DRAM commands per word.
    // Both quantities are derived from the compile params (build-for-max sizes
    // every bus); N_SUBCMD>1 is a normal config, not a special case. Legacy
    // (N_SUBCMD==1) is bit-identical: BURST_WORDS==BL_PUMICE/DFI_RATE as before.
    parameter int BURST_WORDS = (BL_PUMICE >= DFI_RATE) ? (BL_PUMICE / DFI_RATE) : 1,
    parameter int N_SUBCMD    = (DFI_RATE > BL_PUMICE) ? (DFI_RATE / BL_PUMICE) : 1,
    // Column stride (device-word units, scoria_addr_mapper granularity) between the
    // N_SUBCMD sub-bursts of one DFI word = one JEDEC burst = DRAM_BL device beats.
    parameter int SUB_COL_STRIDE = DRAM_BL,
    // DFI-phase stride between the packed sub-bursts (= BL_PUMICE = the phases
    // one JEDEC burst occupies). The N_SUBCMD sub anchors {0, BL_PUMICE, ...}
    // tile the DFI cycle: N_SUBCMD*BL_PUMICE == DFI_RATE in the sub-word regime.
    parameter int SUB_PHASE_STRIDE = (N_SUBCMD > 1) ? (DFI_RATE / N_SUBCMD) : 1,

    // Read-enable window width in DFI cycles = TRUE DQ occupancy, which is
    // ceil(DRAM_BL / DFI_RATE) -- DRAM_BL counts DEVICE beats and the devices
    // sit in PARALLEL, so a narrower device does not shorten the burst in
    // time, it only narrows each beat. scoria TASK-004.
    //
    // This is NOT BURST_WORDS. BURST_WORDS counts DRAM_BEAT_WIDTH-wide beats
    // (BL_PUMICE/DFI_RATE), so it HALVES when a narrow device sits behind a
    // wider beat -- and the DFI plane's RD_EN_CYC defaulted to it, which told
    // the PHY to sample DQ for one DFI cycle of a two-cycle burst and lost the
    // second half of every read. The two agree only when
    // DRAM_BEAT_WIDTH == DRAM_DEVICE_WIDTH, which is the Genesys 2 point and
    // is why nothing was wrong on the board.
    //
    // Deliberately the SAME expression as scoria_top's RD_EN_CYC_TOP, which
    // floors tRTW on it. If these two ever disagree the controller programs a
    // tRTW floor for a read window it is not actually opening; they are both
    // derived from DRAM_BL and DFI_RATE so they cannot.
    parameter int RD_EN_CYC_CORE = (DRAM_BL + DFI_RATE - 1) / DFI_RATE,

    // internal data unit = DFI word
    parameter int DFI_DATA_WIDTH = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DW  = DFI_DATA_WIDTH,      // host AXI data width == DFI word
    parameter int SW  = DW / 8,
    parameter int IW  = AXI_ID_WIDTH,
    parameter int AW  = AXI_ADDR_WIDTH,
    parameter int UW  = 1,
    parameter int RKW = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1,
    parameter int BKW = $clog2(NUM_BANKS),
    parameter int PHW = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 1,
    parameter int N_LU = NUM_BANKS,
    // DFI geometry
    parameter int DFI_STRB_WIDTH = DW / 8,
    parameter int DFI_EN_WIDTH   = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int DFI_ADDR_BUS_W = ROW_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W = BKW * DFI_RATE,
    parameter int DFI_CTRL_BUS_W = 1 * DFI_RATE,
    parameter int DFI_CS_BUS_W   = NUM_RANKS * DFI_RATE
) (
    // ---- controller clock (host AXI + scheduler + CAMs) ----
    input  logic                       aclk,
    input  logic                       aresetn,
    // ---- DFI/PHY clock ----
    input  logic                       dfi_clk,
    input  logic                       dfi_rstn,

    // ---- config (ports; CSR rebuild is a follow-up) ----
    input  memtype_e                   memtype_i,
    input  page_policy_e               page_policy_i,

    // ---- runtime page-policy (TASK-001 Axis 2); all-zero = legacy ----
    input  logic [2:0]                 page_mode_i,
    input  logic [7:0]                 page_tr_init_i,
    input  logic [1:0]                 sched_order_mode_i,
    input  logic [1:0]                 sched_row_sel_i,
    input  logic [1:0]                 sched_col_sel_i,
    input  logic [1:0]                 sched_access_pref_i,
    input  logic [7:0]                 sched_wr_high_wm_i,
    input  logic [7:0]                 sched_wr_batch_max_i,
    input  logic [7:0]                 sched_wr_low_wm_i,
    input  logic [1:0]                 sched_prio_sub_i,
    input  logic                       sched_qos_en_i,
    input  logic [7:0]                 sched_age_thresh_i,
    // stall-cause attribution (TASK-006)
    output logic [31:0]                stall_bp_o,
    output logic [31:0]                stall_refresh_o,
    output logic [31:0]                stall_turnaround_o,
    output logic [31:0]                stall_tccd_o,
    output logic [31:0]                stall_actlimit_o,
    output logic [31:0]                stall_banktimer_o,
    output logic [31:0]                stall_noreq_o,
    output logic [31:0]                stall_zq_o,
    output logic [31:0]                stat_page_hit_o,
    output logic [31:0]                stat_row_hit_o [NUM_BANKS],  // per-bank row hits (BUG-020)
    output logic [31:0]                stat_page_miss_o,
    output logic [31:0]                stat_page_empty_o,
    output logic [31:0]                stat_act_o,
    output logic [31:0]                stat_pre_o,
    output logic [31:0]                stat_ref_o,
    output logic [31:0]                stat_ref_busy_o,   // TASK-012

    input  logic [4:0]                 bank_lsb_i,
    input  logic                       hash_en_i,
    input  logic [7:0]                 hash_seed_i,
    input  logic [7:0]                 t_rcd_i, t_rp_i, t_ras_i, t_rc_i, t_wr_i, t_rtp_i,
    input  logic [7:0]                 t_faw_i, t_rrd_i, t_wtr_i, t_rtw_i, t_ccd_i,
    input  logic [15:0]                t_refi_i,
    // DV/bring-up knob: pulse to reload the tREFI countdown immediately
    // with the current t_refi_i (it otherwise reloads only on expiry).
    // Tie to 0 in production -- no effect unless pulsed.
    input  logic                       refi_reload_i,
    input  logic [15:0]                t_rfc_i,
    input  logic [3:0]                 refresh_burst_i,
    input  logic [3:0]                 ref_postpone_i,
    input  logic [3:0]                 ref_pullin_i,
    input  logic [1:0]                 ref_mode_i,
    input  logic [15:0]                ref_trefi_pb_i,
    input  logic [7:0]                 ref_trfc_pb_i,
    input  logic [15:0]                t_init_wait_i, t_dll_wait_i,
    input  logic [7:0]                 t_mrd_wait_i, t_rp_wait_i, t_rfc_wait_i,
    // DDR3 additions
    input  logic [15:0]                t_xpr_wait_i,     // tXPR, init step 5
    input  logic [15:0]                t_zqinit_wait_i,  // tZQinit, init step 11
    // DDR3 RESET#, carried on the DFI COMMAND interface. Named for the
    // interface it LEAVES this module on, not for the device pin it ends at --
    // a PHY integrator wiring to DFI looks for dfi_reset_n.
    //
    // DFI has defined this since v2.1, gated on MEMORY TYPE not version: it
    // exists for DDR3 and was extended to DDR4/LPDDR4 at v4.0 and DDR5/LPDDR5
    // at v5.x (and renamed dfi_reset in v6.0). So this is not a v3.1 addition
    // -- scoria simply never presented the DFI name. Renamed from
    // dram_reset_n_o 2026-10-01, scoria TASK-005.
    output logic                       dfi_reset_n_o,
    output logic [4:0]                 mr_wr_o,          // write recovery MR0[11:9]
    output logic                       wrlvl_en_o,       // MR1[7]

    // ----- ZQ calibration (DDR3) -----
    input  logic                       zq_enable_i,
    input  logic [31:0]                zq_interval_i,
    input  logic [15:0]                t_zqcs_i,
    output logic                       zq_busy_o,
    output logic [15:0]                zq_total_o,
    output logic [31:0]                zq_interval_cnt_o,
    output logic                       zq_overdue_o,

    // ----- Mode A/B/C CSR fields (TASK-001) ----
    input  logic                       ref_elastic_en_i,
    input  logic [7:0]                 ref_pullin_idle_streak_i,
    input  logic [6:0]                 ref_postpone_demand_streak_i,
    input  logic                       ref_tcr_en_i,
    input  logic [1:0]                 ref_trefi_derate_i,
    input  logic [1:0]                 zq_placement_i,
    input  logic [12:0]                zq_overdue_max_i,
    output logic [15:0]                obs_ref_postpone_events_o,
    output logic [15:0]                obs_ref_pullin_events_o,

    // ----- write leveling (DDR3). The DFI v3.1 leveling handshake is per-CS
    //       and leaves the controller unaltered -- it does not go through
    //       mc_dfi_3p1_plane, because there is no gearing to do on it: the
    //       request/ack pair is a slow control handshake, not phase data. -----
    input  logic                       wrlvl_strobe_i,
    input  logic [3:0]                 wrlvl_cs_sel_i,
    input  logic [15:0]                t_wldqsen_i,
    input  logic [15:0]                t_wlmrd_i,
    input  logic [15:0]                t_wlmrd_max_i,
    input  logic [15:0]                t_wlo_i,
    input  logic [15:0]                t_wloe_i,
    output logic [NUM_CS-1:0]          dfi_phylvl_req_cs_n_o,
    input  logic [NUM_CS-1:0]          dfi_phylvl_ack_cs_n_i,
    output logic [NUM_CS-1:0]          dfi_phy_wrlvl_cs_n_o,
    output logic                       dfi_wrlvl_strobe_o,
    input  logic                       dfi_prime_dq_i,     // dfi_clk domain
    output logic                       wrlvl_result_valid_o,
    output logic                       wrlvl_result_o,
    output logic [15:0]                wrlvl_attempts_o,
    output logic [15:0]                wrlvl_flips_o,
    output logic                       wrlvl_timeout_o,
    output logic                       wrlvl_ever_done_o,
    output logic [2:0]                 wrlvl_state_o,
    input  logic [15:0]                mr0_i, mr1_i, mr2_i, mr3_i,  // CSR MR0..MR3.VAL
    input  logic                       init_restart_i,              // CTRL.init_force_restart
    input  logic [PHW-1:0]             rd_phase_i, wr_phase_i,
    input  logic [7:0]                 t_phy_wrlat_i, t_rddata_en_i,
    // Active DFI gear = log2(active DFI rate). DFI_RATE is the compile-time MAX
    // that sizes all buses; gear_i selects the active phase count at runtime.
    // gear_i = log2(DFI_RATE) (board/default) => active_rate == DFI_RATE => the
    // DFI en masks are all-ones => behaviour is bit-identical to today.
    input  logic [1:0]                 gear_i,
    // JEDEC burst length (device beats: 4/8/16) — the single source of truth for
    // the burst geometry (task #146, DFI_PHASE.bl CSR). Combined with gear_i it
    // derives the ACTIVE sub-DFI-word framing (n_subcmd / col stride) below. The
    // datapath is BUILT for MAX (compile params); this is the runtime selector,
    // so a wrong value is bad config, never a synth mismatch. Board/default value
    // (== compile DRAM_BL) reproduces the compile-time framing bit-for-bit.
    input  logic [3:0]                 bl_i,
    output logic [3:0]                 cl_o, cwl_o, bl_o,
    output logic                       init_done_o,

    // ---- host AXI4 (data width = DFI word; external dwidth shim separate) ----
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

    // ---- DFI 2.1 pin bus (to PHY) ----
    output logic [DFI_ADDR_BUS_W-1:0]  dfi_address_o,
    output logic [DFI_BANK_BUS_W-1:0]  dfi_bank_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_cas_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_ras_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_we_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cs_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_odt_o,
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    // ----- DFI v3.1 per-data-phase chip selects (scoria TASK-005) ----------
    // These exist at EXACTLY v3.1 (min 3.1, max 3.1 -- renamed dfi_wrdata_cs /
    // dfi_rddata_cs in v4.0), so unlike dfi_reset_n above they really are a
    // v3.1-only pair, which is why a v3.1 claim obliges scoria to present them.
    //
    // TWO ROLES, and only the first is satisfied by a constant:
    //   1. which rank owns the DQ bus during the DATA window -- the command
    //      phases carry dfi_cs_n, the data phases carry these. scoria has ONE
    //      rank, so 0 (rank 0 selected) is the only legal value.
    //   2. the CS-UNDER-TRAINING indicator during write leveling / read
    //      training. scoria HAS a write-leveling interface
    //      (mc_xddr3_wrlvl_ifc, dfi_phy_wrlvl_cs_n_o), so this role is live --
    //      it is just degenerate at one rank, where the CS under training is
    //      always CS0. A multi-rank scoria must drive these from the granted
    //      command's rank AND from the rank being levelled.
    //
    // Driven by the controller rather than tied off by the integrator, because
    // presenting them is the controller's side of the contract.
    output logic [DFI_CS_BUS_W-1:0]    dfi_wrdata_cs_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_rddata_cs_n_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i
);

    localparam int PTRW = $clog2(NUM_ENTRIES);
    localparam int CMD_DW = $bits(dram_op_e) + RKW + BKW + ROW_WIDTH + COL_WIDTH + 1;
    localparam int WD_DW  = 1 + DFI_STRB_WIDTH + DFI_DATA_WIDTH;
    localparam int RD_DW  = 1 + 2 + DFI_DATA_WIDTH;

    // ---- runtime sub-DFI-word framing from the bl (device beats) + gear CSRs --
    // BL_SHIFT is a compile device-geometry constant (DRAM_BEAT/DRAM_DEVICE).
    //   bl_pumice = bl_i >> BL_SHIFT            (active DRAM beats / burst)
    //   active_rate = 1 << gear_i               (active DFI phases)
    //   n_subcmd  = active_rate > bl_pumice ? active_rate/bl_pumice : 1
    //   stride    = bl_i                        (device-word column stride)
    // Sized/clamped to the compile MAX (N_SUBCMD) — a value beyond MAX is bad
    // config, never a synth mismatch. Board/default (bl_i==DRAM_BL, gear==log2 rate)
    // => n_subcmd==N_SUBCMD, stride==SUB_COL_STRIDE => bit-identical framing.
    localparam int SUBW_MAX = $clog2(N_SUBCMD + 1);
    // Command release delay so a WR's data (rate-matched drain: fixed pipeline
    // ~5 + its own BURST_WORDS fetch + at most one burst queued ahead) reaches
    // the DFI before the command. Measured: BL8/4-word bursts held up to 6
    // cycles at CMD_DELAY=6 -> 13; BL4 x16 (1 word) needs 7.
    localparam int CMD_DELAY_EFF = (CMD_DELAY == 0) ? (5 + 2 * BURST_WORDS) : CMD_DELAY;
    // tCCD can never be shorter than a column's DQ occupancy (BURST_WORDS DFI
    // words). This clamp is LOAD-BEARING: the DFI cmd path no longer paces
    // columns (it must never stall -- see mc_dfi_3p1_cmd_path), so this is the
    // ONLY thing standing between a too-small tCCD CSR and columns issued on
    // top of the previous burst's data on the shared DQ bus.
    logic [7:0] w_t_ccd_eff;
    assign w_t_ccd_eff = (t_ccd_i < 8'(BURST_WORDS)) ? 8'(BURST_WORDS) : t_ccd_i;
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
        // Active DFI-phase stride between packed sub-bursts = active bl_pumice
        // (the phases one JEDEC burst occupies). Board/default == SUB_PHASE_STRIDE.
        w_sub_phase_stride = PHW'(w_bl_pumice);
    end

    // Boundary reset synchronization. The port aresetn is treated as an
    // asynchronous-assert input of unknown deassert quality: an N=3
    // reset_sync (rtl/cdc, formally proven) produces the internal reset
    // every block below sees. Two domains: aclk (controller/AXI/scheduler)
    // and dfi_clk (DFI/PHY plane); the DFI plane's ctl side lives on aclk
    // and its dfi side lives on dfi_clk.
    logic w_aresetn;
    logic w_aresetn_dfi;
    reset_sync #(
        .N             (3),
        .KEEP_ATTRS    (1'b1),
        .IN_ACTIVE_LOW (1'b1),
        .OUT_ACTIVE_LOW(1'b1),
        .ASYNC_ASSERT  (1'b1)
    ) u_reset_sync_aclk (
        .clk        (aclk),
        .rst_n      (aresetn),
        .sync_rst_n (w_aresetn)
    );
    reset_sync #(
        .N             (3),
        .KEEP_ATTRS    (1'b1),
        .IN_ACTIVE_LOW (1'b1),
        .OUT_ACTIVE_LOW(1'b1),
        .ASYNC_ASSERT  (1'b1)
    ) u_reset_sync_dfi_clk (
        .clk        (dfi_clk),
        .rst_n      (dfi_rstn),
        .sync_rst_n (w_aresetn_dfi)
    );

    // ---- scheduler <-> IFC CAM per-entry vectors ----
    logic [NUM_ENTRIES-1:0]             w_wr_sch_v,     w_rd_sch_v;
    logic [NUM_ENTRIES*BKW-1:0]         w_wr_sch_bank,  w_rd_sch_bank;
    logic [NUM_ENTRIES*ROW_WIDTH-1:0]   w_wr_sch_row,   w_rd_sch_row;
    logic [NUM_ENTRIES*COL_WIDTH-1:0]   w_wr_sch_col,   w_rd_sch_col;
    logic [NUM_ENTRIES*NUM_ENTRIES-1:0] w_wr_sch_older, w_rd_sch_older;
    logic [NUM_ENTRIES-1:0]             w_wr_sch_pend;   // allocated, data not landed
    logic [NUM_ENTRIES-1:0]             w_wr_sch_agex,  w_rd_sch_agex;
    logic [NUM_ENTRIES*4-1:0]           w_wr_sch_qos,   w_rd_sch_qos;
    logic [15:0]                        w_wr_sch_hrel,  w_rd_sch_hrel;
    logic                      w_wr_commit_v, w_wr_commit_rdy;
    logic [PTRW-1:0]           w_wr_commit_slot;
    logic                      w_rd_issue_v, w_rd_issue_rdy;
    logic [PTRW-1:0]           w_rd_issue_slot;

    // ---- IFC wr commit-data -> DFI wrdata ; DFI rddata -> IFC rd return ----
    logic                      w_cm_v, w_cm_rdy, w_cm_last;
    logic [DW-1:0]             w_cm_data;
    logic [SW-1:0]             w_cm_strb;
    logic                      w_ret_v, w_ret_rdy, w_ret_last;
    logic [DW-1:0]             w_ret_data;
    logic [1:0]                w_ret_resp;

    // ---- scheduler cmd stream -> DFI cmd (packed) ----
    logic                      w_cmd_v, w_cmd_rdy;
    dram_op_e                  w_cmd_op;
    logic [RKW-1:0]            w_cmd_rank;
    logic [BKW-1:0]            w_cmd_bank;
    logic [ROW_WIDTH-1:0]      w_cmd_row;
    logic [COL_WIDTH-1:0]      w_cmd_col;
    logic                      w_cmd_ap;
    logic [CMD_DW-1:0]         w_cmd_data;
    assign w_cmd_data = {w_cmd_ap, w_cmd_col, w_cmd_row, w_cmd_bank, w_cmd_rank, w_cmd_op};

    // ---- init handshake scheduler <-> DFI (ctl side) ----
    logic                      w_init_start, w_init_complete;
    // write-leveling handshake, ctl_clk side (crosses inside scoria_dfi_plane)
    logic [NUM_CS-1:0]         w_wl_req_cs_n, w_wl_ack_cs_n, w_wl_mode_cs_n;
    logic                      w_wl_strobe, w_wl_prime_dq;
    // scheduler -> training_plane (ZQ command path + wrlvl mode enable)
    logic                      w_zq_req, w_zq_grant;
    logic                      w_wrlvl_en;
    assign wrlvl_en_o = w_wrlvl_en;

    // ---- AXI4 plane <-> storage plane inter-plane nets ----
    logic                aw_push_valid, aw_push_ready;
    logic [BKW-1:0]      aw_push_bank;  logic [ROW_WIDTH-1:0] aw_push_row;
    logic [COL_WIDTH-1:0] aw_push_col;  logic [IW-1:0]        aw_push_id;
    logic                aw_push_agg,   aw_push_last;
    logic                wd_valid, wd_ready, wd_last;
    logic [DW-1:0]       wd_data;       logic [SW-1:0]        wd_strb;
    logic                wr_done_valid; logic [IW-1:0]        wr_done_id;
    logic                wr_done_ready;

    logic                snarf_probe_valid, snarf_hit, snarf_accept;
    logic [BKW-1:0]      snarf_bank;    logic [ROW_WIDTH-1:0] snarf_row;
    logic [COL_WIDTH-1:0] snarf_col;
    logic [IW-1:0]       snarf_id;      logic [7:0]           snarf_len;
    logic                snarf_rd_valid, snarf_rd_ready, snarf_rd_last;
    logic [DW-1:0]       snarf_rd_data;
    logic                ar_push_valid, ar_push_ready;
    logic                rt_alloc_ready, rd_cam_ins_ready, rt_alloc_merge;
    logic [$clog2(RD_RET_DEPTH)-1:0] rt_alloc_src;
    logic [$clog2(RD_RET_DEPTH)-1:0] rt_alloc_ticket, rd_iss_ticket;
    logic                rd_iss_valid, rd_iss_ready;
    logic [BKW-1:0]      ar_push_bank;  logic [ROW_WIDTH-1:0] ar_push_row;
    logic [COL_WIDTH-1:0] ar_push_col;  logic [IW-1:0]        ar_push_id;
    logic [3:0]           ar_push_qos;   logic [3:0]           aw_push_qos;

    // ======================================================================
    // Plane 1: AXI4 interface (splitters + intakes + return ring)
    // ======================================================================
    mc_axi4_plane #(
        .AXI_ID_WIDTH  (IW),
        .AXI_ADDR_WIDTH(AW),
        .AXI_DATA_WIDTH(DW),
        .AXI_USER_WIDTH(UW),
        // Intake/CAM stay DFI-word granular (one AXI beat == one DFI word):
        // DRAM_BEAT_WIDTH(DW) => GEAR==1, and DRAM_BL == BURST_WORDS (DFI words per
        // burst-group). N_SUBCMD>1 (sub-DFI-word burst) is expanded downstream
        // in the DFI plane, so the front end frames exactly one DFI word/beat.
        .DRAM_BEAT_WIDTH  (DW),
        .NUM_RANKS        (NUM_RANKS),
        .NUM_BANKS        (NUM_BANKS),
        .ROW_WIDTH        (ROW_WIDTH),
        .COL_WIDTH        (COL_WIDTH),
        .BYTE_OFFSET_WIDTH(BYTE_OFFSET_WIDTH),
        .AXI_BEATS_PER_BURST   (BURST_WORDS),
        .NUM_ENTRIES      (NUM_ENTRIES),
        .N_SRAM_SLOTS     (N_SRAM_SLOTS),
        .RD_RET_DEPTH     (RD_RET_DEPTH),
        .N_SCHED_LU       (N_LU),
        .AGE_WIDTH        (AGE_WIDTH)
    ) u_axi_plane (
        .aclk          (aclk),
        .aresetn       (w_aresetn),
        .bank_lsb_i    (bank_lsb_i),
        .hash_en_i     (hash_en_i),
        .hash_seed_i   (hash_seed_i),
        .s_axi_awid    (s_axi_awid),
        .s_axi_awaddr  (s_axi_awaddr),
        .s_axi_awlen   (s_axi_awlen),
        .s_axi_awsize  (s_axi_awsize),
        .s_axi_awburst (s_axi_awburst),
        .s_axi_awlock  (s_axi_awlock),
        .s_axi_awcache (s_axi_awcache),
        .s_axi_awprot  (s_axi_awprot),
        .s_axi_awqos   (s_axi_awqos),
        .s_axi_awregion(s_axi_awregion),
        .s_axi_awuser  (s_axi_awuser),
        .s_axi_awvalid (s_axi_awvalid),
        .s_axi_awready (s_axi_awready),
        .s_axi_wdata   (s_axi_wdata),
        .s_axi_wstrb   (s_axi_wstrb),
        .s_axi_wlast   (s_axi_wlast),
        .s_axi_wuser   (s_axi_wuser),
        .s_axi_wvalid  (s_axi_wvalid),
        .s_axi_wready  (s_axi_wready),
        .s_axi_bid     (s_axi_bid),
        .s_axi_bresp   (s_axi_bresp),
        .s_axi_buser   (s_axi_buser),
        .s_axi_bvalid  (s_axi_bvalid),
        .s_axi_bready  (s_axi_bready),
        .s_axi_arid    (s_axi_arid),
        .s_axi_araddr  (s_axi_araddr),
        .s_axi_arlen   (s_axi_arlen),
        .s_axi_arsize  (s_axi_arsize),
        .s_axi_arburst (s_axi_arburst),
        .s_axi_arlock  (s_axi_arlock),
        .s_axi_arcache (s_axi_arcache),
        .s_axi_arprot  (s_axi_arprot),
        .s_axi_arqos   (s_axi_arqos),
        .s_axi_arregion(s_axi_arregion),
        .s_axi_aruser  (s_axi_aruser),
        .s_axi_arvalid (s_axi_arvalid),
        .s_axi_arready (s_axi_arready),
        .s_axi_rid     (s_axi_rid),
        .s_axi_rdata   (s_axi_rdata),
        .s_axi_rresp   (s_axi_rresp),
        .s_axi_rlast   (s_axi_rlast),
        .s_axi_ruser   (s_axi_ruser),
        .s_axi_rvalid  (s_axi_rvalid),
        .s_axi_rready  (s_axi_rready),
        // storage seam (WR intake push)
        .aw_push_valid_o    (aw_push_valid),
        .aw_push_ready_i    (aw_push_ready),
        .aw_push_bank_o     (aw_push_bank),
        .aw_push_row_o      (aw_push_row),
        .aw_push_col_o      (aw_push_col),
        .aw_push_id_o       (aw_push_id),
        .aw_push_qos_o      (aw_push_qos),
        .aw_push_agg_o      (aw_push_agg),
        .aw_push_last_o     (aw_push_last),
        .wd_valid_o         (wd_valid),
        .wd_ready_i         (wd_ready),
        .wd_data_o          (wd_data),
        .wd_strb_o          (wd_strb),
        .wd_last_o          (wd_last),
        .wr_done_valid_i    (wr_done_valid),
        .wr_done_ready_o    (wr_done_ready),
        .wr_done_id_i       (wr_done_id),
        // storage seam (snarf)
        .snarf_probe_valid_o(snarf_probe_valid),
        .snarf_probe_bank_o (snarf_bank),
        .snarf_probe_row_o  (snarf_row),
        .snarf_probe_col_o  (snarf_col),
        .snarf_probe_id_o   (snarf_id),
        .snarf_probe_len_o  (snarf_len),
        .snarf_hit_i        (snarf_hit),
        .snarf_accept_o     (snarf_accept),
        .snarf_rd_valid_i   (snarf_rd_valid),
        .snarf_rd_ready_o   (snarf_rd_ready),
        .snarf_rd_data_i    (snarf_rd_data),
        .snarf_rd_last_i    (snarf_rd_last),
        // storage seam (RD intake push)
        .ar_push_valid_o    (ar_push_valid),
        .ar_push_ready_i    (ar_push_ready),
        .ar_push_bank_o     (ar_push_bank),
        .ar_push_row_o      (ar_push_row),
        .ar_push_col_o      (ar_push_col),
        .ar_push_id_o       (ar_push_id),
        .ar_push_qos_o      (ar_push_qos),
        // storage seam (return ring <-> rd CAM)
        .rt_alloc_ready_o   (rt_alloc_ready),
        .rt_alloc_ticket_o  (rt_alloc_ticket),
        .rd_iss_ready_o     (rd_iss_ready),
        .rd_iss_valid_i     (rd_iss_valid),
        .rd_iss_ticket_i    (rd_iss_ticket),
        .rd_cam_ins_ready_i (rd_cam_ins_ready),
        .rt_alloc_merge_i   (rt_alloc_merge),
        .rt_alloc_src_i     (rt_alloc_src),
        // DFI return stream
        .rd_dfi_ret_valid_i (w_ret_v),
        .rd_dfi_ret_ready_o (w_ret_rdy),
        .rd_dfi_ret_data_i  (w_ret_data),
        .rd_dfi_ret_resp_i  (w_ret_resp),
        .rd_dfi_ret_last_i  (w_ret_last),
        .busy_o             (),
        .dbg_aw_ragged_o     (),
        .dbg_ret_orphan_o    ()
    );

    // ======================================================================
    // Plane 1b: storage plane (WR/RD CAMs + snarf)
    // ======================================================================
    mc_storage_plane #(
        .AXI_ID_WIDTH  (IW),
        .AXI_DATA_WIDTH(DW),
        .NUM_RANKS     (NUM_RANKS),
        .NUM_BANKS     (NUM_BANKS),
        .ROW_WIDTH     (ROW_WIDTH),
        .COL_WIDTH     (COL_WIDTH),
        .AXI_BEATS_PER_BURST   (BURST_WORDS),
        .NUM_ENTRIES   (NUM_ENTRIES),
        .N_SRAM_SLOTS  (N_SRAM_SLOTS),
        .N_SCHED_LU    (N_LU),
        .AGE_WIDTH     (AGE_WIDTH),
        .RD_RET_DEPTH  (RD_RET_DEPTH)
    ) u_store_plane (
        .aclk               (aclk),
        .aresetn            (w_aresetn),
        // WR intake push
        .aw_push_valid_i    (aw_push_valid),
        .aw_push_ready_o    (aw_push_ready),
        .aw_push_bank_i     (aw_push_bank),
        .aw_push_row_i      (aw_push_row),
        .aw_push_col_i      (aw_push_col),
        .aw_push_id_i       (aw_push_id),
        .aw_push_qos_i      (aw_push_qos),
        .aw_push_agg_i      (aw_push_agg),
        .aw_push_last_i     (aw_push_last),
        .wd_valid_i         (wd_valid),
        .wd_ready_o         (wd_ready),
        .wd_data_i          (wd_data),
        .wd_strb_i          (wd_strb),
        .wd_last_i          (wd_last),
        .wr_done_valid_o    (wr_done_valid),
        .wr_done_ready_i    (wr_done_ready),
        .wr_done_id_o       (wr_done_id),
        .stat_merge_o       (),   // write-merge counter (pumice TASK-060): not observed here
        .stat_rd_merge_o    (),   // read-merge counter (pumice TASK-060): not observed here
        // snarf
        .snarf_probe_valid_i(snarf_probe_valid),
        .snarf_probe_bank_i (snarf_bank),
        .snarf_probe_row_i  (snarf_row),
        .snarf_probe_col_i  (snarf_col),
        .snarf_probe_id_i   (snarf_id),
        .snarf_probe_len_i  (snarf_len),
        .snarf_hit_o        (snarf_hit),
        .snarf_accept_i     (snarf_accept),
        .snarf_rd_valid_o   (snarf_rd_valid),
        .snarf_rd_ready_i   (snarf_rd_ready),
        .snarf_rd_data_o    (snarf_rd_data),
        .snarf_rd_last_o    (snarf_rd_last),
        // RD intake push
        .ar_push_valid_i    (ar_push_valid),
        .ar_push_ready_o    (ar_push_ready),
        .ar_push_bank_i     (ar_push_bank),
        .ar_push_row_i      (ar_push_row),
        .ar_push_col_i      (ar_push_col),
        .ar_push_id_i       (ar_push_id),
        .ar_push_qos_i      (ar_push_qos),
        // return ring <-> rd CAM
        .rt_alloc_ready_i   (rt_alloc_ready),
        .rt_alloc_ticket_i  (rt_alloc_ticket),
        .rd_iss_ready_i     (rd_iss_ready),
        .rd_iss_valid_o     (rd_iss_valid),
        .rd_iss_ticket_o    (rd_iss_ticket),
        .rd_cam_ins_ready_o (rd_cam_ins_ready),
        .rd_ins_merge_o     (rt_alloc_merge),
        .rd_ins_merge_ticket_o(rt_alloc_src),
        // scheduler -> CAMs
        .sched_age_thresh_i (sched_age_thresh_i),
        .wr_commit_valid_i  (w_wr_commit_v),
        .wr_commit_ready_o  (w_wr_commit_rdy),
        .wr_commit_ready_now_o  (),
        .wr_commit_slot_i   (w_wr_commit_slot),
        .rd_issue_valid_i   (w_rd_issue_v),
        .rd_issue_ready_o   (w_rd_issue_rdy),
        .rd_issue_slot_i    (w_rd_issue_slot),
        // scheduler vectors + commit data
        .wr_sch_valid_o     (w_wr_sch_v),
        .wr_sch_bank_o      (w_wr_sch_bank),
        .wr_sch_row_o       (w_wr_sch_row),
        .wr_sch_col_o       (w_wr_sch_col),
        .wr_sch_older_o     (w_wr_sch_older),
        .wr_sch_pend_o      (w_wr_sch_pend),
        .wr_sch_age_exceed_o(w_wr_sch_agex),
        .wr_sch_qos_o       (w_wr_sch_qos),
        .wr_sch_head_rel_o  (w_wr_sch_hrel),
        .rd_sch_valid_o     (w_rd_sch_v),
        .rd_sch_bank_o      (w_rd_sch_bank),
        .rd_sch_row_o       (w_rd_sch_row),
        .rd_sch_col_o       (w_rd_sch_col),
        .rd_sch_older_o     (w_rd_sch_older),
        .rd_sch_age_exceed_o(w_rd_sch_agex),
        .rd_sch_qos_o       (w_rd_sch_qos),
        .rd_sch_head_rel_o  (w_rd_sch_hrel),
        .wr_cm_rd_valid_o   (w_cm_v),
        .wr_cm_rd_ready_i   (w_cm_rdy),
        .wr_cm_rd_data_o    (w_cm_data),
        .wr_cm_rd_strb_o    (w_cm_strb),
        .wr_cm_rd_last_o    (w_cm_last),
        // per-bank head records (storage -> scheduler contract, recovery Phase 1);
        // not consumed until mc_bank_pick lands -- explicit empty, not missing
        .bank_row_active_i  ('0),   // records unused on the FRFCFS core
        .bank_open_row_i    ('0),
        .wr_head_o          (),
        .wr_head2_o         (),
        .rd_head_o          (),
        .rd_head2_o         (),
        .busy_o             ()
    );

    // ======================================================================
    // Plane 2: command scheduler
    // ======================================================================
    scoria_scheduler_plane #(
        .NUM_RANKS     (NUM_RANKS),
        .NUM_CS        (NUM_CS),
        .NUM_BANKS     (NUM_BANKS),
        .ROW_WIDTH     (ROW_WIDTH),
        .COL_WIDTH     (COL_WIDTH),
        .AXI_ID_WIDTH  (IW),
        .NUM_ENTRIES   (NUM_ENTRIES),
        .AGE_WIDTH     (AGE_WIDTH),
        .CMD_HISTORY_EN(CMD_HISTORY_EN),
        .CMD_DELAY     (CMD_DELAY_EFF)
    ) u_sched_plane (
        .aclk               (aclk),
        .aresetn            (w_aresetn),
        .page_policy_i      (page_policy_i),
        .memtype_i          (memtype_i),
        .page_mode_i        (page_mode_i),
        .page_tr_init_i     (page_tr_init_i),
        .stall_bp_o        (stall_bp_o),
        .stall_refresh_o        (stall_refresh_o),
        .stall_turnaround_o        (stall_turnaround_o),
        .stall_tccd_o        (stall_tccd_o),
        .stall_actlimit_o        (stall_actlimit_o),
        .stall_banktimer_o        (stall_banktimer_o),
        .stall_noreq_o        (stall_noreq_o),
        .stall_zq_o           (stall_zq_o),
        .stat_page_hit_o    (stat_page_hit_o),
        .stat_row_hit_o     (stat_row_hit_o),
        .stat_page_miss_o   (stat_page_miss_o),
        .stat_page_empty_o  (stat_page_empty_o),
        .stat_act_o         (stat_act_o),
        .stat_pre_o         (stat_pre_o),
        .stat_ref_o         (stat_ref_o),
        .stat_ref_busy_o    (stat_ref_busy_o),
        .t_rcd_i            (t_rcd_i),
        .t_rp_i             (t_rp_i),
        .t_ras_i            (t_ras_i),
        .t_rc_i             (t_rc_i),
        .t_wr_i             (t_wr_i),
        .t_rtp_i            (t_rtp_i),
        .t_faw_i            (t_faw_i),
        .t_rrd_i            (t_rrd_i),
        .t_wtr_i            (t_wtr_i),
        .t_rtw_i            (t_rtw_i),
        .t_ccd_i            (w_t_ccd_eff),
        .t_refi_i           (t_refi_i),
        .refi_reload_i      (refi_reload_i),
        .t_rfc_i            (t_rfc_i),
        .refresh_burst_i    (refresh_burst_i),
        .ref_postpone_i     (ref_postpone_i),
        .ref_pullin_i       (ref_pullin_i),
        .ref_mode_i         (ref_mode_i),
        .ref_trefi_pb_i     (ref_trefi_pb_i),
        .ref_trfc_pb_i      (ref_trfc_pb_i),
        .t_init_wait_i      (t_init_wait_i),
        .t_dll_wait_i       (t_dll_wait_i),
        .t_mrd_wait_i       (t_mrd_wait_i),
        .t_rp_wait_i        (t_rp_wait_i),
        .t_rfc_wait_i       (t_rfc_wait_i),
        .t_xpr_wait_i       (t_xpr_wait_i),
        .t_zqinit_wait_i    (t_zqinit_wait_i),
        // The scheduler/init_sequencer call it dram_reset_n_o -- correct for
        // them, where it is device sequencing. It becomes a DFI signal at
        // THIS module's boundary, which is where the name changes.
        .dram_reset_n_o     (dfi_reset_n_o),
        .mr_wr_o            (mr_wr_o),
        .wrlvl_en_o         (w_wrlvl_en),
        .zq_req_i           (w_zq_req),
        .zq_grant_o         (w_zq_grant),
        .t_zqcs_i           (t_zqcs_i),
        // Mode A/B/C CSR fields (TASK-001)
        .ref_elastic_en_i            (ref_elastic_en_i),
        .ref_pullin_idle_streak_i    (ref_pullin_idle_streak_i),
        .ref_postpone_demand_streak_i(ref_postpone_demand_streak_i),
        .ref_tcr_en_i                (ref_tcr_en_i),
        .ref_trefi_derate_i          (ref_trefi_derate_i),
        .obs_ref_postpone_events_o   (obs_ref_postpone_events_o),
        .obs_ref_pullin_events_o     (obs_ref_pullin_events_o),
        .mr0_i              (mr0_i),
        .mr1_i              (mr1_i),
        .mr2_i              (mr2_i),
        .mr3_i              (mr3_i),
        .init_restart_i     (init_restart_i),
        .dfi_init_start_o   (w_init_start),
        .dfi_init_complete_i(w_init_complete),
        .init_done_o        (init_done_o),
        .cl_o               (cl_o),
        .cwl_o              (cwl_o),
        .bl_o               (bl_o),
        // wr CAM per-entry vectors + commit
        .wr_sch_valid_i     (w_wr_sch_v),
        .wr_sch_bank_i      (w_wr_sch_bank),
        .wr_sch_row_i       (w_wr_sch_row),
        .wr_sch_col_i       (w_wr_sch_col),
        .wr_sch_older_i     (w_wr_sch_older),
        .wr_sch_pend_i      (w_wr_sch_pend),
        .sched_order_mode_i (sched_order_mode_i),
        .sched_row_sel_i    (sched_row_sel_i),
        .sched_col_sel_i    (sched_col_sel_i),
        .sched_access_pref_i(sched_access_pref_i),
        .sched_wr_high_wm_i (sched_wr_high_wm_i),
        .sched_wr_batch_max_i (sched_wr_batch_max_i),
        .sched_wr_low_wm_i  (sched_wr_low_wm_i),
        .sched_prio_sub_i   (sched_prio_sub_i),
        .sched_qos_en_i     (sched_qos_en_i),
        .rd_sch_qos_i       (w_rd_sch_qos),
        .wr_sch_qos_i       (w_wr_sch_qos),
        .wr_sch_age_exceed_i(w_wr_sch_agex),
        .wr_sch_head_rel_i  (w_wr_sch_hrel),
        .rd_sch_age_exceed_i(w_rd_sch_agex),
        .rd_sch_head_rel_i  (w_rd_sch_hrel),
        .wr_commit_ready_i  (w_wr_commit_rdy),
        .wr_commit_valid_o  (w_wr_commit_v),
        .wr_commit_slot_o   (w_wr_commit_slot),
        // rd CAM per-entry vectors + issue
        .rd_sch_valid_i  (w_rd_sch_v),
        .rd_sch_bank_i   (w_rd_sch_bank),
        .rd_sch_row_i    (w_rd_sch_row),
        .rd_sch_col_i    (w_rd_sch_col),
        .rd_sch_older_i  (w_rd_sch_older),
        .rd_issue_ready_i(w_rd_issue_rdy),
        .rd_issue_valid_o(w_rd_issue_v),
        .rd_issue_slot_o (w_rd_issue_slot),
        // command stream out
        .cmd_valid_o(w_cmd_v),
        .cmd_ready_i(w_cmd_rdy),
        .cmd_op_o   (w_cmd_op),
        .cmd_rank_o (w_cmd_rank),
        .cmd_bank_o (w_cmd_bank),
        .cmd_row_o  (w_cmd_row),
        .cmd_col_o  (w_cmd_col),
        .cmd_ap_o   (w_cmd_ap),
        .busy_o     ()
    );

    // ======================================================================
    // Plane 2b: training wrapper (ZQ + write-leveling)
    // ======================================================================
    mc_xddr3_training_plane #(
        .NUM_CS(NUM_CS),
        .CSW   ((NUM_CS > 1) ? $clog2(NUM_CS) : 1)
    ) u_train_plane (
        .mc_clk             (aclk),
        .mc_rst_n           (w_aresetn),
        .init_done_i        (init_done_o),
        .memtype_i          (memtype_i),
        .zq_enable_i        (zq_enable_i),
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
    // Plane 3: DFI plane (single CDC + datapath)
    // ======================================================================
    // DFI v3.1 data-phase chip selects. One rank, so rank 0 is the only legal
    // selection and these are constant -- driven by the controller rather than
    // tied off by the integrator, because presenting them is the controller's
    // side of the v3.1 contract (scoria TASK-005). Multi-rank must drive these
    // from the granted command's rank, in step with dfi_cs_n.
    assign dfi_wrdata_cs_n_o = '0;
    assign dfi_rddata_cs_n_o = '0;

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
        // TASK-004: set EXPLICITLY. The plane's default was BL_WORDS, and a
        // parameter nobody sets is how that went unnoticed.
        .RD_EN_CYC       (RD_EN_CYC_CORE),
        // The read return has NO backpressure at the PHY (rddata_valid cannot
        // stall), so the aligner's tracking and the return CDC FIFO must cover
        // every read the ring can hold in flight: RD_RET_DEPTH reads x
        // BURST_WORDS DFI words each. Sized here, asserted in the aligner.
        .RD_MAX_OUTSTANDING(RD_RET_DEPTH),
        .RD_FIFO_DEPTH   (RD_RET_DEPTH * BURST_WORDS),
        // Write data is STAGED for CMD_DELAY cycles before its command arrives
        // (that is the point), so the wrdata CDC must hold CMD_DELAY/BURST_WORDS
        // + 2 bursts without stalling the CAM drain -- or the lag comes back.
        .WD_FIFO_DEPTH   (32),
        .CMD_HISTORY_EN  (CMD_HISTORY_EN),
        .HIST_T_RFC      (HIST_T_RFC_CORE),
        .HIST_T_RTW      (HIST_T_RTW_CORE),
        .HIST_T_WTR      (HIST_T_WTR_CORE)
    ) u_dfi_plane (
        .ctl_clk            (aclk),
        .ctl_rstn           (w_aresetn),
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
        .rd_ret_busy_o      (),   // scoria builds no FAST_RD_RELEASE
        .rd_beat_lost_o     (),
        .dfi_clk            (dfi_clk),
        .dfi_rstn           (w_aresetn_dfi),
        .memtype_i          (memtype_i),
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
        .dfi_odt_o          (dfi_odt_o),
        .dfi_wrdata_o       (dfi_wrdata_o),
        .dfi_wrdata_en_o    (dfi_wrdata_en_o),
        .dfi_wrdata_mask_o  (dfi_wrdata_mask_o),
        .dfi_rddata_en_o    (dfi_rddata_en_o),
        .dfi_rddata_i       (dfi_rddata_i),
        .dfi_rddata_valid_i (dfi_rddata_valid_i),
        .dfi_init_start_o   (dfi_init_start_o),
        .dfi_init_complete_i(dfi_init_complete_i),
        // write leveling: ctl_clk side from the scheduler, dfi_clk side to the pins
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

endmodule : scoria_core

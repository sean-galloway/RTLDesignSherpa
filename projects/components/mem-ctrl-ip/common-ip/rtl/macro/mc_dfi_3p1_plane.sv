// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2024-2026 sean galloway
//
// RTL Design Sherpa - Industry-Standard RTL Design and Verification
// https://github.com/sean-galloway/RTLDesignSherpa
//
// Module: mc_dfi_3p1_plane
// Purpose: Common DFI 3.1 plane. Holds the single controller<->PHY crossing
//          (mc_dfi_cdc, async gaxi FIFOs only) and the dfi_clk-domain command
//          path + write serializer + read aligner. Presents the controller-clock
//          command/wrdata/rddata streams on one side and the DFI 3.1 pin bus on
//          the other.
//
//   ctl_clk : cmd (from scheduler), wrdata (from wr CAM), rddata (to rd CAM),
//             init_start/init_complete
//   dfi_clk : DFI command bus, dfi_wrdata/en/mask, dfi_rddata/en/valid,
//             dfi_init_start/complete
//
// Internal datapath unit = the DFI word (dfi_wrdata width, all DFI_RATE phases).
// One FIFO word = one DFI cycle => bubble-free.
//
//          Extracted from scoria_dfi_plane during Phase 2 common-plane reorg
//          (2026-10-10). Authority: JEDEC DFI 3.1 specification plus the
//          simplified study notes in
//          projects/components/mem-ctrl-ip/research-ip/scoria-ddr3-lpddr3/docs/simplified_dfi_3_1/.
//
// Documentation: docs/uarch/PUMICE_DFI_PLANE_UARCH.md
`timescale 1ns / 1ps

`include "reset_defs.svh"

module mc_dfi_3p1_plane
    import mc_common_pkg::*;   // Vivado: pkg export of the family symbols is not honored; import explicitly
#(
    parameter int NUM_RANKS      = 1,
    parameter int NUM_CS         = NUM_RANKS,
    parameter int NUM_BANKS      = 8,
    parameter int ROW_WIDTH      = 14,
    parameter int COL_WIDTH      = 10,
    parameter int DFI_RATE       = 2,
    parameter int DRAM_BEAT_WIDTH = 64,
    parameter int DFI_BEATS_PER_BURST             = 8,     // DRAM beats per burst (BL_PUMICE)
    // Sub-DFI-word burst framing (task #146). N_SUBCMD DRAM column commands are
    // issued per DFI word when a burst is smaller than one DFI word (gear 1:4 +
    // x16 BL4 => N_SUBCMD=2); SUB_COL_STRIDE (device-word col units) separates
    // them. BURST_WORDS = DFI words captured/driven per burst-group (clamps to 1
    // in the sub-word regime). Defaults => N_SUBCMD=1 => legacy (bit-identical).
    parameter int N_SUBCMD       = 1,
    parameter int SUB_COL_STRIDE = 1,
    // Compile MAX DFI-phase stride between packed sub-bursts (= BL_PUMICE).
    parameter int SUB_PHASE_STRIDE = (N_SUBCMD > 1) ? (DFI_RATE / N_SUBCMD) : 1,
    parameter int SUBW_MAX       = $clog2(N_SUBCMD + 1),
    parameter int BURST_WORDS    = (DFI_BEATS_PER_BURST >= DFI_RATE) ? (DFI_BEATS_PER_BURST / DFI_RATE) : 1,
    parameter int CMD_FIFO_DEPTH = 8,
    parameter int WD_FIFO_DEPTH  = 16,
    // Read-return FIFO. dfi_rddata_valid is FIRE-AND-FORGET (no PHY
    // backpressure), so this FIFO must cover the WHOLE read-admission
    // domain or beats are silently lost when it fills: total in-flight
    // read beats anywhere <= rd-CAM depth x BL_WORDS (8 x 4 = 32 at the
    // default build). Depth 16 dropped beats under a paced-but-adjacent
    // burst schedule (found by test_pumice_core_sched_order: the aligner
    // forwarded a beat into a full FIFO and the AR-order drain wedged
    // behind the short burst forever).
    parameter int RD_FIFO_DEPTH  = 32,
    parameter int N_FLOP_CROSS   = 2,
    // Async-FIFO pointer encoding, forwarded to mc_dfi_cdc: 0 = Gray
    // (power-of-2 depths only), 1 = Johnson (any depth, DEPTH-bit pointers).
    // Gray by default -- Johnson is opt-in.
    parameter int USE_JOHNSON    = 0,
    parameter bit DFI_CDC_EN     = 1'b1, // 0 = ctl_clk and dfi_clk are one clock: synchronous FIFOs in mc_dfi_cdc, no crossing
    // mc_dfi_cdc CMD_FALLTHRU (same-clock form only): a command that finds the
    // cmd FIFO empty skips it (as mc_dfi_2p1_plane). 0 = bit-identical.
    parameter bit CMD_FALLTHRU   = 1'b0,

    // ---- derived DFI geometry ----
    parameter int DFI_DATA_WIDTH = DRAM_BEAT_WIDTH * DFI_RATE,
    parameter int DFI_STRB_WIDTH = DFI_DATA_WIDTH / 8,
    parameter int DFI_EN_WIDTH   = DFI_RATE,
    parameter int DFI_VALID_WIDTH = DFI_RATE,
    parameter int DFI_ADDR_WIDTH = ROW_WIDTH,
    parameter int DFI_BANK_WIDTH = $clog2(NUM_BANKS),
    parameter int DFI_CTRL_WIDTH = 1,
    parameter int DFI_CS_WIDTH   = NUM_RANKS,
    parameter int DFI_ADDR_BUS_W = DFI_ADDR_WIDTH * DFI_RATE,
    parameter int DFI_BANK_BUS_W = DFI_BANK_WIDTH * DFI_RATE,
    parameter int DFI_CTRL_BUS_W = DFI_CTRL_WIDTH * DFI_RATE,
    parameter int DFI_CS_BUS_W   = DFI_CS_WIDTH * DFI_RATE,
    parameter int RKW = (NUM_RANKS > 1) ? $clog2(NUM_RANKS) : 1,
    parameter int BKW = $clog2(NUM_BANKS),
    parameter int PHW = (DFI_RATE > 1) ? $clog2(DFI_RATE) : 1,
    // DFI words captured/driven per burst-group. Clamped to >=1 so the
    // sub-DFI-word regime (DFI_BEATS_PER_BURST/DFI_RATE < 1) frames exactly one DFI word.
    // DFI-wire command-history scoreboard (sim only, off by default). Passed
    // straight through to mc_dfi_3p1_cmd_path; see the note there for why a
    // second instance is needed when the scheduler already has one.
    parameter int CMD_HISTORY_EN = 0,
    parameter int HIST_T_RCD     = 0,
    parameter int HIST_T_RP      = 0,
    parameter int HIST_T_RAS     = 0,
    parameter int HIST_T_RFC     = 0,
    parameter int HIST_T_WTR     = 0,
    parameter int HIST_T_RTW     = 0,
    parameter int BL_WORDS = BURST_WORDS,
    // Read aligner outstanding-read tracking depth (exposed). Size >= the read
    // CAM depth so op_ready never deasserts in steady state; the valid/ready
    // handshake to command issue is the just-in-case backpressure.
    parameter int RD_MAX_OUTSTANDING = 16,
    // rddata_en window width = DQ-bus occupancy of one read, in DFI cycles.
    //
    // scoria_core SETS THIS EXPLICITLY (RD_EN_CYC_CORE = ceil(DRAM_BL /
    // DFI_RATE), the true occupancy). The BL_WORDS default is kept only so a
    // bare instantiation of this plane elaborates; it is WRONG whenever
    // DRAM_BEAT_WIDTH > DRAM_DEVICE_WIDTH, because BL_WORDS counts beats of
    // the wider DRAM beat and halves. Do not rely on the default -- that is
    // what TASK-004 was.
    parameter int RD_EN_CYC = BL_WORDS,
    // DUAL_ISSUE (gabbro TASK-001): the command word carries the scheduler's
    // row lane and the row phase, {row_phase, act, pre, bank, row}, above the
    // main command; mc_dfi_3p1_cmd_path drives the lane and places every row
    // command on that phase. 0 = single issue, bit-identical (scoria_core).
    parameter bit DUAL_ISSUE = 1'b0,
    // FIFO payloads
    parameter int CMD_DW = $bits(dram_op_e) + RKW + BKW + ROW_WIDTH + COL_WIDTH + 1
                         + (DUAL_ISSUE ? (PHW + 2 + BKW + ROW_WIDTH) : 0),
    parameter int WD_DW  = 1 + DFI_STRB_WIDTH + DFI_DATA_WIDTH,   // {last,strb,data}
    parameter int RD_DW  = 1 + 2 + DFI_DATA_WIDTH                 // {last,resp,data}
) (
    //=========================================================================
    // Controller domain (ctl_clk)
    //=========================================================================
    input  logic                       ctl_clk,
    input  logic                       ctl_rstn,

    // cmd in (from scheduler cmd stream)
    input  logic                       cmd_valid_i,
    output logic                       cmd_ready_o,
    input  logic [CMD_DW-1:0]          cmd_data_i,
    // wrdata in (from wr CAM drain; DFI-word granular {last,strb,data})
    input  logic                       wd_valid_i,
    output logic                       wd_ready_o,
    input  logic [WD_DW-1:0]           wd_data_i,
    // rddata out (to rd CAM dfi_ret; {last,resp,data})
    output logic                       rd_valid_o,
    input  logic                       rd_ready_i,
    output logic [RD_DW-1:0]           rd_data_o,
    // init handshake (controller side)
    input  logic                       init_start_i,
    output logic                       init_complete_o,
    // read-return busy to the scheduler (FAST_RD_RELEASE), and the aligner's
    // lost-beat pulse on ctl_clk (mc_monlite MC_EV_RD_BEAT_LOST) -- as
    // mc_dfi_2p1_plane (gabbro TASK-001)
    output logic                       rd_ret_busy_o,
    output logic                       rd_beat_lost_o,

    //=========================================================================
    // PHY DFI domain (dfi_clk)
    //=========================================================================
    input  logic                       dfi_clk,
    input  logic                       dfi_rstn,
    input  memtype_e                   memtype_i,
    input  logic [PHW-1:0]             rd_phase_i,
    input  logic [PHW-1:0]             wr_phase_i,
    input  logic [7:0]                 t_phy_wrlat_i,
    input  logic [7:0]                 t_rddata_en_i,
    // Direction turnaround for the DFI-side column pacer (pumice BUG-017 (was PUMICE-042)).
    // Active DFI gear = log2(active DFI rate). DFI_RATE is the compile-time MAX
    // rate that sizes every bus; gear_i selects how many of those phases are
    // active. active_rate = 1 << gear_i. At gear_i = log2(DFI_RATE) (board /
    // default) the mask is all-ones and the DFI en outputs are UNCHANGED.
    input  logic [1:0]                 gear_i,
    // Runtime sub-DFI-word framing (from the bl+gear CSRs; <= compile MAX).
    // n_subcmd_i = active DRAM commands per DFI word; sub_col_stride_i = active
    // device-word column stride; sub_phase_stride_i = active DFI-phase stride
    // (= active bl_pumice) between the packed sub-bursts. Board/default => MAX.
    input  logic [SUBW_MAX-1:0]        n_subcmd_i,
    input  logic [COL_WIDTH-1:0]       sub_col_stride_i,
    input  logic [PHW-1:0]             sub_phase_stride_i,

    // DFI command bus
    output logic [DFI_ADDR_BUS_W-1:0]  dfi_address_o,
    output logic [DFI_BANK_BUS_W-1:0]  dfi_bank_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_cas_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_ras_n_o,
    output logic [DFI_CTRL_BUS_W-1:0]  dfi_we_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_cs_n_o,
    output logic [DFI_CS_BUS_W-1:0]    dfi_odt_o,
    // DFI write data
    output logic [DFI_DATA_WIDTH-1:0]  dfi_wrdata_o,
    output logic [DFI_EN_WIDTH-1:0]    dfi_wrdata_en_o,
    output logic [DFI_STRB_WIDTH-1:0]  dfi_wrdata_mask_o,
    // DFI read data
    output logic [DFI_EN_WIDTH-1:0]    dfi_rddata_en_o,
    input  logic [DFI_DATA_WIDTH-1:0]  dfi_rddata_i,
    input  logic [DFI_VALID_WIDTH-1:0] dfi_rddata_valid_i,
    // DFI init handshake (to/from PHY)
    output logic                       dfi_init_start_o,
    input  logic                       dfi_init_complete_i,

    // ---- DDR3 write-leveling handshake (DFI v3.1, per CS) ----
    // It crosses HERE, with the command path, because this module owns the one
    // ctl_clk/dfi_clk boundary in the design. mc_xddr3_wrlvl_ifc runs on ctl_clk
    // and the PHY samples these pins on dfi_clk; wiring them from the scheduler
    // straight to the top's pin bus would have been an UNSYNCHRONIZED crossing,
    // and no lint pass reports that -- it reports nothing at all.
    //
    // The two directions need different primitives. The request/mode/ack/result
    // signals are slow levels, so a flop chain is enough. wl_strobe_i is a
    // ONE-CYCLE pulse and a flop chain would either duplicate or swallow it
    // depending on the clock ratio, so it goes through sync_pulse's toggle
    // handshake instead.
    input  logic [NUM_CS-1:0]          wl_req_cs_n_i,    // ctl_clk, level
    input  logic [NUM_CS-1:0]          wl_wrlvl_cs_n_i,  // ctl_clk, level
    input  logic                       wl_strobe_i,      // ctl_clk, 1-cycle pulse
    output logic [NUM_CS-1:0]          wl_ack_cs_n_o,    // ctl_clk, level
    output logic                       wl_prime_dq_o,    // ctl_clk, level

    output logic [NUM_CS-1:0]          dfi_phylvl_req_cs_n_o,
    input  logic [NUM_CS-1:0]          dfi_phylvl_ack_cs_n_i,
    output logic [NUM_CS-1:0]          dfi_phy_wrlvl_cs_n_o,
    output logic                       dfi_wrlvl_strobe_o,
    input  logic                       dfi_prime_dq_i
);

    // ---- CDC dfi-side nets ----
    logic               pcmd_valid, pcmd_ready;  logic [CMD_DW-1:0] pcmd_data;
    logic               pwd_valid,  pwd_ready;   logic [WD_DW-1:0]  pwd_data;
    logic               prd_valid,  prd_ready;   logic [RD_DW-1:0]  prd_data;
    logic               pinit_start;

    // ---- fire strobes ----
    logic               w_wr_fire, w_rd_fire, w_rd_op_ready;
    logic               w_wr_staged, w_wr_accept;
    logic [RKW-1:0]     w_fire_rank;

    // ---- active-gear phase mask ------------------------------------------
    // active_rate = 1 << gear_i (number of low DFI phases that are active).
    // Sized to hold DFI_RATE. When active_rate == DFI_RATE (gear_i =
    // log2(DFI_RATE), the board/default), w_phase_active is all-ones and the
    // en outputs below are bit-identical to the un-masked fub outputs.
    localparam int RATEW = $clog2(DFI_RATE) + 1;
    logic [RATEW-1:0]        w_active_rate;
    assign w_active_rate = (RATEW'(1) << gear_i);

    logic [DFI_EN_WIDTH-1:0] w_phase_active;
    always_comb begin
        for (int p = 0; p < DFI_EN_WIDTH; p++)
            w_phase_active[p] = (RATEW'(p) < w_active_rate);
    end

    // fub-driven (un-masked) DFI en; gated to the active phases at the output.
    logic [DFI_EN_WIDTH-1:0] w_dfi_wrdata_en, w_dfi_rddata_en;
    assign dfi_wrdata_en_o = w_dfi_wrdata_en & w_phase_active;
    assign dfi_rddata_en_o = w_dfi_rddata_en & w_phase_active;

    // ---- unpack wrdata / pack rddata ----
    logic                      w_wd_last;
    logic [DFI_STRB_WIDTH-1:0] w_wd_strb;
    logic [DFI_DATA_WIDTH-1:0] w_wd_data;
    assign {w_wd_last, w_wd_strb, w_wd_data} = pwd_data;

    logic                      w_rd_last;
    logic [1:0]                w_rd_resp;
    logic [DFI_DATA_WIDTH-1:0] w_rd_data;
    assign prd_data = {w_rd_last, w_rd_resp, w_rd_data};

    // ======================================================================
    // Single CDC (async gaxi FIFOs only)
    // ======================================================================
    mc_dfi_cdc #(
        .CMD_DW      (CMD_DW),
        .WD_DW       (WD_DW),
        .RD_DW       (RD_DW),
        .CMD_DEPTH   (CMD_FIFO_DEPTH),
        .WD_DEPTH    (WD_FIFO_DEPTH),
        .RD_DEPTH    (RD_FIFO_DEPTH),
        .N_FLOP_CROSS(N_FLOP_CROSS),
        .USE_JOHNSON (USE_JOHNSON),
        .DFI_CDC_EN  (DFI_CDC_EN),
        .CMD_FALLTHRU(CMD_FALLTHRU)
    ) u_cdc (
        .ctl_clk         (ctl_clk),
        .ctl_rstn        (ctl_rstn),
        .cmd_valid_i     (cmd_valid_i),
        .cmd_ready_o     (cmd_ready_o),
        .cmd_data_i      (cmd_data_i),
        .wd_valid_i      (wd_valid_i),
        .wd_ready_o      (wd_ready_o),
        .wd_data_i       (wd_data_i),
        .wd_last_i       (wd_data_i[WD_DW-1]),   // {last, strb, data}: last is the MSB
        .init_start_i    (init_start_i),
        .rd_valid_o      (rd_valid_o),
        .rd_ready_i      (rd_ready_i),
        .rd_data_o       (rd_data_o),
        .init_complete_o (init_complete_o),
        .dfi_clk         (dfi_clk),
        .dfi_rstn        (dfi_rstn),
        .pcmd_valid_o    (pcmd_valid),
        .pcmd_ready_i    (pcmd_ready),
        .pcmd_data_o     (pcmd_data),
        .pwd_valid_o     (pwd_valid),
        .pwd_ready_i     (pwd_ready),
        .pwd_data_o      (pwd_data),
        .pwr_staged_valid_o(w_wr_staged),
        .pwr_staged_pop_i(w_wr_accept),
        .pinit_start_o   (pinit_start),
        .prd_valid_i     (prd_valid),
        .prd_ready_o     (prd_ready),
        .prd_data_i      (prd_data),
        .pinit_complete_i(dfi_init_complete_i)
    );

    assign dfi_init_start_o = pinit_start;

    // ======================================================================
    // Command path (dfi_clk): cmd FIFO -> DFI command bus + fire strobes
    // ======================================================================
    mc_dfi_3p1_cmd_path #(
        .NUM_RANKS       (NUM_RANKS),
        .NUM_BANKS       (NUM_BANKS),
        .ROW_WIDTH       (ROW_WIDTH),
        .COL_WIDTH       (COL_WIDTH),
        .DFI_RATE        (DFI_RATE),
        .N_SUBCMD        (N_SUBCMD),
        .SUB_COL_STRIDE  (SUB_COL_STRIDE),
        .SUB_PHASE_STRIDE(SUB_PHASE_STRIDE),
        .DFI_ADDR_WIDTH  (DFI_ADDR_WIDTH),
        .DFI_BANK_WIDTH  (DFI_BANK_WIDTH),
        .DFI_CTRL_WIDTH  (DFI_CTRL_WIDTH),
        .DFI_CS_WIDTH    (DFI_CS_WIDTH),
        .CMD_HISTORY_EN  (CMD_HISTORY_EN),
        .HIST_T_RCD      (HIST_T_RCD),
        .HIST_T_RP       (HIST_T_RP),
        .HIST_T_RAS      (HIST_T_RAS),
        .HIST_T_RFC      (HIST_T_RFC),
        .HIST_T_WTR      (HIST_T_WTR),
        .HIST_T_RTW      (HIST_T_RTW),
        .DUAL_ISSUE      (DUAL_ISSUE)
    ) u_cmd (
        .dfi_clk           (dfi_clk),
        .dfi_rstn          (dfi_rstn),
        .memtype_i         (memtype_i),
        .rd_phase_i        (rd_phase_i),
        .wr_phase_i        (wr_phase_i),
        .n_subcmd_i        (n_subcmd_i),
        .sub_col_stride_i  (sub_col_stride_i),
        .sub_phase_stride_i(sub_phase_stride_i),
        .cmd_valid_i       (pcmd_valid),
        .cmd_ready_o       (pcmd_ready),
        .cmd_data_i        (pcmd_data),
        .dfi_address_o     (dfi_address_o),
        .dfi_bank_o        (dfi_bank_o),
        .dfi_cas_n_o       (dfi_cas_n_o),
        .dfi_ras_n_o       (dfi_ras_n_o),
        .dfi_we_n_o        (dfi_we_n_o),
        .dfi_cs_n_o        (dfi_cs_n_o),
        .dfi_odt_o         (dfi_odt_o),
        .wr_fire_o         (w_wr_fire),
        .rd_fire_o         (w_rd_fire),
        .fire_rank_o       (w_fire_rank),
        .rd_op_ready_i     (w_rd_op_ready),
        .wr_op_ready_i     (w_wr_staged),
        .wr_accept_o       (w_wr_accept)
    );

    // ======================================================================
    // Write serializer (dfi_clk): wrdata FIFO -> dfi_wrdata at t_phy_wrlat
    // ======================================================================
    mc_dfi_wr_serializer #(
        .DFI_DATA_WIDTH(DFI_DATA_WIDTH),
        .DFI_RATE      (DFI_RATE)
    ) u_wr (
        .dfi_clk          (dfi_clk),
        .dfi_rstn         (dfi_rstn),
        .t_phy_wrlat_i    (t_phy_wrlat_i),
        .wr_fire_i        (w_wr_fire),
        .wd_valid_i       (pwd_valid),
        .wd_ready_o       (pwd_ready),
        .wd_data_i        (w_wd_data),
        .wd_strb_i        (w_wd_strb),
        .wd_last_i        (w_wd_last),
        .db_wr_dbi_en_i   (1'b0),
        .wd_dbi_i         ('0),
        .dfi_wrdata_o     (dfi_wrdata_o),
        .dfi_wrdata_en_o  (w_dfi_wrdata_en),
        .dfi_wrdata_mask_o(dfi_wrdata_mask_o)
    );

    // ======================================================================
    // Read aligner (dfi_clk): dfi_rddata -> rddata FIFO at t_rddata_en
    // ======================================================================
    logic w_rd_beat_lost;
    mc_dfi_rd_aligner #(
        .DFI_DATA_WIDTH (DFI_DATA_WIDTH),
        .DFI_RATE       (DFI_RATE),
        .DFI_VALID_WIDTH(DFI_VALID_WIDTH),
        .BL_WORDS       (BL_WORDS),
        .EN_CYC         (RD_EN_CYC),
        .MAX_OUTSTANDING(RD_MAX_OUTSTANDING),
        .HAS_CAL_CAPTURE(0),
        .HAS_DBI        (0)
    ) u_rd (
        .dfi_clk           (dfi_clk),
        .dfi_rstn          (dfi_rstn),
        .t_rddata_en_i     (t_rddata_en_i),
        .op_valid_i        (w_rd_fire),
        .op_ready_o        (w_rd_op_ready),
        .dfi_rddata_en_o   (w_dfi_rddata_en),
        .dfi_rddata_i      (dfi_rddata_i),
        .dfi_rddata_valid_i(dfi_rddata_valid_i),
        .rd_valid_o        (prd_valid),
        .rd_ready_i        (prd_ready),
        .rd_data_o         (w_rd_data),
        .rd_ret_busy_o     (rd_ret_busy_o),
        .rd_resp_o         (w_rd_resp),
        .rd_last_o         (w_rd_last),
        .rd_dbi_en_i       (1'b0),
        .dfi_rddata_dbi_i  ('0),
        .rd_dbi_o          (),
        .cal_expect_i      (1'b0),
        .cal_data_o        (),
        .cal_valid_o       (),
        .err_beat_lost_o     (w_rd_beat_lost)
    );

    // the aligner runs on dfi_clk: carry its loss pulse to ctl_clk
    generate if (DFI_CDC_EN) begin : g_lost_sync
        sync_pulse u_lost_sync (
            .i_src_clk   (dfi_clk),
            .i_src_rst_n (dfi_rstn),
            .i_pulse     (w_rd_beat_lost),
            .i_dst_clk   (ctl_clk),
            .i_dst_rst_n (ctl_rstn),
            .o_pulse     (rd_beat_lost_o)
        );
    end else begin : g_lost_same
        assign rd_beat_lost_o = w_rd_beat_lost;
    end endgenerate

    wire unused = &{1'b0, w_fire_rank, 1'b0};

    // ========================================================================
    // Write-leveling CDC
    // ========================================================================
    // Every level is synchronized in its ACTIVE-HIGH form and inverted at the
    // far side. glitch_free_n_dff_arn (under cdc_synchronizer) resets its chain
    // to zero, so feeding it an active-low _n signal directly would present
    // "asserted" for the first few destination cycles out of reset -- a
    // spurious leveling request into the PHY before the controller has asked
    // for anything.
    logic [NUM_CS-1:0] w_wl_req_h,   w_wl_req_h_sync;
    logic [NUM_CS-1:0] w_wl_mode_h,  w_wl_mode_h_sync;
    logic [NUM_CS-1:0] w_wl_ack_h,   w_wl_ack_h_sync;
    logic              w_wl_dq_sync;

    assign w_wl_req_h  = ~wl_req_cs_n_i;
    assign w_wl_mode_h = ~wl_wrlvl_cs_n_i;
    assign w_wl_ack_h  = ~dfi_phylvl_ack_cs_n_i;

    // ctl_clk -> dfi_clk
    cdc_synchronizer #(.WIDTH(NUM_CS), .FLOP_COUNT(3)) u_wl_req_sync (
        .clk      (dfi_clk),
        .rst_n    (dfi_rstn),
        .async_in (w_wl_req_h),
        .sync_out (w_wl_req_h_sync)
    );
    cdc_synchronizer #(.WIDTH(NUM_CS), .FLOP_COUNT(3)) u_wl_mode_sync (
        .clk      (dfi_clk),
        .rst_n    (dfi_rstn),
        .async_in (w_wl_mode_h),
        .sync_out (w_wl_mode_h_sync)
    );
    assign dfi_phylvl_req_cs_n_o = ~w_wl_req_h_sync;
    assign dfi_phy_wrlvl_cs_n_o  = ~w_wl_mode_h_sync;

    // dfi_clk -> ctl_clk. prime_dq is a data BIT, but it is a level that the
    // PHY holds steady from tWLO until the next strobe, so a flop chain is the
    // right primitive -- it is not a bus whose bits must agree on one cycle.
    cdc_synchronizer #(.WIDTH(NUM_CS), .FLOP_COUNT(3)) u_wl_ack_sync (
        .clk      (ctl_clk),
        .rst_n    (ctl_rstn),
        .async_in (w_wl_ack_h),
        .sync_out (w_wl_ack_h_sync)
    );
    cdc_synchronizer #(.WIDTH(1), .FLOP_COUNT(3)) u_wl_dq_sync (
        .clk      (ctl_clk),
        .rst_n    (ctl_rstn),
        .async_in (dfi_prime_dq_i),
        .sync_out (w_wl_dq_sync)
    );
    assign wl_ack_cs_n_o = ~w_wl_ack_h_sync;
    assign wl_prime_dq_o = w_wl_dq_sync;

    // The strobe: ONE ctl_clk pulse in, ONE dfi_clk pulse out. sync_pulse
    // crosses a toggle and edge-detects on the far side, which is what makes
    // the count survive the ratio. mc_xddr3_wrlvl_ifc then waits tWLO before
    // sampling, and tWLO is orders of magnitude longer than this crossing, so
    // the synchronizer latency does not eat into the result window.
    sync_pulse #(.SYNC_STAGES(3)) u_wl_strobe_sync (
        .i_src_clk   (ctl_clk),
        .i_src_rst_n (ctl_rstn),
        .i_pulse     (wl_strobe_i),
        .i_dst_clk   (dfi_clk),
        .i_dst_rst_n (dfi_rstn),
        .o_pulse     (dfi_wrlvl_strobe_o)
    );

endmodule : mc_dfi_3p1_plane

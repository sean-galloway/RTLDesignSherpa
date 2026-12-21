// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for jet_prime_control (yosys-compatible) -- SAFETY + COVER.
// Run with: sby jet_prime_control.sby
//
// Task 11 (jet MAS ch05/01) at the tiny geometry SETS=16 / WAYS=2 /
// LINE_BYTES=64 / BUS_WIDTH=64 / MSHR_COUNT=2 / VICTIM_DEPTH=2.  The tiny
// geometry is not a limitation for these properties: MSHR-full (2
// entries), WB-full (2 slots) and set oversubscription (2 claims in a
// 2-way set) are reachable exactly there.
//
// Composition: the DUT plus the REAL jet_prime_mshr / jet_prime_wb_buffer /
// jet_prime_rsp_seq leaf blocks (the control layer drives them over handshake
// pins; proving against the real files keeps the alloc/CAM/claim/snarf
// answers honest).  The tag arrays stay outside: the wrapper carries an
// abstract tag store (a 16x2 store, reset Invalid, applying every port-A
// write -- an exact model of l1_tag_array at this geometry).  The data
// arrays are free inputs: no property claims data values.  jet_prime_fill /
// l1_drain are plane integrations (jet_prime_coh_core), so the harness
// drives their handshake pins as free inputs under the documented engine
// contract (the assumption table below mirrors jet_prime_coh_core's
// fill-launch gate and the jet_prime_fill/l1_drain handshake rules).
//
// The snoop peer is modeled as a want line plus a presenting shim: the
// transport (l1_snoop_resp) accepts an AC only while sn_safe_o, so the
// shim presents exactly then -- the DUT's sn_req |-> sn_safe contract is
// structural here.  The peer holds want/addr/type until the grant (the
// ACVALID rule).
//
// Internal observability: the DUT flat is parameter-specialized (see the
// Makefile) and jet_prime_control.sby exposes 20 internal signals as DUT output
// ports (yosys has no hierarchical references and its bind statement
// never fires on any target -- the amber Task 13 toolchain finding), so
// expose + plain wiring is the mechanism.  Everything else the properties
// need comes from the real leaf outputs or the wrapper's own shadow
// models (driven by the leaf's own alloc/retire event taps, so the shadow
// is exactly the leaf's occupancy).
//
// Assumption inventory (environment obligations; each recorded):
//   - house reset protocol;
//   - A-fill-accept: the launch gate accepts a presented launch
//     combinationally when (and only when) no victim capture streams and
//     the cycle is not a dirty-victim alloc -- the exact jet_prime_coh_core
//     rule (jet_prime_fill's AR register and in-flight room never hold a
//     launch in this environment);
//   - A-fill-flight: several fills in flight (one read ID per entry, plus
//     the upgrade's slot); beats only for an entry in flight, after its
//     AR, in order 0..7; a data fill's done names its entry and class and
//     comes with or after its 8th beat, a CU's with none; completion in
//     any order; AR within 4 cycles of the accept, done within 24 (a fair
//     engine whose three slots share one beat stream);
//   - A-fill-pd: PassDirty at done only on an RNSD flight;
//   - A-drain: done only while a drain is outstanding, forced within 10
//     cycles of the start (a fair l1_drain);
//   - A-cdready: stalled at most 1 cycle (fair manager);
//   - A-snoop-transport: the peer holds want/addr/type until the grant
//     and presents only legal snoop types (0..5).
//
// The CPU frontend needs NO assumptions: the lookup stage is a
// combinational classify of the currently-presented request, so each
// presenting cycle is an independent request (stalled requests retry --
// the J6 story -- and nothing is latched before the accept).

// MSHR geometry: the default build runs MSHR_COUNT=2; -DMSHR3 runs the
// jet-prime BUG-013 L1 variant (jet_prime_control_m3.sby) at MSHR_COUNT=3,
// where a set can be full of claims while an entry is free.  The flat is
// specialized to match (formal/jet-prime/jet_prime_control_m3).
`ifdef MSHR3
`define F_MN  3
`define F_MIW 2
`define F_SW  3
`define F_RD  5
`define F_DONE_MAX 32
`else
`define F_MN  2
`define F_MIW 1
`define F_SW  2
`define F_RD  4
`define F_DONE_MAX 24
`endif

module formal_jet_prime_control (
    input  logic        clk,
    input  logic        rst_n,

    // CPU frontend (free environment)
    input  logic        lkup_valid,
    input  logic [31:0] lkup_addr,
    input  logic        lkup_we,
    input  logic [7:0]  lkup_be,

    // replacement engine (free: any victim way is legal -- the
    // claim-aware victim check (S4) is exactly what makes that safe)
    input  logic        repl_victim_way,

    // snoop peer (free want; the shim presents when the DUT is safe)
    input  logic        sn_want,
    input  logic [31:0] sn_addr,
    input  logic [2:0]  sn_type,
    input  logic        sn_cdready,

    // response frontend (free; the ring backpressures via tag_gnt)
    input  logic        rsp_ready,

    // fill engine (free with the launch-adapter contract, see header)
    input  logic        fill_accept,
    input  logic        fill_pass_dirty,
    input  logic        fill_beat_valid,
    input  logic [`F_MIW-1:0] fill_beat_idx,
    input  logic [2:0]  fill_beat_num,
    input  logic        fill_done,
    input  logic [`F_MIW-1:0] fill_done_idx,
    input  logic [1:0]  fill_done_cls,
    input  logic        fill_ar_done,
    input  logic [`F_MIW-1:0] fill_ar_done_idx,

    // drain engine (free, fair)
    input  logic        drain_done,

    // data-array read data (free; no property claims data values)
    input  logic [63:0] dat_a_rdata,
    input  logic [63:0] dat_b_rdata
);

    // ------------------------------------------------------------------
    // Geometry (the specialized flat is parameterless; these mirror it)
    // ------------------------------------------------------------------
    localparam SETS       = 16;
    localparam WAYS       = 2;
    localparam SET_W      = 4;
    localparam TAG_W      = 22;
    localparam TSW        = 25;
    localparam LINE_W     = 26;
    localparam FILL_BEATS = 8;
    localparam MN         = `F_MN;    // MSHR entries
    localparam MIW        = `F_MIW;   // MSHR index width
    localparam SW         = `F_SW;    // response seq width, $clog2(MN+2)
    localparam RD         = `F_RD;    // response ring depth, MN+2

    // MESI (l1_pkg) and jet class encodings (jet_prime_pkg)
    localparam [2:0] ST_I = 3'b000;
    localparam [2:0] ST_S = 3'b001;
    localparam [2:0] ST_E = 3'b010;
    localparam [2:0] ST_M = 3'b011;
    localparam [1:0] CLS_RNSD = 2'b00;
    localparam [1:0] CLS_RU   = 2'b01;
    localparam [1:0] CLS_CU   = 2'b10;
    // commit / snoop FSM encodings (jet_prime_control localparams)
    localparam [3:0] C_IDLE       = 4'd0;
    localparam [3:0] C_CU_INSTALL = 4'd7;
    localparam [1:0] SN_IDLE = 2'd0;
    localparam [1:0] SN_DATA = 2'd1;
    localparam [1:0] SRC_MSHR = 2'd2;
    localparam [1:0] SRC_WB   = 2'd1;
    // stall sub-reasons (jet_prime_control localparams)
    localparam [2:0] STALL_MSHR_FULL   = 3'd1;
    localparam [2:0] STALL_WB          = 3'd2;
    localparam [2:0] STALL_SET_OVERSUB = 3'd3;
    localparam [2:0] STALL_XCLASS      = 3'd4;
    localparam [2:0] STALL_TAG_FULL    = 3'd5;
    localparam [2:0] STALL_COMMIT      = 3'd6;
    // PF_GUARD mask: keeps {WasUnique, IsShared}, clears PassDirty/DT
    localparam [4:0] CRRESP_NO_DT = 5'b11000;

    // ------------------------------------------------------------------
    // DUT outputs
    // ------------------------------------------------------------------
    logic        dut_init_busy;
    logic        dut_lkup_ready;
    logic        dut_lkup_hit;
    logic        dut_lkup_merge;
    logic        dut_lkup_miss_alloc;
    logic        dut_lkup_upgrade;
    logic        dut_lkup_stall;
    logic [2:0]  dut_stall_reason;
    logic        dut_wr_yield;
    logic        dut_cap_busy;
    logic [3:0]  dut_cap_set;      // the capture's (set, way): the engine's beat hold key
    logic        dut_cap_way;
    logic        dut_tag_req;
    logic        dut_cpl_valid;
    logic [SW-1:0] dut_cpl_tag;
    logic [63:0] dut_cpl_data;
    logic [3:0]  dut_tag_a_set;
    logic        dut_tag_a_wr_en;
    logic [1:0]  dut_tag_a_wr_way;
    logic [3:0]  dut_tag_a_wr_set;
    logic [24:0] dut_tag_a_wr_ts;
    logic        dut_tag_b_req;
    logic [3:0]  dut_tag_b_set;
    logic        dut_mshr_alloc;
    logic [25:0] dut_alloc_line;
    logic [3:0]  dut_alloc_set;
    logic [1:0]  dut_alloc_cls;
    logic        dut_alloc_install;
    logic        dut_alloc_vway;
    logic        dut_alloc_wb_slot;
    logic        dut_alloc_wb_valid;
    logic [SW-1:0] dut_alloc_seq;
    logic [25:0] dut_lkup_line;
    logic [MIW-1:0] dut_cpl_idx;
    logic        dut_mshr_merge;
    logic [MIW-1:0] dut_mshr_merge_idx;
    logic [SW-1:0] dut_mshr_merge_seq;
    logic        dut_mshr_beat;
    logic [MIW-1:0] dut_mshr_beat_idx;
    logic [2:0]  dut_mshr_beat_num;
    logic        dut_mshr_retire;
    logic [MIW-1:0] dut_mshr_retire_idx;
    logic        dut_wb_cap;
    logic [25:0] dut_wb_cap_line;
    logic        dut_wb_cap_beat;
    logic [63:0] dut_wb_cap_beat_data;
    logic [25:0] dut_wb_sn_line;
    logic [1:0]  dut_wb_sn_eff;
    logic        dut_drain_start;
    logic [25:0] dut_mshr_sn_line;
    logic        dut_mshr_sn_eff;
    logic [MIW-1:0] dut_mshr_sn_eff_idx;
    logic [1:0]  dut_mshr_sn_eff_value;
    logic        dut_sn_ready;
    logic        dut_sn_safe;
    logic [4:0]  dut_sn_crresp;
    logic [63:0] dut_sn_cddata;
    logic        dut_sn_cdlast;
    logic        dut_sn_cdvalid;
    logic        dut_fill_start;
    logic [31:0] dut_fill_addr;
    logic [1:0]  dut_fill_cls;
    logic [MIW-1:0] dut_fill_idx;
    logic [3:0]  dut_fill_set;
    logic        dut_fill_way;
    logic        dut_cmt_busy;
    logic        dut_ctrl_error;

    // exposed internals (jet_prime_control.sby `expose`; see the header note)
    logic [3:0]  obs_cmt_state;
    logic [1:0]  obs_sn_state;
    logic [1:0]  obs_sn_src;
    logic        obs_sn_allb;
    logic        obs_upgr_valid;
    logic [25:0] obs_upgr_line;
    logic [3:0]  obs_upgr_set;
    logic        obs_upgr_way;
    logic        obs_upgr_killed;
    logic        obs_fill_pend;
    logic [MIW-1:0] obs_fill_idx;
    logic [MN-1:0] obs_ar_done;
    logic [MN-1:0] obs_claim_vld;
    logic [2:0]  obs_fq_cnt;
    logic        obs_src_wb;
    logic        obs_src_mshr;
    logic        obs_src_array;
    logic [2:0]  obs_sn_ref;
    logic        obs_sn_deliver;
    logic        obs_mshr_pre_ar;
    logic [SW-1:0] obs_upgr_seq;
    logic        obs_upgr_replay;
    logic [2:0]  obs_upgr_beat;
    logic [7:0]  obs_upgr_be;
    logic [63:0] obs_upgr_wdata;
    logic        obs_lk_valid;          // jet BUG-013 L1 (the classify occupant)
    logic [3:0]  obs_lk_set;
    logic        obs_victim_claimed;
    logic        obs_upgr_victim_block;
    logic        dut_dat_wr_en;
    logic [1:0]  dut_dat_wr_way;
    logic [6:0]  dut_dat_wr_addr;
    logic [63:0] dut_dat_wr_wdata;
    logic [7:0]  dut_dat_wr_be;

    // ------------------------------------------------------------------
    // Leaf wiring
    // ------------------------------------------------------------------
    logic        mshr_alloc_gnt;
    logic [MIW-1:0] mshr_alloc_idx;
    logic        mshr_full;
    logic        mshr_set_full;
    logic        mshr_lkup_reg_match;
    logic [MIW-1:0] mshr_lkup_reg_match_idx;
    logic [1:0]  mshr_lkup_reg_match_cls;
    logic        mshr_sn_match;
    logic [MIW-1:0] mshr_sn_match_idx;
    logic [7:0]  mshr_sn_beats;
    logic        mshr_sn_install;
    logic [25:0] mshr_cpl_line;
    logic [1:0]  mshr_cpl_pend_eff;
    logic [MN*SW-1:0] mshr_cpl_merge_seqs;
    logic [MIW:0] mshr_cpl_merge_count;
    logic        mshr_ev_alloc;    // leaf event taps: the TRUE alloc/retire
    logic        mshr_ev_retire;
    logic [MIW-1:0] mshr_ev_retire_idx;

    logic        wb_cap_gnt;
    logic [31:0] wb_drain_addr;
    logic        wb_cap_slot;
    logic        wb_full;
    logic        wb_drain_valid;
    logic        wb_sn_hit;
    logic        wb_sn_passed;
    logic        wb_sn_head;
    logic        wb_sn_match_idx;
    logic        wb_sn_lock;
    logic        wb_sn_rd_slot;
    logic [2:0]  wb_sn_rd_beat;
    logic [63:0] wb_sn_rd_data;
    logic        wb_sn_bresp_cycle;

    logic        seq_tag_gnt;
    logic [SW-1:0] seq_tag;

    // ------------------------------------------------------------------
    // Abstract tag-array model (exact at 16x2): reset to Invalid (the D-3
    // init walk writes {0, I} everywhere, a no-op on the model), every
    // port-A write applied, both ports read combinationally.
    // ------------------------------------------------------------------
    reg [24:0] tag_model [0:31];
    integer mi;
    always @(posedge clk) begin
        if (!rst_n) begin
            for (mi = 0; mi < 32; mi = mi + 1)
                tag_model[mi] <= 25'd0;   // {tag 0, STATE_I}
        end else if (dut_tag_a_wr_en) begin
            if (dut_tag_a_wr_way[0])
                tag_model[dut_tag_a_wr_set] <= dut_tag_a_wr_ts;
            if (dut_tag_a_wr_way[1])
                tag_model[16 + dut_tag_a_wr_set] <= dut_tag_a_wr_ts;
        end
    end

    wire [1:0][24:0] w_tag_a_ts;
    wire [1:0][24:0] w_tag_b_ts;
    assign w_tag_a_ts[0] = tag_model[dut_tag_a_set];
    assign w_tag_a_ts[1] = tag_model[16 + dut_tag_a_set];
    assign w_tag_b_ts[0] = tag_model[dut_tag_b_set];
    assign w_tag_b_ts[1] = tag_model[16 + dut_tag_b_set];

    // ------------------------------------------------------------------
    // Snoop transport shim: present exactly while the DUT is safe (the
    // l1_snoop_resp accept-only-while-safe contract, structural here).
    // ------------------------------------------------------------------
    wire w_sn_req = sn_want & dut_sn_safe;
    wire w_sn_gnt = w_sn_req & dut_sn_ready;

    // ------------------------------------------------------------------
    // DUT
    // ------------------------------------------------------------------
    jet_prime_control dut (
        .clk                     (clk),
        .rst_n                   (rst_n),
        .init_busy_o             (dut_init_busy),
        .lkup_valid_i            (lkup_valid),
        .lkup_addr_i             (lkup_addr),
        .lkup_we_i               (lkup_we),
        .lkup_be_i               (lkup_be),
        .lkup_wdata_i            (64'd0), // tied: no property claims data values
        .lkup_ready_o            (dut_lkup_ready),
        .lkup_hit_o              (dut_lkup_hit),
        .lkup_merge_o            (dut_lkup_merge),
        .lkup_miss_alloc_o       (dut_lkup_miss_alloc),
        .lkup_upgrade_o          (dut_lkup_upgrade),
        .lkup_stall_o            (dut_lkup_stall),
        .lkup_stall_reason_o     (dut_stall_reason),
        .lkup_wr_yield_o         (dut_wr_yield),
        .cap_busy_o              (dut_cap_busy),
        .cap_set_o               (dut_cap_set),
        .cap_way_o               (dut_cap_way),
        .tag_req_o               (dut_tag_req),
        .tag_gnt_i               (seq_tag_gnt),
        .tag_i                   (seq_tag),
        .cpl_valid_o             (dut_cpl_valid),
        .cpl_tag_o               (dut_cpl_tag),
        .cpl_data_o              (dut_cpl_data),
        .tag_a_set_o             (dut_tag_a_set),
        .tag_a_tag_state_i       (w_tag_a_ts),
        .tag_a_wr_en_o           (dut_tag_a_wr_en),
        .tag_a_wr_way_onehot_o   (dut_tag_a_wr_way),
        .tag_a_wr_set_o          (dut_tag_a_wr_set),
        .tag_a_wr_tag_state_o    (dut_tag_a_wr_ts),
        .dat_a_addr_o            (),
        .dat_a_way_o             (),
        .dat_a_rdata_i           (dat_a_rdata),
        .dat_a_wr_en_o           (dut_dat_wr_en),
        .dat_a_wr_way_onehot_o   (dut_dat_wr_way),
        .dat_a_wr_addr_o         (dut_dat_wr_addr),
        .dat_a_wr_wdata_o        (dut_dat_wr_wdata),
        .dat_a_wr_be_o           (dut_dat_wr_be),
        .dat_b_addr_o            (),
        .dat_b_way_o             (),
        .dat_b_rdata_i           (dat_b_rdata),
        .repl_req_o              (),
        .repl_set_o              (),
        .repl_victim_way_i       (repl_victim_way),
        .repl_hit_o              (),
        .repl_update_o           (),
        .repl_hit_way_o          (),
        .mshr_alloc_o            (dut_mshr_alloc),
        .mshr_alloc_line_o       (dut_alloc_line),
        .mshr_alloc_set_o        (dut_alloc_set),
        .mshr_alloc_cls_o        (dut_alloc_cls),
        .mshr_alloc_install_o    (dut_alloc_install),
        .mshr_alloc_victim_way_o (dut_alloc_vway),
        .mshr_alloc_wb_slot_o    (dut_alloc_wb_slot),
        .mshr_alloc_wb_valid_o   (dut_alloc_wb_valid),
        .mshr_alloc_seq_o        (dut_alloc_seq),
        .mshr_alloc_gnt_i        (mshr_alloc_gnt),
        .mshr_alloc_idx_i        (mshr_alloc_idx),
        .mshr_full_i             (mshr_full),
        .mshr_set_full_i         (mshr_set_full),
        .mshr_lkup_line_o        (dut_lkup_line),
        .mshr_lkup_reg_match_i   (mshr_lkup_reg_match),
        .mshr_lkup_reg_match_idx_i(mshr_lkup_reg_match_idx),
        .mshr_lkup_reg_match_cls_i(mshr_lkup_reg_match_cls),
        .mshr_cpl_idx_o          (dut_cpl_idx),
        .mshr_cpl_merge_count_i  (mshr_cpl_merge_count),
        .mshr_cpl_line_i         (mshr_cpl_line),
        .mshr_cpl_pend_eff_i     (mshr_cpl_pend_eff),
        .mshr_cpl_merge_seqs_i   (mshr_cpl_merge_seqs),
        .mshr_merge_o            (dut_mshr_merge),
        .mshr_merge_idx_o        (dut_mshr_merge_idx),
        .mshr_merge_seq_o        (dut_mshr_merge_seq),
        .mshr_beat_o             (dut_mshr_beat),
        .mshr_beat_idx_o         (dut_mshr_beat_idx),
        .mshr_beat_num_o         (dut_mshr_beat_num),
        .mshr_retire_o           (dut_mshr_retire),
        .mshr_retire_idx_o       (dut_mshr_retire_idx),
        .cu_done_o               (),
        .wb_cap_o                (dut_wb_cap),
        .wb_cap_line_o           (dut_wb_cap_line),
        .wb_cap_beat_o           (dut_wb_cap_beat),
        .wb_cap_beat_data_o      (dut_wb_cap_beat_data),
        .wb_cap_gnt_i            (wb_cap_gnt),
        .wb_cap_slot_i           (wb_cap_slot),
        .wb_full_i               (wb_full),
        .wb_sn_line_o            (dut_wb_sn_line),
        .wb_sn_hit_i             (wb_sn_hit),
        .wb_sn_passed_i          (wb_sn_passed),
        .wb_sn_head_i            (wb_sn_head),
        .wb_sn_eff_o             (dut_wb_sn_eff),
        .wb_sn_match_idx_i       (wb_sn_match_idx),
        .wb_sn_lock_o            (wb_sn_lock),
        .wb_sn_rd_slot_o         (wb_sn_rd_slot),
        .wb_sn_rd_beat_o         (wb_sn_rd_beat),
        .wb_sn_rd_data_i         (wb_sn_rd_data),
        .wb_sn_bresp_cycle_i     (wb_sn_bresp_cycle),
        .wb_drain_valid_i        (wb_drain_valid),
        .drain_start_o           (dut_drain_start),
        .drain_done_i            (drain_done),
        .tag_b_req_o             (dut_tag_b_req),
        .tag_b_set_o             (dut_tag_b_set),
        .tag_b_tag_state_i       (w_tag_b_ts),
        .mshr_sn_line_o          (dut_mshr_sn_line),
        .mshr_sn_match_i         (mshr_sn_match),
        .mshr_sn_match_idx_i     (mshr_sn_match_idx),
        .mshr_sn_beats_rcvd_i    (mshr_sn_beats),
        .mshr_sn_install_i       (mshr_sn_install),
        .mshr_sn_eff_o           (dut_mshr_sn_eff),
        .mshr_sn_eff_idx_o       (dut_mshr_sn_eff_idx),
        .mshr_sn_eff_value_o     (dut_mshr_sn_eff_value),
        .sn_req_i                (w_sn_req),
        .sn_want_i               (sn_want),
        .sn_addr_i               (sn_addr),
        .sn_type_i               (sn_type),
        .sn_ready_o              (dut_sn_ready),
        .sn_safe_o               (dut_sn_safe),
        .sn_crresp_o             (dut_sn_crresp),
        .sn_cddata_o             (dut_sn_cddata),
        .sn_cdlast_o             (dut_sn_cdlast),
        .sn_cdvalid_o            (dut_sn_cdvalid),
        .sn_cdready_i            (sn_cdready),
        .fill_start_o            (dut_fill_start),
        .fill_addr_o             (dut_fill_addr),
        .fill_cls_o              (dut_fill_cls),
        .fill_idx_o              (dut_fill_idx),
        .fill_set_o              (dut_fill_set),
        .fill_way_o              (dut_fill_way),
        .fill_accept_i           (fill_accept),
        .fill_beat_valid_i       (fill_beat_valid),
        .fill_beat_idx_i         (fill_beat_idx),
        .fill_beat_num_i         (fill_beat_num),
        .fill_done_i             (fill_done),
        .fill_done_idx_i         (fill_done_idx),
        .fill_done_cls_i         (fill_done_cls),
        .fill_cu_done_i          (fill_done && (fill_done_cls == CLS_CU)),   // the fill stage's contract
        .fill_pass_dirty_i       (fill_pass_dirty),
        .fill_ar_done_i          (fill_ar_done),
        .fill_ar_done_idx_i      (fill_ar_done_idx),
        .cmt_busy_o              (dut_cmt_busy),
        .ctrl_error_o            (dut_ctrl_error),
        .r_cmt_state             (obs_cmt_state),
        .r_sn_state              (obs_sn_state),
        .r_sn_src                (obs_sn_src),
        .r_sn_allb               (obs_sn_allb),
        .r_upgr_valid            (obs_upgr_valid),
        .r_upgr_line             (obs_upgr_line),
        .r_upgr_set              (obs_upgr_set),
        .r_upgr_way              (obs_upgr_way),
        .r_upgr_killed           (obs_upgr_killed),
        .r_fill_pend             (obs_fill_pend),
        .r_fill_idx              (obs_fill_idx),
        .r_ar_done               (obs_ar_done),
        .r_claim_vld             (obs_claim_vld),
        .r_fq_cnt                (obs_fq_cnt),
        .w_src_wb                (obs_src_wb),
        .w_src_mshr              (obs_src_mshr),
        .w_src_array             (obs_src_array),
        .w_sn_ref                (obs_sn_ref),
        .w_sn_deliver            (obs_sn_deliver),
        .w_mshr_pre_ar           (obs_mshr_pre_ar),
        .r_upgr_seq              (obs_upgr_seq),
        .r_upgr_replay           (obs_upgr_replay),
        .r_upgr_beat             (obs_upgr_beat),
        .r_upgr_be               (obs_upgr_be),
        .r_upgr_wdata            (obs_upgr_wdata),
        .r_lk_valid              (obs_lk_valid),
        .w_req_set               (obs_lk_set),
        .w_victim_claimed        (obs_victim_claimed),
        .w_upgr_victim_block     (obs_upgr_victim_block)
    );

    // ------------------------------------------------------------------
    // Real leaf blocks (the control layer's handshake partners)
    // ------------------------------------------------------------------
    jet_prime_mshr #(
        .MSHR_COUNT   (MN),
        .SETS         (SETS),
        .WAYS         (WAYS),
        .LINE_W       (LINE_W),
        .SEQ_W        (SW),
        .VICTIM_DEPTH (2)
    ) mshr (
        .clk                 (clk),
        .rst_n               (rst_n),
        .alloc_i             (dut_mshr_alloc),
        .alloc_line_i        (dut_alloc_line),
        .alloc_set_i         (dut_alloc_set),
        .alloc_cls_i         (dut_alloc_cls),
        .alloc_install_i     (dut_alloc_install),
        .alloc_victim_way_i  (dut_alloc_vway),
        .alloc_wb_slot_i     (dut_alloc_wb_slot),
        .alloc_wb_valid_i    (dut_alloc_wb_valid),
        .alloc_seq_i         (dut_alloc_seq),
        .alloc_gnt_o         (mshr_alloc_gnt),
        .alloc_idx_o         (mshr_alloc_idx),
        .full_o              (mshr_full),
        .set_full_o          (mshr_set_full),
        .lkup_line_i         (dut_lkup_line),
        .lkup_match_o        (),
        .lkup_reg_match_o    (mshr_lkup_reg_match),
        .lkup_reg_match_idx_o(mshr_lkup_reg_match_idx),
        .lkup_reg_match_cls_o(mshr_lkup_reg_match_cls),
        .lkup_match_idx_o    (),
        .lkup_match_cls_o    (),
        .sn_line_i           (dut_mshr_sn_line),
        .sn_match_o          (mshr_sn_match),
        .sn_match_idx_o      (mshr_sn_match_idx),
        .sn_beats_rcvd_o     (mshr_sn_beats),
        .sn_install_o        (mshr_sn_install),
        .merge_i             (dut_mshr_merge),
        .merge_idx_i         (dut_mshr_merge_idx),
        .merge_seq_i         (dut_mshr_merge_seq),
        .beat_i              (dut_mshr_beat),
        .beat_idx_i          (dut_mshr_beat_idx),
        .beat_num_i          (dut_mshr_beat_num),
        .sn_eff_i            (dut_mshr_sn_eff),
        .sn_eff_idx_i        (dut_mshr_sn_eff_idx),
        .sn_eff_value_i      (dut_mshr_sn_eff_value),
        .retire_i            (dut_mshr_retire),
        .retire_idx_i        (dut_mshr_retire_idx),
        .cpl_idx_i           (dut_cpl_idx),
        .cpl_line_o          (mshr_cpl_line),
        .cpl_install_o       (),
        .cpl_pend_eff_o      (mshr_cpl_pend_eff),
        .cpl_merge_seqs_o    (mshr_cpl_merge_seqs),
        .cpl_merge_count_o   (mshr_cpl_merge_count),
        .cpl_wb_slot_o       (),
        .cpl_wb_valid_o      (),
        .occupancy_o         (),
        .alloc_o             (mshr_ev_alloc),
        .alloc_set_o         (),
        .alloc_cls_o         (),
        .merge_o             (),
        .merge_idx_o         (),
        .merge_depth_o       (),
        .retire_o            (mshr_ev_retire),
        .retire_idx_o        (mshr_ev_retire_idx)
    );

    jet_prime_wb_buffer #(
        .VICTIM_DEPTH (2),
        .LINE_W       (LINE_W),
        .ADDR_WIDTH   (32),
        .LINE_BYTES   (64),
        .BUS_WIDTH    (64)
    ) wb (
        .clk             (clk),
        .rst_n           (rst_n),
        .cap_i           (dut_wb_cap),
        .cap_line_i      (dut_wb_cap_line),
        .cap_beat_i      (dut_wb_cap_beat),
        .cap_beat_data_i (dut_wb_cap_beat_data),
        .cap_gnt_o       (wb_cap_gnt),
        .cap_slot_o      (wb_cap_slot),
        .wb_full_o       (wb_full),
        .drain_valid_o   (wb_drain_valid),
        .drain_addr_o    (wb_drain_addr),
        .drain_beat_idx_i (3'd0),
        .drain_beat_data_o(),
        .drain_start_i   (dut_drain_start),
        .drain_done_i    (drain_done),
        .sn_line_i       (dut_wb_sn_line),
        .sn_hit_o        (wb_sn_hit),
        .sn_passed_o     (wb_sn_passed),
        .sn_head_o       (wb_sn_head),
        .sn_match_idx_o  (wb_sn_match_idx),
        .sn_lock_i       (wb_sn_lock),
        .sn_rd_slot_i    (wb_sn_rd_slot),
        .sn_rd_beat_i    (wb_sn_rd_beat),
        .sn_rd_data_o    (wb_sn_rd_data),
        .sn_bresp_cycle_o(wb_sn_bresp_cycle),
        .sn_eff_i        (dut_wb_sn_eff),
        .wb_occupancy_o  ()
    );

    jet_prime_rsp_seq #(
        .RSP_DEPTH (RD),
        .BUS_WIDTH (64),
        .SEQ_W     (SW)
    ) rsp (
        .clk        (clk),
        .rst_n      (rst_n),
        .tag_req_i  (dut_tag_req),
        .tag_gnt_o  (seq_tag_gnt),
        .tag_o      (seq_tag),
        .cpl_i      (dut_cpl_valid),
        .cpl_tag_i  (dut_cpl_tag),
        .cpl_data_i (dut_cpl_data),
        .rsp_valid_o(),
        .rsp_data_o (),
        .rsp_ready_i(rsp_ready)
    );

    // ------------------------------------------------------------------
    // House reset protocol
    // ------------------------------------------------------------------
    reg [7:0] f_past_valid = 0;
    always @(posedge clk)
        f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);

    initial assume (!rst_n);
    always @(posedge clk) begin
        if (f_past_valid >= 2) assume (rst_n);
    end

    // ------------------------------------------------------------------
    // Fill-engine model (jet_prime_fill behind jet_prime_coh_core's launch
    // gate: several fills in flight, one read ID per entry, completion in
    // any order; A-fill-* in the header table).  Slots 0..MN-1 are the
    // MSHR entries, slot MN the no-data CLEAN_UNIQUE upgrade.
    // ------------------------------------------------------------------
    localparam NSL      = MN + 1;
    localparam [1:0] SL_CU = MN;
    // the done bound: the slots' bursts share one beat stream (8 per data
    // fill plus the CU's, plus the AR waits): 24 at two entries, 32 at three
    localparam DONE_MAX = `F_DONE_MAX;
    reg [NSL-1:0] r_sl_busy;       // accepted, not done
    reg [NSL-1:0] r_sl_ar;         // memory-side AR handshake seen
    reg [1:0]  r_sl_cls  [NSL];
    reg [3:0]  r_sl_beats [NSL];   // beats presented so far
    reg [5:0]  r_sl_age  [NSL];    // cycles since the accept (saturating)

    wire [1:0] w_fill_idx_sl = dut_fill_idx;      // zero-extended
    wire [1:0] w_done_idx_sl = fill_done_idx;
    wire [1:0] w_ar_idx_sl   = fill_ar_done_idx;
    wire [1:0] w_launch_sl = (dut_fill_cls == CLS_CU) ? SL_CU : w_fill_idx_sl;
    wire [1:0] w_done_sl   = (fill_done_cls == CLS_CU) ? SL_CU : w_done_idx_sl;
    // the launch: accepted combinationally the cycle it is presented
    // (TASK-001 step 5: no launch gate -- the engine's AR register and
    // FILL_INFLIGHT room never hold a launch in this environment, a fast
    // transport).  The capture contract moved to the engine's beat side:
    // jet_prime_fill holds every beat for the (set, way) the capture is
    // reading, i.e. the capturing entry's own claim; the environment
    // models that hold by entry (r_cap_sl, the dirty-victim alloc's
    // index, held while dut_cap_busy).
    wire w_eng_acceptable = dut_fill_start;
    reg  [MIW-1:0] r_cap_sl;
    always @(posedge clk) begin
        if (!rst_n)
            r_cap_sl <= '0;
        else if (dut_mshr_alloc && dut_alloc_wb_valid)
            r_cap_sl <= mshr_alloc_idx;
    end

    integer sl;
    always @(posedge clk) begin
        if (!rst_n) begin
            r_sl_busy <= '0;
            r_sl_ar   <= '0;
            for (sl = 0; sl < NSL; sl = sl + 1) begin
                r_sl_cls[sl]   <= CLS_RNSD;
                r_sl_beats[sl] <= 4'd0;
                r_sl_age[sl]   <= 6'd0;
            end
        end else begin
            for (sl = 0; sl < NSL; sl = sl + 1) begin
                if (r_sl_busy[sl] && (r_sl_age[sl] != 6'h3F))
                    r_sl_age[sl] <= r_sl_age[sl] + 6'd1;
            end
            if (fill_beat_valid)
                r_sl_beats[fill_beat_idx] <= r_sl_beats[fill_beat_idx] + 4'd1;
            if (fill_ar_done)
                r_sl_ar[fill_ar_done_idx] <= 1'b1;
            if (fill_done)
                r_sl_busy[w_done_sl] <= 1'b0;
            if (fill_accept) begin
                r_sl_busy[w_launch_sl]  <= 1'b1;
                r_sl_ar[w_launch_sl]    <= 1'b0;
                r_sl_cls[w_launch_sl]   <= dut_fill_cls;
                r_sl_beats[w_launch_sl] <= 4'd0;
                r_sl_age[w_launch_sl]   <= 6'd0;
            end
        end
    end

    always @(posedge clk) begin
        if (rst_n) begin
            as_accept_exact: assume (fill_accept == w_eng_acceptable);
            // beats: only for an entry in flight, after its AR, in order,
            // at most FILL_BEATS of them (one beat a cycle, any slot)
            as_beat_busy: assume (!fill_beat_valid
                || (r_sl_busy[fill_beat_idx] && r_sl_ar[fill_beat_idx]
                    && (r_sl_beats[fill_beat_idx] < 4'd8)));
            // the capture contract (the engine's beat hold): no beat for
            // the entry whose victim is being captured
            as_beat_not_captured: assume (!fill_beat_valid
                || !dut_cap_busy || (fill_beat_idx != r_cap_sl));
            as_beat_num: assume (!fill_beat_valid
                || (fill_beat_num == r_sl_beats[fill_beat_idx][2:0]));
            // done: a slot in flight, its own class, after its AR; a data
            // fill with its 8th beat landed (or landing this cycle -- the
            // engine's own alignment), a CU with none
            as_done_busy: assume (!fill_done || r_sl_busy[w_done_sl]);
            as_done_cls:  assume (!fill_done
                || (fill_done_cls == r_sl_cls[w_done_sl]));
            as_done_ar:   assume (!fill_done || (fill_done_cls == CLS_CU)
                || r_sl_ar[w_done_sl]);
            as_done_beats: assume (!fill_done
                || ((fill_done_cls == CLS_CU)
                    ? (r_sl_beats[w_done_sl] == 4'd0)
                    : ((r_sl_beats[w_done_sl] == 4'd8)
                       || ((r_sl_beats[w_done_sl] == 4'd7) && fill_beat_valid
                           && (fill_beat_idx == fill_done_idx)))));
            // the AR: once per data fill, naming an entry in flight
            as_ar_scope: assume (!fill_ar_done
                || (r_sl_busy[w_ar_idx_sl]
                    && !r_sl_ar[w_ar_idx_sl]
                    && (r_sl_cls[w_ar_idx_sl] != CLS_CU)));
            // fairness per slot (as_fill_fair, below): the AR within 4
            // cycles of the accept, the done within DONE_MAX
            // PassDirty is only meaningful for an RNSD done
            as_pd_scope: assume (!(fill_done && fill_pass_dirty)
                                 || (fill_done_cls == CLS_RNSD));
        end
    end

    // fairness per slot: the AR within 4 cycles of the accept (data
    // slots), the done within DONE_MAX (every slot, the CU's included).
    // Spelled out per slot: yosys does not scope labels in a generate loop.
    always @(posedge clk) begin
        if (rst_n) begin
            as_ar_fair0: assume (!r_sl_busy[0] || r_sl_ar[0]
                || (r_sl_age[0] < 6'd4)
                || (fill_ar_done && (w_ar_idx_sl == 2'd0)));
            as_ar_fair1: assume (!r_sl_busy[1] || r_sl_ar[1]
                || (r_sl_age[1] < 6'd4)
                || (fill_ar_done && (w_ar_idx_sl == 2'd1)));
            as_done_fair0: assume (!r_sl_busy[0] || (r_sl_age[0] < DONE_MAX)
                || (fill_done && (w_done_sl == 2'd0)));
            as_done_fair1: assume (!r_sl_busy[1] || (r_sl_age[1] < DONE_MAX)
                || (fill_done && (w_done_sl == 2'd1)));
            as_done_fair2: assume (!r_sl_busy[2] || (r_sl_age[2] < DONE_MAX)
                || (fill_done && (w_done_sl == 2'd2)));
`ifdef MSHR3
            as_ar_fair2: assume (!r_sl_busy[2] || r_sl_ar[2]
                || (r_sl_age[2] < 6'd4)
                || (fill_ar_done && (w_ar_idx_sl == 2'd2)));
            as_done_fair3: assume (!r_sl_busy[3] || (r_sl_age[3] < DONE_MAX)
                || (fill_done && (w_done_sl == 2'd3)));
`endif
        end
    end

    // ------------------------------------------------------------------
    // Drain-engine model (a fair l1_drain: done only while a drain is
    // outstanding, forced within 10 cycles of the start)
    // ------------------------------------------------------------------
    reg       r_drain_busy_sh;
    reg [3:0] f_drain_wait;
    always @(posedge clk) begin
        if (!rst_n) begin
            r_drain_busy_sh <= 1'b0;
            f_drain_wait    <= 4'd0;
        end else begin
            if (dut_drain_start) begin
                r_drain_busy_sh <= 1'b1;
                f_drain_wait    <= 4'd0;
            end else if (r_drain_busy_sh && (f_drain_wait != 4'hF)) begin
                f_drain_wait <= f_drain_wait + 4'd1;
            end
            if (drain_done) begin
                r_drain_busy_sh <= 1'b0;
                f_drain_wait    <= 4'd0;
            end
        end
    end

    always @(posedge clk) begin
        if (rst_n) begin
            as_drain_done_busy: assume (!drain_done || r_drain_busy_sh);
            as_drain_fair: assume (!r_drain_busy_sh || (f_drain_wait < 4'd10)
                                   || drain_done);
        end
    end

    // ------------------------------------------------------------------
    // CD channel (a fair manager: stall at most 1 cycle)
    // ------------------------------------------------------------------
    reg [1:0] f_cd_wait;
    always @(posedge clk) begin
        if (!rst_n) f_cd_wait <= 2'd0;
        else if (dut_sn_cdvalid && !sn_cdready) begin
            if (f_cd_wait != 2'h3) f_cd_wait <= f_cd_wait + 2'd1;
        end else f_cd_wait <= 2'd0;
    end

    always @(posedge clk) begin
        if (rst_n)
            as_cd_fair: assume (!(dut_sn_cdvalid && !sn_cdready)
                                || (f_cd_wait < 2'd1) || sn_cdready);
    end

    // ------------------------------------------------------------------
    // Snoop transport (A-snoop-transport: the peer holds want/addr/type
    // until the grant -- the ACVALID rule -- and presents only the legal
    // snoop encodings 0..5)
    // ------------------------------------------------------------------
    reg        r_sn_want_d, r_sn_gnt_d;
    reg [31:0] r_sn_addr_d;
    reg [2:0]  r_sn_type_d;
    always @(posedge clk) begin
        r_sn_want_d <= sn_want;
        r_sn_gnt_d  <= w_sn_gnt;
        r_sn_addr_d <= sn_addr;
        r_sn_type_d <= sn_type;
    end

    always @(posedge clk) begin
        if (rst_n && (f_past_valid >= 2)) begin
            as_sn_hold: assume (!(r_sn_want_d && !r_sn_gnt_d) || sn_want);
            as_sn_stable: assume (!(r_sn_want_d && !r_sn_gnt_d)
                || ((sn_addr == r_sn_addr_d) && (sn_type == r_sn_type_d)));
            as_sn_type: assume (!sn_want || (sn_type <= 3'd6));   // 6 = DVM (common-ip BUG-003)
        end
    end

    // ------------------------------------------------------------------
    // Shadow MSHR occupancy + claimed-way scoreboard, driven by the leaf's
    // own event taps (so the shadow is exactly the leaf's state).  An
    // entry's way claim lives precisely from its alloc to its retire.
    // ------------------------------------------------------------------
    reg [MN-1:0] sh_vld;
    reg [25:0] sh_line [0:MN-1];
    reg [3:0]  sh_cset [0:MN-1];
    reg        sh_cway [0:MN-1];
    always @(posedge clk) begin
        if (!rst_n) begin
            sh_vld <= '0;
        end else begin
            if (mshr_ev_alloc) begin
                sh_vld[mshr_alloc_idx]  <= 1'b1;
                sh_line[mshr_alloc_idx] <= dut_alloc_line;
                sh_cset[mshr_alloc_idx] <= dut_alloc_set;
                sh_cway[mshr_alloc_idx] <= dut_alloc_vway;
            end
            if (mshr_ev_retire) begin
                sh_vld[mshr_ev_retire_idx] <= 1'b0;
            end
        end
    end

    // pairwise shadow checks over the MN entries (S3 / S4) and the claim
    // count of the classify occupant's own set (jet BUG-013 L1)
    reg f_dup_line, f_dup_claim, f_upgr_claimed;
    reg [MIW:0] f_own_claims;
    integer sa, sb;
    always @(*) begin
        f_dup_line     = 1'b0;
        f_dup_claim    = 1'b0;
        f_upgr_claimed = 1'b0;
        f_own_claims   = '0;
        for (sa = 0; sa < MN; sa = sa + 1) begin
            if (sh_vld[sa] && (sh_cset[sa] == obs_upgr_set)
                    && (sh_cway[sa] == obs_upgr_way))
                f_upgr_claimed = 1'b1;
            if (sh_vld[sa] && (sh_cset[sa] == obs_lk_set))
                f_own_claims = f_own_claims + 1'b1;
            for (sb = sa + 1; sb < MN; sb = sb + 1) begin
                if (sh_vld[sa] && sh_vld[sb]) begin
                    if (sh_line[sa] == sh_line[sb])
                        f_dup_line = 1'b1;
                    if ((sh_cset[sa] == sh_cset[sb]) && (sh_cway[sa] == sh_cway[sb]))
                        f_dup_claim = 1'b1;
                end
            end
        end
    end

    // ------------------------------------------------------------------
    // Independent spec copy of the HAS Table 3.0 CRRESP decode (verified
    // cell for cell against l1_pkg.amber_snoop_crresp; the formal
    // cross-check: a wiring change to the pkg function fails ap_crresp).
    // ------------------------------------------------------------------
    function [4:0] exp_crresp;
        input [2:0] state;
        input [2:0] snoop;
        reg dt, pd, is, wu;
        begin
            dt = 1'b0; pd = 1'b0; is = 1'b0; wu = 1'b0;
            case (state)
                ST_M: begin
                    case (snoop)
                        // ISSUE-002: WasUnique on every answering M row; IsShared only
                        // where a copy stays (CleanInvalid leaves Invalid: IHI0022 C5)
                        3'b000, 3'b011:         begin dt = 1'b1; pd = 1'b1; is = 1'b1; wu = 1'b1; end
                        3'b001, 3'b010, 3'b100: begin dt = 1'b1; pd = 1'b1; wu = 1'b1; end
                        default: ;
                    endcase
                end
                ST_E: begin
                    case (snoop)
                        3'b000, 3'b001: begin dt = 1'b1; is = 1'b1; wu = 1'b1; end
                        3'b010:         begin dt = 1'b1; wu = 1'b1; end
                        3'b011:         begin is = 1'b1; wu = 1'b1; end
                        default: ;
                    endcase
                end
                ST_S: begin
                    case (snoop)
                        3'b000, 3'b001: is = 1'b1;
                        default: ;
                    endcase
                end
                default: ;
            endcase
            exp_crresp = {wu, is, pd, 1'b0, dt};
        end
    endfunction

    // ------------------------------------------------------------------
    // Independent next-state table (common-ip ISSUE-003), written from the
    // "Next state" column of HAS Table 3.0, one line per table row, not
    // from l1_pkg.amber_snoop_next_state.  Rows not listed go Invalid.
    // ------------------------------------------------------------------
    function [2:0] exp_next;
        input [2:0] state;
        input [2:0] snoop;
        begin
            exp_next = ST_I;
            if (state == ST_M && snoop == 3'd0) exp_next = ST_S;  // ReadShared
            if (state == ST_M && snoop == 3'd3) exp_next = ST_S;  // CleanShared
            if (state == ST_M && snoop == 3'd6) exp_next = ST_M;  // DVM
            if (state == ST_E && snoop == 3'd0) exp_next = ST_S;  // ReadShared
            if (state == ST_E && snoop == 3'd1) exp_next = ST_S;  // ReadOnce
            if (state == ST_E && snoop == 3'd3) exp_next = ST_E;  // CleanShared
            if (state == ST_E && snoop == 3'd6) exp_next = ST_E;  // DVM
            if (state == ST_S && snoop == 3'd0) exp_next = ST_S;  // ReadShared
            if (state == ST_S && snoop == 3'd1) exp_next = ST_S;  // ReadOnce
            if (state == ST_S && snoop == 3'd3) exp_next = ST_S;  // CleanShared
            if (state == ST_S && snoop == 3'd6) exp_next = ST_S;  // DVM
        end
    endfunction

    // ------------------------------------------------------------------
    // Independent grant-cycle answer-source resolution (the fixed match
    // order WB > MSHR > array), against the tag MODEL's port-B read and
    // the wrapper's shadow claims -- the DUT's own w_src_* / w_sn_ref are
    // pinned against this independent computation.
    // ------------------------------------------------------------------
    wire [3:0]  f_sn_set = sn_addr[9:6];
    wire [21:0] f_sn_tag = sn_addr[31:10];
    wire [24:0] f_ts0    = tag_model[f_sn_set];
    wire [24:0] f_ts1    = tag_model[16 + f_sn_set];
    // a way claimed by a live entry of the snoop set holds a doomed
    // victim's stale tag: it never answers, and a live copy of the same
    // line in the other way does (jet-prime BUG-006)
    reg f_c0, f_c1;
    integer ci;
    always @(*) begin
        f_c0 = 1'b0;
        f_c1 = 1'b0;
        for (ci = 0; ci < MN; ci = ci + 1) begin
            if (sh_vld[ci] && (sh_cset[ci] == f_sn_set)) begin
                if (sh_cway[ci] == 1'b0) f_c0 = 1'b1;
                else                     f_c1 = 1'b1;
            end
        end
    end
    wire f_h0 = !f_c0 && (f_ts0[24:3] == f_sn_tag)
                && ((f_ts0[2:0] == ST_S) || (f_ts0[2:0] == ST_E)
                    || (f_ts0[2:0] == ST_M));
    wire f_h1 = !f_c1 && (f_ts1[24:3] == f_sn_tag)
                && ((f_ts1[2:0] == ST_S) || (f_ts1[2:0] == ST_E)
                    || (f_ts1[2:0] == ST_M));
    wire       f_thit   = f_h0 | f_h1;
    wire       f_tway   = f_h0 ? 1'b0 : 1'b1;   // way0 first, like the RTL loop
    wire [2:0] f_tstate = f_h0 ? f_ts0[2:0] : f_ts1[2:0];

    // the "not yet the fill's" suppression: the DUT's pre-AR term, plus
    // the wrapper's OWN zero-beat term -- an accepted AR with no beat
    // landed is ordered after a same-line snoop (IHI0022 C6; jet-prime
    // BUG-007 / jet ISSUE-004, amber BUG-009), so the entry answers I and
    // takes no effect.  The beat term is the wrapper's own (a DUT with
    // it dropped fails ap_ref / ap_src_mshr, step 21); the pre-AR term is
    // read from the DUT (obs_mshr_pre_ar), so it is NOT an independent
    // check of the pre-AR rule -- that rests on the unit and rig benches.
    wire f_pre_fill   = mshr_sn_match & (obs_mshr_pre_ar | ~(|mshr_sn_beats));
    wire f_xsrc_wb    = wb_sn_hit & ~wb_sn_passed;
    wire f_xsrc_mshr  = ~f_xsrc_wb & mshr_sn_match & ~f_pre_fill;
    wire f_xsrc_array = ~f_xsrc_wb & ~f_xsrc_mshr & f_thit
                        & ~f_pre_fill;
    wire [2:0] f_xref = f_xsrc_wb    ? ST_M
                        : f_xsrc_mshr  ? (mshr_sn_install ? ST_M : ST_S)
                        : f_xsrc_array ? f_tstate
                        :                ST_I;

    // ------------------------------------------------------------------
    // Shadow of the pend_eff records (BUG-004): the MSHR effect record is
    // written only by dut_mshr_sn_eff pulses (already I-sticks-gated in
    // the DUT) and cleared at the alloc that reuses the entry, so this
    // shadow is exact.  The last-grant shadow tracks the service in
    // flight (grants land only at SN_IDLE -- one service at a time).
    // ------------------------------------------------------------------
    localparam [1:0] PEND_NONE  = 2'b00;
    localparam [1:0] PEND_DN_S  = 2'b01;
    localparam [1:0] PEND_INV_I = 2'b10;
    // shared-domain (non-invalidating) snoop encodings (l1_pkg)
    localparam [2:0] SN_RS = 3'b000;
    localparam [2:0] SN_RO = 3'b001;
    localparam [2:0] SN_CS = 3'b011;

    reg [1:0] sh_pend [0:MN-1];
    reg [2:0] sh_gnt_type;
    reg [MIW-1:0] sh_gnt_idx;
    integer pi;
    reg       sh_gnt_mshr;
    always @(posedge clk) begin
        if (!rst_n) begin
            for (pi = 0; pi < MN; pi = pi + 1)
                sh_pend[pi] <= PEND_NONE;
        end else begin
            // mirror the DUT's same-cycle ordering: the alloc clear wins
            if (dut_mshr_sn_eff)
                sh_pend[dut_mshr_sn_eff_idx] <= dut_mshr_sn_eff_value;
            if (mshr_ev_alloc)
                sh_pend[mshr_alloc_idx] <= PEND_NONE;
        end
    end
    always @(posedge clk) begin
        if (w_sn_gnt) begin
            sh_gnt_type <= sn_type;
            sh_gnt_idx  <= mshr_sn_match_idx;
            sh_gnt_mshr <= f_xsrc_mshr;
        end
    end

    // ------------------------------------------------------------------
    // WB ownership shadow (jet-prime BUG-002): a WB entry that a snoop
    // passed on before its drain started must never drain -- the manager
    // has the line, and a drain landing after the new owner's write-back
    // overwrites it.  f_end_line records such a line from the effect
    // cycle until a NEW victim of that line is captured (a refetched,
    // re-dirtied line drains legitimately).
    // ------------------------------------------------------------------
    reg        f_end_vld;
    reg [25:0] f_end_line;
    reg [25:0] f_drain_line;
    wire       f_eff_on_wb = (dut_wb_sn_eff != 2'd0) & wb_sn_hit;
    wire       f_eff_draining = r_drain_busy_sh & (f_drain_line == dut_wb_sn_line);
    always @(posedge clk) begin
        if (!rst_n) begin
            f_end_vld    <= 1'b0;
            f_end_line   <= 26'd0;
            f_drain_line <= 26'd0;
        end else begin
            if (dut_drain_start) f_drain_line <= wb_drain_addr[31:6];
            if (f_eff_on_wb && !f_eff_draining) begin
                f_end_vld  <= 1'b1;
                f_end_line <= dut_wb_sn_line;
            end else if (dut_wb_cap && (dut_wb_cap_line == f_end_line)) begin
                f_end_vld  <= 1'b0;
            end
        end
    end

    // ------------------------------------------------------------------
    // Killed-upgrade shadow (jet-prime BUG-007, jet BUG-010): a CLEAN_UNIQUE whose S line a
    // snoop invalidated in flight must not acknowledge its store until the
    // store is in a line this cache owns (IHI0022 C4.6.1: reissue).  Armed
    // at the kill with the tracker's seq and line; the acknowledgement of
    // that seq must find the line M in the (exact) tag model.
    // ------------------------------------------------------------------
    // a fill in flight with a beat landed and no F_DONE yet, on the
    // wanting snoop's own line (IHI0022 C6.2, the as_sn_c6_rack term)
    reg f_c6_busy;
    integer c6;
    always @(*) begin
        f_c6_busy = 1'b0;
        for (c6 = 0; c6 < MN; c6 = c6 + 1)
            if (r_sl_busy[c6] && (r_sl_beats[c6] != 4'd0) && sh_vld[c6]
                    && (sh_line[c6] == sn_addr[31:6]))
                f_c6_busy = 1'b1;
    end
`ifdef KU_COVER
    // declared after the shadow MSHR it reads (f_c6_busy), so it sits
    // here rather than with as_sn_hold / as_sn_stable above
    always @(posedge clk) begin
        if (rst_n && (f_past_valid >= 2)) begin
            // IHI0022 C6.2: once a read's first response beat has gone out,
            // the interconnect sends no snoop to that line before RACK.
            // RACK follows RLAST; the control sees such a snoop at F_DONE at
            // the earliest (l1_snoop_resp's AC skid) and its commit window
            // holds it from there.  So no snoop is wanted on a line whose
            // fill is in flight with a beat landed; with as_sn_hold this is
            // also C6.2's other half: while a snoop to the line waits, no
            // beat of that line's fill lands
            as_sn_c6_rack: assume (!(sn_want && f_c6_busy));
            // Scoped to cover_ku (2026-12-12): in the main prove / cover
            // this rule makes every pending-fill answer with a beat landed
            // unreachable (after F_DONE the commit window holds the snoop),
            // so the bypass / PF_GUARD properties would be vacuous there.
            // The main tasks keep the permissive environment the control
            // tolerates; the killed-store checks, which need the legal one,
            // live in cover_ku (cp_ku_bad_*).
        end
    end
`endif
`ifdef KU_COVER
    // cover_ku only: the killed store enables at least one byte, so the
    // pinned witness carries data a dropped-store mutant would lose (a
    // be=0 store is a legal no-op and made such a mutant invisible)
    always @(posedge clk) begin
        if (rst_n)
            as_ku_store_be: assume (!(lkup_valid && lkup_we) || (lkup_be != 8'h00));
    end
`endif
    reg        f_ku_armed;
    reg [SW-1:0] f_ku_seq;
    reg [25:0] f_ku_line;
    reg        f_ku_way;
    reg [2:0]  f_ku_beat;
    reg [7:0]  f_ku_be;
    reg [63:0] f_ku_wdata;
    reg        f_ku_merged;
    // the killed store's bytes written into its line's way by the replay's
    // commit (the data-array write port, end to end): the store survives
    wire [63:0] f_ku_bm = {{8{f_ku_be[7]}}, {8{f_ku_be[6]}}, {8{f_ku_be[5]}},
                           {8{f_ku_be[4]}}, {8{f_ku_be[3]}}, {8{f_ku_be[2]}},
                           {8{f_ku_be[1]}}, {8{f_ku_be[0]}}};
    wire       f_ku_wr_now = f_ku_armed && dut_dat_wr_en
                             && dut_dat_wr_way[f_ku_way]
                             && (dut_dat_wr_addr == {f_ku_line[3:0], f_ku_beat})
                             && ((dut_dat_wr_be & f_ku_be) == f_ku_be)
                             && ((dut_dat_wr_wdata & f_ku_bm)
                                 == (f_ku_wdata & f_ku_bm));
    wire       f_ku_ack = dut_cpl_valid & f_ku_armed & (dut_cpl_tag == f_ku_seq);
    wire [24:0] f_ku_ts0 = tag_model[f_ku_line[3:0]];
    wire [24:0] f_ku_ts1 = tag_model[16 + f_ku_line[3:0]];
    // jet-prime acknowledges merge slot 0 in C_INSTALL, the cycle of the
    // M tag write (the model updates at the edge): that write counts
    wire       f_ku_inst_now = dut_tag_a_wr_en
                               && (dut_tag_a_wr_set == f_ku_line[3:0])
                               && (dut_tag_a_wr_ts == {f_ku_line[25:4], ST_M});
    wire       f_ku_owned =
        ((f_ku_ts0[24:3] == f_ku_line[25:4]) && (f_ku_ts0[2:0] == ST_M))
        || ((f_ku_ts1[24:3] == f_ku_line[25:4]) && (f_ku_ts1[2:0] == ST_M))
        || f_ku_inst_now;
    always @(posedge clk) begin
        if (!rst_n) begin
            f_ku_armed <= 1'b0;
            f_ku_seq   <= '0;
            f_ku_line  <= 26'd0;
            f_ku_way   <= 1'b0;
            f_ku_beat  <= 3'd0;
            f_ku_be    <= 8'd0;
            f_ku_wdata <= 64'd0;
            f_ku_merged <= 1'b0;
        end else if (f_ku_ack) begin
            f_ku_armed <= 1'b0;
        end else if (obs_upgr_valid && obs_upgr_killed && !f_ku_armed) begin
            f_ku_armed <= 1'b1;
            f_ku_seq   <= obs_upgr_seq;
            f_ku_line  <= obs_upgr_line;
            f_ku_way   <= obs_upgr_way;
            f_ku_beat  <= obs_upgr_beat;
            f_ku_be    <= obs_upgr_be;
            f_ku_wdata <= obs_upgr_wdata;
            f_ku_merged <= 1'b0;
        end else if (f_ku_wr_now) begin
            f_ku_merged <= 1'b1;
        end
    end

    // =========================================================================
    // Safety properties (MAS ch05/01)
    // =========================================================================
    always @(posedge clk) begin
        if (rst_n) begin
            // S5 (BUG-004): an armed downgrade-S survives a shared-domain
            // repeat snoop on the pending fill -- RS/RO/CS are fixed
            // points of the ARMED S, so the effect record for such a
            // service is never INVALIDATE_I.  (The repeat snoop chains
            // against the armed state; resolving it against the original
            // post-fill M armed I and the commit silently dropped the
            // merged store -- the Task-12 grid find.)
            ap_pend_chain: assert (!(dut_mshr_sn_eff
                                     && (dut_mshr_sn_eff_value == PEND_INV_I)
                                     && sh_gnt_mshr
                                     && (sh_gnt_idx == dut_mshr_sn_eff_idx)
                                     && (sh_pend[dut_mshr_sn_eff_idx]
                                         == PEND_DN_S)
                                     && ((sh_gnt_type == SN_RS)
                                         || (sh_gnt_type == SN_RO)
                                         || (sh_gnt_type == SN_CS))));
            // S1: the grant-cycle answer-source pins -- the fixed match
            // order WB > MSHR > array with the pre-AR suppression and the
            // claimed-way (stale-victim) suppression, all against the
            // independent resolution above
            ap_src_wb:    assert (!w_sn_gnt || (obs_src_wb == f_xsrc_wb));
            ap_src_mshr:  assert (!w_sn_gnt || (obs_src_mshr == f_xsrc_mshr));
            ap_src_array: assert (!w_sn_gnt || (obs_src_array == f_xsrc_array));
            ap_ref:       assert (!w_sn_gnt || (obs_sn_ref == f_xref));
            ap_deliver:   assert (!w_sn_gnt
                || (obs_sn_deliver == (f_xsrc_wb | f_xsrc_array
                                       | (f_xsrc_mshr & (&mshr_sn_beats)))));
            // S1: CRRESP at the grant equals the Table 3.0 decode at the
            // resolved reference state, PF_GUARD-masked when the fill has
            // not landed every beat
            ap_crresp: assert (!w_sn_gnt
                || (dut_sn_crresp
                    == (obs_sn_deliver ? exp_crresp(obs_sn_ref, sn_type)
                        : (exp_crresp(obs_sn_ref, sn_type) & CRRESP_NO_DT))));
            // a pending fill with at least one beat landed answers its
            // post-fill row, never the Invalid row (was "pending-fill
            // answer is never at the Invalid row"; jet ISSUE-004)
            ap_landed_fill_never_i: assert (!(w_sn_gnt && f_xsrc_mshr)
                                            || (obs_sn_ref != ST_I));
            // ... and a matched entry with NO beat landed answers the
            // Invalid row (pre-AR or AR accepted; jet ISSUE-004 path 2)
            ap_zero_beat_i: assert (!(w_sn_gnt && mshr_sn_match && !f_xsrc_wb
                                      && !(|mshr_sn_beats))
                                    || (obs_sn_ref == ST_I));
            // jet-prime BUG-007 (jet BUG-010): a killed upgrade's store is acknowledged only
            // once its line is M here (the replayed ReadUnique installed it)
`ifdef KU_COVER
            // needs the C6 environment (a snoop after a beat landed would
            // legally invalidate the replay's line after the merge in an
            // illegal one); checked in cover_ku as cp_ku_bad_owned / _merged
            ap_killed_store_owned: assert (!f_ku_ack || f_ku_owned);
            // ... and only after its bytes were written into that line
            ap_killed_store_merged: assert (!f_ku_ack || f_ku_merged
                                            || f_ku_wr_now);
`endif
            // the replay is a ReadUnique of the tracker's own line into the
            // tracker's own way, with the original seq and no victim
            ap_replay_shape: assert (!(obs_upgr_replay && dut_mshr_alloc)
                || ((dut_alloc_cls == CLS_RU)
                    && (dut_alloc_line == obs_upgr_line)
                    && (dut_alloc_vway == obs_upgr_way)
                    && (dut_alloc_seq == obs_upgr_seq)
                    && !dut_alloc_wb_valid));
            // PF_GUARD: without every fill beat landed, the answer carries
            // neither DataTransfer nor PassDirty
            ap_pf_guard: assert (!(w_sn_gnt && f_xsrc_mshr
                                   && !(&mshr_sn_beats))
                || ((dut_sn_crresp[0] == 1'b0) && (dut_sn_crresp[2] == 1'b0)));
            // PF_GUARD beat gating: no CD beat is presented from a pending
            // fill unless every fill beat had landed at the grant
            ap_pf_guard_svc: assert (!((obs_sn_state == SN_DATA)
                                       && (obs_sn_src == SRC_MSHR))
                                     || obs_sn_allb);
            // S3: no two valid MSHR entries share a line (merge, never
            // duplicate fetch)
            ap_no_dup_line: assert (!f_dup_line);
            // S4: no two in-flight misses in a set claim the same way --
            // and the in-flight upgrade's way is never claimed either
            ap_no_dup_claim: assert (!f_dup_claim);
            ap_claim_vs_upgr: assert (!(obs_upgr_valid && f_upgr_claimed));
            // the DUT's claim scoreboard tracks the real occupancy
            ap_claim_shadow_eq: assert (obs_claim_vld == sh_vld);
            // integration pins (the RTL's own contract checks, re-proven
            // against the real leaves)
            ap_alloc_gnt: assert (!dut_mshr_alloc || mshr_alloc_gnt);
            ap_dirty_alloc_wb_gnt: assert (!(dut_mshr_alloc
                                             && dut_alloc_wb_valid)
                                           || wb_cap_gnt);
            ap_beat_has_claim: assert (!fill_beat_valid
                                       || obs_claim_vld[fill_beat_idx]);
            ap_retire_has_claim: assert (!dut_mshr_retire
                                         || obs_claim_vld[dut_mshr_retire_idx]);
            // a data fill's done names a live entry; the done queue never
            // overflows (the entries + the upgrade)
            ap_done_has_claim: assert (!fill_done || (fill_done_cls == CLS_CU)
                                       || obs_claim_vld[fill_done_idx]);
            ap_fq_bounded:     assert (obs_fq_cnt <= (MN + 1));
            // a held launch names the entry whose claim is live (the fast
            // path presents in the alloc cycle, before the claim registers)
            ap_launch_has_claim: assert (!(dut_fill_start
                                           && (dut_fill_cls != CLS_CU)
                                           && !dut_mshr_alloc)
                                         || obs_claim_vld[dut_fill_idx]);
            // structural sanity
            ap_sn_cmt_excl: assert (!((obs_sn_state != SN_IDLE))
                                    || (obs_cmt_state == C_IDLE));
            ap_cmt_legal:   assert (obs_cmt_state <= 4'd8);
            ap_sn_legal:    assert (obs_sn_state != 2'd3);
            ap_no_error:    assert (!dut_ctrl_error);
            // jet-prime BUG-002: the head's drain does not start while a
            // snoop on the head is served from the WB buffer (the effect
            // must not cross its drain start), and an entry passed on
            // before its drain never drains.  A DVM snoop (type 6,
            // common-ip BUG-003) ends no entry and has no service, so its
            // grant may share the cycle of the drain start; the service
            // term stays unconditional
            ap_wb_no_drain_in_svc: assert (!(dut_drain_start && wb_sn_head
                                             && (w_sn_gnt && obs_src_wb
                                                 && (sn_type != 3'd6)
                                                 || (obs_sn_state != SN_IDLE)
                                                    && (obs_sn_src == SRC_WB))));
            ap_wb_ended_never_drains: assert (!(dut_drain_start && f_end_vld
                                                && (wb_drain_addr[31:6] == f_end_line)));
        end
    end

`ifndef MSHR3
    // =========================================================================
    // Cover properties -- the Step-2 reachability evidence: every stall
    // class and the composed corner must be REACHABLE at the tiny geometry
    // (a liveness proof over unreachable states is vacuous).
    // =========================================================================
    always @(posedge clk) begin
        if (rst_n) begin
            // the six J6 stall classes
            cp_stall_mshr_full: cover (dut_lkup_stall
                                       && (dut_stall_reason == STALL_MSHR_FULL));
            cp_stall_wb: cover (dut_lkup_stall
                                && (dut_stall_reason == STALL_WB));
            cp_stall_wb_race: cover (dut_lkup_stall
                                     && (dut_stall_reason == STALL_WB)
                                     && wb_sn_hit);   // the drain-race flavor
            cp_stall_set_oversub: cover (dut_lkup_stall
                                         && (dut_stall_reason == STALL_SET_OVERSUB));
            cp_stall_xclass: cover (dut_lkup_stall
                                    && (dut_stall_reason == STALL_XCLASS));
            cp_stall_tag_full: cover (dut_lkup_stall
                                      && (dut_stall_reason == STALL_TAG_FULL));
            cp_stall_commit: cover (dut_lkup_stall
                                    && (dut_stall_reason == STALL_COMMIT));
            // the composed corner itself: MSHR-full && WB-full && a snoop
            // waiting
            cp_corner: cover (mshr_full && wb_full && sn_want);
            // the three answer sources at the grant, plus the pre-AR
            // suppression and both PF_GUARD flavors
            cp_src_wb:     cover (w_sn_gnt && obs_src_wb);
            // BUG-002: an entry ended by a snoop, and a snoop meeting a
            // passed (draining) entry
            cp_wb_ended:   cover (f_eff_on_wb && !f_eff_draining);
            cp_wb_passed_snoop: cover (w_sn_gnt && wb_sn_hit && wb_sn_passed);
            // common-ip BUG-003: a DVM on the head does not hold its drain
            cp_dvm_drain:  cover (dut_drain_start && wb_sn_head && w_sn_gnt
                                  && obs_src_wb && (sn_type == 3'd6));
            cp_src_mshr:   cover (w_sn_gnt && obs_src_mshr);
            cp_src_array:  cover (w_sn_gnt && obs_src_array);
            cp_pre_ar:     cover (w_sn_gnt && mshr_sn_match
                                  && obs_mshr_pre_ar && !wb_sn_hit);
            cp_pf_guard:   cover (w_sn_gnt && obs_src_mshr && !obs_sn_deliver);
            cp_pf_deliver: cover (w_sn_gnt && obs_src_mshr && obs_sn_deliver);
            // CD beats served from a pending fill (the bypass stream)
            cp_cd_mshr: cover ((obs_sn_state == SN_DATA)
                               && (obs_sn_src == SRC_MSHR) && dut_sn_cdvalid);
            // the upgrade path: a CU commit, and the killed-upgrade corner
            // (a pre-grant snoop invalidated the upgrade's line)
            cp_cu_commit: cover (obs_cmt_state == C_CU_INSTALL);
            cp_killed:    cover ((obs_cmt_state == C_CU_INSTALL)
                                 && obs_upgr_killed);
            // jet-prime BUG-007 reachability: the replay allocates, and the
            // killed store is acknowledged (the property is not vacuous)
            cp_replay_alloc: cover (obs_upgr_replay && dut_mshr_alloc);
            // cp_ku_ack sits past the from-reset solver's reach (step 50):
            // its own task, cover_ku / `make cover-ku`, extends the
            // cp_replay_alloc witness (vault/handbook/dv/formal.md)
`ifdef KU_COVER
            cp_ku_ack:       cover (f_ku_ack);
            // the two killed-store assertions as covers of their negation:
            // cover mode strips assertions, so `make cover-ku` checks these
            // stay UNREACHED on every extension of the pinned prefix
            cp_ku_bad_owned:  cover (f_ku_ack && !f_ku_owned);
            cp_ku_bad_merged: cover (f_ku_ack && !(f_ku_merged || f_ku_wr_now));
`endif
            // ISSUE-004 path 2: a snoop granted on a pending fill whose AR
            // the transport has accepted with no beat landed
            cp_zero_beat_post_ar: cover (w_sn_gnt && mshr_sn_match && !wb_sn_hit
                                         && obs_ar_done[mshr_sn_match_idx]
                                         && !(|mshr_sn_beats));
            // merge and write-hit yield
            cp_merge:    cover (dut_lkup_merge);
            cp_wr_yield: cover (dut_wr_yield);
            // a WB snarf answered in the entry's BRESP cycle (the
            // ships-in-the-night corner)
            cp_wb_bresp: cover (w_sn_gnt && obs_src_wb && wb_sn_bresp_cycle);
            // a retire straight out of a full MSHR file (the J6 release)
            cp_retire_full: cover (mshr_ev_retire && mshr_full);
            // BUG-004 reachability: the armed-downgrade + repeat-snoop
            // corner itself (grant on a pending fill whose shadow effect
            // is DOWNGRADE_S, with a shared-domain snoop), and the armed
            // downgrade surviving to the commit (the fill commits S)
            cp_pend_armed_s_ro: cover (w_sn_gnt && f_xsrc_mshr
                && (sh_pend[mshr_sn_match_idx] == PEND_DN_S)
                && (sn_type == SN_RO));
            cp_pend_armed_s_rs: cover (w_sn_gnt && f_xsrc_mshr
                && (sh_pend[mshr_sn_match_idx] == PEND_DN_S)
                && (sn_type == SN_RS));
        end
    end
`endif

    // =========================================================================
    // jet BUG-013 L1 (jet-prime has the same code): a SET_OVERSUB stall is the occupant's own.  While a
    // killed-upgrade replay is pending the MSHR's set probe carries the
    // replay's set (w_al_set), so the leaf's set_full answers for that set,
    // not the occupant's.  The spec here is independent of that probe: the
    // set-full flavor of SET_OVERSUB needs WAYS live claims in the
    // occupant's OWN set, counted on the shadow MSHR; the other two flavors
    // (the claimed-victim and upgrade-victim blocks) are read from the DUT.
    // Reachable only where a set can fill while an entry is free, so the
    // window cover lives in the MSHR3 build; the assertion runs in both.
    // =========================================================================
    always @(posedge clk) begin
        if (rst_n) begin
            ap_oversub_own: assert (!(dut_lkup_stall
                                      && (dut_stall_reason == STALL_SET_OVERSUB))
                                    || (f_own_claims >= WAYS)
                                    || obs_victim_claimed
                                    || obs_upgr_victim_block);
        end
    end
`ifdef MSHR3
    always @(posedge clk) begin
        if (rst_n) begin
            // the geometry itself: a full set with an entry free
            cp_m3_set_full_free: cover (mshr_set_full && !mshr_full);
            // the BUG-013 L1 window: a replay pending on a full set, an
            // entry free, and the classify occupant in another set
            cp_b13_window: cover (obs_upgr_replay && obs_lk_valid
                                  && mshr_set_full && !mshr_full
                                  && (obs_lk_set != obs_upgr_set));
            // the same window with the occupant's own set full too: the
            // SET_OVERSUB it reports there is its own
            cp_b13_own_full: cover (obs_upgr_replay && dut_lkup_stall
                                    && (dut_stall_reason == STALL_SET_OVERSUB)
                                    && (f_own_claims >= WAYS)
                                    && (obs_lk_set != obs_upgr_set));
        end
    end
`endif

    // =========================================================================
    // common-ip ISSUE-003: the state a snoop leaves behind, against exp_next.
    // The grant records the independent reference state (f_xref, chained
    // through the armed effect of a pending fill) and the table's answer;
    // the effect cycle must apply exactly that to the source that answered,
    // an owed change must not be skipped, and a fill commits what was armed.
    // =========================================================================
    localparam [1:0] SN_EFFECT = 2'd2;
    wire [2:0] f_nx_eff = !f_xsrc_mshr ? f_xref
                          : (sh_pend[mshr_sn_match_idx] == PEND_INV_I) ? ST_I
                          : (sh_pend[mshr_sn_match_idx] == PEND_DN_S)  ? ST_S
                          : f_xref;
    wire [2:0] f_nx_now = exp_next(f_nx_eff, sn_type);
    reg        f_nx_owe, f_nx_wb, f_nx_arr, f_nx_way;
    reg [2:0]  f_nx_ref, f_nx_nxt;
    reg [3:0]  f_nx_set;
    reg [21:0] f_nx_tag;
    always @(posedge clk) begin
        if (!rst_n) begin
            f_nx_owe <= 1'b0;
        end else if (w_sn_gnt) begin
            f_nx_owe <= (f_xsrc_wb | f_xsrc_mshr | f_xsrc_array)
                        && (f_nx_now != f_nx_eff);
        end else if (obs_sn_state == SN_EFFECT) begin
            f_nx_owe <= 1'b0;
        end
        if (w_sn_gnt) begin
            f_nx_wb  <= f_xsrc_wb;
            f_nx_arr <= f_xsrc_array;
            f_nx_ref <= f_xref;
            f_nx_nxt <= f_nx_now;
            f_nx_way <= f_tway;
            f_nx_set <= f_sn_set;
            f_nx_tag <= f_sn_tag;
        end
    end
    wire [1:0] f_nx_enc = (f_nx_nxt == ST_I) ? PEND_INV_I : PEND_DN_S;
    wire       f_nx_eff_cyc = (obs_sn_state == SN_EFFECT);
    wire [1:0]  f_nx_rpend = sh_pend[dut_mshr_retire_idx];
    wire [24:0] f_nx_rts   = tag_model[{sh_cway[dut_mshr_retire_idx],
                                        sh_cset[dut_mshr_retire_idx]}];
    always @(posedge clk) begin
        if (rst_n) begin
            // an owed change is applied before the service ends
            ap_next_not_skipped: assert (!(f_nx_owe && (obs_sn_state == SN_IDLE)));
            // a service whose state does not change has no effect cycle
            ap_next_no_effect: assert (!(f_nx_eff_cyc && (f_nx_nxt == f_nx_ref)));
            // installed line: the tag write carries the table's state
            ap_next_array: assert (!(f_nx_eff_cyc && f_nx_arr)
                || (dut_tag_a_wr_en
                    && (dut_tag_a_wr_way == (f_nx_way ? 2'b10 : 2'b01))
                    && (dut_tag_a_wr_set == f_nx_set)
                    && (dut_tag_a_wr_ts == {f_nx_tag, f_nx_nxt})));
            // pending fill: the armed effect encodes the table's state
            ap_next_mshr: assert (!(f_nx_eff_cyc && sh_gnt_mshr)
                || (dut_mshr_sn_eff
                    ? ((dut_mshr_sn_eff_idx == sh_gnt_idx)
                       && (dut_mshr_sn_eff_value == f_nx_enc))
                    : !f_nx_owe));
            // write-back entry: ended with the table's state
            ap_next_wb: assert (!(f_nx_eff_cyc && f_nx_wb)
                || (dut_wb_sn_eff == f_nx_enc));
            // the fill commits the armed effect: at the retire the line's
            // tag holds I or S as armed
            ap_next_commit: assert (!(dut_mshr_retire && (f_nx_rpend != PEND_NONE))
                || (f_nx_rts[2:0] == ((f_nx_rpend == PEND_INV_I) ? ST_I : ST_S)));
        end
    end
`ifndef MSHR3
    always @(posedge clk) begin
        if (rst_n) begin
            cp_next_array:  cover (f_nx_eff_cyc && f_nx_arr && (f_nx_nxt == ST_S));
            cp_next_mshr:   cover (f_nx_eff_cyc && sh_gnt_mshr && dut_mshr_sn_eff);
            cp_next_wb:     cover (f_nx_eff_cyc && f_nx_wb && (f_nx_nxt == ST_S));
            cp_next_commit: cover (dut_mshr_retire && (f_nx_rpend != PEND_NONE));
            cp_next_dvm_m:  cover (w_sn_gnt && f_xsrc_array && (f_xref == ST_M)
                                   && (sn_type == 3'd6));
        end
    end
`endif

endmodule

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for l1_control (yosys-compatible)
// Run with: sby l1_control.sby
//
// Task 13 proofs (MAS ch06) at the tiny geometry SETS=16 / WAYS=2 /
// LINE_BYTES=64 / BUS_WIDTH=64:
//   (1) no stale data after an external write -- snoop invalidation lands in
//       the tag store and a CPU lookup can never hit a poisoned line
//       (pending-fill state accuracy included: the grant-cycle CRRESP is
//       checked against the resolved reference state, pf/stale/victim/
//       installed priority, against an independent copy of the HAS Table 3.0
//       decode);
//   (2) no deadlock/livelock under fair arbitration -- every transient state
//       residence and the whole request-to-response path are bounded given
//       the fair constraints (fill/drain done, cdready, snoop spacing +
//       per-transaction snoop cap, CPU request only at IDLE).
//
// Structure: the wrapper top holds the abstract tag-array model (a 16x2
// store, reset to Invalid, applying every port-A write -- an exact model of
// l1_tag_array at this geometry) and the no-stale-data poison check on
// that model. The remaining properties and all environment assumptions live
// in amber_control_props, instantiated at the top and fed by the DUT's
// ports plus 52 internal signals that l1_control.sby exposes as DUT
// output ports (yosys has no hierarchical references and no working bind in
// this build; expose over a parameter-specialized flat is the mechanism --
// see the Task 13 report, Toolchain findings). req_wdata and the port-B
// data-array read are tied off: no property claims data VALUES (the
// victim-CD check keeps port-A read data free because it compares against
// the gathered line).

module formal_amber_control #(
    // 1 = the DUT is the PF_GUARD=1 flat (amber_top / amber_ace_top build
    // it; the _pfg tasks of amber_control.sby set it by chparam). It
    // enables only the amber BUG-009 zero-beat block below; every other
    // property is the same on both flats.
    parameter bit F_PFG = 1'b0,
    // the READ_FILL_E=1 flat (peregrine's build): a clean read fill installs
    // Exclusive, so the E rows of the snoop tables are reached
    parameter bit F_RFE = 1'b0
) (
    input  logic        clk,
    input  logic        rst_n,

    // CPU frontend (free environment)
    input  logic        req_valid,
    input  logic [31:0] req_addr,
    input  logic        req_we,
    input  logic [7:0]  req_be,
    input  logic [63:0] req_wdata,
    input  logic        req_maint,     // amber TASK-004 clean-all (free)

    // snoop responder (free environment; l1_snoop_resp contract)
    input  logic        snoop_req,
    input  logic [2:0]  snoop_type,
    input  logic [31:0] snoop_addr,
    input  logic        cdready,

    // replacement engine (free: any victim way is legal)
    input  logic        repl_way,

    // fill / drain partners (free with fair constraints, see props)
    input  logic        fill_done,
    input  logic        fill_pass_dirty,
    input  logic        fill_beat_valid,
    input  logic [2:0]  fill_beat_idx,
    input  logic        drain_done,

    // data-array read data (free; state proofs never depend on data values)
    input  logic [63:0] data_a_rdata,
    input  logic [63:0] data_b_rdata
);

    localparam ADDR_WIDTH = 32;
    localparam SETS       = 16;
    localparam WAYS       = 2;
    localparam LINE_BYTES = 64;
    localparam BUS_WIDTH  = 64;
    localparam SET_INDEX_WIDTH   = 4;
    localparam TAG_WIDTH         = 22;
    localparam TAG_STATE_WIDTH   = 25;
    localparam BEAT_INDEX_WIDTH  = 3;
    localparam WAY_INDEX_WIDTH   = 1;
    localparam MEM_ADDR_WIDTH    = 7;

    // ------------------------------------------------------------------
    // DUT outputs (observed by the wrapper where needed)
    // ------------------------------------------------------------------
    logic        ctrl_req_ready;
    logic        ctrl_rsp_valid;
    logic [63:0] ctrl_rsp_data;
    logic [SET_INDEX_WIDTH-1:0]            ctrl_tag_a_set;
    logic                                  ctrl_tag_a_wr_en;
    logic [WAYS-1:0]                       ctrl_tag_a_wr_way_onehot;
    logic [SET_INDEX_WIDTH-1:0]            ctrl_tag_a_wr_set;
    logic [TAG_STATE_WIDTH-1:0]            ctrl_tag_a_wr_tag_state;
    logic                                  ctrl_tag_b_req;
    logic [SET_INDEX_WIDTH-1:0]            ctrl_tag_b_set;
    logic [MEM_ADDR_WIDTH-1:0]             ctrl_data_a_addr;
    logic [WAY_INDEX_WIDTH-1:0]            ctrl_data_a_way;
    logic                                  ctrl_data_a_wr_en;
    logic [WAYS-1:0]                       ctrl_data_a_wr_way_onehot;
    logic [MEM_ADDR_WIDTH-1:0]             ctrl_data_a_wr_addr;
    logic [BUS_WIDTH-1:0]                  ctrl_data_a_wr_wdata;
    logic [BUS_WIDTH/8-1:0]                ctrl_data_a_wr_be;
    logic [MEM_ADDR_WIDTH-1:0]             ctrl_data_b_addr;
    logic [WAY_INDEX_WIDTH-1:0]            ctrl_data_b_way;
    logic                                  ctrl_repl_req;
    logic                                  ctrl_repl_hit;
    logic                                  ctrl_repl_update;
    logic [WAY_INDEX_WIDTH-1:0]            ctrl_repl_hit_way;
    logic                                  ctrl_victim_load;
    logic [ADDR_WIDTH-1:0]                 ctrl_victim_addr_in;
    logic [BUS_WIDTH-1:0]                  ctrl_victim_beat_data;  // the victim line is read by beat (free index: the drain is modeled, not instantiated)
    logic                                  ctrl_fill_start;
    logic [ADDR_WIDTH-1:0]                 ctrl_fill_addr;
    logic [2:0]                            ctrl_req_class;
    logic                                  ctrl_drain_start;
    logic                                  ctrl_snoop_ready;
    logic [4:0]                            ctrl_crresp;
    logic [BUS_WIDTH-1:0]                  ctrl_cddata;
    logic                                  ctrl_cdlast;
    logic                                  ctrl_cdvalid;
    logic                                  ctrl_init_busy;
    logic [SET_INDEX_WIDTH-1:0]            ctrl_init_set;
    logic [3:0]                            ctrl_state;

    // house reset protocol for the wrapper-side properties
    reg [7:0] f_past_valid = 0;
    always @(posedge clk)
        f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);
    initial assume (!rst_n);
    always @(posedge clk) begin
        if (f_past_valid >= 2) assume (rst_n);
    end

    // ------------------------------------------------------------------
    // Abstract tag-array model (exact model of l1_tag_array at 16x2):
    // reset to Invalid (matches the DUT init walk's net effect; the walk
    // writes {0, I} everywhere, so applying it is a no-op on the model),
    // every port-A write applied. Read combinationally on both ports.
    // ------------------------------------------------------------------
    logic [WAYS-1:0][TAG_STATE_WIDTH-1:0]  tag_a_tag_state;
    logic [WAYS-1:0][TAG_STATE_WIDTH-1:0]  tag_b_tag_state;

    reg [TAG_STATE_WIDTH-1:0] tag_model [0:SETS*WAYS-1];
    integer mi;
    always @(posedge clk) begin
        if (!rst_n) begin
            for (mi = 0; mi < SETS*WAYS; mi = mi+1)
                tag_model[mi] <= {{TAG_STATE_WIDTH-3{1'b0}}, 3'b000};
        end else if (ctrl_tag_a_wr_en) begin
            for (mi = 0; mi < WAYS; mi = mi+1)
                if (ctrl_tag_a_wr_way_onehot[mi])
                    tag_model[mi*SETS + ctrl_tag_a_wr_set]
                        <= ctrl_tag_a_wr_tag_state;
        end
    end

    genvar gw;
    generate
        for (gw = 0; gw < WAYS; gw = gw+1) begin : g_tag_rd
            assign tag_a_tag_state[gw] = tag_model[gw*SETS + ctrl_tag_a_set];
            assign tag_b_tag_state[gw] = tag_model[gw*SETS + ctrl_tag_b_set];
        end
    endgenerate

    logic [15:0]       obs_state_q;
    logic              obs_req_maint_q;
    logic [4-1:0]      obs_req_set;
    logic [22-1:0]     obs_req_tag;
    logic obs_req_we_q;
    logic [8-1:0]      obs_req_be_q;
    logic [64-1:0]     obs_req_wdata_q;
    logic obs_upgr_q;
    logic [2:0]        obs_hit_state_q;
    logic [1-1:0]      obs_hit_way_q;
    logic [2-1:0]      obs_hit_way_onehot;
    logic [1-1:0]      obs_victim_way_q;
    logic [22-1:0]     obs_victim_tag_q;
    logic [2-1:0]      obs_victim_way_onehot;
    logic obs_victim_valid;
    logic [32-1:0]     obs_victim_buf_addr;
    logic [64-1:0]     obs_victim_sn_word;
    logic [4-1:0]      obs_sn_set_q;
    logic [22-1:0]     obs_sn_hit_tag_q;
    logic [1-1:0]      obs_sn_hit_way_q;
    logic [2-1:0]      obs_sn_hit_way_onehot;
    logic obs_sn_hit_any_q;
    logic obs_sn_pf_q;
    logic obs_sn_stale_q;
    logic obs_sn_victim_q;
    logic obs_sn_upgr_line_q;
    logic [3-1:0]      obs_sn_beat_q;
    logic obs_sn_beat_gated;
    logic obs_sn_complete;
    logic obs_sn_wr_tag;
    logic [2:0]        obs_sn_ref_q;
    logic [2:0]        obs_sn_ref_grant;
    logic [2:0]        obs_sn_type_q;
    logic [2:0]        obs_w_sn_nxt;
    logic obs_sn_pf_gnt_match;
    logic obs_sn_stale_gnt;
    logic obs_sn_upgr_line_gnt;
    logic obs_victim_match;
    logic obs_sn_hit_any;
    logic [2:0]        obs_sn_hit_state;
    logic obs_pf_active;
    logic [26-1:0]     obs_pf_addr;
    logic [2:0]        obs_pf_state;
    logic obs_pf_match;
    logic [8-1:0]      obs_pf_data_valid;
    logic obs_pend_vld_q;
    logic [2:0]        obs_pend_state_q;
    logic [2:0]        obs_install_state_eff;
    logic [2:0]        obs_req_class_q;
    logic              obs_fill_pass_dirty_q;
    logic [15:0]       obs_sn_return_q;
    logic obs_fill_seen_q;
    logic obs_fill_done_q;
    logic obs_drain_seen_q;
    logic obs_drain_done_q;

    // ------------------------------------------------------------------
    // DUT -- instantiated without parameter overrides: the committed flat
    // is pre-specialized to the tiny formal geometry by specialize_params
    // (which also strips the parameter declarations so yosys bind fires).
    // ------------------------------------------------------------------
    l1_control dut (
        .clk                     (clk),
        .rst_n                   (rst_n),
        .ctrl_fill_inflight      (1'b1), // formal env: fills complete without a fabric; BUG-002 class out of scope
        .req_valid               (req_valid),
        .req_addr                (req_addr),
        .req_we                  (req_we),
        .req_be                  (req_be),
        .req_maint               (req_maint),
        .req_wdata               (64'd0), // tied: ap_hit_wr checks the merge payload against the latched request, which is tied the same way; no property claims data values
        .ctrl_req_ready          (ctrl_req_ready),
        .ctrl_rsp_valid          (ctrl_rsp_valid),
        .ctrl_rsp_data           (ctrl_rsp_data),
        .ctrl_rsp_err            (),
        .ctrl_tag_a_set          (ctrl_tag_a_set),
        .ctrl_tag_a_tag_state    (tag_a_tag_state),
        .ctrl_tag_a_wr_en        (ctrl_tag_a_wr_en),
        .ctrl_tag_a_wr_way_onehot(ctrl_tag_a_wr_way_onehot),
        .ctrl_tag_a_wr_set       (ctrl_tag_a_wr_set),
        .ctrl_tag_a_wr_tag_state (ctrl_tag_a_wr_tag_state),
        .ctrl_data_a_addr        (ctrl_data_a_addr),
        .ctrl_data_a_way         (ctrl_data_a_way),
        .ctrl_data_a_rdata       (data_a_rdata), // free: the victim-CD source assertion compares against this gather data
        .ctrl_data_a_wr_en       (ctrl_data_a_wr_en),
        .ctrl_data_a_wr_way_onehot(ctrl_data_a_wr_way_onehot),
        .ctrl_data_a_wr_addr     (ctrl_data_a_wr_addr),
        .ctrl_data_a_wr_wdata    (ctrl_data_a_wr_wdata),
        .ctrl_data_a_wr_be       (ctrl_data_a_wr_be),
        .ctrl_tag_b_req          (ctrl_tag_b_req),
        .ctrl_tag_b_set          (ctrl_tag_b_set),
        .ctrl_tag_b_tag_state    (tag_b_tag_state),
        .ctrl_data_b_addr        (ctrl_data_b_addr),
        .ctrl_data_b_way         (ctrl_data_b_way),
        .ctrl_data_b_rdata       (64'd0), // tied: CD data values are never claimed
        .ctrl_repl_req           (ctrl_repl_req),
        .ctrl_repl_set           (),
        .ctrl_repl_way           (repl_way),
        .ctrl_repl_hit           (ctrl_repl_hit),
        .ctrl_repl_update        (ctrl_repl_update),
        .ctrl_repl_hit_way       (ctrl_repl_hit_way),
        .ctrl_victim_load        (ctrl_victim_load),
        .ctrl_victim_addr_in     (ctrl_victim_addr_in),
        .ctrl_victim_beat_idx    (3'd0),
        .ctrl_victim_beat_data   (ctrl_victim_beat_data),
        .ctrl_fill_start         (ctrl_fill_start),
        .ctrl_fill_addr          (ctrl_fill_addr),
        .ctrl_req_class          (ctrl_req_class),
        .ctrl_fill_done          (fill_done),
        .ctrl_fill_pass_dirty    (fill_pass_dirty),
        .ctrl_fill_beat_valid    (fill_beat_valid),
        .ctrl_fill_beat_idx      (fill_beat_idx),
        .ctrl_drain_start        (ctrl_drain_start),
        .ctrl_drain_done         (drain_done),
        .ctrl_drain_clean        (),
        // no bus-error contract in this harness (amber TASK-008)
        .ctrl_fill_err           (1'b0),
        .ctrl_drain_err          (1'b0),
        .ctrl_snoop_req          (snoop_req),
        .ctrl_snoop_ready        (ctrl_snoop_ready),
        .ctrl_snoop_type         (snoop_type),
        .ctrl_snoop_addr         (snoop_addr),
        .ctrl_crresp             (ctrl_crresp),
        .ctrl_cddata             (ctrl_cddata),
        .ctrl_cdlast             (ctrl_cdlast),
        .ctrl_cdvalid            (ctrl_cdvalid),
        .ctrl_cdready            (cdready),
        .ctrl_init_busy          (ctrl_init_busy),
        .ctrl_init_set           (ctrl_init_set),
        .ctrl_state              (ctrl_state),
        .state_q                  (obs_state_q),
        .req_maint_q              (obs_req_maint_q),
        .req_set                  (obs_req_set),
        .req_tag                  (obs_req_tag),
        .req_we_q                 (obs_req_we_q),
        .req_be_q                 (obs_req_be_q),
        .req_wdata_q              (obs_req_wdata_q),
        .upgr_q                   (obs_upgr_q),
        .hit_state_q              (obs_hit_state_q),
        .hit_way_q                (obs_hit_way_q),
        .hit_way_onehot           (obs_hit_way_onehot),
        .victim_way_q             (obs_victim_way_q),
        .victim_tag_q             (obs_victim_tag_q),
        .victim_way_onehot        (obs_victim_way_onehot),
        .victim_valid             (obs_victim_valid),
        .victim_buf_addr          (obs_victim_buf_addr),
        .victim_sn_word           (obs_victim_sn_word),
        .sn_set_q                 (obs_sn_set_q),
        .sn_hit_tag_q             (obs_sn_hit_tag_q),
        .sn_hit_way_q             (obs_sn_hit_way_q),
        .sn_hit_way_onehot        (obs_sn_hit_way_onehot),
        .sn_hit_any_q             (obs_sn_hit_any_q),
        .sn_pf_q                  (obs_sn_pf_q),
        .sn_stale_q               (obs_sn_stale_q),
        .sn_victim_q              (obs_sn_victim_q),
        .sn_upgr_line_q           (obs_sn_upgr_line_q),
        .sn_beat_q                (obs_sn_beat_q),
        .sn_beat_gated            (obs_sn_beat_gated),
        .sn_complete              (obs_sn_complete),
        .sn_wr_tag                (obs_sn_wr_tag),
        .sn_ref_q                 (obs_sn_ref_q),
        .sn_ref_grant             (obs_sn_ref_grant),
        .sn_type_q                (obs_sn_type_q),
        .w_sn_nxt                 (obs_w_sn_nxt),
        .sn_pf_gnt_match          (obs_sn_pf_gnt_match),
        .sn_stale_gnt             (obs_sn_stale_gnt),
        .sn_upgr_line_gnt         (obs_sn_upgr_line_gnt),
        .victim_match             (obs_victim_match),
        .sn_hit_any               (obs_sn_hit_any),
        .sn_hit_state             (obs_sn_hit_state),
        .pf_active                (obs_pf_active),
        .pf_addr                  (obs_pf_addr),
        .pf_state                 (obs_pf_state),
        .pf_match                 (obs_pf_match),
        .pf_data_valid            (obs_pf_data_valid),
        .pend_vld_q               (obs_pend_vld_q),
        .pend_state_q             (obs_pend_state_q),
        .install_state_eff        (obs_install_state_eff),
        .req_class_q              (obs_req_class_q),
        .fill_pass_dirty_q        (obs_fill_pass_dirty_q),
        .sn_return_q              (obs_sn_return_q),
        .fill_seen_q              (obs_fill_seen_q),
        .fill_done_q              (obs_fill_done_q),
        .drain_seen_q             (obs_drain_seen_q),
        .drain_done_q             (obs_drain_done_q)
    );

    // ------------------------------------------------------------------
    // Internal observability. The DUT flat is parameter-specialized (see
    // the Makefile) and l1_control.sby exposes the internal signals
    // below as DUT output ports; yosys has no hierarchical references and
    // its bind statement never fires on any target (verified in Task 13),
    // so expose + a plain property-module instantiation is the mechanism.
    // ------------------------------------------------------------------

    // ------------------------------------------------------------------
    // Proof (1): no stale data after an external write. When an
    // invalidating snoop completes on an installed line, that (set, tag)
    // is poisoned; until any (re)install writes the set, no way of the set
    // may present the poisoned tag in a valid MESI state. The check runs on
    // the exact tag-array model above, so a dropped or misdirected
    // invalidation write fails here. The completion condition uses the
    // exposed DUT internals.
    // ------------------------------------------------------------------
    localparam [3:0] W_CS_LOOKUP = 4'd2;
    localparam [3:0] W_CS_SNOOP  = 4'd10;
    localparam [2:0] W_ST_I      = 3'b000;

    reg             poison_vld;
    reg [SET_INDEX_WIDTH-1:0] poison_set;
    reg [TAG_WIDTH-1:0]       poison_tag;

    wire f_inv_complete = (ctrl_state == W_CS_SNOOP) && obs_sn_complete
                          && obs_sn_hit_any_q && !obs_sn_pf_q && !obs_sn_stale_q
                          && !obs_sn_victim_q && !obs_sn_upgr_line_q
                          && (obs_w_sn_nxt == W_ST_I);

    always @(posedge clk) begin
        if (!rst_n) begin
            poison_vld <= 1'b0;
        end else begin
            if (poison_vld && ctrl_tag_a_wr_en
                && (ctrl_tag_a_wr_set == poison_set))
                poison_vld <= 1'b0;   // a (re)install to the set ends the watch
            if (f_inv_complete) begin
                poison_vld <= 1'b1;   // new watch outranks the clear above
                poison_set <= obs_sn_set_q;
                poison_tag <= obs_sn_hit_tag_q;
            end
        end
    end

    wire [TAG_STATE_WIDTH-1:0] w_pway0 = tag_model[poison_set];
    wire [TAG_STATE_WIDTH-1:0] w_pway1 = tag_model[SETS + poison_set];
    wire w_poisoned = poison_vld
        && (((w_pway0[TAG_STATE_WIDTH-1 -: TAG_WIDTH] == poison_tag)
             && (w_pway0[2:0] != W_ST_I))
            || ((w_pway1[TAG_STATE_WIDTH-1 -: TAG_WIDTH] == poison_tag)
                && (w_pway1[2:0] != W_ST_I)));

    always @(posedge clk) begin
        if (rst_n)
            ap_no_stale_after_ext_write: assert (!w_poisoned);
    end

    // the poisoned line is looked up (and, per the assertion, misses)
    always @(posedge clk) begin
        if (rst_n)
            cp_poisoned_lookup: cover (poison_vld && (ctrl_state == W_CS_LOOKUP)
                                       && (obs_req_set == poison_set));
    end

    // ------------------------------------------------------------------
    // Proof (2), amber TASK-005: the accept-cycle classification. Every
    // cycle of a hit service, the tag model holds the latched request's
    // tag at the latched hit way in the latched hit state, and that state
    // is valid (S/E/M) -- owned (E/M) for a write hit. Nothing writes the
    // tag array in IDLE or HIT_RD, so the accept-cycle read and the
    // service see the same entry; a hit classified off the wrong set,
    // tag or way fails here.
    // ------------------------------------------------------------------
    localparam [3:0] W_CS_HIT_RD = 4'd3;
    localparam [3:0] W_CS_HIT_WR = 4'd4;
    wire [TAG_STATE_WIDTH-1:0] w_hit_entry =
        tag_model[obs_hit_way_q*SETS + obs_req_set];
    always @(posedge clk) begin
        if (rst_n) begin
            ap_hit_matches_tags: assert (!((ctrl_state == W_CS_HIT_RD)
                                           || (ctrl_state == W_CS_HIT_WR))
                || ((w_hit_entry[TAG_STATE_WIDTH-1 -: TAG_WIDTH] == obs_req_tag)
                    && (w_hit_entry[2:0] == obs_hit_state_q)
                    && (obs_hit_state_q != W_ST_I)));
            ap_hit_wr_owned: assert (!(ctrl_state == W_CS_HIT_WR)
                || (obs_hit_state_q == 3'b010) || (obs_hit_state_q == 3'b011));
        end
    end

    // ------------------------------------------------------------------
    // amber TASK-009, the commit window on the exact tag model: a write
    // whose fill commits with no snoop effect recorded against it (no
    // pend at FILL_WRITE, so the line installs owned) is answered by a
    // write hit on its replay -- the store performs on the line it was
    // granted, never misses and fetches again. The liveness harness
    // proves no snoop is granted from the completion to the response;
    // this is the half it cannot prove (its replay is assumed to hit).
    // ------------------------------------------------------------------
    localparam [3:0] W_CS_FILL_WRITE = 4'd8;
    reg f_own_wr;
    always @(posedge clk) begin
        if (!rst_n) f_own_wr <= 1'b0;
        else if (ctrl_rsp_valid) f_own_wr <= 1'b0;
        else if ((ctrl_state == W_CS_FILL_WRITE) && obs_req_we_q
                 && !obs_pend_vld_q)
            f_own_wr <= 1'b1;
    end
    always @(posedge clk) begin
        if (rst_n) begin
            ap_cw_owned_store_hits: assert (!(f_own_wr && ctrl_rsp_valid)
                                            || (ctrl_state == W_CS_HIT_WR));
            ap_cw_owned_no_refill: assert (!(f_own_wr && ctrl_fill_start));
            cp_cw_owned_store: cover (f_own_wr && ctrl_rsp_valid);
        end
    end

    // ------------------------------------------------------------------
    // Proof (3), amber TASK-004: the clean-all walk on the exact tag
    // model. Termination is the conjunction of: nothing writes M while the
    // walk runs (ap_clean_no_new_m), every commit leaves the cleaned way
    // non-M (ap_clean_commit), the gather only ever stages an M line
    // (ap_clean_gather_m) and the per-state residence bounds of the
    // liveness wrapper; the walk's completeness claim is
    // ap_clean_rsp_no_m -- when it responds, no line is Modified.
    // ------------------------------------------------------------------
    localparam [3:0] W_CS_CLEAN_GATHER = 4'd13;
    localparam [3:0] W_CS_CLEAN_COMMIT = 4'd14;
    localparam [3:0] W_CS_CLEAN_RSP    = 4'd15;
    localparam [2:0] W_ST_E = 3'b010;
    localparam [2:0] W_ST_M = 3'b011;

    wire [TAG_STATE_WIDTH-1:0] w_cl_entry =
        tag_model[obs_victim_way_q*SETS + obs_req_set];
    reg f_any_m;
    integer ci;
    always @(*) begin
        f_any_m = 1'b0;
        for (ci = 0; ci < SETS*WAYS; ci = ci+1)
            if (tag_model[ci][2:0] == W_ST_M) f_any_m = 1'b1;
    end

    always @(posedge clk) begin
        if (rst_n) begin
            ap_clean_gather_m: assert (!(ctrl_state == W_CS_CLEAN_GATHER)
                || (w_cl_entry == {obs_victim_tag_q, W_ST_M}));
            ap_clean_commit: assert (!(ctrl_state == W_CS_CLEAN_COMMIT)
                || ((ctrl_tag_a_wr_en == (w_cl_entry == {obs_victim_tag_q, W_ST_M}))
                    && (!ctrl_tag_a_wr_en
                        || ((ctrl_tag_a_wr_set == obs_req_set)
                            && (ctrl_tag_a_wr_way_onehot == obs_victim_way_onehot)
                            && (ctrl_tag_a_wr_tag_state == {obs_victim_tag_q, W_ST_E})))));
            ap_clean_no_new_m: assert (!(obs_req_maint_q && ctrl_tag_a_wr_en)
                || (ctrl_tag_a_wr_tag_state[2:0] != W_ST_M));
            ap_clean_rsp_no_m: assert (!(ctrl_state == W_CS_CLEAN_RSP) || !f_any_m);
            ap_clean_no_buffer: assert (!(obs_req_maint_q && obs_victim_match));
        end
    end

    // the walk really cleans a line and then completes
    reg f_cl_wrote;
    always @(posedge clk) begin
        if (!rst_n) f_cl_wrote <= 1'b0;
        else if (ctrl_state == W_CS_CLEAN_COMMIT && ctrl_tag_a_wr_en) f_cl_wrote <= 1'b1;
        else if (ctrl_state == W_CS_CLEAN_RSP) f_cl_wrote <= 1'b0;
    end
    always @(posedge clk) begin
        if (rst_n) begin
            cp_clean_commit_wr: cover (ctrl_state == W_CS_CLEAN_COMMIT && ctrl_tag_a_wr_en);
            cp_clean_rsp_after_wr: cover (ctrl_state == W_CS_CLEAN_RSP && f_cl_wrote);
        end
    end

    // ------------------------------------------------------------------
    // amber BUG-009 (Chinnakonda §7.8; IHI0022 C6: a snoop that arrives
    // before a transaction's first response beat is ordered ahead of it),
    // PF_GUARD=1 only. A snoop granted in MISS_FILL on the line of the
    // true fill in flight, before any of that fill's beats has landed, is
    // answered not present -- the Invalid row (CRRESP 0: no DataTransfer,
    // no PassDirty, no IsShared, no WasUnique), no CD beat -- and leaves
    // no effect recorded against the pending fill, which then installs its
    // own state.
    //
    // "No beat landed" is the HARNESS's count of this fill's R beats (the
    // fill_beat_valid strobes since ctrl_fill_start), never the DUT's
    // pf_data_valid: reading the gate's own operand would make the
    // property a tautology. The fill's line is latched from the AR the
    // DUT presents (ctrl_fill_addr at ctrl_fill_start). A beat strobed in
    // the grant cycle itself has not landed (it is written at that edge).
    // True fills only: the no-data CleanUnique upgrade keeps the line
    // installed S and is answered from the tag hit (sn_upgr_line).
    // ------------------------------------------------------------------
    localparam [3:0] W_CS_MISS_FILL = 4'd7;
    localparam [2:0] W_ST_S         = 3'b001;
    localparam [2:0] W_RC_CLEAN_UNIQUE = 3'd2;   // amber_ace_req_t
    localparam [2:0] W_RC_MAKE_UNIQUE  = 3'd3;
    localparam [2:0] W_RC_RNSD         = 3'd6;

    reg [3:0]           f_zb_beats;     // this fill's landed beats (harness)
    reg [TAG_WIDTH+SET_INDEX_WIDTH-1:0] f_zb_line;  // this fill's line
    reg                 f_zb_pd;        // PassDirty seen on this fill
    always @(posedge clk) begin
        if (!rst_n) begin
            f_zb_beats <= 4'd0;
            f_zb_line  <= '0;
            f_zb_pd    <= 1'b0;
        end else if (ctrl_fill_start) begin
            f_zb_beats <= 4'd0;
            f_zb_line  <= ctrl_fill_addr[ADDR_WIDTH-1:6];
            f_zb_pd    <= 1'b0;
        end else begin
            if (fill_beat_valid && (f_zb_beats != 4'hF))
                f_zb_beats <= f_zb_beats + 4'd1;
            // the RTL samples RRESP[2] in MISS_FILL past its first cycle
            // (the start cycle, excluded by this branch)
            if (fill_pass_dirty && (ctrl_state == W_CS_MISS_FILL))
                f_zb_pd <= 1'b1;
        end
    end
    wire [3:0] f_zb_beats_now = ctrl_fill_start ? 4'd0 : f_zb_beats;
    wire [TAG_WIDTH+SET_INDEX_WIDTH-1:0] f_zb_line_now =
        ctrl_fill_start ? ctrl_fill_addr[ADDR_WIDTH-1:6] : f_zb_line;
    wire f_zb_true_fill = (ctrl_req_class != W_RC_CLEAN_UNIQUE)
                       && (ctrl_req_class != W_RC_MAKE_UNIQUE);
    wire f_zb_on_line = (ctrl_state == W_CS_MISS_FILL) && f_zb_true_fill
                     && (snoop_addr[ADDR_WIDTH-1:6] == f_zb_line_now);
    // the zero-beat grant, and a later grant on the line once beats landed
    wire f_zb_gnt   = ctrl_snoop_ready && f_zb_on_line && (f_zb_beats_now == 4'd0);
    wire f_zb_beatd = ctrl_snoop_ready && f_zb_on_line && (f_zb_beats_now != 4'd0);

    // service window: from the cycle after the grant through the first
    // cycle back out of CTRL_SNOOP (the pend register is written at the
    // completing edge, so the return cycle is where an effect shows)
    reg       f_zb_live;
    reg       f_zb_pv;      // pend_vld_q at the grant
    reg [2:0] f_zb_ps;      // pend_state_q at the grant
    // this fill saw a zero-beat grant / a beat-landed grant on its line
    reg       f_zb_fill, f_zb_later;
    always @(posedge clk) begin
        if (!rst_n) begin
            f_zb_live <= 1'b0; f_zb_pv <= 1'b0; f_zb_ps <= 3'd0;
            f_zb_fill <= 1'b0; f_zb_later <= 1'b0;
        end else begin
            if (f_zb_gnt) begin
                f_zb_live <= 1'b1;
                f_zb_pv   <= obs_pend_vld_q;
                f_zb_ps   <= obs_pend_state_q;
            end else if (ctrl_state != W_CS_SNOOP) begin
                f_zb_live <= 1'b0;
            end
            if (ctrl_state == W_CS_FILL_WRITE) begin
                f_zb_fill <= 1'b0; f_zb_later <= 1'b0;
            end else begin
                if (f_zb_gnt)   f_zb_fill  <= 1'b1;
                if (f_zb_beatd) f_zb_later <= 1'b1;
            end
        end
    end

    // the fill's own install state (MAS ch03/03, as S3b): ReadNotShared-
    // Dirty without PassDirty installs Shared (READ_FILL_E=0), every other
    // true fill installs Modified
    wire [2:0] f_zb_own_state =
        ((ctrl_req_class == W_RC_RNSD) && !f_zb_pd) ? W_ST_S : W_ST_M;

    generate if (F_PFG) begin : g_zb
        always @(posedge clk) begin
            if (rst_n) begin
                // (a) the grant-cycle answer is the Invalid row
                ap_zb_not_present: assert (!f_zb_gnt || (ctrl_crresp == 5'b00000));
                // (b) the service is not a bypass service and moves no data
                ap_zb_no_bypass: assert (!(f_zb_live && (ctrl_state == W_CS_SNOOP))
                    || (!obs_sn_pf_q && !ctrl_cdvalid));
                // (c) no effect recorded against the pending fill
                ap_zb_no_pend: assert (!f_zb_live
                    || ((obs_pend_vld_q == f_zb_pv) && (obs_pend_state_q == f_zb_ps)));
                // (d) the fill installs its own state, unaffected (when no
                // snoop found a landed beat on the line -- that one may
                // legitimately arm an effect)
                ap_zb_fill_own: assert (!((ctrl_state == W_CS_FILL_WRITE)
                                          && f_zb_fill && !f_zb_later)
                    || (ctrl_tag_a_wr_en && !obs_pend_vld_q
                        && (ctrl_tag_a_wr_set == f_zb_line[SET_INDEX_WIDTH-1:0])
                        && (ctrl_tag_a_wr_tag_state
                            == {f_zb_line[TAG_WIDTH+SET_INDEX_WIDTH-1:SET_INDEX_WIDTH],
                                f_zb_own_state})));
                cp_zb_gnt: cover (f_zb_gnt);
                cp_zb_fill_own: cover ((ctrl_state == W_CS_FILL_WRITE)
                                       && f_zb_fill && !f_zb_later);
            end
        end
    end endgenerate

    amber_control_props #(.F_RFE(F_RFE)) props (
        .clk                      (clk),
        .rst_n                    (rst_n),
        .ctrl_state               (ctrl_state),
        // the DUT's request class: unconnected before 2026-12-12, which left
        // the class-dependent assumptions (f_no_data_fill and its beat
        // rules, as_pass_dirty_scope) on a free input -- sound but loose
        .ctrl_req_class           (ctrl_req_class),
        .state_q                  (obs_state_q),
        .req_valid                (req_valid),
        .ctrl_req_ready           (ctrl_req_ready),
        .ctrl_rsp_valid           (ctrl_rsp_valid),
        .ctrl_tag_a_wr_en         (ctrl_tag_a_wr_en),
        .ctrl_tag_a_wr_set        (ctrl_tag_a_wr_set),
        .ctrl_tag_a_wr_way_onehot (ctrl_tag_a_wr_way_onehot),
        .ctrl_tag_a_wr_tag_state  (ctrl_tag_a_wr_tag_state),
        .ctrl_data_a_wr_en        (ctrl_data_a_wr_en),
        .ctrl_data_a_wr_be        (ctrl_data_a_wr_be),
        .ctrl_data_a_wr_wdata     (ctrl_data_a_wr_wdata),
        .ctrl_fill_start          (ctrl_fill_start),
        .ctrl_fill_done           (fill_done),
        .ctrl_fill_pass_dirty     (fill_pass_dirty),
        .ctrl_fill_beat_valid     (fill_beat_valid),
        .ctrl_fill_beat_idx       (fill_beat_idx),
        .ctrl_drain_start         (ctrl_drain_start),
        .ctrl_drain_done          (drain_done),
        .snoop_req                (snoop_req),
        .snoop_type               (snoop_type),
        .ctrl_snoop_ready         (ctrl_snoop_ready),
        .ctrl_crresp              (ctrl_crresp),
        .ctrl_cdvalid             (ctrl_cdvalid),
        .ctrl_cdlast              (ctrl_cdlast),
        .ctrl_cddata              (ctrl_cddata),
        .cdready                  (cdready),
        .req_set                  (obs_req_set),
        .req_tag                  (obs_req_tag),
        .req_we_q                 (obs_req_we_q),
        .req_be_q                 (obs_req_be_q),
        .req_wdata_q              (obs_req_wdata_q),
        .upgr_q                   (obs_upgr_q),
        .hit_state_q              (obs_hit_state_q),
        .hit_way_q                (obs_hit_way_q),
        .hit_way_onehot           (obs_hit_way_onehot),
        .victim_way_q             (obs_victim_way_q),
        .victim_tag_q             (obs_victim_tag_q),
        .victim_way_onehot        (obs_victim_way_onehot),
        .victim_valid             (obs_victim_valid),
        .victim_buf_addr          (obs_victim_buf_addr),
        .victim_sn_word           (obs_victim_sn_word),
        .sn_set_q                 (obs_sn_set_q),
        .sn_hit_tag_q             (obs_sn_hit_tag_q),
        .sn_hit_way_q             (obs_sn_hit_way_q),
        .sn_hit_way_onehot        (obs_sn_hit_way_onehot),
        .sn_hit_any_q             (obs_sn_hit_any_q),
        .sn_pf_q                  (obs_sn_pf_q),
        .sn_stale_q               (obs_sn_stale_q),
        .sn_victim_q              (obs_sn_victim_q),
        .sn_upgr_line_q           (obs_sn_upgr_line_q),
        .sn_beat_q                (obs_sn_beat_q),
        .sn_beat_gated            (obs_sn_beat_gated),
        .sn_complete              (obs_sn_complete),
        .sn_wr_tag                (obs_sn_wr_tag),
        .sn_ref_q                 (obs_sn_ref_q),
        .sn_ref_grant             (obs_sn_ref_grant),
        .sn_type_q                (obs_sn_type_q),
        .w_sn_nxt                 (obs_w_sn_nxt),
        .sn_pf_gnt_match          (obs_sn_pf_gnt_match),
        .sn_stale_gnt             (obs_sn_stale_gnt),
        .sn_upgr_line_gnt         (obs_sn_upgr_line_gnt),
        .victim_match             (obs_victim_match),
        .sn_hit_any               (obs_sn_hit_any),
        .sn_hit_state             (obs_sn_hit_state),
        .pf_active                (obs_pf_active),
        .pf_addr                  (obs_pf_addr),
        .pf_state                 (obs_pf_state),
        .pf_match                 (obs_pf_match),
        .pf_data_valid            (obs_pf_data_valid),
        .pend_vld_q               (obs_pend_vld_q),
        .pend_state_q             (obs_pend_state_q),
        .install_state_eff        (obs_install_state_eff),
        .req_class_q              (obs_req_class_q),
        .fill_pass_dirty_q        (obs_fill_pass_dirty_q),
        .sn_return_q              (obs_sn_return_q),
        .fill_seen_q              (obs_fill_seen_q),
        .fill_done_q              (obs_fill_done_q),
        .drain_seen_q             (obs_drain_seen_q),
        .drain_done_q             (obs_drain_done_q)
    );

endmodule

// ===========================================================================
// Property module: bound into l1_control (ports resolve in DUT scope)
// ===========================================================================
//
// Assumption inventory (environment obligations; each recorded):
//   - house reset protocol;
//   - A-fill: done only after start, one pulse per launch, forced within 12
//     cycles of the start (fair partner), and only as RLAST (all 8 beats
//     delivered first); beats arrive in order 0..7, one strobe per beat,
//     only between start and done (AXI R-channel contract);
//   - A-drain: done only after start, forced within 6 cycles;
//   - A-cdready: stalled at most 1 cycle (fair manager);
//   - A-snoop (fair arbitration): a grant may follow a previous grant only
//     after >= 6 cycles, and at most 2 grants per accepted CPU request;
//   - A-drain is re-armed by FILL_WRITE (a miss) or CLEAN_COMMIT (a
//     clean-all line, amber TASK-004);
//   - A-cpu (fair arbitration): req_valid only raises at IDLE or HIT_RD
//     (the back-to-back accept, amber TASK-005) and only one request is
//     outstanding -- the next may be presented in the previous one's
//     response cycle.
//
// The bounded-liveness assertions are the contrapositive of deadlock/
// livelock: under these fair constraints no state residence and no whole
// request can exceed its bound. Bounds are generous on purpose (the honest
// path uses ~half); a FAIL means the RTL can actually be starved/stuck.
//
module amber_control_props #(
    parameter bit F_RFE = 1'b0
) (
    input  logic        clk,
    input  logic        rst_n,
    input  logic [3:0]  ctrl_state,
    input  logic [15:0] state_q,
    input  logic        req_valid,
    input  logic        ctrl_req_ready,
    input  logic        ctrl_rsp_valid,
    input  logic        ctrl_tag_a_wr_en,
    input  logic [3:0]  ctrl_tag_a_wr_set,
    input  logic [1:0]  ctrl_tag_a_wr_way_onehot,
    input  logic [24:0] ctrl_tag_a_wr_tag_state,
    input  logic        ctrl_data_a_wr_en,
    input  logic [7:0]  ctrl_data_a_wr_be,
    input  logic [63:0] ctrl_data_a_wr_wdata,
    input  logic        ctrl_fill_start,
    input  logic        ctrl_fill_done,
    input  logic        ctrl_fill_pass_dirty,
    input  logic        ctrl_fill_beat_valid,
    input  logic [2:0]  ctrl_fill_beat_idx,
    input  logic [2:0]  ctrl_req_class,
    input  logic        ctrl_drain_start,
    input  logic        ctrl_drain_done,
    input  logic        snoop_req,
    input  logic [2:0]  snoop_type,
    input  logic        ctrl_snoop_ready,
    input  logic [4:0]  ctrl_crresp,
    input  logic        ctrl_cdvalid,
    input  logic        ctrl_cdlast,
    input  logic [63:0] ctrl_cddata,
    input  logic        cdready,
    input  logic [3:0]  req_set,
    input  logic [21:0] req_tag,
    input  logic        req_we_q,
    input  logic [7:0]  req_be_q,
    input  logic [63:0] req_wdata_q,
    input  logic        upgr_q,
    input  logic [2:0]  hit_state_q,
    input  logic        hit_way_q,
    input  logic [1:0]  hit_way_onehot,
    input  logic        victim_way_q,
    input  logic [21:0] victim_tag_q,
    input  logic [1:0]  victim_way_onehot,
    input  logic        victim_valid,
    input  logic [31:0] victim_buf_addr,
    input  logic [63:0]  victim_sn_word,
    input  logic [3:0]  sn_set_q,
    input  logic [21:0] sn_hit_tag_q,
    input  logic        sn_hit_way_q,
    input  logic [1:0]  sn_hit_way_onehot,
    input  logic        sn_hit_any_q,
    input  logic        sn_pf_q,
    input  logic        sn_stale_q,
    input  logic        sn_victim_q,
    input  logic        sn_upgr_line_q,
    input  logic [2:0]  sn_beat_q,
    input  logic        sn_beat_gated,
    input  logic        sn_complete,
    input  logic        sn_wr_tag,
    input  logic [2:0]  sn_ref_q,
    input  logic [2:0]  sn_ref_grant,
    input  logic [2:0]  sn_type_q,
    input  logic [2:0]  w_sn_nxt,
    input  logic        sn_pf_gnt_match,
    input  logic        sn_stale_gnt,
    input  logic        sn_upgr_line_gnt,
    input  logic        victim_match,
    input  logic        sn_hit_any,
    input  logic [2:0]  sn_hit_state,
    input  logic        pf_active,
    input  logic [25:0] pf_addr,
    input  logic [2:0]  pf_state,
    input  logic        pf_match,
    input  logic [7:0]  pf_data_valid,
    input  logic        pend_vld_q,
    input  logic [2:0]  pend_state_q,
    input  logic [2:0]  install_state_eff,
    input  logic [2:0]  req_class_q,
    input  logic        fill_pass_dirty_q,
    input  logic [15:0] sn_return_q,
    input  logic        fill_seen_q,
    input  logic        fill_done_q,
    input  logic        drain_seen_q,
    input  logic        drain_done_q
);

    localparam SETS       = 16;
    localparam WAYS       = 2;
    localparam TAGW       = 22;
    localparam TAGSW      = 25;
    localparam FILL_BEATS = 8;

    // amber_ace_req_t encodings (l1_pkg)
    localparam [2:0] ACE_READ_SHARED          = 3'd0;
    localparam [2:0] ACE_READ_UNIQUE          = 3'd1;
    localparam [2:0] ACE_CLEAN_UNIQUE         = 3'd2;
    localparam [2:0] ACE_MAKE_UNIQUE          = 3'd3;
    localparam [2:0] ACE_WRITE_BACK           = 3'd4;
    localparam [2:0] ACE_EVICT                = 3'd5;
    localparam [2:0] ACE_READ_NOT_SHARED_DIRTY= 3'd6;

    // ctrl_state_t encodings (l1_pkg)
    localparam [3:0] CS_IDLE        = 4'd0;
    localparam [3:0] CS_LOOKUP      = 4'd2;
    localparam [3:0] CS_HIT_RD      = 4'd3;
    localparam [3:0] CS_HIT_WR      = 4'd4;
    localparam [3:0] CS_MISS_VICTIM = 4'd5;
    localparam [3:0] CS_MISS_DRAIN  = 4'd6;
    localparam [3:0] CS_MISS_FILL   = 4'd7;
    localparam [3:0] CS_FILL_WRITE  = 4'd8;
    localparam [3:0] CS_REPLAY      = 4'd9;
    localparam [3:0] CS_SNOOP       = 4'd10;
    localparam [3:0] CS_ERROR       = 4'd11;

    // cache_state_t encodings (l1_pkg)
    localparam [2:0] ST_I = 3'b000;
    localparam [2:0] ST_S = 3'b001;
    localparam [2:0] ST_E = 3'b010;
    localparam [2:0] ST_M = 3'b011;

    localparam [15:0] OH_MISS_DRAIN = 16'h0040;
    localparam [15:0] OH_CLEAN_SCAN = 16'h1000;
    localparam [3:0]  CS_CLEAN_SCAN   = 4'd12;
    localparam [3:0]  CS_CLEAN_COMMIT = 4'd14;
    localparam [3:0]  CS_CLEAN_RSP    = 4'd15;

    // ------------------------------------------------------------------
    // Independent spec copy of the HAS Table 3.0 CRRESP decode. l1_pkg
    // is the RTL authority; this copy is the formal cross-check: a wiring
    // change to the pkg function fails ap_grant_crresp. Verified cell for
    // cell against l1_pkg.amber_snoop_crresp (IHI0022 bit order
    // {WU[4], IS[3], PD[2], Err[1], DT[0]}).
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
    // Formal infrastructure (house pattern)
    // ------------------------------------------------------------------
    reg [7:0] f_past_valid = 0;
    always @(posedge clk)
        f_past_valid <= f_past_valid + (f_past_valid < 8'hFF);

    initial assume (!rst_n);
    always @(posedge clk) begin
        if (f_past_valid >= 2) assume (rst_n);
    end

    // =========================================================================
    // Environment assumptions (fair arbitration + well-behaved partners)
    // =========================================================================

    // ---- fill partner ----
    wire f_no_data_fill = (ctrl_req_class == ACE_CLEAN_UNIQUE)
                       || (ctrl_req_class == ACE_MAKE_UNIQUE);
    reg f_fill_start_seen, f_fill_done_seen;
    reg [3:0] f_fill_wait;
    reg [3:0] f_beat_count;
    always @(posedge clk) begin
        if (!rst_n) begin
            f_fill_start_seen <= 1'b0; f_fill_done_seen <= 1'b0;
            f_fill_wait <= 4'd0; f_beat_count <= 4'd0;
        end else begin
            if (ctrl_fill_start) begin
                f_fill_start_seen <= 1'b1;
                f_fill_wait <= 4'd0;
                f_beat_count <= 4'd0;
            end else if (!f_fill_done_seen && (f_fill_wait != 4'hF)) begin
                f_fill_wait <= f_fill_wait + 4'd1;
            end
            if (ctrl_fill_done) f_fill_done_seen <= 1'b1;
            if (ctrl_fill_beat_valid && (f_beat_count != 4'hF))
                f_beat_count <= f_beat_count + 4'd1;
            if (ctrl_state == CS_FILL_WRITE) begin
                f_fill_start_seen <= 1'b0; f_fill_done_seen <= 1'b0;
                f_fill_wait <= 4'd0; f_beat_count <= 4'd0;
            end
        end
    end

    always @(posedge clk) begin
        if (rst_n) begin
            as_fill_done_after_start: assume (!ctrl_fill_done || f_fill_start_seen);
            as_fill_done_once: assume (!ctrl_fill_done || !f_fill_done_seen);
            // Structural minimum: 8 in-order beat strobes for true fills,
            // or 0 beats for no-data AR CleanUnique/MakeUnique, all BEFORE
            // done. The fair window must exceed the longest path or the
            // assumption set is UNSATISFIABLE.
            as_fill_done_fair: assume (!(f_fill_start_seen && !f_fill_done_seen)
                                       || (f_fill_wait < 12) || ctrl_fill_done);
            as_fill_done_is_rlast: assume (!ctrl_fill_done
                || (f_no_data_fill ? (f_beat_count == 4'd0)
                                   : (f_beat_count == FILL_BEATS)));
            as_no_data_no_beats: assume (!ctrl_fill_beat_valid || !f_no_data_fill);
            as_beat_order: assume (!ctrl_fill_beat_valid
                || (f_fill_start_seen && !f_fill_done_seen && !f_no_data_fill
                    && (ctrl_fill_beat_idx == f_beat_count[2:0])));
            // PassDirty is only meaningful for READ_NOT_SHARED_DIRTY fills.
            as_pass_dirty_scope: assume (!ctrl_fill_pass_dirty
                || (ctrl_req_class == ACE_READ_NOT_SHARED_DIRTY));
        end
    end

    // ---- drain partner ----
    reg f_drain_start_seen, f_drain_done_seen;
    reg [3:0] f_drain_wait;
    always @(posedge clk) begin
        if (!rst_n) begin
            f_drain_start_seen <= 1'b0; f_drain_done_seen <= 1'b0;
            f_drain_wait <= 4'd0;
        end else begin
            if (ctrl_drain_start) begin
                f_drain_start_seen <= 1'b1;
                f_drain_wait <= 4'd0;
            end else if (!f_drain_done_seen && (f_drain_wait != 4'hF)) begin
                f_drain_wait <= f_drain_wait + 4'd1;
            end
            if (ctrl_drain_done) f_drain_done_seen <= 1'b1;
            // FILL_WRITE retires a miss's drain, CLEAN_COMMIT a clean-all's
            if (ctrl_state == CS_FILL_WRITE || ctrl_state == CS_CLEAN_COMMIT) begin
                f_drain_start_seen <= 1'b0; f_drain_done_seen <= 1'b0;
                f_drain_wait <= 4'd0;
            end
        end
    end

    always @(posedge clk) begin
        if (rst_n) begin
            as_drain_done_after_start: assume (!ctrl_drain_done || f_drain_start_seen);
            as_drain_done_once: assume (!ctrl_drain_done || !f_drain_done_seen);
            as_drain_done_fair: assume (!(f_drain_start_seen && !f_drain_done_seen)
                                        || (f_drain_wait < 6) || ctrl_drain_done);
        end
    end

    // ---- CD channel (fair manager) ----
    reg [1:0] f_cd_wait;
    always @(posedge clk) begin
        if (!rst_n) f_cd_wait <= 0;
        else if (ctrl_cdvalid && !cdready) begin
            if (f_cd_wait != 2'h3) f_cd_wait <= f_cd_wait + 1;
        end else f_cd_wait <= 0;
    end

    always @(posedge clk) begin
        if (rst_n)
            as_cdready_fair: assume (!(ctrl_cdvalid && !cdready)
                                     || (f_cd_wait < 1) || cdready);
    end

    // ---- CPU / snoop fair arbitration ----
    reg        f_req_pending;
    wire       f_req_accept = req_valid && ctrl_req_ready;
    always @(posedge clk) begin
        if (!rst_n) f_req_pending <= 1'b0;
        else if (f_req_accept) f_req_pending <= 1'b1;
        else if (ctrl_rsp_valid) f_req_pending <= 1'b0;
    end

    reg [3:0] f_sn_gap;
    reg [1:0] f_sn_per_txn;
    always @(posedge clk) begin
        if (!rst_n) begin
            f_sn_gap <= 4'hF;
            f_sn_per_txn <= 2'd0;
        end else begin
            if (ctrl_snoop_ready) begin
                f_sn_gap <= 4'd0;
                if (f_req_pending && (f_sn_per_txn != 2'h3))
                    f_sn_per_txn <= f_sn_per_txn + 1;
            end else if (f_sn_gap != 4'hF) begin
                f_sn_gap <= f_sn_gap + 4'd1;
            end
            if (f_req_accept) f_sn_per_txn <= 2'd0;
        end
    end

    always @(posedge clk) begin
        if (rst_n) begin
            as_sn_spacing: assume (!snoop_req || (f_sn_gap >= 6));
            as_sn_per_txn: assume (!ctrl_snoop_ready || (f_sn_per_txn < 2));
            // amber TASK-005: a request is presented where control can take
            // it -- IDLE, or HIT_RD (the back-to-back accept) -- and the
            // only overlap allowed is the in-flight request's response
            // cycle (ctrl_rsp_valid), i.e. one request outstanding at a
            // time with zero dead cycles between them
            as_req_at_idle: assume (!req_valid || (ctrl_state == CS_IDLE)
                                    || (ctrl_state == 4'd3));
            as_single_outstanding: assume (!req_valid || !f_req_pending
                                           || ctrl_rsp_valid);
        end
    end

    // =========================================================================
    // Safety properties
    // =========================================================================

    // S0 the one-hot FSM is never corrupted and never enters sticky ERROR.
    // sn_return_q carries the same one-hot discipline: it is reset to
    // OH_IDLE and latched only from a one-hot state_q at the snoop grant.
    // That second clause is not redundant: without it k-induction's
    // arbitrary step state can inject a multi-hot sn_return_q, which
    // state_d then inherits out of CTRL_SNOOP (found by the induction
    // step failing on ap_fsm_onehot -- it is the closing lemma).
    always @(posedge clk) begin
        if (rst_n) begin
            ap_fsm_onehot: assert ((state_q != 16'd0)
                                   && ((state_q & (state_q - 16'd1)) == 16'd0));
            ap_sn_return_onehot: assert ((sn_return_q != 16'd0)
                                         && ((sn_return_q & (sn_return_q - 16'd1)) == 16'd0));
            ap_never_error: assert (ctrl_state != CS_ERROR);
        end
    end

    // S1 the invalidation actually lands: the snoop's final-cycle tag write
    // carries the resolved next state to the probed way.
    always @(posedge clk) begin
        if (rst_n)
            ap_inv_write_lands: assert (!(ctrl_state == CS_SNOOP && sn_complete && sn_wr_tag)
                || (ctrl_tag_a_wr_en
                    && (ctrl_tag_a_wr_set == sn_set_q)
                    && (ctrl_tag_a_wr_way_onehot == sn_hit_way_onehot)
                    && (ctrl_tag_a_wr_tag_state == {sn_hit_tag_q, w_sn_nxt})));
    end

    // S3 fill commit installs exactly the resolved line: the request tag at
    // the (upgrade hit | victim) way, in the effective install state.
    always @(posedge clk) begin
        if (rst_n)
            ap_fill_install: assert (!(ctrl_state == CS_FILL_WRITE)
                || (ctrl_tag_a_wr_en
                    && (ctrl_tag_a_wr_set == req_set)
                    && (ctrl_tag_a_wr_way_onehot == (upgr_q ? hit_way_onehot : victim_way_onehot))
                    && (ctrl_tag_a_wr_tag_state == {req_tag, install_state_eff})));
    end

    // S3b fill install rule (MAS ch03/03 fabric_ace, amber TASK-006),
    // stated independently of the DUT's install_state: with no armed
    // snoop effect, a ReadNotSharedDirty fill without PassDirty installs
    // F_READ_FILL_STATE, and every other fill (PassDirty, ReadUnique,
    // CleanUnique / MakeUnique upgrade) installs Modified. The main flat
    // pins READ_FILL_E=0 (amber's configuration), so F_READ_FILL_STATE is
    // Shared; the _rfe tasks (READ_FILL_E=1, peregrine) make it Exclusive.
    localparam [2:0] F_STATE_S         = 3'b001;
    localparam [2:0] F_STATE_M         = 3'b011;
    localparam [2:0] F_STATE_E         = 3'b010;
    localparam [2:0] F_READ_FILL_STATE = F_RFE ? F_STATE_E : F_STATE_S;
    always @(posedge clk) begin
        if (rst_n)
            ap_fill_install_rule: assert (!(ctrl_state == CS_FILL_WRITE && !pend_vld_q)
                || (ctrl_tag_a_wr_tag_state[2:0] ==
                    ((req_class_q == ACE_READ_NOT_SHARED_DIRTY && !fill_pass_dirty_q)
                        ? F_READ_FILL_STATE : F_STATE_M)));
    end

    // S4 an armed post-commit snoop effect (invalidation-sticks) is what the
    // fill installs.
    always @(posedge clk) begin
        if (rst_n)
            ap_pend_install: assert (!(ctrl_state == CS_FILL_WRITE && pend_vld_q)
                || (ctrl_tag_a_wr_tag_state[2:0] == pend_state_q));
    end

    // S5 pending-fill state accuracy (MAS ch02/02): at the grant the CRRESP
    // reflects the resolved reference state -- pf > stale > victim-buffer >
    // installed hit > Invalid -- checked against the independent spec copy.
    wire [2:0] f_exp_ref = sn_pf_gnt_match ? pf_state  :
                           sn_stale_gnt    ? ST_I      :
                           victim_match    ? ST_M      :
                           sn_hit_any      ? sn_hit_state : ST_I;
    always @(posedge clk) begin
        if (rst_n)
            ap_grant_crresp: assert (!ctrl_snoop_ready
                || ((ctrl_crresp == exp_crresp(f_exp_ref, snoop_type))
                    && (f_exp_ref == sn_ref_grant)));
    end

    // S1b the state a snoop leaves behind, against the independent table
    // (common-ip ISSUE-003). ap_inv_write_lands above compares with the
    // DUT's own w_sn_nxt; this one records the independent reference at the
    // grant and applies exp_next. An installed line is written exactly when
    // its state changes; on a pending fill or an in-flight upgrade, the
    // state the commit will install (the armed effect, else the reference)
    // is what moves.
    reg        f_nx_inst, f_nx_pend, f_nx_chk;
    reg [2:0]  f_nx_ref, f_nx_typ, f_nx_want;
    wire       f_nx_done = (ctrl_state == CS_SNOOP) && sn_complete;
    wire [2:0] f_nx_eff  = (f_nx_pend && pend_vld_q) ? pend_state_q : f_nx_ref;
    wire [2:0] f_nx_nxt  = exp_next(f_nx_eff, f_nx_typ);
    always @(posedge clk) begin
        if (ctrl_snoop_ready) begin
            f_nx_ref  <= f_exp_ref;
            f_nx_typ  <= snoop_type;
            f_nx_pend <= sn_pf_gnt_match || sn_upgr_line_gnt;
            f_nx_inst <= !sn_pf_gnt_match && !sn_stale_gnt && !victim_match
                         && !sn_upgr_line_gnt && sn_hit_any;
        end
        f_nx_chk  <= rst_n && f_nx_done && f_nx_pend;
        f_nx_want <= f_nx_nxt;
    end
    always @(posedge clk) begin
        if (rst_n) begin
            ap_next_array: assert (!f_nx_done
                || (ctrl_tag_a_wr_en == (f_nx_inst && (f_nx_nxt != f_nx_ref))));
            ap_next_array_state: assert (!(f_nx_done && ctrl_tag_a_wr_en)
                || (ctrl_tag_a_wr_tag_state[2:0] == f_nx_nxt));
            ap_next_pend: assert (!f_nx_chk
                || ((pend_vld_q ? pend_state_q : f_nx_ref) == f_nx_want));
            cp_next_array: cover (f_nx_done && f_nx_inst && (f_nx_nxt == ST_S)
                                  && (f_nx_ref == ST_M));
            cp_next_pend:  cover (f_nx_chk && (f_nx_want != f_nx_ref));
            cp_next_dvm_m: cover (f_nx_done && f_nx_inst && (f_nx_ref == ST_M)
                                  && (f_nx_typ == 3'd6));
        end
    end
    generate if (F_RFE) begin : g_rfe
        always @(posedge clk) begin
            if (rst_n)
                cp_next_from_e: cover (f_nx_done && f_nx_inst
                                       && (f_nx_ref == ST_E) && (f_nx_nxt == ST_S));
        end
    end endgenerate

    // S6 CD beat gating: beats present exactly when servable, cdlast on the
    // final beat index (the pf per-beat pf_data_valid gate included).
    always @(posedge clk) begin
        if (rst_n)
            ap_cd_gating: assert (!(ctrl_state == CS_SNOOP)
                || ((ctrl_cdvalid == sn_beat_gated)
                    && (ctrl_cdlast == (sn_beat_q == 3'd7))));
    end

    // S7 the stale-victim entry is answered Invalid, no data transfer.
    // The coupling lemma (sn_stale_q -> sn_ref_q == I) is a grant-cycle
    // latch invariant: k-induction's arbitrary step state otherwise pairs
    // sn_stale_q with an unrelated sn_ref_q. Reachable: both are latched
    // from the same grant where sn_stale_gnt forces sn_ref_grant = I.
    always @(posedge clk) begin
        if (rst_n)
            ap_stale_ref_i: assert (!sn_stale_q || (sn_ref_q == ST_I));
    end

    always @(posedge clk) begin
        if (rst_n)
            ap_stale_nodt: assert (!(ctrl_state == CS_SNOOP && sn_stale_q)
                || !ctrl_crresp[0]);
    end

    // S8 victim-buffer handoff: while the drain is outstanding the snoop's CD
    // beats are sourced from the staged victim line.
    always @(posedge clk) begin
        if (rst_n)
            ap_victim_cd_data: assert (!(ctrl_state == CS_SNOOP && sn_victim_q)
                || (ctrl_cddata == victim_sn_word));
    end

    // S9 write hit: byte merge into the request beat, promote E->M (M keeps
    // its tag entry) at exactly the hit way (the Task-7 one-hot pin).
    always @(posedge clk) begin
        if (rst_n)
            ap_hit_wr: assert (!(ctrl_state == CS_HIT_WR)
                || (ctrl_data_a_wr_en
                    && (ctrl_data_a_wr_be == req_be_q)
                    && (ctrl_data_a_wr_wdata == req_wdata_q)
                    && (ctrl_tag_a_wr_en == (hit_state_q != ST_M))
                    && (ctrl_tag_a_wr_way_onehot == hit_way_onehot)
                    && (ctrl_tag_a_wr_tag_state == {req_tag, ST_M})));
    end

    // =========================================================================
    // Liveness lives in formal_amber_control_live.sv / amber_control_live.sby
    // (a model-free wrapper: the bounded-residence and whole-request bounds
    // quantify over all tag behaviors, so they need no tag store -- and BMC
    // at depth 126 pays for the tag memory's store chains unnecessarily).
    // This file proves the SAFETY properties (incl. the poison invariant,
    // BMC depth 126 in l1_control.sby) and the cover statements.
    // =========================================================================

    // =========================================================================
    // Cover properties
    // =========================================================================

    // a CD beat served from the pending fill
    always @(posedge clk) begin
        if (rst_n)
            cp_pf_cd_beat: cover (ctrl_state == CS_SNOOP && sn_pf_q && ctrl_cdvalid);
    end

    // fill commit honoring an armed post-commit snoop effect
    always @(posedge clk) begin
        if (rst_n)
            cp_pend_commit: cover (ctrl_state == CS_FILL_WRITE && pend_vld_q);
    end

    // amber TASK-004: a snoop granted at the walk's yield point
    always @(posedge clk) begin
        if (rst_n)
            cp_clean_snoop: cover (ctrl_state == CS_SNOOP
                                   && (sn_return_q == OH_CLEAN_SCAN));
    end

    // a snoop detour taken out of the drain wait, returning to it
    always @(posedge clk) begin
        if (rst_n)
            cp_detour_drain: cover (ctrl_state == CS_SNOOP
                                    && (sn_return_q == OH_MISS_DRAIN));
    end

    // a response to a request that went through the miss path
    reg f_saw_miss;
    always @(posedge clk) begin
        if (!rst_n) f_saw_miss <= 1'b0;
        else if (ctrl_rsp_valid) f_saw_miss <= 1'b0;
        else if (ctrl_state == 4'd5) f_saw_miss <= 1'b1;   // MISS_VICTIM
    end
    always @(posedge clk) begin
        if (rst_n)
            cp_miss_rsp: cover (ctrl_rsp_valid && f_saw_miss);
    end

    // a grant answered from the pending fill (the bypass path)
    always @(posedge clk) begin
        if (rst_n)
            cp_pf_grant: cover (ctrl_snoop_ready && (ctrl_state == CS_MISS_FILL)
                                && pf_match);
    end

    // hit service both ways
    always @(posedge clk) begin
        if (rst_n)
            cp_hits: cover ((ctrl_state == CS_HIT_RD) || (ctrl_state == CS_HIT_WR));
    end

    // amber TASK-005: a request accepted in HIT_RD (back to back), and the
    // response valid in the hit state itself
    always @(posedge clk) begin
        if (rst_n) begin
            cp_hit_b2b: cover ((ctrl_state == CS_HIT_RD) && req_valid
                               && ctrl_req_ready);
            cp_hit_wr_rsp: cover ((ctrl_state == CS_HIT_WR) && ctrl_rsp_valid);
        end
    end

    // S10 (amber TASK-005) the response is valid exactly in the hit
    // states, and ready is only ever high in IDLE or HIT_RD
    always @(posedge clk) begin
        if (rst_n) begin
            ap_rsp_in_hit: assert (ctrl_rsp_valid
                == ((ctrl_state == CS_HIT_RD) || (ctrl_state == CS_HIT_WR)
                    || (ctrl_state == CS_CLEAN_RSP)));
            // amber TASK-004: the clean-all response only after the last
            // write-back's B (every started drain retired by its commit)
            ap_clean_rsp_after_b: assert (!(ctrl_state == CS_CLEAN_RSP)
                || !f_drain_start_seen);
            ap_ready_states: assert (!ctrl_req_ready || (ctrl_state == CS_IDLE)
                                     || (ctrl_state == CS_HIT_RD));
        end
    end

endmodule

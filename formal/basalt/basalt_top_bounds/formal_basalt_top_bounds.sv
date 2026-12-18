// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// formal_basalt_top_bounds -- the write-response time bound of basalt_top
// (PRD criterion 3 / T6; basalt ISSUE-001). A DATA-FREE copy of
// formal/basalt/basalt_top/formal_basalt_top.sv: the byte shadows of the
// tracked address (mem_a, up_a, the write trackers' strobed bytes, the read
// tracker's void flag, am_mem_rdata, cp_t1_beat) are removed. The control
// ghosts of A's line and every helper invariant (ap_inv_*, ap_sp_*) are
// kept unchanged: they are what k-induction needs, and A is a control
// symbol there. Properties live here, never in the RTL.
//
// Geometry (pinned in the flat by the Makefile): SETS 16, WAYS 2,
// MSHR_COUNT 2, VICTIM_DEPTH 1, RD_INFLIGHT 3, SLOT_PICK_T 2, AXI_ID_WIDTH 2,
// WR_SLOTS 3, SPEC_EN 1, USE_MONITOR 0. 64-bit bus, 64-byte lines, eight
// beats per line (fixed by basalt_pkg, so the data path is not narrowed;
// no property reads data).
//
// The bound section (BOUND, near the end) adds the fairness environment,
// the per-write age counters, the bound (ab_bresp*), the reduction to the
// oldest write's service bound (ab_red, P1) and its bookkeeping.
//
// The basalt_top environment below is unchanged:
// Environment (assumptions):
//   reset low for the first two cycles;
//   upstream master: legal AXI4, addresses below 4 KB (16 sets on tags 0..3,
//     so three lines can compete for a 2-way set), AxLEN <= 15 (the AXI4
//     limit for WRAP and FIXED; INCR is held to it as well), AxSIZE <= 3,
//     no reserved burst, WRAP length 2/4/8/16 and
//     aligned, INCR inside the 4 KB page; W beats only for an accepted AW,
//     WLAST on the AW's last beat, strobes only inside the beat's lanes;
//     valid sticky and payload stable until ready; RREADY and BREADY free;
//   memory slave: legal AXI4; R only for an outstanding ARID, in order,
//     RLAST on the burst's last beat; WREADY only once the W beat's AW has
//     been accepted (a legal slave choice); B only after the AW's last W
//     beat; no EXOKAY; ready signals free. (basalt_top's am_mem_rdata, A's
//     byte from mem_a, is gone with the data shadows.)
// The bound section adds R8, FW, FB and EM (see there).
//
// Tasks (basalt_top_bounds.sby): b_red (k-induction: the bound from P1, P1
// assumed), b_tail (k-induction: P1's stage lemmas), b_ind (k-induction:
// everything, P1 asserted), b_pdr (abc pdr of the bound), b_bmc, b_cover.
// Results and N's derivation: the .sby header.
// ----------------------------------------------------------------------------

`include "basalt_fws.vh"

module formal_basalt_top_bounds (
    input logic clk
);
    localparam int IW = 2;
    localparam int AW = 32;
    // write slots (basalt TASK-003): FWS is the flat's WR_SLOTS, both set by
    // the Makefile's FWS (basalt_fws.vh); FWW the slot pointer width, WBD /
    // WBA the W line buffer's depth (8 x 2^ceil(log2 FWS)) and address width
    localparam int FWS = `BASALT_FWS;
    localparam int FWW = (FWS > 1) ? $clog2(FWS) : 1;
    localparam int WBD = 8 * (1 << $clog2(FWS));
    localparam int WBA = $clog2(WBD);
    // the slot after p, and q's age from the oldest write b (0 = oldest)
    function automatic logic [FWW-1:0] f_inc(input logic [FWW-1:0] p);
        f_inc = (32'(p) == FWS - 1) ? '0 : p + FWW'(1);
    endfunction
    function automatic logic [FWW-1:0] f_age(input logic [FWW-1:0] q, input logic [FWW-1:0] b);
        f_age = (q >= b) ? (q - b) : FWW'(32'(q) + FWS - 32'(b));
    endfunction
    // the slot of age t from b
    function automatic logic [FWW-1:0] f_slot(input logic [FWW-1:0] b, input int t);
        f_slot = (32'(b) + t >= FWS) ? FWW'(32'(b) + t - FWS) : FWW'(32'(b) + t);
    endfunction
    localparam int DW = 64;
    localparam int SW = 8;

    // ------------------------------------------------------------------
    // reset
    // ------------------------------------------------------------------
    logic [1:0] r_rst_cnt = 2'd0;
    logic       aresetn;
    always_ff @(posedge clk) if (r_rst_cnt != 2'd3) r_rst_cnt <= r_rst_cnt + 2'd1;
    assign aresetn = (r_rst_cnt >= 2'd2);
    logic f_past_valid = 1'b0;
    always_ff @(posedge clk) f_past_valid <= 1'b1;

    // ------------------------------------------------------------------
    // free inputs
    // ------------------------------------------------------------------
    (* anyseq *) logic [IW-1:0] s_arid;    (* anyseq *) logic [AW-1:0] s_araddr;
    (* anyseq *) logic [7:0]    s_arlen;   (* anyseq *) logic [2:0]    s_arsize;
    (* anyseq *) logic [1:0]    s_arburst; (* anyseq *) logic          s_arlock;
    (* anyseq *) logic [3:0]    s_arcache; (* anyseq *) logic [2:0]    s_arprot;
    (* anyseq *) logic          s_arvalid; (* anyseq *) logic          s_rready;
    (* anyseq *) logic [IW-1:0] s_awid;    (* anyseq *) logic [AW-1:0] s_awaddr;
    (* anyseq *) logic [7:0]    s_awlen;   (* anyseq *) logic [2:0]    s_awsize;
    (* anyseq *) logic [1:0]    s_awburst; (* anyseq *) logic          s_awlock;
    (* anyseq *) logic [3:0]    s_awcache; (* anyseq *) logic [2:0]    s_awprot;
    (* anyseq *) logic          s_awvalid;
    (* anyseq *) logic [DW-1:0] s_wdata;   (* anyseq *) logic [SW-1:0] s_wstrb;
    (* anyseq *) logic          s_wlast;   (* anyseq *) logic          s_wvalid;
    (* anyseq *) logic          s_bready;

    (* anyseq *) logic          m_arready;
    (* anyseq *) logic [IW-1:0] m_rid;     (* anyseq *) logic [DW-1:0] m_rdata;
    (* anyseq *) logic [1:0]    m_rresp;   (* anyseq *) logic          m_rlast;
    (* anyseq *) logic          m_rvalid;
    (* anyseq *) logic          m_awready; (* anyseq *) logic          m_wready;
    (* anyseq *) logic [IW-1:0] m_bid;     (* anyseq *) logic [1:0]    m_bresp;
    (* anyseq *) logic          m_bvalid;

    (* anyconst *) logic [AW-1:0] A;
    (* anyseq *)   logic          trk_pick;

    // DUT outputs
    logic          s_arready, s_rvalid, s_rlast, s_awready, s_wready, s_bvalid;
    logic [IW-1:0] s_rid, s_bid;
    logic [DW-1:0] s_rdata;
    logic [1:0]    s_rresp, s_bresp;
    logic [IW-1:0] m_arid, m_awid;
    logic [AW-1:0] m_araddr, m_awaddr;
    logic [7:0]    m_arlen, m_awlen;
    logic [2:0]    m_arsize, m_awsize;
    logic [1:0]    m_arburst, m_awburst;
    logic [3:0]    m_arcache, m_awcache;
    logic          m_arvalid, m_rready, m_awvalid, m_wvalid, m_wlast, m_bready;
    logic [DW-1:0] m_wdata;
    logic [SW-1:0] m_wstrb;

    // exposed internals (basalt_top.sby: flatten, then expose)
    logic [3:0] x_act;
    logic [FWS-1:0] x_wp;   // the write claim (basalt ISSUE-001)
    logic [FWS-1:0] x_ws_wt, x_ws_wk;  // a write slot waits / its wait cleared (the sticky wake)
    logic       x_lk_b;
    logic [1:0] x_lk_kind;
    logic [FWW-1:0] x_lk_ws;
    logic       x_init_done;
    logic [1:0] x_tg_mask;
    logic [3:0] x_tg_set;
    logic       x_tg_valid, x_tg_dirty;
    logic [21:0] x_tg_tag;
    logic       x_da_en;
    logic [1:0] x_da_way;
    logic [6:0] x_da_addr;
    logic [2:0] x_hq;
    logic [3:0] x_hset [3];
    logic       x_hway [3];
    logic [1:0] x_m_busy, x_m_vh, x_m_ar;
    // speculation (SPEC_EN, basalt TASK-006): an MSHR reserved at a pick
    // (sp) or holding a dropped read (drop) holds an ID and a read at
    // memory but owns no line or way; x_m_own is the owner view. In a flat
    // without SPEC_EN both are 0 and x_m_own is x_m_busy.
    logic [1:0] x_m_sp, x_m_drop, x_m_skip, x_m_ownr;
    logic       x_lk_sp, x_lk_sm;
    wire  [1:0] x_m_own = x_m_busy & ~x_m_sp & ~x_m_drop;
    (* anyconst *) logic [1:0] f_spec_mode;
    logic [25:0] x_m_line [2];
    logic [3:0] x_m_set [2];
    logic       x_m_way [2];
    logic       x_vic_busy, x_vic_copied;
    logic [25:0] x_vic_line;
    logic [3:0] x_vic_set;
    logic       x_vic_way;
    logic [2:0] x_ws_st [FWS];
    logic [25:0] x_ws_lo [FWS];
    logic [25:0] x_ws_hi [FWS];
    logic [1:0] x_rs_st;
    logic [25:0] x_rs_lo, x_rs_hi;
    logic       x_gnt_ws;
    logic [25:0] x_lk_line;
    logic       x_f_rvalid, x_f_rready, x_f_rlast;
    logic       x_pick;
    logic [1:0] x_pick_kind, x_rt_e;
    logic [2:0] x_elig, x_rt_vld;
    logic       x_fallback;
    logic [31:0] x_cnt_vict_err;
    logic [1:0] x_f_rid;
    logic       x_rsv_valid;
    logic [25:0] x_rsv_line;
    // the victim copy engine (basalt TASK-004): data-array port B's address,
    // the engine's present / capture registers
    logic [6:0] x_b_addr;
    logic       x_ce_act, x_ce_cap;
    logic [2:0] x_ce_k, x_ce_cap_k;
`ifdef PROVE_IND
    // exposed internals read only by the helper invariants
    logic [13:0] x_cnt_ev;          // basalt_counters' event register
    // the seven gaxi_skid_buffers: 0 rtab AR, 1 rtab R, 2 master-rd AR,
    // 3 master-rd R, 4 master-wr AW, 5 master-wr W, 6 master-wr B
    logic [3:0]  x_sk_cnt [7];      // entries held
    logic [6:0]  x_sk_rv, x_sk_wr;  // rd_valid, wr_ready
    logic [4:0]  x_bsk [2];         // memory B skid slots {BID, BRESP, BUSER}
    logic [1:0]  x_rt_ptr, x_rt_ovt; // the read-table pick's turn pointer and overtake count
    logic        x_wp_prio;          // the write port's priority for the head write slot
    logic [3:0]  x_wp_cnt;           // fills that won the port against the head write (ISSUE-001 W_ARR)
    logic        x_ws_wreq;          // the head write slot requests the port
    logic [3:0]  x_init_set;         // the reset sweep's next set
    logic        x_ar_vld, x_ar_pass, x_ar_m; // ctrl's memory AR register
    logic [1:0]  x_m_inv;
    logic [FWW-1:0] x_wa, x_ww, x_wd, x_wb;  // write-slot pointers
    logic [1:0]     x_lk_turn;               // the pick's round-robin turn
    localparam int  FNB = 2 + 1 + 2 * FWS + 1; // busy bits: MSHR 0-1, victim 2, ws_own, RS, claims
    logic [FNB-1:0] x_ws_wv [FWS];           // each write slot's wait vector
    logic [FNB-1:0] x_busy;                  // the busy vector
    logic           x_why_vic;               // this verdict waits for a free victim entry
    logic [FNB-1:0] x_wv;                    // this verdict's wait vector
    logic [FWS-1:0] x_w_lastin;
    logic [1:0]  x_ws_id [FWS];
    logic [1:0]  x_sq;                       // victim sequencer's AW stage: 0 idle, 1 AW
    logic        x_sq_pass, x_sq_e, x_ring0;
    logic [1:0]  x_wq_v, x_wq_pass;          // its W queue: [0] on W, [1] next (TASK-004)
    logic [1:0]  x_wq_ev;                    // their entries, packed by sv2v: [1] is entry 0
    logic [2:0]  x_wk;                       // the sequencer W stage's beat (bounds harness)
    logic [1:0]  x_vwr, x_vcp, x_vdr;        // victim ring pointers
    logic [1:0]  x_cpp;                      // the copy engine's read pointer (TASK-004)
    logic [63:0] x_awsk [2];                 // master-wr AW skid slots (ID [63:62])
    logic [63:0] x_arsk [2];                 // master-rd AR skid slots (ID [63:62])
    logic [69:0] x_rsk  [4];                 // master-rd R skid slots (ID [69:68], RLAST [1])
    logic [73:0] x_wsk  [4];                 // master-wr W skid slots (WLAST [1])
    logic [WBA:0] x_wb_wp, x_wb_rp;          // W line buffer (WBD-deep FIFO) pointers
    logic        x_wb_full, x_wb_empty, x_wf_pop;
    logic [72:0] x_wbm [WBD];                // W line buffer words {WDATA, WSTRB, WLAST}
    logic [2:0]  x_ws_k [FWS];               // write slots' array beat counts
    logic [7:0]  x_ws_len [FWS];
    logic [31:0] x_ws_addr [FWS];
    logic [2:0]  x_ws_size [FWS];
    logic [1:0]  x_ws_burst [FWS];
    logic [3:0]  x_ws_cache [FWS];
    logic [FWS-1:0] x_ws_ep, x_ws_whole;
    logic        x_s2_v, x_s2_last;          // rtab read stage
    logic [1:0]  x_s2_e;
    logic        x_rp_act;                   // rtab R pick: staying with a read
    logic [1:0]  x_rp_e;
    logic [2:0]  x_rt_act, x_rt_done;
    logic        x_lk_c;                     // lookup in its verdict cycle
    logic [1:0]  x_lk_e;                     // ... and its read-table entry
    logic [1:0]  x_rt_id [3];                // rtab entry IDs
    logic [7:0]  x_rt_len [3];               // rtab entry AxLEN
    logic [8:0]  x_rt_kout [3];              // rtab entry beats sent to the read stage
    logic [8:0]  x_rt_mcnt [3];              // rtab entry beats in from memory
    logic [2:0]  x_rt_pass;                  // rtab entry is the pass-through read
    logic [1:0]  x_rs_ent;                   // the read slot's entry
    // the lookup's compare-cycle registers (basalt_ctrl r_c_*)
    logic        x_c_rvw, x_c_inrs, x_c_ovws_rs, x_c_hit, x_c_hdirty, x_c_hway;
    logic [FWS-1:0] x_c_ovws_ws;              // per write slot (basalt TASK-003), own bit 0
    logic [FWS-1:0] x_c_inws, x_c_wsset, x_c_ovws_rt;
    logic [1:0]  x_c_meq, x_c_mset, x_c_tv, x_c_td, x_c_cls;
    logic        x_c_veq, x_c_vset;
    logic [43:0] x_c_tags;                   // way 0 [43:22], way 1 [21:0]
    logic [25:0] x_c_lo, x_c_hi;
    logic [1:0]  x_m_vd;
    logic [FWS-1:0] x_ws_vh, x_ws_go;
    logic        x_m_vi [2], x_ws_vi [FWS], x_ws_way [FWS];
    logic [3:0]  x_ws_set [FWS];
    logic [25:0] x_ws_cur [FWS], x_rs_cur;
    logic        x_rs_wt;
    logic [23:0] x_tq [2];                   // tag array read registers
    logic [25:0] x_rt_lo [3], x_rt_hi [3];
    logic [1:0]  x_rt_cls [3];
    logic [2:0]  x_rt_src, x_rt_hs;          // rtab entry: hit-sourced, hit job started
    logic        x_he_act, x_he_cap, x_he_cap_last;   // rtab hit engine
    logic [1:0]  x_he_e, x_he_cap_e;
    logic [2:0]  x_he_k, x_he_cap_k;
    logic [1:0]  x_he_ptr;                   // rtab hit engine round-robin pointer
    logic        x_f_wvalid, x_f_wready;     // the victim sequencer's W port (into the master W skid)
    logic        x_pw_valid;                 // a pass write offered to the sequencer
    logic [1:0]  x_ar_ptr;                   // ctrl's AR round-robin pointer (MSHRs 0, 1; 2 the read slot)
    logic [FNB-1:0] x_rs_wv;                 // the read slot's wait vector
    logic        x_rs_wk, x_rs_vc;           // its sticky wake; its victim claim (ISSUE-001)
    logic [3:0]  x_rt_hcnt [3];
    logic [2:0]  x_m_beat [2];
    logic [1:0]  x_m_ent [2], x_m_err;
    logic [31:0] x_rt_addr [3];
    logic [2:0]  x_rt_size [3], x_rt_wd [3];
    logic [1:0]  x_rt_burst [3];
    logic [3:0]  x_rt_cache [3];
    logic [63:0] x_uarsk [2];                // rtab (upstream) AR skid slots (ID [63:62])
    logic [68:0] x_ursk  [2];                // rtab (upstream) R skid slots (ID [68:67], RLAST [0])
`endif
`ifdef MRAM_X
    logic [65:0] x_mram [32];                // rtab memory buffers {entry, slot}: {resp, data}
    logic [1:0]  x_ws_resp [FWS];            // write slot B response
    logic [2:0]  x_s2_slot;                  // rtab read stage: buffer slot, hit buffer
    logic        x_s2_hit;
`endif
`ifdef X_TAGS
    logic [23:0] x_tag0 [16], x_tag1 [16];   // tag array {valid, dirty, tag}, way 0 / way 1
`endif

    basalt_top dut (
        .aclk(clk), .aresetn(aresetn),
        .s_axi_arid(s_arid), .s_axi_araddr(s_araddr), .s_axi_arlen(s_arlen),
        .s_axi_arsize(s_arsize), .s_axi_arburst(s_arburst), .s_axi_arlock(s_arlock),
        .s_axi_arcache(s_arcache), .s_axi_arprot(s_arprot), .s_axi_arqos(4'd0),
        .s_axi_arregion(4'd0), .s_axi_aruser(1'b0), .s_axi_arvalid(s_arvalid),
        .s_axi_arready(s_arready),
        .s_axi_rid(s_rid), .s_axi_rdata(s_rdata), .s_axi_rresp(s_rresp),
        .s_axi_rlast(s_rlast), .s_axi_ruser(), .s_axi_rvalid(s_rvalid),
        .s_axi_rready(s_rready),
        .s_axi_awid(s_awid), .s_axi_awaddr(s_awaddr), .s_axi_awlen(s_awlen),
        .s_axi_awsize(s_awsize), .s_axi_awburst(s_awburst), .s_axi_awlock(s_awlock),
        .s_axi_awcache(s_awcache), .s_axi_awprot(s_awprot), .s_axi_awqos(4'd0),
        .s_axi_awregion(4'd0), .s_axi_awuser(1'b0), .s_axi_awvalid(s_awvalid),
        .s_axi_awready(s_awready),
        .s_axi_wdata(s_wdata), .s_axi_wstrb(s_wstrb), .s_axi_wlast(s_wlast),
        .s_axi_wuser(1'b0), .s_axi_wvalid(s_wvalid), .s_axi_wready(s_wready),
        .s_axi_bid(s_bid), .s_axi_bresp(s_bresp), .s_axi_buser(),
        .s_axi_bvalid(s_bvalid), .s_axi_bready(s_bready),
        .m_axi_arid(m_arid), .m_axi_araddr(m_araddr), .m_axi_arlen(m_arlen),
        .m_axi_arsize(m_arsize), .m_axi_arburst(m_arburst), .m_axi_arlock(),
        .m_axi_arcache(m_arcache), .m_axi_arprot(), .m_axi_arqos(), .m_axi_arregion(),
        .m_axi_aruser(), .m_axi_arvalid(m_arvalid), .m_axi_arready(m_arready),
        .m_axi_rid(m_rid), .m_axi_rdata(m_rdata), .m_axi_rresp(m_rresp),
        .m_axi_rlast(m_rlast), .m_axi_ruser(1'b0), .m_axi_rvalid(m_rvalid),
        .m_axi_rready(m_rready),
        .m_axi_awid(m_awid), .m_axi_awaddr(m_awaddr), .m_axi_awlen(m_awlen),
        .m_axi_awsize(m_awsize), .m_axi_awburst(m_awburst), .m_axi_awlock(),
        .m_axi_awcache(m_awcache), .m_axi_awprot(), .m_axi_awqos(), .m_axi_awregion(),
        .m_axi_awuser(), .m_axi_awvalid(m_awvalid), .m_axi_awready(m_awready),
        .m_axi_wdata(m_wdata), .m_axi_wstrb(m_wstrb), .m_axi_wlast(m_wlast),
        .m_axi_wuser(), .m_axi_wvalid(m_wvalid), .m_axi_wready(m_wready),
        .m_axi_bid(m_bid), .m_axi_bresp(m_bresp), .m_axi_buser(1'b0),
        .m_axi_bvalid(m_bvalid), .m_axi_bready(m_bready),
        .i_mon_time('0), .mon_valid(), .mon_ready(1'b1), .mon_packet(),
        .mon_timestamp(), .mon_dropped(),
        .mon_cfg_enable(1'b0), .mon_cfg_perf_enable(1'b0), .mon_cfg_error_enable(1'b0),
        .mon_cfg_pkt_mask(16'd0), .mon_cfg_perf_mask(16'd0), .mon_cfg_error_mask(16'd0),
        .mon_cfg_addr_win_enable(1'b0), .mon_cfg_addr_win_low('0),
        .mon_cfg_addr_win_high('0), .cfg_spec_mode(f_spec_mode),
        .cnt_clear(1'b0),
        .cnt_rd_hit(), .cnt_rd_miss(), .cnt_wr_alloc(), .cnt_wr_hit(), .cnt_wr_merge(),
        .cnt_pass_rd(), .cnt_pass_wr(), .cnt_evict_dev(), .cnt_mem_rd(), .cnt_mem_wr(),
        .cnt_mshr_full(), .cnt_vict_full(), .cnt_repl_fallback(), .cnt_vict_err(x_cnt_vict_err),
        .cnt_mshr_occ_sum(), .cnt_mshr_occ_max(),
        .\u_ctrl.w_act (x_act), .\u_ctrl.w_wp (x_wp), .\u_ctrl.r_ws_wt (x_ws_wt), .\u_ctrl.r_ws_wk (x_ws_wk),
        .\u_ctrl.r_lk_b (x_lk_b),
        .\u_ctrl.r_lk_kind (x_lk_kind), .\u_ctrl.r_lk_ws (x_lk_ws),
        .\u_ctrl.r_init_done (x_init_done),
        .f_wvalid(x_f_wvalid), .f_wready(x_f_wready), .pw_valid(x_pw_valid),
        .tg_wr_mask(x_tg_mask), .tg_wr_set(x_tg_set), .tg_wr_valid(x_tg_valid),
        .tg_wr_dirty(x_tg_dirty), .tg_wr_tag(x_tg_tag),
        .da_wr_en(x_da_en), .da_wr_way_onehot(x_da_way), .da_wr_addr(x_da_addr),
        .hq(x_hq),
        .\u_rtab.r_hset[0] (x_hset[0]), .\u_rtab.r_hset[1] (x_hset[1]), .\u_rtab.r_hset[2] (x_hset[2]),
        .\u_rtab.r_hway[0] (x_hway[0]), .\u_rtab.r_hway[1] (x_hway[1]), .\u_rtab.r_hway[2] (x_hway[2]),
        .\u_ctrl.r_m_busy (x_m_busy), .\u_ctrl.r_m_vh (x_m_vh), .\u_ctrl.r_m_ar (x_m_ar),
        .\u_ctrl.r_m_sp (x_m_sp), .\u_ctrl.r_m_drop (x_m_drop),
        .\u_ctrl.r_m_skip (x_m_skip), .\u_ctrl.r_m_own (x_m_ownr),
        .\u_ctrl.r_lk_sp (x_lk_sp), .\u_ctrl.r_lk_sm (x_lk_sm),
        .\u_ctrl.r_m_line[0] (x_m_line[0]), .\u_ctrl.r_m_line[1] (x_m_line[1]),
        .\u_ctrl.r_m_set[0] (x_m_set[0]), .\u_ctrl.r_m_set[1] (x_m_set[1]),
        .\u_ctrl.r_m_way[0] (x_m_way[0]), .\u_ctrl.r_m_way[1] (x_m_way[1]),
        .vic_busy(x_vic_busy), .vic_copied(x_vic_copied),
        .\u_victim.r_line[0] (x_vic_line), .\u_victim.r_set[0] (x_vic_set),
        .\u_victim.r_way[0] (x_vic_way),
        .\u_ctrl.r_ws_st[0] (x_ws_st[0]), .\u_ctrl.r_ws_st[1] (x_ws_st[1]),
        .\u_ctrl.r_ws_wv[0] (x_ws_wv[0]), .\u_ctrl.r_ws_wv[1] (x_ws_wv[1]), .\u_ctrl.w_busy (x_busy),
        .\u_ctrl.w_why_vic (x_why_vic), .\u_ctrl.w_wv (x_wv),
        .\u_ctrl.r_ws_lo[0] (x_ws_lo[0]), .\u_ctrl.r_ws_lo[1] (x_ws_lo[1]),
        .\u_ctrl.r_ws_hi[0] (x_ws_hi[0]), .\u_ctrl.r_ws_hi[1] (x_ws_hi[1]),
`ifdef BASALT_FWS_GT2
        .\u_ctrl.r_ws_st[2] (x_ws_st[2]), .\u_ctrl.r_ws_lo[2] (x_ws_lo[2]), .\u_ctrl.r_ws_hi[2] (x_ws_hi[2]),
        .\u_ctrl.r_ws_wv[2] (x_ws_wv[2]),
`endif
`ifdef BASALT_FWS_GT3
        .\u_ctrl.r_ws_st[3] (x_ws_st[3]), .\u_ctrl.r_ws_lo[3] (x_ws_lo[3]), .\u_ctrl.r_ws_hi[3] (x_ws_hi[3]),
        .\u_ctrl.r_ws_wv[3] (x_ws_wv[3]),
`endif
        .\u_ctrl.r_rs_st (x_rs_st), .\u_ctrl.r_rs_lo (x_rs_lo), .\u_ctrl.r_rs_hi (x_rs_hi),
        .\u_ctrl.w_gnt_ws (x_gnt_ws), .\u_ctrl.r_lk_line (x_lk_line),
        .f_rvalid(x_f_rvalid), .f_rready(x_f_rready), .f_rid(x_f_rid), .f_rlast(x_f_rlast),
        .\u_ctrl.w_pick (x_pick), .\u_ctrl.w_pick_kind (x_pick_kind), .\u_ctrl.w_rt_e (x_rt_e),
        .elig(x_elig), .\u_rtab.r_vld (x_rt_vld), .ev_fallback(x_fallback),
        .rsv_valid(x_rsv_valid), .rsv_line(x_rsv_line),
        .b_addr(x_b_addr), .\u_victim.r_ce_act (x_ce_act), .\u_victim.r_ce_cap (x_ce_cap),
        .\u_victim.r_ce_k (x_ce_k), .\u_victim.r_ce_cap_k (x_ce_cap_k)
`ifdef PROVE_IND
        , .\u_cnt.r_ev (x_cnt_ev)
        , .\u_rtab.u_ar_skid.r_data_count (x_sk_cnt[0])
        , .\u_rtab.u_ar_skid.rd_valid (x_sk_rv[0])
        , .\u_rtab.u_ar_skid.wr_ready (x_sk_wr[0])
        , .\u_rtab.u_r_skid.r_data_count (x_sk_cnt[1])
        , .\u_rtab.u_r_skid.rd_valid (x_sk_rv[1])
        , .\u_rtab.u_r_skid.wr_ready (x_sk_wr[1])
        , .\u_mrd.ar_channel.r_data_count (x_sk_cnt[2])
        , .\u_mrd.ar_channel.rd_valid (x_sk_rv[2])
        , .\u_mrd.ar_channel.wr_ready (x_sk_wr[2])
        , .\u_mrd.r_channel.r_data_count (x_sk_cnt[3])
        , .\u_mrd.r_channel.rd_valid (x_sk_rv[3])
        , .\u_mrd.r_channel.wr_ready (x_sk_wr[3])
        , .\u_mwr.aw_channel.r_data_count (x_sk_cnt[4])
        , .\u_mwr.aw_channel.rd_valid (x_sk_rv[4])
        , .\u_mwr.aw_channel.wr_ready (x_sk_wr[4])
        , .\u_mwr.w_channel.r_data_count (x_sk_cnt[5])
        , .\u_mwr.w_channel.rd_valid (x_sk_rv[5])
        , .\u_mwr.w_channel.wr_ready (x_sk_wr[5])
        , .\u_mwr.b_channel.r_data_count (x_sk_cnt[6])
        , .\u_mwr.b_channel.rd_valid (x_sk_rv[6])
        , .\u_mwr.b_channel.wr_ready (x_sk_wr[6])
        , .\u_mwr.b_channel.r_data[0] (x_bsk[0])
        , .\u_mwr.b_channel.r_data[1] (x_bsk[1])
        , .\u_ctrl.r_wp_prio (x_wp_prio), .\u_ctrl.r_init_set (x_init_set)
        , .\u_ctrl.r_wp_cnt (x_wp_cnt), .\u_ctrl.w_ws_wreq (x_ws_wreq)
        , .\u_ctrl.r_rt_ptr (x_rt_ptr)
        , .\u_ctrl.r_rt_ovt (x_rt_ovt)
        , .\u_ctrl.r_ar_vld (x_ar_vld)
        , .\u_ctrl.r_ar_pass (x_ar_pass)
        , .\u_ctrl.r_ar_m (x_ar_m)
        , .\u_ctrl.r_m_inv (x_m_inv)
        , .\u_ctrl.r_wa (x_wa)
        , .\u_ctrl.r_ww (x_ww)
        , .\u_ctrl.r_wd (x_wd)
        , .\u_ctrl.r_wb (x_wb)
        , .\u_ctrl.r_lk_turn (x_lk_turn)
        , .\u_ctrl.r_w_lastin (x_w_lastin)
        , .\u_ctrl.r_ws_id[0] (x_ws_id[0])
        , .\u_ctrl.r_ws_id[1] (x_ws_id[1])
        , .\u_victim.r_sq (x_sq)
        , .\u_victim.r_sq_pass (x_sq_pass)
        , .\u_victim.r_sq_e (x_sq_e)
        , .\u_victim.r_ring[0] (x_ring0)
        , .\u_victim.r_wr (x_vwr)
        , .\u_victim.r_cp (x_vcp)
        , .\u_victim.r_dr (x_vdr)
        , .\u_victim.r_cpp (x_cpp)
        , .\u_victim.r_wq_v (x_wq_v)
        , .\u_victim.r_wq_pass (x_wq_pass)
        , .\u_victim.r_wq_e (x_wq_ev)
        , .\u_victim.r_w_k (x_wk)
        , .\u_mwr.aw_channel.r_data[0] (x_awsk[0])
        , .\u_mwr.aw_channel.r_data[1] (x_awsk[1])
        , .\u_mrd.ar_channel.r_data[0] (x_arsk[0])
        , .\u_mrd.ar_channel.r_data[1] (x_arsk[1])
        , .\u_mrd.r_channel.r_data[0] (x_rsk[0])
        , .\u_mrd.r_channel.r_data[1] (x_rsk[1])
        , .\u_mrd.r_channel.r_data[2] (x_rsk[2])
        , .\u_mrd.r_channel.r_data[3] (x_rsk[3])
        , .\u_mwr.w_channel.r_data[0] (x_wsk[0])
        , .\u_mwr.w_channel.r_data[1] (x_wsk[1])
        , .\u_mwr.w_channel.r_data[2] (x_wsk[2])
        , .\u_mwr.w_channel.r_data[3] (x_wsk[3])
        , .\u_ctrl.u_wbuf.r_wr_ptr_bin (x_wb_wp)
        , .\u_ctrl.u_wbuf.r_rd_ptr_bin (x_wb_rp)
        , .\u_ctrl.u_wbuf.fifo_control_inst.wr_full (x_wb_full)
        , .\u_ctrl.u_wbuf.fifo_control_inst.rd_empty (x_wb_empty)
        , .\u_ctrl.w_wf_pop (x_wf_pop)
        , .\u_ctrl.r_ws_k[0] (x_ws_k[0])
        , .\u_ctrl.r_ws_k[1] (x_ws_k[1])
        , .\u_ctrl.r_ws_len[0] (x_ws_len[0])
        , .\u_ctrl.r_ws_len[1] (x_ws_len[1])
        , .\u_ctrl.r_ws_addr[0] (x_ws_addr[0])
        , .\u_ctrl.r_ws_addr[1] (x_ws_addr[1])
        , .\u_ctrl.r_ws_size[0] (x_ws_size[0])
        , .\u_ctrl.r_ws_size[1] (x_ws_size[1])
        , .\u_ctrl.r_ws_burst[0] (x_ws_burst[0])
        , .\u_ctrl.r_ws_burst[1] (x_ws_burst[1])
        , .\u_ctrl.r_ws_cache[0] (x_ws_cache[0])
        , .\u_ctrl.r_ws_cache[1] (x_ws_cache[1])
        , .\u_ctrl.r_ws_ep (x_ws_ep)
        , .\u_ctrl.r_ws_whole (x_ws_whole)
        , .\u_rtab.r_s2_v (x_s2_v)
        , .\u_rtab.r_s2_e (x_s2_e)
        , .\u_rtab.r_s2_last (x_s2_last)
        , .\u_rtab.r_rp_act (x_rp_act)
        , .\u_rtab.r_rp_e (x_rp_e)
        , .\u_rtab.r_act (x_rt_act)
        , .\u_rtab.r_done (x_rt_done)
        , .\u_ctrl.r_lk_c (x_lk_c)
        , .\u_ctrl.r_lk_e (x_lk_e)
        , .\u_rtab.r_id[0] (x_rt_id[0])
        , .\u_rtab.r_id[1] (x_rt_id[1])
        , .\u_rtab.r_id[2] (x_rt_id[2])
        , .\u_rtab.r_len[0] (x_rt_len[0])
        , .\u_rtab.r_len[1] (x_rt_len[1])
        , .\u_rtab.r_len[2] (x_rt_len[2])
        , .\u_rtab.r_kout[0] (x_rt_kout[0])
        , .\u_rtab.r_kout[1] (x_rt_kout[1])
        , .\u_rtab.r_kout[2] (x_rt_kout[2])
        , .\u_rtab.r_mcnt[0] (x_rt_mcnt[0])
        , .\u_rtab.r_mcnt[1] (x_rt_mcnt[1])
        , .\u_rtab.r_mcnt[2] (x_rt_mcnt[2])
        , .\u_rtab.r_pass (x_rt_pass)
        , .\u_ctrl.r_rs_ent (x_rs_ent)
        , .\u_ctrl.r_c_rvw (x_c_rvw)
        , .\u_ctrl.r_c_meq (x_c_meq)
        , .\u_ctrl.r_c_mset (x_c_mset)
        , .\u_ctrl.r_c_veq (x_c_veq)
        , .\u_ctrl.r_c_vset (x_c_vset)
        , .\u_ctrl.r_c_inws (x_c_inws)
        , .\u_ctrl.r_c_wsset (x_c_wsset)
        , .\u_ctrl.r_c_ovws_rt (x_c_ovws_rt)
        , .\u_ctrl.r_c_inrs (x_c_inrs)
        , .\u_ctrl.r_c_ovws_rs (x_c_ovws_rs)
        , .\u_ctrl.r_c_ovws_ws (x_c_ovws_ws)
        , .\u_ctrl.r_c_hit (x_c_hit)
        , .\u_ctrl.r_c_hdirty (x_c_hdirty)
        , .\u_ctrl.r_c_hway (x_c_hway)
        , .\u_ctrl.r_c_tv (x_c_tv)
        , .\u_ctrl.r_c_td (x_c_td)
        , .\u_ctrl.r_c_tags (x_c_tags)
        , .\u_ctrl.r_c_cls (x_c_cls)
        , .\u_ctrl.r_c_lo (x_c_lo)
        , .\u_ctrl.r_c_hi (x_c_hi)
        , .\u_ctrl.r_m_vd (x_m_vd)
        , .\u_ctrl.r_ws_vh (x_ws_vh)
        , .\u_ctrl.r_ws_go (x_ws_go)
        , .\u_ctrl.r_rs_cur (x_rs_cur)
        , .\u_ctrl.r_rs_wt (x_rs_wt)
        , .\u_tags.gen_way[0].r_q (x_tq[0])
        , .\u_tags.gen_way[1].r_q (x_tq[1])
        , .\u_ctrl.r_ws_cur[0] (x_ws_cur[0])
        , .\u_ctrl.r_ws_cur[1] (x_ws_cur[1])
        , .\u_ctrl.r_ws_way[0] (x_ws_way[0])
        , .\u_ctrl.r_ws_way[1] (x_ws_way[1])
        , .\u_ctrl.r_ws_vi[0] (x_ws_vi[0])
        , .\u_ctrl.r_ws_vi[1] (x_ws_vi[1])
        , .\u_ctrl.r_ws_set[0] (x_ws_set[0])
        , .\u_ctrl.r_ws_set[1] (x_ws_set[1])
        , .\u_ctrl.r_m_vi[0] (x_m_vi[0])
        , .\u_ctrl.r_m_vi[1] (x_m_vi[1])
        , .\u_rtab.r_lo[0] (x_rt_lo[0])
        , .\u_rtab.r_lo[1] (x_rt_lo[1])
        , .\u_rtab.r_lo[2] (x_rt_lo[2])
        , .\u_rtab.r_hi[0] (x_rt_hi[0])
        , .\u_rtab.r_hi[1] (x_rt_hi[1])
        , .\u_rtab.r_hi[2] (x_rt_hi[2])
        , .\u_rtab.r_cls[0] (x_rt_cls[0])
        , .\u_rtab.r_cls[1] (x_rt_cls[1])
        , .\u_rtab.r_cls[2] (x_rt_cls[2])
        , .\u_rtab.r_src_hit (x_rt_src)
        , .\u_rtab.r_hs (x_rt_hs)
        , .\u_rtab.r_he_act (x_he_act)
        , .\u_rtab.r_he_e (x_he_e)
        , .\u_rtab.r_he_k (x_he_k)
        , .\u_rtab.r_he_cap (x_he_cap)
        , .\u_rtab.r_he_cap_e (x_he_cap_e)
        , .\u_rtab.r_he_cap_k (x_he_cap_k)
        , .\u_rtab.r_he_cap_last (x_he_cap_last)
        , .\u_rtab.r_he_ptr (x_he_ptr)
        , .\u_ctrl.r_ar_ptr (x_ar_ptr)
        , .\u_ctrl.r_rs_wv (x_rs_wv), .\u_ctrl.r_rs_wk (x_rs_wk), .\u_ctrl.r_rs_vc (x_rs_vc)
        , .\u_rtab.r_hcnt[0] (x_rt_hcnt[0])
        , .\u_rtab.r_hcnt[1] (x_rt_hcnt[1])
        , .\u_rtab.r_hcnt[2] (x_rt_hcnt[2])
        , .\u_ctrl.r_m_beat[0] (x_m_beat[0])
        , .\u_ctrl.r_m_beat[1] (x_m_beat[1])
        , .\u_ctrl.r_m_ent[0] (x_m_ent[0])
        , .\u_ctrl.r_m_ent[1] (x_m_ent[1])
        , .\u_ctrl.r_m_err (x_m_err)
        , .\u_rtab.r_addr[0] (x_rt_addr[0])
        , .\u_rtab.r_addr[1] (x_rt_addr[1])
        , .\u_rtab.r_addr[2] (x_rt_addr[2])
        , .\u_rtab.r_size[0] (x_rt_size[0])
        , .\u_rtab.r_size[1] (x_rt_size[1])
        , .\u_rtab.r_size[2] (x_rt_size[2])
        , .\u_rtab.r_burst[0] (x_rt_burst[0])
        , .\u_rtab.r_burst[1] (x_rt_burst[1])
        , .\u_rtab.r_burst[2] (x_rt_burst[2])
        , .\u_rtab.r_wd[0] (x_rt_wd[0])
        , .\u_rtab.r_wd[1] (x_rt_wd[1])
        , .\u_rtab.r_wd[2] (x_rt_wd[2])
        , .\u_rtab.r_cache[0] (x_rt_cache[0])
        , .\u_rtab.r_cache[1] (x_rt_cache[1])
        , .\u_rtab.r_cache[2] (x_rt_cache[2])
        , .\u_rtab.u_ar_skid.r_data[0] (x_uarsk[0])
        , .\u_rtab.u_ar_skid.r_data[1] (x_uarsk[1])
        , .\u_rtab.u_r_skid.r_data[0] (x_ursk[0])
        , .\u_rtab.u_r_skid.r_data[1] (x_ursk[1])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[0] (x_wbm[0])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[1] (x_wbm[1])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[2] (x_wbm[2])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[3] (x_wbm[3])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[4] (x_wbm[4])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[5] (x_wbm[5])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[6] (x_wbm[6])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[7] (x_wbm[7])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[8] (x_wbm[8])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[9] (x_wbm[9])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[10] (x_wbm[10])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[11] (x_wbm[11])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[12] (x_wbm[12])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[13] (x_wbm[13])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[14] (x_wbm[14])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[15] (x_wbm[15])
`ifdef BASALT_FWS_GT2
        , .\u_ctrl.r_ws_id[2] (x_ws_id[2])
        , .\u_ctrl.r_ws_k[2] (x_ws_k[2])
        , .\u_ctrl.r_ws_len[2] (x_ws_len[2])
        , .\u_ctrl.r_ws_addr[2] (x_ws_addr[2])
        , .\u_ctrl.r_ws_size[2] (x_ws_size[2])
        , .\u_ctrl.r_ws_burst[2] (x_ws_burst[2])
        , .\u_ctrl.r_ws_cache[2] (x_ws_cache[2])
        , .\u_ctrl.r_ws_cur[2] (x_ws_cur[2])
        , .\u_ctrl.r_ws_way[2] (x_ws_way[2])
        , .\u_ctrl.r_ws_vi[2] (x_ws_vi[2])
        , .\u_ctrl.r_ws_set[2] (x_ws_set[2])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[16] (x_wbm[16])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[17] (x_wbm[17])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[18] (x_wbm[18])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[19] (x_wbm[19])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[20] (x_wbm[20])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[21] (x_wbm[21])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[22] (x_wbm[22])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[23] (x_wbm[23])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[24] (x_wbm[24])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[25] (x_wbm[25])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[26] (x_wbm[26])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[27] (x_wbm[27])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[28] (x_wbm[28])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[29] (x_wbm[29])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[30] (x_wbm[30])
        , .\u_ctrl.u_wbuf.genblk1.gen_auto.mem[31] (x_wbm[31])
`endif
`ifdef BASALT_FWS_GT3
        , .\u_ctrl.r_ws_id[3] (x_ws_id[3])
        , .\u_ctrl.r_ws_k[3] (x_ws_k[3])
        , .\u_ctrl.r_ws_len[3] (x_ws_len[3])
        , .\u_ctrl.r_ws_addr[3] (x_ws_addr[3])
        , .\u_ctrl.r_ws_size[3] (x_ws_size[3])
        , .\u_ctrl.r_ws_burst[3] (x_ws_burst[3])
        , .\u_ctrl.r_ws_cache[3] (x_ws_cache[3])
        , .\u_ctrl.r_ws_cur[3] (x_ws_cur[3])
        , .\u_ctrl.r_ws_way[3] (x_ws_way[3])
        , .\u_ctrl.r_ws_vi[3] (x_ws_vi[3])
        , .\u_ctrl.r_ws_set[3] (x_ws_set[3])
`endif
`endif
`ifdef MRAM_X
        , .\u_rtab.r_s2_slot (x_s2_slot), .\u_rtab.r_s2_hit (x_s2_hit)
        , .\u_ctrl.r_ws_resp[0] (x_ws_resp[0]), .\u_ctrl.r_ws_resp[1] (x_ws_resp[1])
`ifdef BASALT_FWS_GT2
        , .\u_ctrl.r_ws_resp[2] (x_ws_resp[2])
`endif
`ifdef BASALT_FWS_GT3
        , .\u_ctrl.r_ws_resp[3] (x_ws_resp[3])
`endif
        , .\u_rtab.mram[0] (x_mram[0])
        , .\u_rtab.mram[1] (x_mram[1])
        , .\u_rtab.mram[2] (x_mram[2])
        , .\u_rtab.mram[3] (x_mram[3])
        , .\u_rtab.mram[4] (x_mram[4])
        , .\u_rtab.mram[5] (x_mram[5])
        , .\u_rtab.mram[6] (x_mram[6])
        , .\u_rtab.mram[7] (x_mram[7])
        , .\u_rtab.mram[8] (x_mram[8])
        , .\u_rtab.mram[9] (x_mram[9])
        , .\u_rtab.mram[10] (x_mram[10])
        , .\u_rtab.mram[11] (x_mram[11])
        , .\u_rtab.mram[12] (x_mram[12])
        , .\u_rtab.mram[13] (x_mram[13])
        , .\u_rtab.mram[14] (x_mram[14])
        , .\u_rtab.mram[15] (x_mram[15])
        , .\u_rtab.mram[16] (x_mram[16])
        , .\u_rtab.mram[17] (x_mram[17])
        , .\u_rtab.mram[18] (x_mram[18])
        , .\u_rtab.mram[19] (x_mram[19])
        , .\u_rtab.mram[20] (x_mram[20])
        , .\u_rtab.mram[21] (x_mram[21])
        , .\u_rtab.mram[22] (x_mram[22])
        , .\u_rtab.mram[23] (x_mram[23])
        , .\u_rtab.mram[24] (x_mram[24])
        , .\u_rtab.mram[25] (x_mram[25])
        , .\u_rtab.mram[26] (x_mram[26])
        , .\u_rtab.mram[27] (x_mram[27])
        , .\u_rtab.mram[28] (x_mram[28])
        , .\u_rtab.mram[29] (x_mram[29])
        , .\u_rtab.mram[30] (x_mram[30])
        , .\u_rtab.mram[31] (x_mram[31])
`endif
`ifdef X_TAGS
        , .\u_tags.gen_way[0].mem[0] (x_tag0[0])
        , .\u_tags.gen_way[0].mem[1] (x_tag0[1])
        , .\u_tags.gen_way[0].mem[2] (x_tag0[2])
        , .\u_tags.gen_way[0].mem[3] (x_tag0[3])
        , .\u_tags.gen_way[0].mem[4] (x_tag0[4])
        , .\u_tags.gen_way[0].mem[5] (x_tag0[5])
        , .\u_tags.gen_way[0].mem[6] (x_tag0[6])
        , .\u_tags.gen_way[0].mem[7] (x_tag0[7])
        , .\u_tags.gen_way[0].mem[8] (x_tag0[8])
        , .\u_tags.gen_way[0].mem[9] (x_tag0[9])
        , .\u_tags.gen_way[0].mem[10] (x_tag0[10])
        , .\u_tags.gen_way[0].mem[11] (x_tag0[11])
        , .\u_tags.gen_way[0].mem[12] (x_tag0[12])
        , .\u_tags.gen_way[0].mem[13] (x_tag0[13])
        , .\u_tags.gen_way[0].mem[14] (x_tag0[14])
        , .\u_tags.gen_way[0].mem[15] (x_tag0[15])
        , .\u_tags.gen_way[1].mem[0] (x_tag1[0])
        , .\u_tags.gen_way[1].mem[1] (x_tag1[1])
        , .\u_tags.gen_way[1].mem[2] (x_tag1[2])
        , .\u_tags.gen_way[1].mem[3] (x_tag1[3])
        , .\u_tags.gen_way[1].mem[4] (x_tag1[4])
        , .\u_tags.gen_way[1].mem[5] (x_tag1[5])
        , .\u_tags.gen_way[1].mem[6] (x_tag1[6])
        , .\u_tags.gen_way[1].mem[7] (x_tag1[7])
        , .\u_tags.gen_way[1].mem[8] (x_tag1[8])
        , .\u_tags.gen_way[1].mem[9] (x_tag1[9])
        , .\u_tags.gen_way[1].mem[10] (x_tag1[10])
        , .\u_tags.gen_way[1].mem[11] (x_tag1[11])
        , .\u_tags.gen_way[1].mem[12] (x_tag1[12])
        , .\u_tags.gen_way[1].mem[13] (x_tag1[13])
        , .\u_tags.gen_way[1].mem[14] (x_tag1[14])
        , .\u_tags.gen_way[1].mem[15] (x_tag1[15])
`endif
    );

    // ------------------------------------------------------------------
    // burst arithmetic
    // ------------------------------------------------------------------
    // byte window [lo, hi) that beat k of a burst carries
    function automatic logic [AW-1:0] f_al(input logic [AW-1:0] a, input logic [2:0] sz);
        f_al = (a >> sz) << sz;
    endfunction
    function automatic logic [AW-1:0] f_beat(input logic [AW-1:0] a, input logic [7:0] len,
                                             input logic [2:0] sz, input logic [1:0] bu,
                                             input logic [7:0] k);
        logic [AW-1:0] cont, base;
        if (bu == 2'd0)
            f_beat = a;
        else if (bu == 2'd1)
            f_beat = (k == 8'd0) ? a : f_al(a, sz) + (AW'(k) << sz);
        else begin
            cont   = AW'(len + 1) << sz;
            base   = a & ~(cont - 1);
            f_beat = base + (((a - base) + (AW'(k) << sz)) & (cont - 1));
        end
    endfunction
    function automatic logic f_has(input logic [AW-1:0] ba, input logic [2:0] sz);
        // beat address ba of size sz carries byte A
        f_has = (A >= ba) && (A < f_al(ba, sz) + (AW'(1) << sz));
    endfunction
    function automatic logic [AW-7:0] f_line_hi(input logic [AW-1:0] a, input logic [7:0] len,
                                                input logic [2:0] sz);
        f_line_hi = (f_al(a, sz) + (AW'(len) << sz) + ((AW'(1) << sz) - 1)) >> 6;
    endfunction
    // the lines a burst touches (a WRAP: its whole container)
    function automatic logic f_touch_a(input logic [AW-1:0] a, input logic [7:0] len,
                                       input logic [2:0] sz, input logic [1:0] bu);
        logic [AW-1:0] cont, lo;
        cont = AW'(len + 1) << sz;
        lo   = (bu == 2'd2) ? (a & ~(cont - 1)) : a;
        // a FIXED burst carries one beat's bytes, however long
        f_touch_a = ((A >> 6) >= (lo >> 6))
                 && ((A >> 6) <= f_line_hi(lo, (bu == 2'd0) ? 8'd0 : len, sz));
    endfunction
    function automatic logic f_legal(input logic [AW-1:0] a, input logic [7:0] len,
                                     input logic [2:0] sz, input logic [1:0] bu);
        f_legal = (a[31:12] == 20'd0) && (len <= 8'd15) && (sz <= 3'd3) && (bu != 2'd3)
               && ((bu != 2'd2) || (((len == 8'd1) || (len == 8'd3) || (len == 8'd7)
                                     || (len == 8'd15)) && (a == f_al(a, sz))))
               && ((bu != 2'd1) || ((f_al(a, sz) + (AW'(len + 1) << sz)) <= AW'(4096)));
    endfunction

    // ------------------------------------------------------------------
    // reset and tracked address
    // ------------------------------------------------------------------
    always_comb assume(A[31:12] == 20'd0);

    // ------------------------------------------------------------------
    // upstream master
    // ------------------------------------------------------------------
    wire s_ar_hs = s_arvalid && s_arready;
    wire s_r_hs  = s_rvalid && s_rready;
    wire s_aw_hs = s_awvalid && s_awready;
    wire s_w_hs  = s_wvalid && s_wready;
    wire s_b_hs  = s_bvalid && s_bready;

    always_comb begin
        if (!aresetn) assume(!s_arvalid && !s_awvalid && !s_wvalid);
        if (s_arvalid) assume(f_legal(s_araddr, s_arlen, s_arsize, s_arburst));
        if (s_awvalid) assume(f_legal(s_awaddr, s_awlen, s_awsize, s_awburst));
    end
`ifdef BASALT_FSPEC
    // the stale-data gate (basalt TASK-006): an MSHR is reserved only from a
    // pick at which no victim entry was busy and no write slot was bound for
    // memory (W_ISSUE 4, W_MEMB 5)
    logic r_gate_d;
    always_ff @(posedge clk) begin
        r_gate_d <= !x_vic_busy;
        for (int q = 0; q < FWS; q++)
            if ((x_ws_st[q] == 3'd4) || (x_ws_st[q] == 3'd5)) r_gate_d <= 1'b0;
    end
    logic [1:0] r_sp_d;
    always_ff @(posedge clk) r_sp_d <= aresetn ? x_m_sp : 2'b00;
    always_ff @(posedge clk) if (f_past_valid && aresetn && $past(aresetn))
        if ((x_m_sp & ~r_sp_d) != 2'b00) ap_sp_gate: assert(r_gate_d);
`endif
    always_ff @(posedge clk) if (f_past_valid && aresetn && $past(aresetn)) begin
        if ($past(s_arvalid && !s_arready))
            assume(s_arvalid && $stable({s_arid, s_araddr, s_arlen, s_arsize, s_arburst,
                                         s_arlock, s_arcache, s_arprot}));
        if ($past(s_awvalid && !s_awready))
            assume(s_awvalid && $stable({s_awid, s_awaddr, s_awlen, s_awsize, s_awburst,
                                         s_awlock, s_awcache, s_awprot}));
        if ($past(s_wvalid && !s_wready))
            assume(s_wvalid && $stable({s_wdata, s_wstrb, s_wlast}));
    end


    // the accepted writes: basalt takes FWS at a time (one per write slot;
    // ISSUE-005, TASK-003), and AXI gives W in AW order; B is asserted in AW
    // order (ap_bid). h_wa / h_ww / h_wb: the tracker the next AW, the W
    // beats and the next B belong to, each stepping round the FWS trackers.
    logic [FWW-1:0] h_wa, h_ww, h_wb;
    logic [FWS-1:0] r_uw_open, r_uw_wdone;
    logic [IW-1:0] r_uw_id    [FWS];
    logic [AW-1:0] r_uw_addr  [FWS];
    logic [7:0]    r_uw_len   [FWS];
    logic [7:0]    r_uw_k     [FWS];
    logic [2:0]    r_uw_size  [FWS];
    logic [1:0]    r_uw_burst [FWS];
    wire [AW-1:0]  w_uw_beat = f_beat(r_uw_addr[h_ww], r_uw_len[h_ww], r_uw_size[h_ww],
                                      r_uw_burst[h_ww], r_uw_k[h_ww]);
    wire [SW-1:0]  w_uw_lanes;
    genvar gl;
    generate for (gl = 0; gl < SW; gl++) begin : g_lanes
        assign w_uw_lanes[gl] = f_has_lane(w_uw_beat, r_uw_size[h_ww], 3'(gl));
    end endgenerate
    function automatic logic f_has_lane(input logic [AW-1:0] ba, input logic [2:0] sz,
                                        input logic [2:0] ln);
        logic [AW-1:0] b;
        b = {ba[AW-1:3], ln};
        f_has_lane = (b >= ba) && (b < f_al(ba, sz) + (AW'(1) << sz));
    endfunction

    always_comb begin
        if (s_wvalid) begin
            assume(r_uw_open[h_ww] && !r_uw_wdone[h_ww]);
            assume(s_wlast == (r_uw_k[h_ww] == r_uw_len[h_ww]));
            assume((s_wstrb & ~w_uw_lanes) == '0);
        end
    end

    always_ff @(posedge clk) begin
        if (!aresetn) begin
            r_uw_open <= '0; r_uw_wdone <= '0;
            for (int q = 0; q < FWS; q++) r_uw_k[q] <= '0;
            h_wa <= '0; h_ww <= '0; h_wb <= '0;
        end else begin
            if (s_aw_hs) begin
                h_wa               <= f_inc(h_wa);
                r_uw_open[h_wa]    <= 1'b1;
                r_uw_wdone[h_wa]   <= 1'b0;
                r_uw_id[h_wa]      <= s_awid;
                r_uw_addr[h_wa]    <= s_awaddr;
                r_uw_len[h_wa]     <= s_awlen;
                r_uw_size[h_wa]    <= s_awsize;
                r_uw_burst[h_wa]   <= s_awburst;
                r_uw_k[h_wa]       <= '0;
            end
            if (s_w_hs) begin
                r_uw_k[h_ww] <= r_uw_k[h_ww] + 8'd1;
                if (s_wlast) begin
                    r_uw_wdone[h_ww] <= 1'b1;
                    h_ww             <= f_inc(h_ww);
                end
            end
            if (s_b_hs) begin
                r_uw_open[h_wb] <= 1'b0;
                h_wb            <= f_inc(h_wb);
            end
        end
    end

    // per-ID outstanding upstream reads
    logic [2:0] r_ur_out [4];
    always_ff @(posedge clk) begin
        for (int i = 0; i < 4; i++) begin
            if (!aresetn)
                r_ur_out[i] <= '0;
            else
                r_ur_out[i] <= r_ur_out[i]
                             + ((s_ar_hs && (s_arid == IW'(i))) ? 3'd1 : 3'd0)
                             - ((s_r_hs && s_rlast && (s_rid == IW'(i))) ? 3'd1 : 3'd0);
        end
    end

    // the tracked upstream read
    logic          r_tr_act;
    logic [IW-1:0] r_tr_id;
    logic [2:0]    r_tr_ahead;
    logic [AW-1:0] r_tr_addr;
    logic [7:0]    r_tr_len, r_tr_k;
    logic [2:0]    r_tr_size;
    logic [1:0]    r_tr_burst;
    wire           w_tr_mine = s_r_hs && r_tr_act && (s_rid == r_tr_id) && (r_tr_ahead == 3'd0);
    wire [AW-1:0]  w_tr_beat = f_beat(r_tr_addr, r_tr_len, r_tr_size, r_tr_burst, r_tr_k);
    always_ff @(posedge clk) begin
        if (!aresetn) begin
            r_tr_act <= 1'b0;
        end else begin
            if (s_ar_hs && !r_tr_act && trk_pick) begin
                r_tr_act   <= 1'b1;
                r_tr_id    <= s_arid;
                r_tr_ahead <= r_ur_out[s_arid]
                            - ((s_r_hs && s_rlast && (s_rid == s_arid)) ? 3'd1 : 3'd0);
                r_tr_addr  <= s_araddr;
                r_tr_len   <= s_arlen;
                r_tr_size  <= s_arsize;
                r_tr_burst <= s_arburst;
                r_tr_k     <= '0;
            end
            if (r_tr_act) begin
                if (s_r_hs && s_rlast && (s_rid == r_tr_id) && (r_tr_ahead != 3'd0))
                    r_tr_ahead <= r_tr_ahead - 3'd1;
                if (w_tr_mine) begin
                    r_tr_k <= r_tr_k + 8'd1;
                    if (s_rlast) r_tr_act <= 1'b0;
                end
            end
        end
    end

    // ------------------------------------------------------------------
    // memory slave
    // ------------------------------------------------------------------
    wire m_ar_hs = m_arvalid && m_arready;
    wire m_r_hs  = m_rvalid && m_rready;
    wire m_aw_hs = m_awvalid && m_awready;
    wire m_w_hs  = m_wvalid && m_wready;
    wire m_b_hs  = m_bvalid && m_bready;

    // read records per ARID (0, 1: MSHRs; 2: the pass read)
    logic          r_mr_act [4];
    logic [AW-1:0] r_mr_addr[4];
    logic [7:0]    r_mr_len [4], r_mr_k [4];
    logic [2:0]    r_mr_size[4];
    logic [1:0]    r_mr_burst[4];
    always_ff @(posedge clk) begin
        for (int i = 0; i < 4; i++) begin
            if (!aresetn)
                r_mr_act[i] <= 1'b0;
            else begin
                if (m_r_hs && (m_rid == IW'(i))) begin
                    r_mr_k[i] <= r_mr_k[i] + 8'd1;
                    if (m_rlast) r_mr_act[i] <= 1'b0;
                end
                if (m_ar_hs && (m_arid == IW'(i))) begin
                    r_mr_act[i]   <= 1'b1;
                    r_mr_addr[i]  <= m_araddr;
                    r_mr_len[i]   <= m_arlen;
                    r_mr_size[i]  <= m_arsize;
                    r_mr_burst[i] <= m_arburst;
                    r_mr_k[i]     <= '0;
                end
            end
        end
    end
    // a skipping MSHR's beats taken (TASK-006): the RTL counts none of them
    // (r_m_beat stays the fill's count); the memory-read invariant does
    logic [3:0] r_skb [2];
    always_ff @(posedge clk)
        for (int m = 0; m < 2; m++)
            if (!aresetn) r_skb[m] <= '0;
            else if (x_f_rvalid && x_f_rready && (x_f_rid == IW'(m)) && x_m_skip[m])
                r_skb[m] <= x_f_rlast ? 4'd0 : r_skb[m] + 4'd1;
    wire [AW-1:0] w_mr_beat = f_beat(r_mr_addr[m_rid], r_mr_len[m_rid], r_mr_size[m_rid],
                                     r_mr_burst[m_rid], r_mr_k[m_rid]);

    // write records per AWID (0: the victim entry; 1: the pass write)
    logic          r_mw_act [2], r_mw_wdone [2];
    logic [AW-1:0] r_mw_addr[2];
    logic [7:0]    r_mw_len [2], r_mw_k [2];
    logic [2:0]    r_mw_size[2];
    logic [1:0]    r_mw_burst[2];
    // W order: the AWIDs whose W beats are still owed, oldest first
    logic [1:0]    r_wq_n;
    logic          r_wq [2];
    wire           w_wq_h  = r_wq[0];
    wire [AW-1:0]  w_mw_beat = f_beat(r_mw_addr[w_wq_h], r_mw_len[w_wq_h], r_mw_size[w_wq_h],
                                      r_mw_burst[w_wq_h], r_mw_k[w_wq_h]);

    always_ff @(posedge clk) begin
        if (!aresetn) begin
            r_mw_act[0] <= 1'b0; r_mw_act[1] <= 1'b0;
            r_wq_n <= '0;
        end else begin
            logic [1:0] n;
            n = r_wq_n;
            if (m_w_hs) begin
                r_mw_k[w_wq_h] <= r_mw_k[w_wq_h] + 8'd1;
                if (m_wlast) begin
                    r_mw_wdone[w_wq_h] <= 1'b1;
                    r_wq[0] <= r_wq[1];
                    n = n - 2'd1;
                end
            end
            if (m_aw_hs) begin
                r_mw_act[m_awid[0]]   <= 1'b1;
                r_mw_wdone[m_awid[0]] <= 1'b0;
                r_mw_addr[m_awid[0]]  <= m_awaddr;
                r_mw_len[m_awid[0]]   <= m_awlen;
                r_mw_size[m_awid[0]]  <= m_awsize;
                r_mw_burst[m_awid[0]] <= m_awburst;
                r_mw_k[m_awid[0]]     <= '0;
                if (n == 2'd0) r_wq[0] <= m_awid[0];
                else           r_wq[1] <= m_awid[0];
                n = n + 2'd1;
            end
            if (m_b_hs) r_mw_act[m_bid[0]] <= 1'b0;
            r_wq_n <= n;
        end
    end

    always_comb begin
        if (!aresetn) assume(!m_rvalid && !m_bvalid);
        if (m_rvalid) begin
            assume(m_rid <= IW'(2) && r_mr_act[m_rid]);
            assume(m_rlast == (r_mr_k[m_rid] == r_mr_len[m_rid]));
            assume(m_rresp != 2'b01);
        end
        if (m_wready) assume(r_wq_n != 2'd0);
        if (m_bvalid) begin
            assume(m_bid <= IW'(1) && r_mw_act[m_bid[0]] && r_mw_wdone[m_bid[0]]);
            assume(m_bresp != 2'b01);
        end
    end
    always_ff @(posedge clk) if (f_past_valid && aresetn && $past(aresetn)) begin
        if ($past(m_rvalid && !m_rready))
            assume(m_rvalid && $stable({m_rid, m_rdata, m_rresp, m_rlast}));
        if ($past(m_bvalid && !m_bready))
            assume(m_bvalid && $stable({m_bid, m_bresp}));
    end


    // ------------------------------------------------------------------
    // ghost of A's line in the tag array, from the tag write port
    // ------------------------------------------------------------------
    wire [25:0] LA = A[31:6];
    logic [1:0] g_held, g_dirty;
    logic       g_vpend;          // A's line left the array dirty; not yet written back
    wire        w_tg_a = (x_tg_set == A[9:6]);
    wire [1:0]  w_evict_dirty;
    genvar gw;
    generate for (gw = 0; gw < 2; gw++) begin : g_gw
        assign w_evict_dirty[gw] = x_tg_mask[gw] && w_tg_a && g_held[gw] && g_dirty[gw]
                                && !(x_tg_valid && (x_tg_tag == A[31:10]) && x_tg_dirty);
    end endgenerate
    wire w_vic_b_a = m_b_hs && (m_bid == 2'd0) && (r_mw_addr[0][31:6] == LA);
    // the victim entry was reserved for A's line in the previous cycle
    logic r_rsv_a = 1'b0;
    always_ff @(posedge clk) r_rsv_a <= aresetn && x_rsv_valid && (x_rsv_line == LA);

    // the victim's copy-out, beat by beat (TASK-004): g_vrd[b] once port B
    // has read beat b of the victim's set for its capture (the address
    // seen at the port a cycle before the capture); cleared at the
    // reservation. A write into the victim's way may only follow it.
    logic [6:0] r_bad_d;
    logic [7:0] g_vrd;
    always_ff @(posedge clk) begin
        r_bad_d <= x_b_addr;
        if (!aresetn || x_rsv_valid)
            g_vrd <= '0;
        else if (x_ce_cap && (r_bad_d[6:3] == x_vic_set))
            g_vrd[r_bad_d[2:0]] <= 1'b1;
    end
    always_ff @(posedge clk) begin
        if (!aresetn) begin
            g_held <= 2'b00; g_dirty <= 2'b00; g_vpend <= 1'b0;
        end else begin
            for (int w = 0; w < 2; w++)
                if (x_tg_mask[w] && w_tg_a) begin
                    g_held[w]  <= x_tg_valid && (x_tg_tag == A[31:10]);
                    g_dirty[w] <= x_tg_valid && (x_tg_tag == A[31:10]) && x_tg_dirty;
                end
            if (|w_evict_dirty) g_vpend <= 1'b1;
            else if (w_vic_b_a) g_vpend <= 1'b0;
        end
    end
    logic [FWS-1:0] w_wsq_own, w_own_wsq;
    always_comb
        for (int q = 0; q < FWS; q++) begin
            w_wsq_own[q] = (x_ws_st[q] == 3'd2) || (x_ws_st[q] == 3'd3)
                        || (x_ws_st[q] == 3'd4) || (x_ws_st[q] == 3'd5);
            w_own_wsq[q] = w_wsq_own[q] && (x_ws_lo[q] <= LA) && (LA <= x_ws_hi[q]);
        end
    wire w_rs_own = (x_rs_st != 2'd0);
    wire w_own_m0 = x_m_own[0] && (x_m_line[0] == LA);
    wire w_own_m1 = x_m_own[1] && (x_m_line[1] == LA);
    wire w_own_v  = x_vic_busy && (x_vic_line == LA);
    wire w_own_ws = |w_own_wsq;
    wire w_own_rs = w_rs_own && (x_rs_lo <= LA) && (LA <= x_rs_hi);
    logic w_fence_bad;
    always_comb begin
        w_fence_bad = 1'b0;
        for (int e = 0; e < 3; e++)
            if (x_da_en && x_hq[e] && (x_hset[e] == x_da_addr[6:3]) && x_da_way[x_hway[e]])
                w_fence_bad = 1'b1;
    end

    // each MSHR's own victim (MAS 2.4: the fill AR is offered once its
    // victim is copied): g_mv -- the victim entry still holds this MSHR's
    // victim; g_mvc -- that victim has been copied (or there was none).
    // Both start when the MSHR becomes an owner: its allocation, or the
    // verdict that adopts a reserved MSHR (TASK-006: busy rises at the pick,
    // before the verdict has chosen a victim)
    logic [1:0] r_mb_d, g_mv, g_mvc;
    always_ff @(posedge clk) begin
        r_mb_d <= aresetn ? x_m_own : 2'b00;
        for (int m = 0; m < 2; m++)
            if (!aresetn) begin
                g_mv[m] <= 1'b0; g_mvc[m] <= 1'b1;
            end else if (x_m_own[m] && !r_mb_d[m]) begin
                g_mv[m]  <= x_m_vh[m];
                g_mvc[m] <= !x_m_vh[m];
            end else begin
                if (g_mv[m] && x_vic_busy && x_vic_copied) g_mvc[m] <= 1'b1;
                if (g_mv[m] && !x_vic_busy) g_mv[m] <= 1'b0;
            end
    end
    // read-table overtakes: how often each eligible entry was passed by
    // another read-table pick
    logic [3:0] r_ovt [3];
    wire        w_rt_pick = x_pick && (x_pick_kind == 2'd0);
    always_ff @(posedge clk)
        for (int e = 0; e < 3; e++)
            if (!aresetn || !x_elig[e] || (w_rt_pick && (x_rt_e == 2'(e))))
                r_ovt[e] <= '0;
            else if (w_rt_pick && (r_ovt[e] != 4'hf))
                r_ovt[e] <= r_ovt[e] + 4'd1;
    // (SLOT_PICK_T + 1) * (RD_INFLIGHT - 1)
    localparam int OVT_MAX = (2 + 1) * (3 - 1);
    // victim drains memory answered with an error, counted at the port
    logic [31:0] r_verr;
    always_ff @(posedge clk)
        if (!aresetn) r_verr <= '0;
        else if (m_b_hs && (m_bid == 2'd0) && (m_bresp != 2'b00)) r_verr <= r_verr + 32'd1;
    // a pass read longer than 8 beats holds memory R from its AR until its
    // last beat leaves the R skid (its tail can sit there behind a stalled
    // upstream): the recorded v1 limit (MAS 2.8)
    logic r_long_pass;
    always_ff @(posedge clk)
        if (!aresetn) r_long_pass <= 1'b0;
        else if (m_ar_hs && (m_arid == 2'd2) && (m_arlen > 8'd7)) r_long_pass <= 1'b1;
        else if (x_f_rvalid && x_f_rready && (x_f_rid == 2'd2) && x_f_rlast) r_long_pass <= 1'b0;
    wire w_long_pass = r_long_pass;
    // consecutive cycles a fill beat waits on the array write port
    logic [4:0] r_fstall;
    always_ff @(posedge clk)
        if (!aresetn) r_fstall <= '0;
        else if (w_long_pass) r_fstall <= '0;
        else if (m_rvalid && (m_rid < 2'd2) && !m_rready) r_fstall <= r_fstall + 5'd1;
        else r_fstall <= '0;
    // a fill beat behind a pass-through read longer than 8 beats can wait on
    // upstream R (the recorded v1 limit, MAS 2.8); cp_long_pass_hold shows it
    logic [5:0] r_lstall;
    always_ff @(posedge clk)
        if (!aresetn) r_lstall <= '0;
        else if (w_long_pass && m_rvalid && (m_rid < 2'd2) && !m_rready && (r_lstall != 6'h3f))
            r_lstall <= r_lstall + 6'd1;
        else r_lstall <= '0;


`ifdef PROVE_IND
    // ------------------------------------------------------------------
    // helper invariants for k-induction (each asserted as ap_inv_*)
    // ------------------------------------------------------------------
    // helper bound for ap_inv_park: the most times entry e can have been
    // passed, given the turn pointer and the overtake count. Enumerated over
    // the pick (NR 3, SLOT_PICK_T 2) with eligibility free every cycle; the
    // table is closed under a step. At pointer 0 the turn-holder is the
    // lowest entry, so every pick is a turn pick and the count stays 0.
    function automatic logic [3:0] f_ovt_bound(input int e, input logic [1:0] p,
                                               input logic [1:0] o);
        case (e)
            0:       f_ovt_bound = (p == 2'd0) ? 4'd1 : (p == 2'd1) ? 4'd0 : ((o == 2'd0) ? 4'd1 : 4'd0);
            1:       f_ovt_bound = (p == 2'd0) ? 4'd3 : (p == 2'd1) ? 4'd4 + 4'(o) : 4'(o);
            default: f_ovt_bound = (p == 2'd0) ? 4'd0 : (p == 2'd1) ? 4'd1 + 4'(o) : 4'd4 + 4'(o);
        endcase
    endfunction
    logic w_park_ok;
    always_comb begin
        w_park_ok = (x_rt_ptr <= 2'd2) && (x_rt_ovt <= 2'd2)
                 && ((x_rt_ptr != 2'd0) || (x_rt_ovt == 2'd0));
        for (int e = 0; e < 3; e++)
            if (r_ovt[e] > f_ovt_bound(e, x_rt_ptr, x_rt_ovt)) w_park_ok = 1'b0;
    end

    wire [1:0] w_verr_skid = 2'((x_sk_cnt[6] >= 4'd1) && (x_bsk[0][4:3] == 2'd0) && (x_bsk[0][2:1] != 2'b00))
                           + 2'((x_sk_cnt[6] >= 4'd2) && (x_bsk[1][4:3] == 2'd0) && (x_bsk[1][2:1] != 2'b00));
    // a skid holds 0..DEPTH entries, is valid exactly when it holds one, and
    // is never ready when full (ready rises the cycle after reset)
    function automatic logic [3:0] f_sk_depth(input int k);
        f_sk_depth = ((k == 3) || (k == 5)) ? 4'd4 : 4'd2;
    endfunction
    logic w_skid_ok;
    always_comb begin
        w_skid_ok = 1'b1;
        for (int k = 0; k < 7; k++)
            if ((x_sk_cnt[k] > f_sk_depth(k)) || (x_sk_rv[k] != (x_sk_cnt[k] != 4'd0))
                || (x_sk_wr[k] && (x_sk_cnt[k] == f_sk_depth(k))))
                w_skid_ok = 1'b0;
    end
    // memory reads, one per ID (0, 1: the MSHRs; 2: the pass read): the read
    // is in exactly one place -- ctrl's AR register, the AR skid, at memory
    // (r_mr_act), or as its last beat in the R skid -- exactly while its
    // owner has it issued and not finished
    logic w_mrd_ok;
    always_comb begin
        w_mrd_ok = 1'b1;
        for (int i = 0; i < 3; i++) begin
            logic [3:0] n;
            logic       own;
            n = 4'((x_ar_vld && (x_ar_pass ? (i == 2) : ((i < 2) && (32'(x_ar_m) == i)))))
              + 4'(r_mr_act[i]);
            for (int k = 0; k < 2; k++)
                n = n + 4'((4'(k) < x_sk_cnt[2]) && (32'(x_arsk[k][63:62]) == i));
            for (int k = 0; k < 4; k++)
                n = n + 4'((4'(k) < x_sk_cnt[3]) && (32'(x_rsk[k][69:68]) == i) && x_rsk[k][1]);
            own = (i < 2) ? (x_m_busy[i] && (x_m_ar[i] || x_m_skip[i]) && !x_m_inv[i]) : (x_rs_st == 2'd3);
            if (n != 4'(own)) w_mrd_ok = 1'b0;
            // a beat in the R skid: its read is at memory, or its last
            // beat is behind it; nothing of the read behind its last beat
            for (int k = 0; k < 4; k++)
                if ((4'(k) < x_sk_cnt[3]) && (32'(x_rsk[k][69:68]) == i)) begin
                    logic later_last, later_any;
                    later_last = 1'b0; later_any = 1'b0;
                    for (int j = k + 1; j < 4; j++)
                        if ((4'(j) < x_sk_cnt[3]) && (32'(x_rsk[j][69:68]) == i)) begin
                            later_any = 1'b1;
                            if (x_rsk[j][1]) later_last = 1'b1;
                        end
                    if (x_rsk[k][1] && later_any) w_mrd_ok = 1'b0;
                    if (!x_rsk[k][1] && !(r_mr_act[i] || later_last)) w_mrd_ok = 1'b0;
                end
        end
        for (int k = 0; k < 2; k++)
            if ((4'(k) < x_sk_cnt[2]) && (x_arsk[k][63:62] == 2'd3)) w_mrd_ok = 1'b0;
        // an AR in the AR skid carries its owner's fields
        for (int k = 0; k < 2; k++)
            if (4'(k) < x_sk_cnt[2]) begin
                if (x_arsk[k][63:62] < 2'd2) begin
                    if ((x_arsk[k][61:30] != {x_m_line[x_arsk[k][62]], 6'd0}) || (x_arsk[k][29:22] != 8'd7)
                        || (x_arsk[k][21:19] != 3'd3) || (x_arsk[k][18:17] != 2'd1)) w_mrd_ok = 1'b0;
                end else if (x_arsk[k][63:62] == 2'd2) begin
                    if ((x_arsk[k][61:30] != x_rt_addr[x_rs_ent]) || (x_arsk[k][29:22] != x_rt_len[x_rs_ent])
                        || (x_arsk[k][21:19] != x_rt_size[x_rs_ent]) || (x_arsk[k][18:17] != x_rt_burst[x_rs_ent]))
                        w_mrd_ok = 1'b0;
                end
            end
        // memory's record of a fill is its MSHR's line burst; of the pass
        // read, its entry's
        for (int i = 0; i < 2; i++)
            if (r_mr_act[i] && ((r_mr_addr[i] != {x_m_line[i], 6'd0}) || (r_mr_len[i] != 8'd7)
                                || (r_mr_size[i] != 3'd3) || (r_mr_burst[i] != 2'd1))) w_mrd_ok = 1'b0;
        if (r_mr_act[2] && ((r_mr_addr[2] != x_rt_addr[x_rs_ent]) || (r_mr_len[2] != x_rt_len[x_rs_ent])
                            || (r_mr_size[2] != x_rt_size[x_rs_ent]) || (r_mr_burst[2] != x_rt_burst[x_rs_ent])))
            w_mrd_ok = 1'b0;
        for (int k = 0; k < 4; k++)
            if ((4'(k) < x_sk_cnt[3]) && (x_rsk[k][69:68] == 2'd3)) w_mrd_ok = 1'b0;
    end

    // memory writes, one per ID (0: the victim entry; 1: the pass write):
    // the write is in exactly one place -- the victim sequencer's AW (ID 0), the
    // AW skid, at memory (r_mw_act), or its B in the B skid -- exactly
    // while the victim entry is drained-and-busy / a write slot is in
    // W_MEMB. The victim ring (V = 1) holds at most one step of work.
    logic [15:0] w_mwr_why;     // which clause failed (trace aid)
    logic w_mwr_ok;
    assign w_mwr_ok = (w_mwr_why == '0);
    always_comb begin
        logic [2:0] n_memb;
        w_mwr_why = '0;
        n_memb = '0;
        for (int q = 0; q < FWS; q++) n_memb = n_memb + 3'(x_ws_st[q] == 3'd5);
        for (int i = 0; i < 2; i++) begin
            logic [3:0] n;
            logic [2:0] own;
            // (the pass write's slot enters W_MEMB as its AW leaves the
            // sequencer, so only the victim's sequencer AW counts)
            n = 4'((i == 0) && (x_sq == 2'd1) && !x_sq_pass) + 4'(r_mw_act[i]);
            for (int k = 0; k < 2; k++) begin
                n = n + 4'((4'(k) < x_sk_cnt[4]) && (32'(x_awsk[k][63:62]) == i));
                n = n + 4'((4'(k) < x_sk_cnt[6]) && (32'(x_bsk[k][4:3]) == i));
            end
            own = (i == 0) ? 3'(x_vic_busy && (x_vdr == x_vwr)) : n_memb;
            if (n != 4'(own)) w_mwr_why[0] = 1'b1;
        end
        if (n_memb > 3'd1) w_mwr_why[1] = 1'b1;
        for (int k = 0; k < 2; k++) begin
            if ((4'(k) < x_sk_cnt[4]) && x_awsk[k][63]) w_mwr_why[2] = 1'b1;
            if ((4'(k) < x_sk_cnt[6]) && x_bsk[k][4]) w_mwr_why[3] = 1'b1;
        end
        // victim ring: one entry, so the pointers only toggle bit 1; at most
        // one of copy / drain pending; all equal when free
        if (x_vwr[0] || x_vcp[0] || x_vdr[0]) w_mwr_why[4] = 1'b1;
        if ((x_vwr[1] != x_vcp[1]) && (x_vcp[1] != x_vdr[1])) w_mwr_why[5] = 1'b1;
        if (!x_vic_busy && ((x_vwr != x_vcp) || (x_vcp != x_vdr))) w_mwr_why[6] = 1'b1;
        if ((x_vwr != x_vdr) && x_ring0) w_mwr_why[7] = 1'b1;
        // copied exactly when the copy pointer has passed the reservation
        if (x_vic_busy && (x_vic_copied != (x_vwr == x_vcp))) w_mwr_why[7] = 1'b1;
        if (x_sq[1]) w_mwr_why[8] = 1'b1;
        if ((x_sq != 2'd0) && !x_sq_pass && x_sq_e) w_mwr_why[9] = 1'b1;
        for (int k = 0; k < 2; k++)
            if (x_wq_v[k] && !x_wq_pass[k] && x_wq_ev[1 - k]) w_mwr_why[9] = 1'b1;
        // the pass write's sequencer phase matches its slot
        if ((x_sq == 2'd1) && x_sq_pass && !((x_ws_st[x_wd] == 3'd4) && (n_memb == 3'd0)))
            w_mwr_why[10] = 1'b1;
        for (int k = 0; k < 2; k++)
            if (x_wq_v[k] && x_wq_pass[k] && (x_ws_st[x_wd] != 3'd5)) w_mwr_why[11] = 1'b1;
        // the W queue fills from [0]; its bursts and the AW stage's are
        // distinct IDs (one per ID in flight)
        if (x_wq_v[1] && !x_wq_v[0]) w_mwr_why[12] = 1'b1;
        if ((x_wq_v == 2'b11) && (x_wq_pass[0] == x_wq_pass[1])) w_mwr_why[12] = 1'b1;
        for (int k = 0; k < 2; k++)
            if ((x_sq == 2'd1) && x_wq_v[k] && (x_wq_pass[k] == x_sq_pass)) w_mwr_why[13] = 1'b1;
    end

    // memory W order: the harness's queue (r_wq) holds exactly the IDs whose
    // AW memory took and whose WLAST it has not; the bursts owing W beats at
    // the port are those plus the AWs in the AW skid, in AW order; every one
    // of them the sequencer has finished has its WLAST beat in the W skid,
    // and those still in its W queue (TASK-004) are the youngest, in order
    logic [7:0] w_wq_why;
    logic       w_wq_ok;
    assign w_wq_ok = (w_wq_why == '0);
    always_comb begin
        logic [2:0] n_l, n_last;
        logic       last_id;
        w_wq_why = '0;
        if (r_wq_n > 2'd2) w_wq_why[0] = 1'b1;
        if ((r_wq_n == 2'd2) && (r_wq[0] == r_wq[1])) w_wq_why[1] = 1'b1;
        for (int b = 0; b < 2; b++) begin
            logic inq;
            inq = ((r_wq_n >= 2'd1) && (32'(r_wq[0]) == b)) || ((r_wq_n == 2'd2) && (32'(r_wq[1]) == b));
            if (inq != (r_mw_act[b] && !r_mw_wdone[b])) w_wq_why[2] = 1'b1;
        end
        n_l = 3'(r_wq_n) + 3'(x_sk_cnt[4]);
        n_last = '0;
        for (int k = 0; k < 4; k++)
            n_last = n_last + 3'((4'(k) < x_sk_cnt[5]) && x_wsk[k][1]);
        if (n_last != n_l - 3'(x_wq_v[0]) - 3'(x_wq_v[1])) w_wq_why[3] = 1'b1;
        // the bursts owing W in AW order: r_wq, then the AW skid
        begin
            logic l [4];
            for (int i = 0; i < 4; i++) begin
                if (3'(i) < 3'(r_wq_n))
                    l[i] = r_wq[i % 2];
                else if (3'(i) - 3'(r_wq_n) == 3'd0)
                    l[i] = x_awsk[0][62];
                else
                    l[i] = x_awsk[1][62];
            end
            last_id = (n_l == 3'd0) ? 1'b0 : l[n_l - 3'd1];
            if (x_wq_v[1]) begin
                if ((n_l < 3'd2) || (last_id != x_wq_pass[1]) || (l[n_l - 3'd2] != x_wq_pass[0]))
                    w_wq_why[4] = 1'b1;
            end else if (x_wq_v[0]) begin
                if ((n_l == 3'd0) || (last_id != x_wq_pass[0])) w_wq_why[4] = 1'b1;
            end
        end
    end

    // basalt_pkg's burst shape functions, restated for the helpers
    function automatic logic f_pk_regular(input logic [5:0] off, input logic [7:0] len,
                                          input logic [2:0] size, input logic [1:0] burst);
        logic [8:0] last_word;
        last_word = 9'(off[5:3]) + 9'(len);
        if (size != 3'd3)        f_pk_regular = 1'b0;
        else if (burst == 2'd1)  f_pk_regular = (last_word <= 9'd7);
        else if (burst == 2'd2)  f_pk_regular = (len == 8'd1) || (len == 8'd3) || (len == 8'd7);
        else                     f_pk_regular = 1'b0;
    endfunction
    function automatic logic [51:0] f_pk_span(input logic [31:0] addr, input logic [7:0] len,
                                              input logic [2:0] size, input logic [1:0] burst);
        logic [31:0] blk, base, last;
        blk = (32'(len) + 32'd1) << size;
        if (burst == 2'd0) begin
            base = addr; last = addr;
        end else if (burst == 2'd2) begin
            base = addr & ~(blk - 32'd1); last = base + blk - 32'd1;
        end else begin
            base = addr & ~((32'd1 << size) - 32'd1); last = base + blk - 32'd1;
        end
        f_pk_span = {base[31:6], last[31:6]};
    endfunction
    // a read's class (basalt_pkg encoding: LINE 0, PART 1, EP 2)
    function automatic logic [1:0] f_pk_rd_cls(input logic [5:0] off, input logic [7:0] len,
                                               input logic [2:0] size, input logic [1:0] burst,
                                               input logic [3:0] cache);
        if (f_pk_regular(off, len, size, burst) && (len == 8'd7)
            && cache[1] && cache[0] && (cache[3] || cache[2]))              f_pk_rd_cls = 2'd0;
        else if (f_pk_regular(off, len, size, burst) && cache[1])           f_pk_rd_cls = 2'd1;
        else                                                                f_pk_rd_cls = 2'd2;
    endfunction
    // the write slots' AW fields and the flags derived from them at AW
    logic [7:0] w_wsf_why;
    logic       w_wsf_ok;
    assign w_wsf_ok = (w_wsf_why == '0);
    always_comb begin
        w_wsf_why = '0;
        for (int q = 0; q < FWS; q++)
            if (r_uw_open[q]) begin
                if ((x_ws_addr[q] != r_uw_addr[q]) || (x_ws_len[q] != r_uw_len[q])
                    || (x_ws_size[q] != r_uw_size[q]) || (x_ws_burst[q] != r_uw_burst[q]))
                    w_wsf_why[0] = 1'b1;
                if (x_ws_ep[q] != !(f_pk_regular(x_ws_addr[q][5:0], x_ws_len[q], x_ws_size[q], x_ws_burst[q])
                                    && x_ws_cache[q][1])) w_wsf_why[1] = 1'b1;
                if (x_ws_whole[q] != (f_pk_regular(x_ws_addr[q][5:0], x_ws_len[q], x_ws_size[q], x_ws_burst[q])
                                      && (x_ws_len[q] == 8'd7))) w_wsf_why[2] = 1'b1;
                if ({x_ws_lo[q], x_ws_hi[q]} != f_pk_span(x_ws_addr[q], x_ws_len[q], x_ws_size[q], x_ws_burst[q]))
                    w_wsf_why[3] = 1'b1;
                if ((x_ws_st[q] == 3'd3) && x_ws_ep[q]) w_wsf_why[4] = 1'b1;
            end
    end

    // upstream reads per ID: the harness's outstanding count is the ARs in
    // the rtab AR skid, the live entries, and the last beats in the
    // upstream R skid (an entry frees as its last beat leaves the read
    // stage); one live entry per ID; a beat in the R skid that is not a
    // last has its entry live or its last behind it; the read stage names
    // a live entry
    logic [7:0] w_rt_why;
    logic       w_rt_ok;
    assign w_rt_ok = (w_rt_why == '0);
    always_comb begin
        w_rt_why = '0;
        for (int i = 0; i < 4; i++) begin
            logic [2:0] n;
            logic       live;
            n = '0; live = 1'b0;
            for (int k = 0; k < 2; k++) begin
                n = n + 3'((4'(k) < x_sk_cnt[0]) && (32'(x_uarsk[k][63:62]) == i));
                n = n + 3'((4'(k) < x_sk_cnt[1]) && (32'(x_ursk[k][68:67]) == i) && x_ursk[k][0]);
            end
            for (int e = 0; e < 3; e++)
                if (x_rt_vld[e] && (32'(x_rt_id[e]) == i)) begin
                    if (live) w_rt_why[1] = 1'b1;
                    live = 1'b1;
                    n = n + 3'd1;
                end
            if (n != r_ur_out[i]) w_rt_why[0] = 1'b1;
            for (int k = 0; k < 2; k++)
                if ((4'(k) < x_sk_cnt[1]) && (32'(x_ursk[k][68:67]) == i) && !x_ursk[k][0]
                    && !live && !((k == 0) && (x_sk_cnt[1] == 4'd2) && (32'(x_ursk[1][68:67]) == i) && x_ursk[1][0]))
                    w_rt_why[2] = 1'b1;
        end
        if (x_s2_v && ((x_s2_e > 2'd2) || !x_rt_vld[x_s2_e])) w_rt_why[3] = 1'b1;
        for (int k = 0; k < 2; k++)
            if ((4'(k) < x_sk_cnt[0])
                && !f_legal(x_uarsk[k][61:30], x_uarsk[k][29:22], x_uarsk[k][21:19], x_uarsk[k][18:17]))
                w_rt_why[3] = 1'b1;
        if (x_rp_act && ((x_rp_e > 2'd2) || !x_rt_vld[x_rp_e] || !x_rt_act[x_rp_e] || x_rt_done[x_rp_e]))
            w_rt_why[4] = 1'b1;
        if ((x_lk_b || x_lk_c) && (x_lk_kind == 2'd0)
            && ((x_lk_e > 2'd2) || !x_rt_vld[x_lk_e] || x_rt_act[x_lk_e])) w_rt_why[7] = 1'b1;
        for (int e = 0; e < 3; e++) begin
            if (x_rt_done[e] != (x_s2_v && x_s2_last && (32'(x_s2_e) == e))) w_rt_why[5] = 1'b1;
            if ((x_rt_act[e] || x_rt_done[e]) && !x_rt_vld[e]) w_rt_why[6] = 1'b1;
            if (x_rt_done[e] && !x_rt_act[e]) w_rt_why[6] = 1'b1;
        end
    end

    // the tracked upstream read, placed in the DUT. Per ID the outstanding
    // reads are, oldest first: draining reads (entry freed, beats left in
    // the upstream R skid up to their RLAST), the live entry, the ARs in the
    // rtab AR skid. The tracked read is the r_tr_ahead-th; it has had r_tr_k
    // beats upstream and the rest are where its place says. Per entry: the
    // read stage's beat is the entry's last iff its count is AxLEN + 1.
    logic [7:0] w_tr_why;
    logic       w_tr_ok;
    assign w_tr_ok = (w_tr_why == '0);
    always_comb begin
        logic [2:0] nd, grp, mn;
        logic       lv;
        logic [1:0] le;
        logic [2:0] na, c;
        logic       found;
        w_tr_why = '0;
        nd = '0; grp = '0; mn = '0; lv = 1'b0; le = '0; na = '0; c = '0; found = 1'b0;
        // per entry
        for (int e = 0; e < 3; e++)
            if (x_rt_vld[e]) begin
                if (x_rt_kout[e] > 9'(x_rt_len[e]) + 9'd1) w_tr_why[0] = 1'b1;
                if (x_s2_v && (32'(x_s2_e) == e)
                    && ((x_rt_kout[e] == 9'd0) || (x_s2_last != (x_rt_kout[e] == 9'(x_rt_len[e]) + 9'd1))))
                    w_tr_why[0] = 1'b1;
                if (!(x_s2_v && (32'(x_s2_e) == e)) && (x_rt_kout[e] == 9'(x_rt_len[e]) + 9'd1))
                    w_tr_why[0] = 1'b1;
            end
        if (r_tr_act) begin
            if (r_tr_k > r_tr_len) w_tr_why[1] = 1'b1;
            if (32'(r_tr_ahead) + 1 > 32'(r_ur_out[r_tr_id])) w_tr_why[1] = 1'b1;
            for (int k = 0; k < 2; k++)
                if ((4'(k) < x_sk_cnt[1]) && (x_ursk[k][68:67] == r_tr_id)) begin
                    if (grp == r_tr_ahead) mn = mn + 3'd1;
                    if (x_ursk[k][0]) begin nd = nd + 3'd1; grp = grp + 3'd1; end
                end
            for (int e = 0; e < 3; e++)
                if (x_rt_vld[e] && (x_rt_id[e] == r_tr_id)) begin lv = 1'b1; le = 2'(e); end
            if (r_tr_ahead < nd) begin
                // draining: its last beats are in the R skid
                if (8'(mn) + r_tr_k != r_tr_len + 8'd1) w_tr_why[2] = 1'b1;
            end else if ((r_tr_ahead == nd) && lv) begin
                // in its entry: the beats sent are those upstream, those in
                // the R skid (none its last) and the read stage's
                if (x_rt_len[le] != r_tr_len) w_tr_why[3] = 1'b1;
                if (x_rt_kout[le] != 9'(r_tr_k) + 9'(mn) + 9'(x_s2_v && (x_s2_e == le))) w_tr_why[4] = 1'b1;
            end else begin
                // in the AR skid, unstarted
                if (r_tr_k != 8'd0) w_tr_why[5] = 1'b1;
                if (mn != 3'd0) w_tr_why[5] = 1'b1;
                na = 3'(r_tr_ahead) - nd - 3'(lv);
                for (int k = 0; k < 2; k++)
                    if ((4'(k) < x_sk_cnt[0]) && (x_uarsk[k][63:62] == r_tr_id)) begin
                        if (c == na) begin
                            found = 1'b1;
                            if (x_uarsk[k][29:22] != r_tr_len) w_tr_why[6] = 1'b1;
                        end
                        c = c + 3'd1;
                    end
                if (!found) w_tr_why[7] = 1'b1;
            end
        end
    end

    // the pass-through read: while it is out (R_DATA) its entry is live and
    // marked pass, has sent no more beats than it took in, and its beats in
    // the ring plus those in the R skid plus those memory still owes are
    // AxLEN + 1 once its AR is past the port (none in before that);
    // r_long_pass is exactly "a pass read longer than 8 beats is past the
    // port with beats not yet out of the R skid". Memory's read records
    // count no further than their AxLEN.
    logic [7:0] w_pass_why;
    logic       w_pass_ok;
    assign w_pass_ok = (w_pass_why == '0);
    always_comb begin
        logic [3:0] n2;
        logic       out2;
        logic [1:0] ent;
        w_pass_why = '0;
        n2 = '0;
        for (int k = 0; k < 4; k++)
            n2 = n2 + 4'((4'(k) < x_sk_cnt[3]) && (x_rsk[k][69:68] == 2'd2));
        out2 = r_mr_act[2] || (n2 != 4'd0);
        ent = x_rs_ent;
        for (int i = 0; i < 3; i++)
            if (r_mr_act[i] && (r_mr_k[i] > r_mr_len[i])) w_pass_why[0] = 1'b1;
        if (r_long_pass != (out2 && (r_mr_len[2] > 8'd7))) w_pass_why[1] = 1'b1;
        if (out2 && (x_rs_st != 2'd3)) w_pass_why[2] = 1'b1;
        if ((x_rs_st != 2'd0) && ((ent > 2'd2) || !x_rt_vld[ent] || !x_rt_pass[ent] || !x_rt_act[ent]))
            w_pass_why[3] = 1'b1;
        if (((x_rs_st == 2'd1) || (x_rs_st == 2'd2))
            && ((x_rt_mcnt[ent] != 9'd0) || (x_rt_kout[ent] != 9'd0) || (x_s2_v && (x_s2_e == ent))))
            w_pass_why[4] = 1'b1;
        if (x_rs_st == 2'd3) begin
            if (x_rt_kout[ent] > x_rt_mcnt[ent]) w_pass_why[4] = 1'b1;
            if (out2) begin
                if (r_mr_len[2] != x_rt_len[ent]) w_pass_why[5] = 1'b1;
                if (x_rt_mcnt[ent] + 9'(n2) + (r_mr_act[2] ? (9'(r_mr_len[2]) + 9'd1 - 9'(r_mr_k[2])) : 9'd0)
                    != 9'(x_rt_len[ent]) + 9'd1) w_pass_why[6] = 1'b1;
            end else if (x_rt_mcnt[ent] != 9'd0) w_pass_why[7] = 1'b1;
            for (int k = 0; k < 2; k++)
                if ((4'(k) < x_sk_cnt[2]) && (x_arsk[k][63:62] == 2'd2) && (x_arsk[k][29:22] != x_rt_len[ent]))
                    w_pass_why[7] = 1'b1;
        end
    end

    // the lookup pipeline: one lookup at a time; a lookup in flight is of a
    // known kind and its requester is still waiting for it (a read-table
    // entry live and not yet active, a write slot in W_LOOK / W_WALK, the
    // read slot walking)
    logic [7:0] w_lk_why;
    logic       w_lk_ok;
    assign w_lk_ok = (w_lk_why == '0);
    always_comb begin
        w_lk_why = '0;
        if (x_lk_b && x_lk_c) w_lk_why[0] = 1'b1;
        if (x_lk_b || x_lk_c) begin
            if (x_lk_kind == 2'd3) w_lk_why[1] = 1'b1;
            if ((x_lk_kind == 2'd1) && ((32'(x_lk_ws) >= FWS)
                                        || ((x_ws_st[x_lk_ws] != 3'd1) && (x_ws_st[x_lk_ws] != 3'd2))))
                w_lk_why[2] = 1'b1;
            if ((x_lk_kind == 2'd2) && (x_rs_st != 2'd1)) w_lk_why[3] = 1'b1;
        end
    end

    // A's line in the tag array, and its owners. SA / TA: A's set and tag.
    // The effective entry of a way folds in a registered tag write that
    // has not landed yet. The ghost (g_held, g_dirty) is the array; at most
    // one way holds A's line; an MSHR of A's line has it valid and clean in
    // its way (set from the line); a victim entry of A's line means the line
    // is held nowhere (set from the line).
    wire [3:0]  SA = A[9:6];
    wire [21:0] TA = A[31:10];
    logic [23:0] w_tg_ent [2], w_tg_eff [2];
    always_comb begin
        w_tg_ent[0] = x_tag0[SA];
        w_tg_ent[1] = x_tag1[SA];
        for (int w = 0; w < 2; w++)
            w_tg_eff[w] = (x_tg_mask[w] && (x_tg_set == SA)) ? {x_tg_valid, x_tg_dirty, x_tg_tag} : w_tg_ent[w];
    end
    wire [1:0] w_held_now = {w_tg_ent[1][23] && (w_tg_ent[1][21:0] == TA), w_tg_ent[0][23] && (w_tg_ent[0][21:0] == TA)};
    wire [1:0] w_held_eff = {w_tg_eff[1][23] && (w_tg_eff[1][21:0] == TA), w_tg_eff[0][23] && (w_tg_eff[0][21:0] == TA)};
    // effective entry of {set, way}: the array, or the registered write
    // about to land on it
    logic [23:0] w_eff0 [16], w_eff1 [16];
    always_comb
        for (int s = 0; s < 16; s++) begin
            w_eff0[s] = (x_tg_mask[0] && (x_tg_set == 4'(s))) ? {x_tg_valid, x_tg_dirty, x_tg_tag} : x_tag0[s];
            w_eff1[s] = (x_tg_mask[1] && (x_tg_set == 4'(s))) ? {x_tg_valid, x_tg_dirty, x_tg_tag} : x_tag1[s];
        end
    // the reset sweep: set s holds a real entry once the sweep has written
    // it (counting a write about to land); after the sweep every set does
    logic r_idone_d;
    always_ff @(posedge clk) r_idone_d <= aresetn && x_init_done;
    function automatic logic f_swept(input logic [3:0] s, input logic done, input logic [3:0] nxt);
        f_swept = done || (s < nxt);
    endfunction
    wire w_sweptA = f_swept(SA, x_init_done, x_init_set);
    logic [15:0] w_tag_why;
    logic        w_tag_ok;
    assign w_tag_ok = (w_tag_why == '0);
    always_comb begin
        w_tag_why = '0;
        for (int w = 0; w < 2; w++)
            if (x_init_done && r_idone_d) begin
                if (g_held[w] != w_held_now[w]) w_tag_why[0] = 1'b1;
                if (g_dirty[w] != (w_held_now[w] && w_tg_ent[w][22])) w_tag_why[1] = 1'b1;
            end else if (g_held[w] || g_dirty[w]) w_tag_why[0] = 1'b1;
        // no set holds a tag twice
        for (int s = 0; s < 16; s++) begin
            logic [23:0] e0, e1;
            e0 = w_eff0[s];
            e1 = w_eff1[s];
            if (f_swept(4'(s), x_init_done, x_init_set) && e0[23] && e1[23] && (e0[21:0] == e1[21:0])) w_tag_why[2] = 1'b1;
        end
        // a busy MSHR: its {set, way} holds its line, valid and clean; two
        // busy MSHRs hold different lines
        for (int m = 0; m < 2; m++)
            if (x_m_own[m]) begin
                if (x_m_set[m] != x_m_line[m][3:0]) w_tag_why[3] = 1'b1;
                if ((x_m_way[m] ? w_eff1[x_m_set[m]] : w_eff0[x_m_set[m]]) != {2'b10, x_m_line[m][25:4]})
                    w_tag_why[4] = 1'b1;
            end
        if ((x_m_own == 2'b11) && (x_m_line[0] == x_m_line[1])) w_tag_why[8] = 1'b1;
        // an errored fill waits for its invalidation, busy, with its AR
        // issued and its victim job done; a fill's AR follows its victim job
        for (int m = 0; m < 2; m++) begin
            if (x_m_inv[m] && !(x_m_own[m] && x_m_ar[m] && x_m_vd[m])) w_tag_why[12] = 1'b1;
            if (x_m_own[m] && x_m_ar[m] && !x_m_vd[m]) w_tag_why[12] = 1'b1;
            if (x_m_busy[m] && !x_m_ar[m] && (x_m_beat[m] != 3'd0)) w_tag_why[12] = 1'b1;
            // a reserved or dropping MSHR: its AR is out, it is never invalidated
            if ((x_m_sp[m] || x_m_drop[m]) && !(x_m_busy[m] && x_m_ar[m] && !x_m_inv[m]))
                w_tag_why[12] = 1'b1;
        end
        // a victim entry: its line is held nowhere
        if (x_vic_busy) begin
            if (x_vic_set != x_vic_line[3:0]) w_tag_why[5] = 1'b1;
            for (int w = 0; w < 2; w++) begin
                logic [23:0] ent;
                ent = w ? w_eff1[x_vic_set] : w_eff0[x_vic_set];
                if (ent[23] && (ent[21:0] == x_vic_line[25:4])) w_tag_why[6] = 1'b1;
            end
        end
        // a write slot writing the array: its {set, way} holds its line
        for (int q = 0; q < FWS; q++)
            if (x_ws_st[q] == 3'd3) begin
                if (x_ws_set[q] != x_ws_lo[q][3:0]) w_tag_why[9] = 1'b1;
                begin
                    logic [23:0] ent;
                    ent = x_ws_way[q] ? w_eff1[x_ws_set[q]] : w_eff0[x_ws_set[q]];
                    if (!(ent[23] && (ent[21:0] == x_ws_lo[q][25:4]))) w_tag_why[10] = 1'b1;
                end
                for (int m = 0; m < 2; m++)
                    if (x_m_own[m] && (x_m_line[m] == x_ws_lo[q])) w_tag_why[11] = 1'b1;
            end
        // a pending tag write is the reset sweep or a verdict's: never both
        // (warm start: the sweep is done)
        if ((x_tg_mask == 2'b11) && x_init_done && r_idone_d) w_tag_why[7] = 1'b1;
    end

`ifdef COLD_IND
    localparam logic RST_COLD = 1'b1;
`else
    localparam logic RST_COLD = 1'b0;
`endif
    // the reset window: until the sweep is done (cold tasks; the warm model
    // starts with it done) and in the cycle after, nothing is owned or in
    // flight past the read table's AR skid, the only tag write is the
    // sweep's (both ways, invalid, the set just swept), every swept set is
    // invalid, and A's ghost is clear; in the cycle the sweep finishes, its
    // last write (set 15) is the one pending
    logic w_cold_ok;
    always_comb begin
        w_cold_ok = 1'b1;
        if (!RST_COLD && !x_init_done) w_cold_ok = 1'b0;   // warm: the sweep is done from reset
        if (!x_init_done || !r_idone_d) begin
            for (int q = 0; q < FWS; q++) if (x_ws_st[q] != 3'd0) w_cold_ok = 1'b0;
            if ((x_m_busy != 2'b00) || (x_rs_st != 2'd0)
                || x_vic_busy || x_lk_b || x_lk_c || (x_rt_vld != 3'b000) || (r_uw_open != '0)
                || r_mr_act[0] || r_mr_act[1] || r_mr_act[2] || r_mw_act[0] || r_mw_act[1]
                || x_ar_vld || (x_sq != 2'd0) || (x_wq_v != 2'b00) || !x_wb_empty || g_vpend || (r_wq_n != 2'd0)
                || (x_sk_cnt[2] != 4'd0) || (x_sk_cnt[3] != 4'd0) || (x_sk_cnt[4] != 4'd0)
                || (x_sk_cnt[5] != 4'd0) || (x_sk_cnt[6] != 4'd0) || (x_sk_cnt[1] != 4'd0)) w_cold_ok = 1'b0;
            if ((x_tg_mask != 2'b00) && !((x_tg_mask == 2'b11) && !x_tg_valid
                                          && (x_tg_set == (x_init_done ? 4'd15 : x_init_set - 4'd1))))
                w_cold_ok = 1'b0;
            if (!x_init_done && (x_tg_mask != 2'b00) && (x_init_set == 4'd0)) w_cold_ok = 1'b0;
            if (x_init_done && (x_tg_mask != (RST_COLD ? 2'b11 : 2'b00))) w_cold_ok = 1'b0;
            for (int s = 0; s < 16; s++)
                if (f_swept(4'(s), x_init_done, x_init_set) && (w_eff0[s][23] || w_eff1[s][23])) w_cold_ok = 1'b0;
        end
    end
    // the lookup in flight. Compare cycle (r_lk_b): the tag RAM's read
    // registers hold the looked-up set. Verdict cycle (r_lk_c): the
    // registered compares equal the live ones -- the tag bits of the set, the
    // owners' line / set compares (an owner that holds its state), the
    // ranges -- because no verdict and no tag write falls in between.
    function automatic logic f_ovl(input logic [25:0] alo, input logic [25:0] ahi,
                                   input logic [25:0] blo, input logic [25:0] bhi);
        f_ovl = (alo <= bhi) && (blo <= ahi);
    endfunction
    wire [3:0]  w_lk_s = x_lk_line[3:0];
    wire [21:0] w_lk_t = x_lk_line[25:4];
    logic [15:0] w_lkc_why;
    logic        w_lkc_ok;
    assign w_lkc_ok = (w_lkc_why == '0);
    always_comb begin
        logic [23:0] e0, e1;
        e0 = x_tag0[w_lk_s];
        e1 = x_tag1[w_lk_s];
        w_lkc_why = '0;
        if ((x_lk_b || x_lk_c) && (x_tg_mask != 2'b00)) w_lkc_why[0] = 1'b1;
        if (x_lk_b && ((x_tq[0] != e0) || (x_tq[1] != e1))) w_lkc_why[1] = 1'b1;
        if (x_lk_c) begin
            if ((x_c_tv != {e1[23], e0[23]}) || (x_c_td != {e1[22], e0[22]})
                || (x_c_tags != {e0[21:0], e1[21:0]})) w_lkc_why[2] = 1'b1;
            if (x_c_hit != ((e0[23] && (e0[21:0] == w_lk_t)) || (e1[23] && (e1[21:0] == w_lk_t))))
                w_lkc_why[3] = 1'b1;
            if (x_c_hit && (x_c_hway ? !(e1[23] && (e1[21:0] == w_lk_t)) : !(e0[23] && (e0[21:0] == w_lk_t))))
                w_lkc_why[3] = 1'b1;
            if (x_c_hit && (x_c_hdirty != (x_c_hway ? e1[22] : e0[22]))) w_lkc_why[3] = 1'b1;
            for (int m = 0; m < 2; m++)
                if (x_m_busy[m] && ((x_c_meq[m] != (x_m_line[m] == x_lk_line)) || (x_c_mset[m] != (x_m_set[m] == w_lk_s))))
                    w_lkc_why[4] = 1'b1;
            if (x_vic_busy && ((x_c_veq != (x_vic_line == x_lk_line)) || (x_c_vset != (x_vic_set == w_lk_s))))
                w_lkc_why[5] = 1'b1;
            for (int q = 0; q < FWS; q++) begin
                if (w_wsq_own[q] && (x_c_inws[q] != ((x_lk_line >= x_ws_lo[q]) && (x_lk_line <= x_ws_hi[q]))))
                    w_lkc_why[6] = 1'b1;
                if ((x_ws_st[q] == 3'd3) && (x_c_wsset[q] != (x_ws_set[q] == w_lk_s))) w_lkc_why[7] = 1'b1;
                if (w_wsq_own[q] && (x_lk_kind == 2'd0)
                    && (x_c_ovws_rt[q] != f_ovl(x_rt_lo[x_lk_e], x_rt_hi[x_lk_e], x_ws_lo[q], x_ws_hi[q])))
                    w_lkc_why[8] = 1'b1;
            end
            if (w_rs_own && (x_c_inrs != ((x_lk_line >= x_rs_lo) && (x_lk_line <= x_rs_hi)))) w_lkc_why[9] = 1'b1;
            if (w_rs_own && (x_lk_kind == 2'd1)
                && (x_c_ovws_rs != f_ovl(x_ws_lo[x_lk_ws], x_ws_hi[x_lk_ws], x_rs_lo, x_rs_hi))) w_lkc_why[10] = 1'b1;
            // per write slot since basalt TASK-003: each other slot's bit is
            // the overlap, the looked-up slot's own bit is 0
            for (int q = 0; q < FWS; q++)
                if ((FWW'(q) != x_lk_ws) && w_wsq_own[q] && (x_lk_kind == 2'd1)
                    && (x_c_ovws_ws[q] != f_ovl(x_ws_lo[x_lk_ws], x_ws_hi[x_lk_ws], x_ws_lo[q], x_ws_hi[q])))
                    w_lkc_why[11] = 1'b1;
            if ((x_lk_kind == 2'd1) && x_c_ovws_ws[x_lk_ws]) w_lkc_why[11] = 1'b1;
        end
        if (x_lk_c && (x_lk_kind == 2'd0)
            && ((x_c_cls != x_rt_cls[x_lk_e]) || (x_c_lo != x_rt_lo[x_lk_e]) || (x_c_hi != x_rt_hi[x_lk_e])))
            w_lkc_why[15] = 1'b1;
        // the looked-up line is the requester's
        if ((x_lk_b || x_lk_c) && (x_lk_kind == 2'd0) && (x_lk_line != x_rt_lo[x_lk_e])) w_lkc_why[12] = 1'b1;
        if ((x_lk_b || x_lk_c) && (x_lk_kind == 2'd1)
            && (x_lk_line != ((x_ws_st[x_lk_ws] == 3'd2) ? x_ws_cur[x_lk_ws] : x_ws_lo[x_lk_ws]))) w_lkc_why[13] = 1'b1;
        if ((x_lk_b || x_lk_c) && (x_lk_kind == 2'd2) && (x_lk_line != x_rs_cur)) w_lkc_why[14] = 1'b1;
    end

    // read-table entries: an active entry is a hit, a fill or a pass; an
    // inactive one holds no beats and no job; a hit job (queued, started)
    // belongs to an active hit entry of at most 8 beats; one job runs at a
    // time and its presented beats are those captured plus the one in
    // capture; a busy MSHR names a live fill entry whose memory count is
    // the MSHR's beat count (8 once the fill errored)
    logic [15:0] w_ent_why;   // (bit 13: below)
    logic        w_ent_ok;
    assign w_ent_ok = (w_ent_why == '0);
    always_comb begin
        logic [1:0] n_hs;
        w_ent_why = '0;
        n_hs = '0;
        for (int e = 0; e < 3; e++) begin
            logic hq;
            hq = x_hq[e];
            if (x_rt_vld[e] && !x_rt_act[e]
                && ((x_rt_mcnt[e] != 9'd0) || (x_rt_kout[e] != 9'd0) || (x_rt_hcnt[e] != 4'd0)
                    || hq || x_rt_hs[e] || x_rt_src[e] || x_rt_pass[e])) w_ent_why[0] = 1'b1;
            if (x_rt_src[e] && x_rt_pass[e]) w_ent_why[1] = 1'b1;
            if ((hq && !(x_rt_vld[e] && x_rt_act[e] && x_rt_src[e])) || (x_rt_hs[e] && !hq)) w_ent_why[2] = 1'b1;
            // a started job is presenting or capturing
            if (x_rt_hs[e] && !((x_he_act && (32'(x_he_e) == e)) || (x_he_cap && (32'(x_he_cap_e) == e))))
                w_ent_why[2] = 1'b1;
            if (x_rt_vld[e] && x_rt_src[e] && (x_rt_len[e] > 8'd7)) w_ent_why[3] = 1'b1;
            n_hs = n_hs + 2'(x_rt_hs[e]);
            if (x_rt_vld[e] && x_rt_src[e]) begin
                logic [3:0] pres;
                pres = !hq ? (4'(x_rt_len[e]) + 4'd1)
                     : !x_rt_hs[e] ? 4'd0
                     : (x_he_act && (32'(x_he_e) == e)) ? 4'(x_he_k) : (4'(x_rt_len[e]) + 4'd1);
                if (pres != x_rt_hcnt[e] + 4'(x_he_cap && (32'(x_he_cap_e) == e))) w_ent_why[4] = 1'b1;
                if (x_rt_kout[e] > 9'(x_rt_hcnt[e])) w_ent_why[5] = 1'b1;
            end
            if (x_rt_vld[e] && x_rt_act[e] && !x_rt_src[e] && (x_rt_hcnt[e] != 4'd0)) w_ent_why[6] = 1'b1;
        end
        if (n_hs > 2'd1) w_ent_why[7] = 1'b1;
        if (x_he_act && ((x_he_e > 2'd2) || !x_rt_hs[x_he_e] || (8'(x_he_k) > x_rt_len[x_he_e]) || (x_he_k == 3'd0)))
            w_ent_why[8] = 1'b1;
        if (x_he_cap && ((x_he_cap_e > 2'd2) || !x_rt_hs[x_he_cap_e]
                         || (x_he_cap_last != (8'(x_he_cap_k) == x_rt_len[x_he_cap_e]))
                         || (4'(x_he_cap_k) != x_rt_hcnt[x_he_cap_e])))
            w_ent_why[9] = 1'b1;
        if (x_he_act && x_he_cap && (x_he_cap_e != x_he_e)) w_ent_why[9] = 1'b1;
        for (int m = 0; m < 2; m++)
            if (x_m_own[m] && !x_m_inv[m]) begin
                logic [1:0] ent;
                ent = x_m_ent[m];
                if ((ent > 2'd2) || !x_rt_vld[ent] || !x_rt_act[ent] || x_rt_src[ent] || x_rt_pass[ent]) w_ent_why[10] = 1'b1;
                if (x_rt_mcnt[ent] != 9'(x_m_beat[m])) w_ent_why[11] = 1'b1;
                if (x_m_own[!m] && !x_m_inv[!m] && (x_m_ent[!m] == ent)) w_ent_why[12] = 1'b1;
            end
        for (int e = 0; e < 3; e++)
            if (x_rt_vld[e]) begin
                logic [2:0] st, msk, wk;
                st  = x_rt_addr[e][5:3];
                msk = (x_rt_burst[e] == 2'd2) ? x_rt_len[e][2:0] : 3'b111;
                wk  = st + x_rt_kout[e][2:0];
                if (!f_legal(x_rt_addr[e], x_rt_len[e], x_rt_size[e], x_rt_burst[e])) w_ent_why[14] = 1'b1;
                if (x_rt_cls[e] != f_pk_rd_cls(x_rt_addr[e][5:0], x_rt_len[e], x_rt_size[e], x_rt_burst[e], x_rt_cache[e]))
                    w_ent_why[14] = 1'b1;
                if ({x_rt_lo[e], x_rt_hi[e]} != f_pk_span(x_rt_addr[e], x_rt_len[e], x_rt_size[e], x_rt_burst[e]))
                    w_ent_why[14] = 1'b1;
                if (x_rt_wd[e] != ((st & ~msk) | (wk & msk))) w_ent_why[14] = 1'b1;
                if (x_rt_act[e] && !x_rt_src[e] && !x_rt_pass[e]) begin
                    // a fill: a whole line, 8 beats in line order; every word
                    // sent upstream is among those in
                    if ((x_rt_len[e] != 8'd7) || (x_rt_size[e] != 3'd3) || (x_rt_kout[e] > 9'd8)
                        || (x_rt_mcnt[e] > 9'd8)) w_ent_why[15] = 1'b1;
                    if ((x_rt_burst[e] == 2'd1) && (st != 3'd0)) w_ent_why[15] = 1'b1;
                    if ((x_rt_mcnt[e] < 9'd8) && (x_rt_kout[e] != 9'd0)
                        && (9'(st) + x_rt_kout[e] > x_rt_mcnt[e])) w_ent_why[15] = 1'b1;
                end
                if (x_rt_act[e] && x_rt_pass[e] && (x_rt_mcnt[e] > 9'(x_rt_len[e]) + 9'd1)) w_ent_why[15] = 1'b1;
            end
        // a fill entry still taking beats has its MSHR
        for (int e = 0; e < 3; e++)
            if (x_rt_vld[e] && x_rt_act[e] && !x_rt_src[e] && !x_rt_pass[e] && (x_rt_mcnt[e] < 9'd8)
                && !((x_m_own[0] && !x_m_inv[0] && (x_m_ent[0] == 2'(e)))
                     || (x_m_own[1] && !x_m_inv[1] && (x_m_ent[1] == 2'(e)))))
                w_ent_why[13] = 1'b1;
    end

    // memory read beats: the j-th beat of read i in the R skid is beat
    // (count taken by ctrl) + j of its burst -- an MSHR's beat count, the
    // pass entry's memory count -- with RLAST exactly on the burst's last;
    // memory's record has counted those plus the ones in the skid (a fill
    // is 8 beats)
    logic [7:0] w_rb_why;
    logic       w_rb_ok;
    assign w_rb_ok = (w_rb_why == '0);
    always_comb begin
        w_rb_why = '0;
        for (int i = 0; i < 3; i++) begin
            logic       own;
            logic [8:0] base, len;
            logic [3:0] jn;
            own  = (i < 2) ? (x_m_busy[i] && (x_m_ar[i] || x_m_skip[i]) && !x_m_inv[i]) : (x_rs_st == 2'd3);
            base = (i < 2) ? (x_m_skip[i] ? 9'(r_skb[i]) : 9'(x_m_beat[i])) : x_rt_mcnt[x_rs_ent];
            len  = (i < 2) ? 9'd7 : 9'(x_rt_len[x_rs_ent]);
            jn = '0;
            if (own) begin
                for (int k = 0; k < 4; k++)
                    if ((4'(k) < x_sk_cnt[3]) && (32'(x_rsk[k][69:68]) == i)) begin
                        if (x_rsk[k][1] != (base + 9'(jn) == len)) w_rb_why[0] = 1'b1;
                        jn = jn + 4'd1;
                    end
                if (r_mr_act[i] && ((9'(r_mr_k[i]) != base + 9'(jn)) || (9'(r_mr_len[i]) != len)))
                    w_rb_why[1] = 1'b1;
                if (base + 9'(jn) > len + 9'd1) w_rb_why[2] = 1'b1;
                // AR not yet at memory: nothing received
                begin
                    logic pre;
                    pre = x_ar_vld && (x_ar_pass ? (i == 2) : ((i < 2) && (32'(x_ar_m) == i)));
                    for (int k = 0; k < 2; k++)
                        if ((4'(k) < x_sk_cnt[2]) && (32'(x_arsk[k][63:62]) == i)) pre = 1'b1;
                    if (pre && ((base != 9'd0) || (jn != 4'd0))) w_rb_why[3] = 1'b1;
                end
            end
        end
    end

    // T2: a dirty copy of A's line leaving the array. A registered tag write
    // that evicts it is pending exactly when the victim entry was reserved
    // for A's line in the verdict cycle (r_rsv_a); a victim entry of A's
    // line is then pending write-back (g_vpend) until memory's BRESP, which
    // waits in the B skid for a cycle; memory's write record of the victim
    // entry, and its AW in the AW skid, carry the victim's line
    logic [7:0] w_t2_why;
    logic       w_t2_ok;
    assign w_t2_ok = (w_t2_why == '0);
    always_comb begin
        logic ev, bpend;
        ev = 1'b0;
        for (int w = 0; w < 2; w++)
            if (x_tg_mask[w] && (x_tg_set == SA) && g_held[w] && g_dirty[w]
                && !(x_tg_valid && (x_tg_tag == TA) && x_tg_dirty)) ev = 1'b1;
        bpend = ((x_sk_cnt[6] >= 4'd1) && (x_bsk[0][4:3] == 2'd0)) || ((x_sk_cnt[6] >= 4'd2) && (x_bsk[1][4:3] == 2'd0));
        w_t2_why = '0;
        if (ev != r_rsv_a) w_t2_why[0] = 1'b1;
        if (r_rsv_a && !(x_vic_busy && (x_vic_line == LA))) w_t2_why[1] = 1'b1;
        if (x_vic_busy && (x_vic_line == LA) && (32'(g_vpend) + 32'(r_rsv_a) + 32'(bpend) != 1)) w_t2_why[2] = 1'b1;
        if (g_vpend && !(x_vic_busy && (x_vic_line == LA))) w_t2_why[3] = 1'b1;
        if (r_mw_act[0] && ((r_mw_addr[0] != {x_vic_line, 6'd0}) || (r_mw_len[0] != 8'd7)
                            || (r_mw_size[0] != 3'd3) || (r_mw_burst[0] != 2'd1))) w_t2_why[4] = 1'b1;
        for (int k = 0; k < 2; k++)
            if ((4'(k) < x_sk_cnt[4]) && (x_awsk[k][63:62] == 2'd0)
                && ((x_awsk[k][61:30] != {x_vic_line, 6'd0}) || (x_awsk[k][29:22] != 8'd7)
                    || (x_awsk[k][21:19] != 3'd3) || (x_awsk[k][18:17] != 2'd1))) w_t2_why[5] = 1'b1;
    end

    // pass / end-point accesses: the read slot's range is its entry's span;
    // a walk's cursor stays in its range; a slot that owns lines it has
    // walked (or a pass line, a miss at its verdict) covers no copy of A's
    // line -- none in the array, no MSHR, no victim entry; memory's record
    // of the pass write, and its AW in the AW skid, carry the W_MEMB slot's
    // burst
    logic [7:0] w_dev_why;
    logic       w_dev_ok;
    assign w_dev_ok = (w_dev_why == '0);
    always_comb begin
        logic none, cov;
        logic [FWW-1:0] qs;
        none = (w_held_eff == 2'b00) && !(x_m_own[0] && (x_m_line[0] == LA))
            && !(x_m_own[1] && (x_m_line[1] == LA)) && !(x_vic_busy && (x_vic_line == LA));
        w_dev_why = '0;
        if ((x_rs_st != 2'd0) && ((x_rs_lo != x_rt_lo[x_rs_ent]) || (x_rs_hi != x_rt_hi[x_rs_ent])))
            w_dev_why[0] = 1'b1;
        if ((x_rs_st == 2'd1) && !((x_rs_lo <= x_rs_cur) && (x_rs_cur <= x_rs_hi))) w_dev_why[1] = 1'b1;
        cov = (((x_rs_st == 2'd2) || (x_rs_st == 2'd3)) && (x_rs_lo <= LA) && (LA <= x_rs_hi))
           || ((x_rs_st == 2'd1) && (x_rs_lo <= LA) && (LA < x_rs_cur));
        if (cov && !none) w_dev_why[2] = 1'b1;
        for (int i = 0; i < FWS; i++) begin
            if ((x_ws_st[i] == 3'd2) && !((x_ws_lo[i] <= x_ws_cur[i]) && (x_ws_cur[i] <= x_ws_hi[i])))
                w_dev_why[3] = 1'b1;
            cov = (((x_ws_st[i] == 3'd4) || (x_ws_st[i] == 3'd5)) && (x_ws_lo[i] <= LA) && (LA <= x_ws_hi[i]))
               || ((x_ws_st[i] == 3'd2) && (x_ws_lo[i] <= LA) && (LA < x_ws_cur[i]));
            if (cov && !none) w_dev_why[4] = 1'b1;
        end
        // the W_MEMB slot (at most one: ap_inv_mwr)
        qs = '0;
        for (int q = 0; q < FWS; q++) if (x_ws_st[q] == 3'd5) qs = FWW'(q);
        if (r_mw_act[1] && ((r_mw_addr[1] != x_ws_addr[qs]) || (r_mw_len[1] != x_ws_len[qs])
                            || (r_mw_size[1] != x_ws_size[qs]) || (r_mw_burst[1] != x_ws_burst[qs]))) w_dev_why[5] = 1'b1;
        for (int k = 0; k < 2; k++)
            if ((4'(k) < x_sk_cnt[4]) && (x_awsk[k][63:62] == 2'd1)
                && ((x_awsk[k][61:30] != x_ws_addr[qs]) || (x_awsk[k][29:22] != x_ws_len[qs])
                    || (x_awsk[k][21:19] != x_ws_size[qs]) || (x_awsk[k][18:17] != x_ws_burst[qs])))
                w_dev_why[6] = 1'b1;
    end

    // the fence and the victim copy: an MSHR past its victim job, or a
    // write slot allowed to write (go), has no hit job naming its {set,
    // way}; a victim entry not yet copied shares its {set, way} only with
    // the MSHR whose verdict evicted it (its own victim, not yet seen
    // copied; TASK-007: before or after its early victim job), or the
    // write slot that evicted it, still holding it (vh; its beats follow
    // the copy-out, TASK-004)
    logic [7:0] w_fen_why;
    logic       w_fen_ok;
    assign w_fen_ok = (w_fen_why == '0);
    always_comb begin
        w_fen_why = '0;
        for (int e = 0; e < 3; e++)
            if (x_hq[e]) begin
                for (int m = 0; m < 2; m++)
                    if (x_m_own[m] && x_m_vd[m] && (x_hset[e] == x_m_set[m]) && (x_hway[e] == x_m_way[m]))
                        w_fen_why[0] = 1'b1;
                for (int q = 0; q < FWS; q++)
                    if ((x_ws_st[q] == 3'd3) && x_ws_go[q] && (x_hset[e] == x_ws_set[q]) && (x_hway[e] == x_ws_way[q]))
                        w_fen_why[1] = 1'b1;
            end
        if (x_vic_busy && !x_vic_copied) begin
            for (int m = 0; m < 2; m++)
                if (x_m_own[m] && (x_m_set[m] == x_vic_set) && (x_m_way[m] == x_vic_way)
                    && !(x_m_vh[m] && (!r_mb_d[m] || (g_mv[m] && !g_mvc[m]))))
                    w_fen_why[2] = 1'b1;
            for (int q = 0; q < FWS; q++)
                if ((x_ws_st[q] == 3'd3) && (x_ws_set[q] == x_vic_set) && (x_ws_way[q] == x_vic_way)
                    && !x_ws_vh[q])
                    w_fen_why[3] = 1'b1;
            // its way is invalid (an end-point walk's eviction) or holds the
            // evicting owner's line
            begin
                logic [23:0] ent;
                logic        own;
                ent = x_vic_way ? w_eff1[x_vic_set] : w_eff0[x_vic_set];
                own = 1'b0;
                for (int m = 0; m < 2; m++)
                    if (x_m_own[m] && (x_m_set[m] == x_vic_set) && (x_m_way[m] == x_vic_way)) own = 1'b1;
                for (int q = 0; q < FWS; q++)
                    if ((x_ws_st[q] == 3'd3) && (x_ws_set[q] == x_vic_set) && (x_ws_way[q] == x_vic_way)) own = 1'b1;
                if (ent[23] && !own) w_fen_why[4] = 1'b1;
            end
        end
    end

    // the victim copy engine (TASK-004; V = 1): the read pointer is ahead of
    // the copied pointer only in beat 7's capture cycle; a presenting
    // engine works on the reserved, uncopied entry with its capture one
    // beat behind; every capture is of the victim's set at the captured
    // beat; g_vrd is exactly the beats captured so far; a write slot in
    // W_ARR holding its victim (vh) holds the busy entry (index 0) on its
    // {set, way}
    logic [7:0] w_vce_why;
    logic       w_vce_ok;
    assign w_vce_ok = (w_vce_why == '0);
    always_comb begin
        logic [7:0] vmask;
        w_vce_why = '0;
        if (x_cpp[0]) w_vce_why[0] = 1'b1;
        if ((x_cpp != x_vcp) != (x_ce_cap && (x_ce_cap_k == 3'd7))) w_vce_why[1] = 1'b1;
        if (x_ce_act && (!x_vic_busy || x_vic_copied || (x_cpp == x_vwr) || (x_ce_k == 3'd0)
                         || !x_ce_cap || (x_ce_cap_k != x_ce_k - 3'd1)))
            w_vce_why[2] = 1'b1;
        if (x_ce_cap && !x_ce_act && (x_ce_cap_k != 3'd7)) w_vce_why[3] = 1'b1;
        if (x_ce_cap && (!x_vic_busy || x_vic_copied || (r_bad_d != {x_vic_set, x_ce_cap_k})))
            w_vce_why[4] = 1'b1;
        vmask = x_ce_act ? ((8'd1 << (x_ce_k - 3'd1)) - 8'd1) : x_ce_cap ? 8'h7f : 8'h00;
        if (x_vic_busy && !x_vic_copied && (g_vrd != vmask)) w_vce_why[5] = 1'b1;
        if (!x_ce_act && !x_ce_cap && (x_ce_k != 3'd0)) w_vce_why[6] = 1'b1;
        for (int q = 0; q < FWS; q++)
            if ((x_ws_st[q] == 3'd3) && x_ws_vh[q]
                && (!x_vic_busy || x_ws_vi[q] || (x_vic_set != x_ws_set[q]) || (x_vic_way != x_ws_way[q])
                    // an allocation: a whole line, INCR from beat 0 or WRAP 8
                    || (x_ws_len[q] != 8'd7) || ((x_ws_burst[q] != 2'd2) && (x_ws_addr[q][5:3] != 3'd0))))
                w_vce_why[7] = 1'b1;
        // ... and every beat it has written (a whole line from its start
        // beat, INCR or WRAP 8) the copy-out had read
        for (int q = 0; q < FWS; q++)
            if ((x_ws_st[q] == 3'd3) && x_ws_vh[q] && x_vic_busy && !x_vic_copied)
                for (int i = 0; i < 8; i++)
                    if ((3'(i) < x_ws_k[q]) && !g_vrd[3'(x_ws_addr[q][5:3] + 3'(i))])
                        w_vce_why[7] = 1'b1;
    end

    // memory R stalls: r_blk counts the consecutive cycles a fill beat at
    // the R skid's head was refused (the write slot held the array port),
    // r_blk_d is that count a cycle late. A refused run is the head write
    // slot's piece (priority held, each refusal one array beat), so at most
    // 8; a port stall follows a refused cycle, so it is bounded by r_blk_d;
    // a full skid that is not ready was refused in the last cycle.
    logic [3:0] r_blk, r_blk_d;
    always_ff @(posedge clk) begin
        if (!aresetn) begin
            r_blk <= '0; r_blk_d <= '0;
        end else begin
            r_blk   <= (x_f_rvalid && (x_f_rid < 2'd2) && !x_f_rready && (r_blk != 4'hf)) ? r_blk + 4'd1
                     : (x_f_rvalid && (x_f_rid < 2'd2) && !x_f_rready) ? r_blk : 4'd0;
            r_blk_d <= r_blk;
        end
    end
    logic [7:0] w_fst_why;
    logic       w_fst_ok;
    assign w_fst_ok = (w_fst_why == '0);
    always_comb begin
        w_fst_why = '0;
        if ((r_blk > 4'd8) || (r_blk_d > 4'd8)) w_fst_why[0] = 1'b1;
        if (x_wp_prio && !((x_ws_st[x_wd] == 3'd3) && x_ws_go[x_wd])) w_fst_why[1] = 1'b1;
        if ((r_blk != 4'd0) && x_wp_prio && (4'(x_ws_k[x_wd]) < r_blk)) w_fst_why[2] = 1'b1;
        if (!r_long_pass && (r_fstall != 5'd0) && (r_fstall > 5'(r_blk_d))) w_fst_why[3] = 1'b1;
        if (!r_long_pass && !x_sk_wr[3] && (x_sk_cnt[3] == 4'd4) && (r_blk != r_blk_d + 4'd1)) w_fst_why[4] = 1'b1;
    end

    // MSHR victim ghosts: past its victim job an MSHR with a victim has
    // seen that victim copied; before it, the victim entry still holds it
    // or it was copied already (the entry can drain before a fenced vd)
    logic w_far_ok;
    always_comb begin
        w_far_ok = 1'b1;
        for (int m = 0; m < 2; m++)
            if (x_m_own[m] && x_m_vh[m] && r_mb_d[m]) begin   // (the ghost follows the allocation by a cycle)
                if (x_m_vd[m] && !g_mvc[m] && !(g_mv[m] && x_vic_busy)) w_far_ok = 1'b0;   // (g_mvc follows copied by a cycle)
                // the entry still holds this MSHR's victim and the ghost saw
                // it copied: it is copied (copied holds until the release,
                // which clears g_mv)
                if (g_mv[m] && g_mvc[m] && x_vic_busy && !x_vic_copied) w_far_ok = 1'b0;
                if (!x_m_vd[m] && !(g_mv[m] && x_vic_busy) && !g_mvc[m]) w_far_ok = 1'b0;
            end
    end

    // the early victim job (basalt TASK-007): an MSHR past its victim job
    // whose victim (the uncopied entry on its {set, way}) is not yet copied
    // has had fewer of its fill's beats come from memory than the copy-out
    // has presented on port B before this cycle (pres): beat k leaves
    // memory only after the copy-out presented it, so the fill can write it
    // only once the copy-out has read it. Before beat 0 is presented the
    // AR has not reached memory. A skipping MSHR (its speculative burst is
    // discarded) took its victim job only once the copy-out had started.
    logic [3:0] w_evd_why;
    logic       w_evd_ok;
    assign w_evd_ok = (w_evd_why == '0);
    always_comb begin
        logic [3:0] pres, got;
        w_evd_why = '0;
        got = '0;
        pres = x_ce_act ? 4'(x_ce_k) : (x_ce_cap ? 4'd8 : 4'd0);
        for (int m = 0; m < 2; m++)
            if (x_m_own[m] && x_m_vh[m] && x_m_vd[m] && x_vic_busy && !x_vic_copied
                && (x_m_set[m] == x_vic_set) && (x_m_way[m] == x_vic_way)) begin
                got = 4'(x_m_beat[m]);
                for (int k = 0; k < 4; k++)
                    if ((4'(k) < x_sk_cnt[3]) && (32'(x_rsk[k][69:68]) == m)) got = got + 4'd1;
                if (x_m_skip[m]) begin
                    if (pres == 4'd0) w_evd_why[0] = 1'b1;
                end else if (pres == 4'd0) begin
                    if (r_mr_act[m] || (got != 4'd0)) w_evd_why[1] = 1'b1;
                end else if (got > pres - 4'd1) begin
                    w_evd_why[2] = 1'b1;
                end
            end
    end

`ifdef MRAM_X
    // no buffered response is EXOKAY: memory's EXOKAY is mapped to OKAY as a
    // beat enters the response table's memory buffer, hits answer OKAY
    logic w_resp_ok;
    always_comb begin
        w_resp_ok = 1'b1;
        // (live words only: the buffer is not reset) a fill's words already
        // in; a pass read's ring from the beat in the read stage on
        for (int e = 0; e < 3; e++)
            if (x_rt_vld[e] && x_rt_act[e] && !x_rt_src[e])
                for (int k = 0; k < 16; k++) begin
                    logic live;
                    if (x_rt_pass[e])
                        live = (9'(k) >= x_rt_kout[e] - 9'(x_s2_v && (x_s2_e == 2'(e)))) && (9'(k) < x_rt_mcnt[e]);
                    else
                        live = (k < 8) && (9'(k) < x_rt_mcnt[e]);
                    if (live && (x_mram[{2'(e), 3'(k)}][65:64] == 2'b01)) w_resp_ok = 1'b0;
                end
        for (int k = 0; k < 2; k++)
            if ((4'(k) < x_sk_cnt[1]) && (x_ursk[k][2:1] == 2'b01)) w_resp_ok = 1'b0;
        // a write slot's B response is OKAY, SLVERR or DECERR
        for (int q = 0; q < FWS; q++)
            if (x_ws_resp[q] == 2'b01) w_resp_ok = 1'b0;
        // a pass entry sends only beats already in, and its ring holds 8
        for (int e = 0; e < 3; e++)
            if (x_rt_vld[e] && x_rt_act[e] && x_rt_pass[e]
                && ((x_rt_kout[e] > x_rt_mcnt[e]) || (x_rt_mcnt[e] > x_rt_kout[e] + 9'd8)))
                w_resp_ok = 1'b0;
        // the read stage reads its entry's buffer at its beat's slot
        if (x_s2_v) begin
            logic [1:0] ent;
            logic [2:0] st, msk, kk;
            ent = x_s2_e;
            kk = x_rt_kout[ent][2:0] - 3'd1;
            st  = x_rt_addr[ent][5:3];
            msk = (x_rt_burst[ent] == 2'd2) ? x_rt_len[ent][2:0] : 3'b111;
            if (x_s2_hit != x_rt_src[ent]) w_resp_ok = 1'b0;
            if ((x_rt_src[ent] || x_rt_pass[ent]) ? (x_s2_slot != kk) : (x_s2_slot != ((st & ~msk) | ((st + kk) & msk))))
                w_resp_ok = 1'b0;
        end
    end
`endif
    // ghost: each write slot's beats popped from the W line buffer
    logic [4:0] r_cons [FWS];
    always_ff @(posedge clk)
        for (int q = 0; q < FWS; q++)
            if (!aresetn) r_cons[q] <= '0;
            else if (s_aw_hs && (h_wa == FWW'(q))) r_cons[q] <= '0;
            else if (x_wf_pop && (x_wd == FWW'(q))) r_cons[q] <= r_cons[q] + 5'd1;
    // the W line buffer: well formed; it holds the head slot's (r_wd)
    // remaining beats, then each younger slot's in AW order, each beat's
    // WLAST that of its index; a slot consumes beats only as the head, in
    // W_ARR (one per array beat) or W_MEMB (to the sequencer), and answers B
    // once all are consumed; a W_MEMB slot still sending owes memory its WLAST
    logic [15:0] w_wbuf_why;
    logic        w_wbuf_ok;
    assign w_wbuf_ok = (w_wbuf_why == '0);
    always_comb begin
        logic [WBA:0] cnt;
        logic [4:0]   rem [FWS];
        logic [6:0]   tot;
        logic         wrap;
        w_wbuf_why = '0;
        wrap = x_wb_wp[WBA] != x_wb_rp[WBA];
        cnt  = wrap ? ((WBA+1)'(x_wb_wp[WBA-1:0]) + (WBA+1)'(WBD) - (WBA+1)'(x_wb_rp[WBA-1:0]))
                    : ((WBA+1)'(x_wb_wp[WBA-1:0]) - (WBA+1)'(x_wb_rp[WBA-1:0]));
        if (wrap ? (x_wb_wp[WBA-1:0] > x_wb_rp[WBA-1:0]) : (x_wb_wp[WBA-1:0] < x_wb_rp[WBA-1:0])) w_wbuf_why[0] = 1'b1;
        if (x_wb_full != (cnt == (WBA+1)'(WBD))) w_wbuf_why[1] = 1'b1;
        if (x_wb_empty != (cnt == '0)) w_wbuf_why[2] = 1'b1;
        tot = '0;
        for (int q = 0; q < FWS; q++) begin
            rem[q] = r_uw_open[q] ? (5'(r_uw_k[q]) - r_cons[q]) : 5'd0;
            tot = tot + 7'(rem[q]);
            if (r_uw_open[q]) begin
                if (!f_legal(r_uw_addr[q], r_uw_len[q], r_uw_size[q], r_uw_burst[q])) w_wbuf_why[3] = 1'b1;
                if (r_uw_k[q] > r_uw_len[q] + 8'd1) w_wbuf_why[3] = 1'b1;
                if (r_uw_wdone[q] != (r_uw_k[q] == r_uw_len[q] + 8'd1)) w_wbuf_why[4] = 1'b1;
                if (8'(r_cons[q]) > r_uw_k[q]) w_wbuf_why[5] = 1'b1;
                if (x_ws_len[q] != r_uw_len[q]) w_wbuf_why[6] = 1'b1;
                // consumption by state
                if (((x_ws_st[q] == 3'd1) || (x_ws_st[q] == 3'd2) || (x_ws_st[q] == 3'd4))
                    && (r_cons[q] != 5'd0)) w_wbuf_why[7] = 1'b1;
                if ((x_ws_st[q] == 3'd3) && ((r_uw_len[q] > 8'd7) || (5'(x_ws_k[q]) != r_cons[q])))
                    w_wbuf_why[8] = 1'b1;
                if ((x_ws_st[q] == 3'd6) && (8'(r_cons[q]) != r_uw_len[q] + 8'd1)) w_wbuf_why[9] = 1'b1;
                // only the head consumes; a non-head slot is untouched or done
                if ((x_wd != FWW'(q)) && (r_cons[q] != 5'd0) && (8'(r_cons[q]) != r_uw_len[q] + 8'd1))
                    w_wbuf_why[10] = 1'b1;
                if (x_ws_st[q] == 3'd5) begin
                    if (((x_wq_v[0] && x_wq_pass[0]) || (x_wq_v[1] && x_wq_pass[1]))
                        != (8'(r_cons[q]) != r_uw_len[q] + 8'd1))
                        w_wbuf_why[11] = 1'b1;
                    if ((8'(r_cons[q]) != r_uw_len[q] + 8'd1)
                        && ((x_wd != FWW'(q)) || (r_mw_act[1] && r_mw_wdone[1])
                            || ((x_sk_cnt[6] >= 4'd1) && (x_bsk[0][4:3] == 2'd1))
                            || ((x_sk_cnt[6] >= 4'd2) && (x_bsk[1][4:3] == 2'd1))))
                        w_wbuf_why[12] = 1'b1;
                end
            end
        end
        if (7'(cnt) != tot) w_wbuf_why[13] = 1'b1;
        // pointer order: in age order from the oldest write (r_wb), the open
        // slots, those whose beats are all in, and those whose beats are all
        // consumed are each a prefix; AW points past the open slots, W past
        // the slots whose beats are all in, the line buffer's head past the
        // consumed ones; a younger slot has no beats until the next older
        // one's are all in, and consumes none until its are all consumed
        begin
            logic [FWW-1:0] qa, qp;
            logic [2:0]     n_open, n_in, n_cons;
            logic           p_open, p_in, p_cons, c_open, c_in, c_cons;
            n_open = '0; n_in = '0; n_cons = '0;
            p_open = 1'b1; p_in = 1'b1; p_cons = 1'b1;
            for (int t = 0; t < FWS; t++) begin
                qa = f_slot(h_wb, t);
                c_open = r_uw_open[qa];
                c_in   = c_open && r_uw_wdone[qa];
                c_cons = c_open && (8'(r_cons[qa]) == r_uw_len[qa] + 8'd1);
                if (c_open && !p_open) w_wbuf_why[15] = 1'b1;
                if (c_in && !p_in) w_wbuf_why[15] = 1'b1;
                if (c_cons && !p_cons) w_wbuf_why[15] = 1'b1;
                if (t > 0) begin
                    qp = f_slot(h_wb, t - 1);
                    if (c_open && !(r_uw_open[qp] && r_uw_wdone[qp]) && (r_uw_k[qa] != 8'd0))
                        w_wbuf_why[15] = 1'b1;
                    if (c_open && !(r_uw_open[qp] && (8'(r_cons[qp]) == r_uw_len[qp] + 8'd1))
                        && (r_cons[qa] != 5'd0)) w_wbuf_why[15] = 1'b1;
                end
                n_open = n_open + 3'(c_open);
                n_in   = n_in + 3'(c_in);
                n_cons = n_cons + 3'(c_cons);
                p_open = c_open; p_in = c_in; p_cons = c_cons;
            end
            if ((h_wa != f_slot(h_wb, 32'(n_open) % FWS)) || (h_ww != f_slot(h_wb, 32'(n_in) % FWS))
                || (x_wd != f_slot(h_wb, 32'(n_cons) % FWS)))
                w_wbuf_why[15] = 1'b1;
        end
        // each held beat's WLAST: walk the slots in age order from the head
        // (older slots are fully consumed and hold none)
        for (int j = 0; j < WBD; j++)
            if ((WBA+1)'(j) < cnt) begin
                logic [WBA-1:0] a;
                logic [FWW-1:0] qs, qt;
                logic [6:0]     acc;
                logic [4:0]     idx;
                logic           fnd;
                a = x_wb_rp[WBA-1:0] + WBA'(j);
                qs = x_wd; idx = '0; acc = '0; fnd = 1'b0;
                for (int t = 0; t < FWS; t++) begin
                    qt = f_slot(x_wd, t);
                    if (!fnd && (7'(j) < acc + 7'(rem[qt]))) begin
                        fnd = 1'b1;
                        qs  = qt;
                        idx = r_cons[qt] + 5'(7'(j) - acc);
                    end
                    acc = acc + 7'(rem[qt]);
                end
                if (x_wbm[a][0] != (8'(idx) == r_uw_len[qs])) w_wbuf_why[14] = 1'b1;
            end
    end

    // upstream writes: the harness trackers are the write slots (pointers,
    // open, ID)
    logic w_uw_ok;
    always_comb begin
        w_uw_ok = (h_wa == x_wa) && (h_ww == x_ww) && (h_wb == x_wb);
        if ((32'(h_wa) >= FWS) || (32'(h_ww) >= FWS) || (32'(h_wb) >= FWS)) w_uw_ok = 1'b0;
        for (int q = 0; q < FWS; q++) begin
            if (r_uw_open[q] != (x_ws_st[q] != 3'd0)) w_uw_ok = 1'b0;
            if (r_uw_open[q] && (r_uw_id[q] != x_ws_id[q])) w_uw_ok = 1'b0;
            if (x_ws_st[q] == 3'd7) w_uw_ok = 1'b0;
        end
    end
    // upstream W beats: the slot's WLAST flag is the tracker's, and a slot
    // answers B only once its beats are all in
    logic w_uww_ok;
    always_comb begin
        w_uww_ok = 1'b1;
        for (int q = 0; q < FWS; q++) begin
            if (r_uw_open[q] && (r_uw_wdone[q] != x_w_lastin[q])) w_uww_ok = 1'b0;
            if ((x_ws_st[q] == 3'd6) && !x_w_lastin[q]) w_uww_ok = 1'b0;
        end
    end
`endif

    // two write slots own A's line; a slot other than the one being looked
    // up owns it
    logic w_ws_two_own, w_ws_own_other;
    always_comb begin
        w_ws_two_own = 1'b0; w_ws_own_other = 1'b0;
        for (int q = 0; q < FWS; q++) begin
            for (int r = q + 1; r < FWS; r++)
                if (w_own_wsq[q] && w_own_wsq[r]) w_ws_two_own = 1'b1;
            if (w_own_wsq[q] && !((x_lk_kind == 2'd1) && (x_lk_ws == FWW'(q)))) w_ws_own_other = 1'b1;
        end
    end

    // ==================================================================
    // properties
    // ==================================================================
`ifdef PROVE_CORE
    always_ff @(posedge clk) if (aresetn) begin
        // the memory port's ID discipline the environment relies on
        if (m_arvalid) begin
            ap_mem_arid:   assert(m_arid <= IW'(2));
            ap_mem_ar_one: assert(!r_mr_act[m_arid]);
        end
        if (m_awvalid) begin
            ap_mem_awid:   assert(m_awid <= IW'(1));
            ap_mem_aw_one: assert(!r_mw_act[m_awid[0]]);
        end
        // upstream protocol
        // FWS writes at most (ap_one_write keeps its name): AW is taken
        // only into a free tracker; B answers the oldest, in AW order
        if (s_awready) ap_one_write: assert(!r_uw_open[h_wa]);
        if (s_bvalid) begin
            ap_b_after_w: assert(r_uw_open[h_wb] && r_uw_wdone[h_wb]);
            ap_bid:       assert(s_bid == r_uw_id[h_wb]);
        end
        if (s_rvalid) ap_rid_out: assert(r_ur_out[s_rid] != 3'd0);
        ap_no_exokay: assert(!(s_rvalid && s_rresp == 2'b01) && !(s_bvalid && s_bresp == 2'b01));
        // T1 (a read beat of A returns the last OKAY write's byte) is not
        // proven formally: Micro Architect decision 2026-12-05 (header). The ghosts
        // it read (r_up_a, the read tracker) stay in the harness.

        // T3: a same-ID read's beats arrive in order and whole
        if (w_tr_mine) ap_t3_order: assert(s_rlast == (r_tr_k == r_tr_len));
        // T5: owner exclusivity on A's line. An MSHR and the victim entry
        // never hold it together, nor two MSHRs; the two slots' ranges never
        // both cover it. A slot's range is a claim taken at TAKE_EP before
        // its walk: an MSHR or a victim may sit inside it, and the walk waits
        // on each (ap_dev_endpoint holds the memory side). An allocation of
        // A's line starts only when no owner of any kind holds it.
        ap_t5_mm:   assert(!(w_own_m0 && w_own_m1));
        ap_t5_mv:   assert(!((w_own_m0 || w_own_m1) && w_own_v));
        ap_t5_wsrs: assert(!(w_own_ws && w_own_rs));
        // no two write slots own A's line (ISSUE-005; any slot count,
        // TASK-003)
        ap_t5_ww:   assert(!w_ws_two_own);
        if ((x_act == 4'd3) && (x_lk_line == LA))
            ap_t5_alloc: assert(!w_own_m0 && !w_own_m1 && !w_own_v && !w_own_rs
                                && !w_ws_own_other);
        // T2: a dirty copy of A's line that leaves the array is held by the
        // victim entry until its memory write is answered. The eviction's tag
        // write is registered (basalt ISSUE-004) and lands the cycle after
        // its verdict, which is where the victim entry was reserved.
        if (g_vpend) ap_t2_dirty: assert(w_own_v);
        if (|w_evict_dirty) ap_t2_rsv: assert(r_rsv_a);
        // a drain answered with an error is counted once (VICT_ERR), an
        // OKAY drain never; the count trails the port by the B skid. Stated
        // on the difference: both counters wrap at 2^32, so "count <= r_verr"
        // fails at the wrap; below 2^32 drains the two forms are the same.
        ap_vict_err: assert(r_verr - x_cnt_vict_err <= 32'd2);
        // a Device / pass access touching A's line reaches memory only when
        // no copy of the line is held anywhere
        if ((m_ar_hs && (m_arid == 2'd2) && f_touch_a(m_araddr, m_arlen, m_arsize, m_arburst))
            || (m_aw_hs && (m_awid == 2'd1) && f_touch_a(m_awaddr, m_awlen, m_awsize, m_awburst)))
            ap_dev_endpoint: assert((g_held == 2'b00) && !w_own_m0 && !w_own_m1 && !w_own_v);
        // the fence: no array write to {set, way} while a hit job naming it
        // has not finished reading
        ap_fence: assert(!w_fence_bad);
        // a fill writes a way whose victim has not been copied out only at
        // a beat the copy-out has already read (TASK-007: the fill AR no
        // longer waits for the whole copy, only for it to start)
        if (x_da_en && !x_gnt_ws && x_vic_busy && !x_vic_copied && x_da_way[x_vic_way]
            && (x_vic_set == x_da_addr[6:3]))
            ap_fill_after_vic: assert(g_vrd[x_da_addr[2:0]]
                                      || (x_ce_cap && (r_bad_d == x_da_addr)));
        // TASK-004: a write slot's array write into an uncopied victim's
        // {set, way} only rewrites a beat the copy-out has already read
        // (on an earlier cycle: captured, or captured this cycle)
        if (x_gnt_ws && x_vic_busy && !x_vic_copied && x_da_way[x_vic_way]
            && (x_vic_set == x_da_addr[6:3]))
            ap_wr_after_vic: assert(g_vrd[x_da_addr[2:0]]
                                    || (x_ce_cap && (r_bad_d == x_da_addr)));
        // MAS 2.4 / 5.2: a fill AR is never issued before the copy-out of
        // ITS victim has started (TASK-007: before, before it was copied;
        // with one victim entry the entry may already hold the next
        // eviction's line; that is not this fill's victim). g_mv follows
        // the allocation by a cycle; in the cycle after the verdict the
        // victim was reserved in it.
        // (TASK-006: not the early burst of a skipping MSHR, whose
        // speculative AR can still be waiting at its verdict; it is
        // discarded, and the fill's own AR follows the victim)
        if (m_ar_hs && (m_arid < 2'd2) && x_m_vh[m_arid[0]] && !x_m_skip[m_arid[0]])
            ap_fill_ar_after_vic: assert(g_mvc[m_arid[0]] || !r_mb_d[m_arid[0]]
                                         || (g_mv[m_arid[0]] && x_vic_busy));
        // memory R: behind the house R skid, a fill beat waits only on the
        // write slot's array write; at the port (the skid's ready lags its
        // drain by a cycle) a fill beat waits at most FILL_BEATS cycles,
        // except behind a pass read longer than 8 beats (the v1 limit)
        // (or, with speculation, a reserved MSHR's beat waits for its verdict)
        if (x_f_rvalid && (x_f_rid < 2'd2) && !x_f_rready)
            ap_mem_r_why: assert(x_gnt_ws || x_m_sp[x_f_rid[0]]);
        ap_mem_r_free: assert(r_fstall <= 5'd8);
`ifdef BASALT_FSPEC
        // ---- speculation (SPEC_EN; basalt TASK-006) ----
        // a reserved MSHR belongs to the lookup in flight, which picked it,
        // and is resolved by that lookup's verdict (the verdict cycle is the
        // one with an action: x_lk_c is bound only under PROVE_IND)
        if (x_m_sp != 2'b00)
            ap_sp_lk: assert((x_lk_b || (x_act != 4'd0)) && x_lk_sp && (x_lk_kind == 2'd0)
                             && (x_m_sp == (2'b01 << x_lk_sm)));
        // reserved and dropping are exclusive, and both hold a busy MSHR
        ap_sp_excl: assert(((x_m_sp & x_m_drop) == 2'b00)
                           && (((x_m_sp | x_m_drop) & ~x_m_busy) == 2'b00));
        // a reserved or dropping MSHR has no victim and no error state: the
        // reservation clears them and the drop does not set them
        ap_sp_novh: assert(((x_m_sp | x_m_drop) & (x_m_vh | x_m_vd | x_m_inv)) == 2'b00);
        // a skipping MSHR has taken no fill beat yet, and its skipped beats
        // taken are fewer than a burst
        ap_sp_skb:  assert(((x_m_skip[0] || (r_skb[0] == 4'd0)) && (x_m_skip[1] || (r_skb[1] == 4'd0)))
                           && (!x_m_skip[0] || ((x_m_beat[0] == '0) && (r_skb[0] < 4'd8)))
                           && (!x_m_skip[1] || ((x_m_beat[1] == '0) && (r_skb[1] < 4'd8))));
        // a dropped or skipped burst's beat is taken at once and written nowhere
        if (x_f_rvalid && (x_f_rid < 2'd2) && (x_m_drop[x_f_rid[0]] || x_m_skip[x_f_rid[0]]))
            ap_sp_drop_take: assert(x_f_rready && !(x_da_en && !x_gnt_ws));
        // the owner register mirrors busy, not reserved, not dropping; a
        // skipping MSHR is an owner with no AR of its own yet
        ap_sp_own:  assert(x_m_ownr == x_m_own);
        ap_sp_skip: assert(((x_m_skip & ~x_m_ownr) == 2'b00) && ((x_m_skip & x_m_ar) == 2'b00));
        // a reserved MSHR's beat is not taken (its verdict is pending)
        if (x_f_rvalid && (x_f_rid < 2'd2) && x_m_sp[x_f_rid[0]])
            ap_sp_hold: assert(!x_f_rready);
`endif
        // the read table's hybrid pick: an eligible entry is passed at most
        // (SLOT_PICK_T + 1)(RD_INFLIGHT - 1) times
        ap_park_ovt: assert((r_ovt[0] <= 4'(OVT_MAX)) && (r_ovt[1] <= 4'(OVT_MAX))
                            && (r_ovt[2] <= 4'(OVT_MAX)));
    end
    always_ff @(posedge clk) if (f_past_valid && aresetn && $past(aresetn)) begin
        if ($past(s_rvalid && !s_rready))
            ap_r_stable: assert(s_rvalid && $stable({s_rid, s_rdata, s_rresp, s_rlast}));
        if ($past(s_bvalid && !s_bready))
            ap_b_stable: assert(s_bvalid && $stable({s_bid, s_bresp}));
        if ($past(m_arvalid && !m_arready))
            ap_mar_stable: assert(m_arvalid && $stable({m_arid, m_araddr, m_arlen, m_arsize,
                                                        m_arburst}));
        if ($past(m_awvalid && !m_awready))
            ap_maw_stable: assert(m_awvalid && $stable({m_awid, m_awaddr, m_awlen, m_awsize,
                                                        m_awburst}));
        if ($past(m_wvalid && !m_wready))
            ap_mw_stable: assert(m_wvalid && $stable({m_wdata, m_wstrb, m_wlast}));
    end
`endif
`ifdef PROVE_IND
    // helper invariants for k-induction (unbounded proofs). Each must hold:
    // it is proven with the property it supports, never assumed.
    always_ff @(posedge clk) if (aresetn) begin
        // every gaxi_skid_buffer: count <= DEPTH, valid iff it holds one, not ready when full
        ap_inv_skid: assert(w_skid_ok);
        // victim error drains between the port and VICT_ERR = error B's in the B skid + the event register
        ap_inv_verr: assert((r_verr - x_cnt_vict_err == 32'(w_verr_skid) + 32'(x_cnt_ev[13])));
        // each read-table entry's overtake count within its bound for the pick's pointer and turn count
        ap_inv_park: assert(w_park_ok);
        // each memory read ID is in exactly one place (AR reg, AR skid, memory, last beat in R skid) while its owner has it out; ARs carry their owner's burst
        ap_inv_mrd:  assert(w_mrd_ok);
        // each memory write ID is in exactly one place (sequencer AW, AW skid, memory, B in B skid) while its owner has it out; victim ring well formed
        ap_inv_mwr:  assert(w_mwr_ok);
        // the harness write trackers are the write slots: pointers, open, ID
        ap_inv_uw:   assert(w_uw_ok);
        // a slot's WLAST flag is its tracker's, and it answers B only once its beats are all in
        ap_inv_uww:  assert(w_uww_ok);
        // memory W order: the bursts owing W are the harness queue plus the AW skid, one WLAST in the W skid per finished burst
        ap_inv_wq:   assert(w_wq_ok);
        // the W line buffer holds the head slot's remaining beats then the other's, WLAST at each burst's last; slots consume in AW order
        ap_inv_wbuf: assert(w_wbuf_ok);
        // a write slot's stored AW fields are its tracker's, and its EP / whole / span flags derive from them
        ap_inv_wsf:  assert(w_wsf_ok);
        // per upstream read ID: outstanding count = AR skid + live entry + last beats in the R skid; R pick and lookup name live entries
        ap_inv_rt:   assert(w_rt_ok);
        // the tracked upstream read is placed in the DUT (draining, its entry, or the AR skid) with its beat count
        ap_inv_tr:   assert(w_tr_ok);
        // the pass read: entry live and pass, ring fill + beats in flight = AxLEN + 1, r_long_pass exact
        ap_inv_pass: assert(w_pass_ok);
        // one lookup at a time, of a known kind, its requester still waiting for it
        ap_inv_lk:   assert(w_lk_ok);
        // tag array: the ghost of A's line is the array; no duplicate tags; MSHR / victim / W_ARR slot lines where they belong
        ap_inv_tag:  assert(w_tag_ok);
        // in the verdict cycle the registered compares equal the live ones; the looked-up line is the requester's
        ap_inv_lkc:  assert(w_lkc_ok);
        // read-table entries: hit / fill / pass well formed; hit engine and MSHR beat counts agree
        ap_inv_ent:  assert(w_ent_ok);
        // memory read beats in the R skid carry the right beat index and RLAST; nothing before the AR reaches memory
        ap_inv_rb:   assert(w_rb_ok);
        // a pending eviction of dirty A is exactly r_rsv_a; a victim of A is reserved, pending (g_vpend) or answered; victim AW carries its line
        ap_inv_t2:   assert(w_t2_ok);
        // a slot owning walked / pass lines covers no copy of A (array, MSHR, victim); pass-write AW carries its slot's burst
        ap_inv_dev:  assert(w_dev_ok);
        // no hit job on a way being written; an uncopied victim's way belongs only to its evicting owner, before its victim job
        ap_inv_fen:  assert(w_fen_ok);
        // the victim copy engine's pointers and beats, and the beats the copy-out has read (TASK-004)
        ap_inv_vce:  assert(w_vce_ok);
        // a refused run of fill beats is one write piece (<= 8); a port stall is bounded by the last cycle's run
        ap_inv_fst:  assert(w_fst_ok);
        // an MSHR past its victim job has seen its own victim copied, or the copy-out of it is under way
        ap_inv_far:  assert(w_far_ok);
        // TASK-007: an early victim job's fill beats leave memory behind the copy-out
        ap_inv_evd:  assert(w_evd_ok);
`ifdef MRAM_X
        // no response-table buffer or upstream R skid beat holds EXOKAY
        ap_inv_resp: assert(w_resp_ok);
`endif
        // the reset window: nothing owned or in flight, only the sweep's tag writes, swept sets invalid
        ap_inv_rst:  assert(w_cold_ok);
`ifndef BASALT_FSPEC
        // a flat without SPEC_EN never reserves or drops an MSHR (its sp /
        // drop / lk_sp registers reset to 0 and are never set): induction
        // must not start with them set
        ap_inv_nosp: assert((x_m_sp == 2'b00) && (x_m_drop == 2'b00) && (x_m_skip == 2'b00)
                            && !x_lk_sp);
`endif
    end
`endif

`ifdef BOUND
    // ==================================================================
    // the write-response time bound (PRD criterion 3 / T6; ISSUE-001)
    // ==================================================================
    // Environment added for the bound (each a claim about the system):
    //   R8  upstream reads are at most 8 beats: s_axi_rready is free, and a
    //       pass read longer than 8 beats holds memory R on a stalled
    //       upstream (MAS 2.8, the recorded v1 limit; ap_mem_r_free).
    //   FW  upstream W is fair: once a write's AW is taken, its next W beat
    //       is offered within FW_B cycles (WVALID low at most FW_B cycles
    //       in a row while a beat is owed). FW_B = 1.
    //   FB  upstream B is fair: BREADY low at most FB_B cycles in a row
    //       while BVALID is high. FB_B = 1.
    //   EM  memory is fair with bound E = 1: ARREADY / AWREADY low at most
    //       E cycles in a row against a valid; WREADY low at most E cycles
    //       in a row against a valid beat whose AW memory holds; read data
    //       in AR order across IDs (one burst at a time) with RVALID low at
    //       most E cycles in a row while a read is outstanding; BRESP in AW
    //       order, BVALID low at most E cycles in a row once the oldest
    //       write's last W beat is in.
    localparam int FW_B = 1;
    localparam int FB_B = 1;
    localparam int E_M  = 1;
`ifndef COVER_LAT
`define COVER_LAT 16
`endif
    // T1: the oldest write's service bound (P1 below); N = FWS * T1 - 2
    // (the reduction's arithmetic, see ab_red: the youngest of FWS waiting
    // writes had its AW after the previous BRESP freed its slot and its
    // WLAST after that, so the oldest's phase is at least 2 at that WLAST)
`ifndef BOUND_T1
`define BOUND_T1 100
`endif
    localparam int T1_W = `BOUND_T1;
`ifndef BOUND_N
`define BOUND_N (`BASALT_FWS * `BOUND_T1 - 2)
`endif
    localparam int NB_W = `BOUND_N;
    // the phase and age counters: 23 bits holds N = FWS * T1 - 2 for the
    // composed T1 (about 1.35M, BOUND_COMP; N about 4.05M)
    localparam int PHW = 23;
    // The owner bounds (ISSUE-001 step 3): an MSHR, the victim entry, the
    // read slot and a hit job are busy (queued) fewer than PB_F, PB_V,
    // PB_RS, PB_H consecutive cycles. b_own proves exactly these
    // (ab_ow_f0/f1, ab_ow_v, ab_ow_s, ab_ow_h0..2 compare against them) with
    // no P1 lemma among its assumptions; P1's lemmas (BOUND_P1C) assume them
    // (ap_own_*, ap_own_hq*). PB_x is that task's L*_N: LF_N, LV_N, LS_N, LH_N.
    localparam int PB_F = 626, PB_V = 206, PB_RS = 6778, PB_H = 26;
    localparam int PHW2 = PHW + 2;

    always_comb if (s_arvalid) assume(s_arlen <= 8'd7);                  // R8

    // FW / FB / EM wait counters: consecutive cycles a fair party has held
    // off; each is assumed below its bound
    wire w_w_owed = r_uw_open[h_ww] && !r_uw_wdone[h_ww];
    logic [1:0] r_fw_wait, r_fb_wait, r_ar_wait, r_aw_wait, r_mw_wait, r_r_wait, r_b_wait;
    // memory reads outstanding in AR order (IDs 0..2, one each)
    logic [1:0] r_rq [3];
    logic [1:0] r_rq_n;
    // memory writes outstanding in AW order (IDs 0, 1)
    logic       r_bq [2];
    logic [1:0] r_bq_n;
    wire        w_b_due = (r_bq_n != 2'd0) && r_mw_wdone[r_bq[0]];
    always_ff @(posedge clk) begin
        if (!aresetn) begin
            r_fw_wait <= '0; r_fb_wait <= '0; r_ar_wait <= '0; r_aw_wait <= '0;
            r_mw_wait <= '0; r_r_wait <= '0; r_b_wait <= '0;
            r_rq_n <= '0; r_bq_n <= '0;
        end else begin
            logic [1:0] n;
            r_fw_wait <= (w_w_owed && !s_wvalid) ? r_fw_wait + 2'd1 : 2'd0;
            r_fb_wait <= (s_bvalid && !s_bready) ? r_fb_wait + 2'd1 : 2'd0;
            r_ar_wait <= (m_arvalid && !m_arready) ? r_ar_wait + 2'd1 : 2'd0;
            r_aw_wait <= (m_awvalid && !m_awready) ? r_aw_wait + 2'd1 : 2'd0;
            r_mw_wait <= (m_wvalid && !m_wready && (r_wq_n != 2'd0)) ? r_mw_wait + 2'd1 : 2'd0;
            r_r_wait  <= ((r_rq_n != 2'd0) && !m_rvalid) ? r_r_wait + 2'd1 : 2'd0;
            r_b_wait  <= (w_b_due && !m_bvalid) ? r_b_wait + 2'd1 : 2'd0;
            n = r_rq_n;
            if (m_r_hs && m_rlast) begin
                r_rq[0] <= r_rq[1]; r_rq[1] <= r_rq[2];
                n = n - 2'd1;
            end
            if (m_ar_hs) begin
                r_rq[n] <= m_arid;
                n = n + 2'd1;
            end
            r_rq_n <= n;
            n = r_bq_n;
            if (m_b_hs) begin
                r_bq[0] <= r_bq[1];
                n = n - 2'd1;
            end
            if (m_aw_hs) begin
                r_bq[n[0]] <= m_awid[0];
                n = n + 2'd1;
            end
            r_bq_n <= n;
        end
    end
    always_comb if (aresetn) begin
        if (r_fw_wait >= 2'(FW_B) && w_w_owed)  assume(s_wvalid);          // FW
        if (r_fb_wait >= 2'(FB_B) && s_bvalid)  assume(s_bready);          // FB
        if (r_ar_wait >= 2'(E_M) && m_arvalid)  assume(m_arready);         // EM
        if (r_aw_wait >= 2'(E_M) && m_awvalid)  assume(m_awready);
        if (r_mw_wait >= 2'(E_M) && m_wvalid && (r_wq_n != 2'd0)) assume(m_wready);
        if (m_rvalid) assume((r_rq_n != 2'd0) && (m_rid == r_rq[0]));
        if (r_r_wait >= 2'(E_M) && (r_rq_n != 2'd0)) assume(m_rvalid);
        if (m_bvalid) assume(w_b_due && (m_bid[0] == r_bq[0]));
        if (r_b_wait >= 2'(E_M) && w_b_due) assume(m_bvalid);
    end

    // the age of each accepted write: cycles since its WLAST was taken
    // (1 in the cycle after), counted while it waits for its BRESP;
    // saturates. At the B handshake the age is the write's latency from
    // its WLAST handshake to its B handshake.
    logic [PHW-1:0] r_bage [FWS];
    always_ff @(posedge clk)
        for (int q = 0; q < FWS; q++)
            if (!aresetn) r_bage[q] <= '0;
            else if (s_b_hs && (h_wb == FWW'(q))) r_bage[q] <= '0;
            else if (s_w_hs && s_wlast && (h_ww == FWW'(q))) r_bage[q] <= PHW'(1);
            else if (r_uw_open[q] && r_uw_wdone[q] && (r_bage[q] != {PHW{1'b1}}))
                r_bage[q] <= r_bage[q] + PHW'(1);
    always_ff @(posedge clk) if (aresetn) begin
        // slot 0: the bound, and the counter's bookkeeping
        if (r_uw_open[0] && r_uw_wdone[0]) ab_bresp0: assert(r_bage[0] <= PHW'(NB_W));
        if (!(r_uw_open[0] && r_uw_wdone[0])) ab_bage0_0: assert(r_bage[0] == PHW'(0));
        else ab_bage1_0: assert(r_bage[0] != PHW'(0));
        // slot 1: the bound, and the counter's bookkeeping
        if (r_uw_open[1] && r_uw_wdone[1]) ab_bresp1: assert(r_bage[1] <= PHW'(NB_W));
        if (!(r_uw_open[1] && r_uw_wdone[1])) ab_bage0_1: assert(r_bage[1] == PHW'(0));
        else ab_bage1_1: assert(r_bage[1] != PHW'(0));
`ifdef BASALT_FWS_GT2
        // slot 2: the bound, and the counter's bookkeeping
        if (r_uw_open[2] && r_uw_wdone[2]) ab_bresp2: assert(r_bage[2] <= PHW'(NB_W));
        if (!(r_uw_open[2] && r_uw_wdone[2])) ab_bage0_2: assert(r_bage[2] == PHW'(0));
        else ab_bage1_2: assert(r_bage[2] != PHW'(0));
`endif
`ifdef BASALT_FWS_GT3
        // slot 3: the bound, and the counter's bookkeeping
        if (r_uw_open[3] && r_uw_wdone[3]) ab_bresp3: assert(r_bage[3] <= PHW'(NB_W));
        if (!(r_uw_open[3] && r_uw_wdone[3])) ab_bage0_3: assert(r_bage[3] == PHW'(0));
        else ab_bage1_3: assert(r_bage[3] != PHW'(0));
`endif
    end
    // S1 (strengthening): writes complete their W in AW order, so an older
    // write's WLAST was taken on an earlier cycle: among waiting writes the
    // older one is strictly older in age (or both saturated)
    logic w_ord_bad;
    always_comb begin
        w_ord_bad = 1'b0;
        for (int q = 0; q < FWS; q++)
            for (int k = 0; k < FWS; k++)
                if ((f_age(FWW'(k), h_wb) < f_age(FWW'(q), h_wb))
                    && r_uw_open[q] && r_uw_wdone[q]) begin
                    if (!(r_uw_open[k] && r_uw_wdone[k])) w_ord_bad = 1'b1;
                    else if (!((r_bage[k] > r_bage[q]) || (r_bage[k] == {PHW{1'b1}}))) w_ord_bad = 1'b1;
                end
    end
    always_ff @(posedge clk) if (aresetn) ab_ord: assert(!w_ord_bad);
    // ------------------------------------------------------------------
    // The reduction (R): B in AW order, so a write's wait is the service of
    // the writes ahead of it, one at a time, then its own. r_ph is the
    // oldest write's phase: cycles since the later of its WLAST and the
    // previous BRESP (1 in the cycle after), counted while it waits with
    // its beats in. P1: r_ph <= T1. Given P1, each waiting write q at
    // position pos(q) from the oldest satisfies
    //     age(q) + T1 * (pos(q) + 1) <= r_ph + N,   N = FWS * T1 - 2,
    // which at pos 0 with P1 gives age(q) <= N (ab_bresp).
    // ------------------------------------------------------------------
    wire            w_ow  = r_uw_open[h_wb] && r_uw_wdone[h_wb];
    wire [FWW-1:0]  w_nxt = f_inc(h_wb);
    logic [PHW-1:0] r_ph;
    always_ff @(posedge clk)
        if (!aresetn) r_ph <= '0;
        else if (s_b_hs)
            r_ph <= (r_uw_open[w_nxt] && (r_uw_wdone[w_nxt] || (s_w_hs && s_wlast && (h_ww == w_nxt))))
                  ? PHW'(1) : PHW'(0);
        else if (s_w_hs && s_wlast && (h_ww == h_wb)) r_ph <= PHW'(1);
        else if (w_ow && (r_ph != {PHW{1'b1}})) r_ph <= r_ph + PHW'(1);
    // T1 * (pos + 1), a constant per position (keeps the solver off a multiply)
    function automatic logic [PHW2-1:0] f_red_c(input logic [FWW-1:0] pos);
        f_red_c = '0;
        for (int i = 0; i < FWS; i++) if (32'(pos) == i) f_red_c = PHW2'(T1_W * (i + 1));
    endfunction
    logic w_red_bad;
    always_comb begin
        w_red_bad = 1'b0;
        for (int q = 0; q < FWS; q++)
            if (r_uw_open[q] && r_uw_wdone[q])
                if (PHW2'(r_bage[q]) + f_red_c(f_age(FWW'(q), h_wb)) > PHW2'(r_ph) + PHW2'(NB_W))
                    w_red_bad = 1'b1;
    end
    always_ff @(posedge clk) if (aresetn) begin
        // the phase timer's bookkeeping
        if (!w_ow) ab_ph0: assert(r_ph == PHW'(0));
        else       ab_ph1: assert((r_ph != PHW'(0)) && (r_ph <= r_bage[h_wb]));
        ab_red: assert(!w_red_bad);
`ifdef BOUND_P1_ASSUME
        if (w_ow) assume(r_ph <= PHW'(T1_W));
`elsif BOUND_P1_OFF
`else
        // P1: the oldest write's service bound
        if (w_ow) ab_p1: assert(r_ph <= PHW'(T1_W));
`endif
    end
    // ------------------------------------------------------------------
    // P1's stages, one lemma each (the oldest write, during its phase):
    // w_stc counts the cycles the oldest has spent in its present state in
    // this phase (1 in the first). L_B: in W_B at most LB_N cycles.
    // ------------------------------------------------------------------
    localparam int LB_N = 4;
    localparam int LI_N = 10;
    logic [8:0]     r_stc;
    logic [2:0]     r_ost_d;
    logic [FWW-1:0] r_hwb_d;
    logic           r_ow_d;
    wire  [2:0]     w_ost = x_ws_st[h_wb];
    wire  [8:0]     w_stc = !w_ow ? 9'd0
                          : (r_ow_d && (h_wb == r_hwb_d) && (w_ost == r_ost_d))
                            ? ((r_stc == 9'h1ff) ? r_stc : r_stc + 9'd1) : 9'd1;
    always_ff @(posedge clk)
        if (!aresetn) begin r_stc <= '0; r_ow_d <= 1'b0; r_ost_d <= '0; r_hwb_d <= '0; end
        else begin r_stc <= w_stc; r_ow_d <= w_ow; r_ost_d <= w_ost; r_hwb_d <= h_wb; end
    wire [3:0] w_aw_cost = (x_sk_cnt[4] >= 4'd2) ? (4'd2 - 4'(r_aw_wait)) : 4'd0;
    wire       w_drain_pend = (x_vdr != x_vcp);
    wire [3:0] w_i_cost = (x_sq == 2'd0) ? (w_drain_pend ? 4'd7 : 4'd3)
                        : !x_sq_pass ? (w_aw_cost + 4'd4) : w_aw_cost;
    always_ff @(posedge clk) if (aresetn) begin
        // L_I: the oldest in W_ISSUE (its pass write offered to the
        // victim sequencer, ctrl:1191) at most LI_N cycles: at most one
        // drain is ahead of it (VICTIM_DEPTH 1, victim:215 / 303)
        if (w_ow && (w_ost == 3'd4)) begin
            ab_li: assert(w_stc <= 9'(LI_N));
            // its ranking (S9): the cycles left in W_ISSUE after this one,
            // by the sequencer's AW stage (victim:215-219, 297-309): idle,
            // it picks the pass write unless a drain is pending and has
            // the turn (then the pass write is next: r_sq_turn); a burst in
            // the AW stage hands over when the AW skid has room, at most
            // 2 - r_aw_wait cycles when it is full (S6: ready = not full)
            ab_li_rk: assert(w_stc + 9'(w_i_cost) <= 9'd8);
        end
        if (w_ow && (w_ost == 3'd6)) begin
            ab_lb: assert(w_stc <= 9'(LB_N));
            // its ranking (S2): the held hit event (BVALID low in W_B,
            // r_ws_hev) fires in the first cycle with no verdict (r_lk_c),
            // and a verdict cycle is never followed by another (ctrl:566,
            // 1229); then BVALID waits at most FB_B cycles for BREADY
            if (!s_bvalid) ab_lb_hev: assert((w_stc <= 9'd1) || ((w_stc == 9'd2) && !x_lk_c));
            else           ab_lb_rdy: assert(w_stc <= 9'd3 + 9'(r_fb_wait));
        end
    end
    // S3 (strengthening, for L_I / L_M): a beat in the master W skid
    // belongs to a burst memory still owes W for -- one whose AW is in
    // the AW skid or at memory (r_wq). The sequencer offers W only for a
    // burst in its W queue (victim:234), which a burst joins at its AW
    // handshake into the AW skid (victim:315-333), and the harness drops a
    // burst from r_wq only at its WLAST at memory. (ap_inv_wq counts only
    // the WLAST beats, so an induction start could hold orphan beats.)
    // S3b: and beats after the youngest WLAST in the W skid belong to the
    // burst the sequencer is still sending (its W queue head): a burst
    // leaves that queue only with its WLAST beat (victim:315-322)
    logic w_wsk_trail;
    always_comb begin
        w_wsk_trail = 1'b0;
        for (int k = 0; k < 4; k++)
            if (4'(k) + 4'd1 == x_sk_cnt[5]) w_wsk_trail = !x_wsk[k][1];
    end
    always_ff @(posedge clk) if (aresetn) begin
        if (x_sk_cnt[5] != 4'd0) ab_s3_wsk: assert((r_wq_n != 2'd0) || (x_sk_cnt[4] != 4'd0));
        if (w_wsk_trail) ab_s3_trail: assert(x_wq_v[0]);
    end
    // S4 (strengthening): the fairness wait counters never pass their
    // bound -- at the bound the fair party is forced (the EM / FW / FB
    // assumptions), which clears the counter
    always_ff @(posedge clk) if (aresetn)
        ab_s4_fair: assert((r_fw_wait <= 2'(FW_B)) && (r_fb_wait <= 2'(FB_B)) && (r_ar_wait <= 2'(E_M))
                           && (r_aw_wait <= 2'(E_M)) && (r_mw_wait <= 2'(E_M)) && (r_r_wait <= 2'(E_M))
                           && (r_b_wait <= 2'(E_M)));
    // S6 (strengthening): a gaxi_skid_buffer is ready exactly when it is not
    // full, from the second cycle out of reset (gaxi_skid_buffer.sv:254:
    // ready is registered from the next count); ap_inv_skid states only
    // "not ready when full", so an induction start could hold an empty
    // skid that refuses.
    logic w_sk_rdy_bad;
    always_comb begin
        w_sk_rdy_bad = 1'b0;
        for (int k = 0; k < 7; k++)
            if (x_sk_wr[k] != (x_sk_cnt[k] < f_sk_depth(k))) w_sk_rdy_bad = 1'b1;
    end
    always_ff @(posedge clk) if (aresetn && (r_rst_cnt == 2'd3)) ab_s6_skrdy: assert(!w_sk_rdy_bad);
    // ... and the first cycle out of reset (r_rst_cnt 2) holds the reset
    // state: every skid empty and not ready, every write slot idle
    logic w_rst1_bad;
    always_comb begin
        w_rst1_bad = (x_sk_wr != 7'd0);
        for (int k = 0; k < 7; k++) if (x_sk_cnt[k] != 4'd0) w_rst1_bad = 1'b1;
        for (int q = 0; q < FWS; q++) if (x_ws_st[q] != 3'd0) w_rst1_bad = 1'b1;
    end
    always_ff @(posedge clk) if (aresetn && (r_rst_cnt == 2'd2)) ab_s6_rst1: assert(!w_rst1_bad);
    // S7 (strengthening): memory's W bursts complete in AW order (AXI W
    // order; the sequencer's W queue follows its AW order, victim:315-333):
    // of the two outstanding writes the younger is not W-done before the
    // older
    // older; and the harness's W queue (r_wq) is the AW-order queue (r_bq)
    // with its W-done entries left out, in the same order
    logic w_s7_bad;
    always_comb begin
        logic [1:0] n;
        logic       u [2];
        n = '0; u[0] = 1'b0; u[1] = 1'b0;
        for (int i = 0; i < 2; i++)
            if ((2'(i) < r_bq_n) && !r_mw_wdone[r_bq[i]]) begin
                u[n[0]] = r_bq[i];
                n = n + 2'd1;
            end
        w_s7_bad = (n != r_wq_n);
        if ((n >= 2'd1) && (r_wq[0] != u[0])) w_s7_bad = 1'b1;
        if ((n == 2'd2) && (r_wq[1] != u[1])) w_s7_bad = 1'b1;
        if ((r_bq_n == 2'd2) && !r_mw_wdone[r_bq[0]] && r_mw_wdone[r_bq[1]]) w_s7_bad = 1'b1;
    end
    always_ff @(posedge clk) if (aresetn) ab_s7_word: assert(!w_s7_bad);
`ifdef BOUND_BEATS
    // S10 (strengthening, for the beat count): a memory write record has
    // counted at most its AxLEN + 1 beats, exactly that many once W-done
    // S10a: the beat accounting of every burst memory owes W for, in W
    // order (r_wq, then the AW skid): beats memory took + its beats in the
    // W skid (segments split at WLAST) = AxLEN + 1 once the sequencer sent
    // its WLAST; = the beats the sequencer sent (pass: popped from the W
    // line buffer, r_cons; drain: r_w_k) for the burst on its W stage;
    // = 0 for one queued behind it (victim:234-240, 315-333)
    logic w_s10a_bad;
    always_comb begin
        logic [2:0] n_l, n_fin, seg;
        logic [4:0] segc [4];
        logic       id [4];
        logic [7:0] ln [4];
        w_s10a_bad = 1'b0;
        n_l = 3'(r_wq_n) + 3'(x_sk_cnt[4]);
        for (int j = 0; j < 4; j++) begin segc[j] = '0; id[j] = 1'b0; ln[j] = 8'd0; end
        for (int j = 0; j < 4; j++) begin
            if (3'(j) < 3'(r_wq_n)) begin
                id[j] = r_wq[j % 2]; ln[j] = r_mw_len[r_wq[j % 2]];
            end else if (3'(j) - 3'(r_wq_n) == 3'd0) begin
                id[j] = x_awsk[0][62]; ln[j] = x_awsk[0][29:22];
            end else begin
                id[j] = x_awsk[1][62]; ln[j] = x_awsk[1][29:22];
            end
        end
        seg = '0;
        for (int k = 0; k < 4; k++)
            if (4'(k) < x_sk_cnt[5]) begin
                segc[seg[1:0]] = segc[seg[1:0]] + 5'd1;
                if (x_wsk[k][1]) seg = seg + 3'd1;
            end
        n_fin = n_l - 3'(x_wq_v[0]) - 3'(x_wq_v[1]);
        for (int j = 0; j < 4; j++)
            if (3'(j) < n_l) begin
                logic [8:0] mk, tgt;
                mk = (3'(j) < 3'(r_wq_n)) ? 9'(r_mw_k[id[j]]) : 9'd0;
                if (3'(j) < n_fin)                     tgt = 9'(ln[j]) + 9'd1;
                else if (3'(j) == n_fin)               tgt = x_wq_pass[0] ? 9'(r_cons[x_wd]) : 9'(x_wk);
                else                                   tgt = 9'd0;
                if (mk + 9'(segc[j]) != tgt) w_s10a_bad = 1'b1;
            end
        // the W stage's beat counter counts every W beat it sends and
        // clears at each WLAST (victim:313-314): 0 with no burst on W, the
        // beats sent (mod 8) of the pass write on W
        if (!x_wq_v[0] && (x_wk != 3'd0)) w_s10a_bad = 1'b1;
        if (x_wq_v[0] && x_wq_pass[0] && (x_wk != r_cons[x_wd][2:0])) w_s10a_bad = 1'b1;
        // a pass write queued behind a drain has popped no beat yet (its
        // beats leave the W line buffer only on the W stage, ctrl:1201-1203)
        if (x_wq_v[1] && x_wq_pass[1] && (r_cons[x_wd] != 5'd0)) w_s10a_bad = 1'b1;
        // the pass write's AxLEN, wherever its AW is, is its W_MEMB slot's
        begin
            logic [FWW-1:0] mq;
            logic           mv;
            mq = '0; mv = 1'b0;
            for (int q = 0; q < FWS; q++) if (x_ws_st[q] == 3'd5) begin mq = FWW'(q); mv = 1'b1; end
            if (mv) begin
                for (int k = 0; k < 2; k++)
                    if ((4'(k) < x_sk_cnt[4]) && (x_awsk[k][63:62] == 2'd1) && (x_awsk[k][29:22] != x_ws_len[mq]))
                        w_s10a_bad = 1'b1;
                if (r_mw_act[1] && (r_mw_len[1] != x_ws_len[mq])) w_s10a_bad = 1'b1;
            end
        end
    end
    always_ff @(posedge clk) if (aresetn) ab_s10a_acct: assert(!w_s10a_bad);
    logic w_s10_bad;
    always_comb begin
        w_s10_bad = 1'b0;
        for (int i = 0; i < 2; i++)
            if (r_mw_act[i]) begin
                if (!r_mw_wdone[i] && (r_mw_k[i] > r_mw_len[i])) w_s10_bad = 1'b1;
                if (r_mw_wdone[i] && (9'(r_mw_k[i]) != 9'(r_mw_len[i]) + 9'd1)) w_s10_bad = 1'b1;
            end
    end
    always_ff @(posedge clk) if (aresetn) ab_s10_mwk: assert(!w_s10_bad);
`endif
    // L_M: the oldest in W_MEMB (its pass write at memory). Three
    // sub-stages, which partition W_MEMB by ap_inv_mwr (the pass write's
    // ID 1 is in exactly one place):
    //   M1 its AW in the master AW skid      -- at most LM1_N cycles
    //   M2 at memory, W beats still owed      -- each memory W beat within
    //      LM_G cycles of the last; at most LM_BEATS beats (its own <= 16,
    //      a drain ahead of it in W order <= 8)
    //   M3 its W done, BRESP at memory or in the B skid -- at most LM3_N
    localparam int LM1_N = 5;
    localparam int LM_G  = 3;
    localparam int LM_BEATS = 24;
    localparam int LM3_N = 7;
    logic w_x_awsk, w_x_bsk;
    logic [1:0] w_x_awpos;      // the pass AW's place in the AW skid, 1 = head
    always_comb begin
        w_x_awsk = 1'b0; w_x_bsk = 1'b0; w_x_awpos = '0;
        for (int k = 0; k < 2; k++) begin
            if ((4'(k) < x_sk_cnt[4]) && (x_awsk[k][63:62] == 2'd1)) begin
                w_x_awsk = 1'b1; w_x_awpos = 2'(k + 1);
            end
            if ((4'(k) < x_sk_cnt[6]) && (x_bsk[k][4:3] == 2'd1))   w_x_bsk  = 1'b1;
        end
    end
    logic [3:0] w_m3_cost;
    always_comb begin
        w_m3_cost = 4'd0;
        if (w_x_bsk) begin
            for (int k = 0; k < 2; k++)
                if ((4'(k) < x_sk_cnt[6]) && (x_bsk[k][4:3] == 2'd1)) w_m3_cost = 4'(k);
        end else begin
            w_m3_cost = 4'd1 - 4'(r_b_wait) + 4'd1 + x_sk_cnt[6]
                      + (((r_bq_n == 2'd2) && (r_bq[0] == 1'b0)) ? 4'd2 : 4'd0);
        end
    end
    wire [1:0] w_ms = !(w_ow && (w_ost == 3'd5)) ? 2'd0
                    : w_x_awsk ? 2'd1
                    : (r_mw_act[1] && !r_mw_wdone[1]) ? 2'd2 : 2'd3;
    // W beats memory still owes up to the pass write's last (M2)
    wire [5:0] w_m_rem = 6'(r_mw_len[1]) + 6'd1 - 6'(r_mw_k[1])
                       + (((r_wq_n == 2'd2) && (r_wq[0] == 1'b0)) ? (6'(r_mw_len[0]) + 6'd1 - 6'(r_mw_k[0])) : 6'd0);
    logic [1:0] r_ms_d;
    logic [FWW-1:0] r_mhwb_d;
    logic [7:0] r_mt, r_mg, r_mgap;
    wire        w_ms_same = (w_ms != 2'd0) && (w_ms == r_ms_d) && (h_wb == r_mhwb_d);
    wire [7:0]  w_mt   = (w_ms == 2'd0) ? 8'd0 : w_ms_same ? ((r_mt == 8'hff) ? r_mt : r_mt + 8'd1) : 8'd1;
    wire [7:0]  w_mg   = (w_ms == 2'd0) ? 8'd0 : w_ms_same ? r_mg : 8'd0;
    wire [7:0]  w_mgap = (w_ms == 2'd0) ? 8'd0 : w_ms_same ? ((r_mgap == 8'hff) ? r_mgap : r_mgap + 8'd1) : 8'd1;
    always_ff @(posedge clk)
        if (!aresetn) begin r_ms_d <= '0; r_mhwb_d <= '0; r_mt <= '0; r_mg <= '0; r_mgap <= '0; end
        else begin
            r_ms_d   <= w_ms;
            r_mhwb_d <= h_wb;
            r_mt     <= w_mt;
            r_mg     <= w_mg + 8'(m_w_hs && (w_mg != 8'hff));
            r_mgap   <= m_w_hs ? 8'd0 : w_mgap;
        end
    always_ff @(posedge clk) if (aresetn) begin
        if (w_ms == 2'd1) begin
            ab_lm1: assert(w_mt <= 8'(LM1_N));
            // its ranking (S5): each AW at or ahead of the pass write's in
            // the AW skid costs at most 2 cycles at E = 1 (one wait, then
            // the handshake); r_aw_wait is the wait already spent
            ab_lm1_rk: assert(w_mt + 8'd2 * 8'(w_x_awpos) <= 8'd5 + 8'(r_aw_wait));
        end
        if (w_ms == 2'd2) begin
            ab_lm_gap:   assert(w_mgap <= 8'(LM_G));
            ab_lm_sum:   assert(12'(w_mt) <= 12'(LM_G) * 12'(w_mg) + 12'(w_mgap));
`ifdef BOUND_BEATS
            // the beat count: at most LM_BEATS memory W beats in M2
            ab_lm_beats: assert(9'(w_m_rem) + 9'(w_mg) <= 9'(LM_BEATS));
`endif
        end
        if (w_ms == 2'd3) begin
            ab_lm3: assert(w_mt <= 8'(LM3_N));
            // its ranking (S8): the cycles left in M3 after this one -- a
            // B in the B skid at place k leaves in k cycles and the slot
            // moves to W_B the cycle after it is presented (victim:245,
            // ctrl:1516); a B memory owes comes within 1 - r_b_wait cycles,
            // a drain's B ahead of it (AW order) first
            ab_lm3_rk: assert(w_mt + 8'(w_m3_cost) <= 8'd6);
        end
    end
    // the order queues are the memory records: the read queue holds
    // exactly the outstanding ARIDs (distinct), the write queue exactly
    // the outstanding AWIDs (distinct); no read with ARID 3
    logic w_q_bad;
    always_comb begin
        logic [3:0] inq;
        logic [1:0] inbq;
        w_q_bad = (r_rq_n > 2'd3) || (r_bq_n > 2'd2) || r_mr_act[3];
        inq = '0;
        for (int i = 0; i < 3; i++)
            if (2'(i) < r_rq_n) begin
                if (inq[r_rq[i]] || !r_mr_act[r_rq[i]] || (r_rq[i] == 2'd3)) w_q_bad = 1'b1;
                inq[r_rq[i]] = 1'b1;
            end
        for (int m = 0; m < 3; m++) if (r_mr_act[m] && !inq[m]) w_q_bad = 1'b1;
        inbq = '0;
        for (int i = 0; i < 2; i++)
            if (2'(i) < r_bq_n) begin
                if (inbq[r_bq[i]] || !r_mw_act[r_bq[i]]) w_q_bad = 1'b1;
                inbq[r_bq[i]] = 1'b1;
            end
        for (int m = 0; m < 2; m++) if (r_mw_act[m] && !inbq[m]) w_q_bad = 1'b1;
    end
    always_ff @(posedge clk) if (aresetn) ab_fair: assert(!w_q_bad);
`ifdef BOUND_P1C
    // ------------------------------------------------------------------
    // P1, step 2 (ISSUE-001): the oldest write's lookup and walk stages.
    // Lemma A (wake to pick): the oldest write in W_LOOK or W_WALK during
    // its phase that is ready (no wait, or its wait has cleared: the sticky
    // wake) is picked within LA_N cycles. r_pa counts its ready cycles with
    // no lookup of its own in flight. A walk is never passed over for a
    // younger write's claim: G1 takes the oldest claimed or walking
    // candidate (ISSUE-001, W_WALK), and younger slots are in W_LOOK.
    // ------------------------------------------------------------------
    // Its ranking (ab_p1a_rk): r_pa plus the cycles the pick can still
    // be held off. The pick slot frees within w_pa_g cycles (a lookup's
    // compare 3, its verdict 2, a tag write landing 1). At a free slot the
    // pick is the oldest write's, unless an errored fill's invalidation
    // takes it (2 cycles each: at most one per busy MSHR, so 2 per busy
    // MSHR and 2 for an in-flight read lookup that may allocate one), or,
    // without the claim (G1), a read or the read slot's walk ahead of
    // the write slots in the round robin (8 each: a lookup's 4 cycles, and
    // the MSHR it may reserve or allocate).
    localparam int LA_N = 41;
    wire w_pa_own = (x_lk_b || x_lk_c) && (x_lk_kind == 2'd1) && (x_lk_ws == h_wb);
    wire w_pa_lw  = (x_ws_st[h_wb] == 3'd1) || (x_ws_st[h_wb] == 3'd2);
    wire w_pa_rdy = w_ow && w_pa_lw && (!x_ws_wt[h_wb] || x_ws_wk[h_wb]) && !w_pa_own;
    wire [2:0] w_pa_g = x_lk_b ? 3'd3 : x_lk_c ? 3'd2 : (x_tg_mask != 2'b00) ? 3'd1 : 3'd0;
    // under the claim the read slot can still take picks ahead of it: on its
    // turn (every write pick hands it the turn) one, and that pick's verdict
    // may be a victim-full wait whose claim takes one more; a pick under its
    // claim gets a verdict with the victim entry free (ab_p1a_rsf), so no
    // claim follows it. After its pick the turn is the read table's, which
    // the write's claim passes (ISSUE-001).
    wire       w_pa_rsl = (x_lk_b || x_lk_c) && (x_lk_kind == 2'd2);
    wire       w_pa_rsc = x_rs_vc && x_rs_wt;
    wire [1:0] w_pa_rso = (x_rs_st != 2'd1)  ? 2'd0
                        : w_pa_rsl           ? (w_pa_rsc ? 2'd0 : 2'd1)
                        : w_pa_rsc           ? 2'd1
                        : (x_lk_turn == 2'd2) ? 2'd2 : 2'd0;
    // without the claim: the round robin from the turn (the read table 1,
    // the read slot 2), plus the read slot's claim, which goes ahead of the
    // turn once woken and hands the turn to the read table. Held, the read
    // slot may be unwoken while the round robin goes on: 2 on the write
    // slots' turn (it, then a read), else 3 (a read first). A lookup in
    // flight (the turn is the read table's) that may take a claim 3, one
    // that holds it 1 (no claim follows). Its turn while walking 4 (its
    // pick, then as a lookup that may take a claim).
    wire       w_pa_rsw = (x_rs_st == 2'd1);
    wire [2:0] w_pa_o = x_wp[h_wb]               ? 3'(w_pa_rso)
                      : (w_pa_rsw && w_pa_rsl)   ? (w_pa_rsc ? 3'd1 : 3'd3)
                      : (w_pa_rsw && w_pa_rsc)   ? ((x_lk_turn == 2'd1) ? 3'd2 : 3'd3)
                      : (x_lk_turn == 2'd2)      ? (w_pa_rsw ? 3'd4 : 3'd2)
                      : (x_lk_turn == 2'd0)      ? 3'd1 : 3'd0;
    // the read slot's victim claim: its wait names the victim entry alone,
    // and once woken (or its lookup in flight) the entry stays free to the
    // verdict (only a dirty ALLOC or a WALK_DIRTY takes one, and the claim
    // blocks both for every other lookup)
    always_ff @(posedge clk) if (aresetn) begin
        if ((x_rs_st == 2'd1) && w_pa_rsc) ab_p1a_rsv: assert(x_rs_wv == FNB'(4));
        if ((x_rs_st == 2'd1) && w_pa_rsc && (x_rs_wk || w_pa_rsl)) ab_p1a_rsf: assert(!x_busy[2]);
        // a read-slot pick hands the turn to the read table, and nothing is
        // picked while its lookup is in flight
        if (w_pa_rsl) ab_p1a_rst: assert(x_lk_turn == 2'd0);
        // the turn is a kind: RT, WS or RS
        ab_p1a_trn: assert(x_lk_turn <= 2'd2);
    end
    wire       w_pa_rt = (x_lk_b || x_lk_c) && (x_lk_kind == 2'd0);
    wire [5:0] w_pa_cost = 6'(w_pa_g) + 6'd2 * (6'(x_m_busy[0]) + 6'(x_m_busy[1]) + 6'(w_pa_rt))
                         + 6'd8 * 6'(w_pa_o);
    logic [5:0] r_pa;
    always_ff @(posedge clk)
        if (!aresetn || !w_pa_rdy) r_pa <= '0;
        else if (r_pa != 6'h3f)    r_pa <= r_pa + 6'd1;
    always_ff @(posedge clk) if (aresetn) begin
        if (w_pa_rdy) ab_p1a: assert(r_pa <= 6'(LA_N));
        if (w_pa_rdy) ab_p1a_rk: assert(7'(r_pa) + 7'(w_pa_cost) <= 7'(LA_N));
    end
    // Lemma B (one wait): the oldest write in W_LOOK or W_WALK during its phase,
    // waiting with no bit of its wait vector clear yet (not woken), stays
    // so at most T_OWN cycles. Owner completion bounds are assumed here,
    // at the values b_own proves (ISSUE-001 step 3; PB_*): an MSHR, the
    // victim entry and the read slot are each busy fewer than T_F, T_V,
    // T_RS consecutive cycles. Every owner the write waits on has been busy at
    // least as long as the wait (ab_p1b_age), no write slot or claim bit
    // it waits on is busy (ab_p1b_bits: the younger slots are idle or in
    // W_LOOK while the oldest is, ab_p1h_young), and the vector is never
    // empty (ab_p1b_nz).
    localparam int T_F = PB_F, T_V = PB_V, T_RS = PB_RS;
    localparam int T_OWN = (T_RS > T_F) ? ((T_RS > T_V) ? T_RS : T_V) : ((T_F > T_V) ? T_F : T_V);
    logic [12:0] r_ag [4];    // consecutive busy cycles before this one: MSHR 0, 1, victim, RS
    wire  [3:0] w_ag_b = {x_busy[3 + FWS], x_busy[2], x_busy[1], x_busy[0]};
    always_ff @(posedge clk)
        for (int i = 0; i < 4; i++)
            if (!aresetn || !w_ag_b[i]) r_ag[i] <= '0;
            else if (r_ag[i] != 13'h1fff) r_ag[i] <= r_ag[i] + 13'd1;
    always_ff @(posedge clk) if (aresetn) begin
        if (w_ag_b[0]) ap_own_f0: assume(r_ag[0] < 13'(T_F));
        if (w_ag_b[1]) ap_own_f1: assume(r_ag[1] < 13'(T_F));
        if (w_ag_b[2]) ap_own_v:  assume(r_ag[2] < 13'(T_V));
        if (w_ag_b[3]) ap_own_rs: assume(r_ag[3] < 13'(T_RS));
    end
    wire [FNB-1:0] w_pb_wv = x_ws_wv[h_wb];
    wire w_pb_wt = w_ow && w_pa_lw && x_ws_wt[h_wb] && !x_ws_wk[h_wb]
                && !(|(w_pb_wv & ~x_busy));
    logic [12:0] r_pb;
    always_ff @(posedge clk)
        if (!aresetn || !w_pb_wt) r_pb <= '0;
        else if (r_pb != 13'h1fff) r_pb <= r_pb + 13'd1;
    wire [3:0] w_pb_vb = {w_pb_wv[3 + FWS], w_pb_wv[2], w_pb_wv[1], w_pb_wv[0]};
    function automatic [2:0] f_p1_age(input logic [FWW-1:0] q);
        if (q >= h_wb) f_p1_age = 3'(q) - 3'(h_wb);
        else           f_p1_age = 3'(q) + 3'(FWS) - 3'(h_wb);
    endfunction
    logic w_pb_age_bad, w_young_bad, w_wv_empty, w_wv_claim;
    always_comb begin
        w_pb_age_bad = 1'b0;
        for (int i = 0; i < 4; i++)
            if (w_pb_vb[i] && (r_ag[i] < r_pb)) w_pb_age_bad = 1'b1;
        // a slot in W_LOOK has no younger slot past W_LOOK (in age order
        // from the oldest, h_wb)
        // every waiting slot waits on something
        w_wv_empty = 1'b0;
        for (int q = 0; q < FWS; q++)
            if (x_ws_wt[q] && (x_ws_wv[q] == '0)) w_wv_empty = 1'b1;
        // a write slot never names its own claim, and an unwoken wait of a
        // slot in W_LOOK / W_WALK names only OLDER slots' claims (the victim
        // rule against write verdicts, ISSUE-001 W_WALK). A stale vector
        // (woken, or the slot past its verdict) may name any other slot:
        // the older slot may since have left and been refilled by a younger
        // AW, but the wake fired the cycle its claim cleared.
        w_wv_claim = 1'b0;
        for (int q = 0; q < FWS; q++)
            for (int r = 0; r < FWS; r++)
                if (x_ws_wv[q][4 + FWS + r]
                    && ((r == q)
                        || (x_ws_wt[q] && !x_ws_wk[q]
                            && ((x_ws_st[q] == 3'd1) || (x_ws_st[q] == 3'd2))
                            && (f_p1_age(FWW'(r)) >= f_p1_age(FWW'(q))))))
                    w_wv_claim = 1'b1;
        w_young_bad = 1'b0;
        for (int q = 0; q < FWS; q++)
            for (int r = 0; r < FWS; r++)
                if ((x_ws_st[q] == 3'd1) && (x_ws_st[r] != 3'd0) && (x_ws_st[r] != 3'd1)
                    && (f_p1_age(FWW'(q)) < f_p1_age(FWW'(r)))) w_young_bad = 1'b1;
    end
    always_ff @(posedge clk) if (aresetn) begin
        ab_p1h_young: assert(!w_young_bad);
        ab_p1b_nz: assert(!w_wv_empty);
        ab_p1h_noclaim: assert(!w_wv_claim);
        if (w_pb_wt) begin
            ab_p1b_bits: assert((w_pb_wv & ~(FNB'(3'b111) | (FNB'(1) << (3 + FWS)))) == '0);
            ab_p1b_age:  assert(!w_pb_age_bad);
            ab_p1b:      assert(r_pb <= 13'(T_OWN));
        end
    end
    // Lemma C (WAIT rounds): the oldest write's WAIT verdicts during its
    // phase, in W_LOOK, are at most RC_N. Its first verdict in the phase
    // may come without a claim (its wait vector can still name an older
    // slot); every later one is claimed (ab_p1c_cl). The claimed rounds
    // split in two:
    //   T1, a wait on owners (the line's MSHR, victim entry or read slot,
    //     the ways of its set): the claim admits no new such owner, so
    //     phi1 (MSHRs owning in its set, the victim entry in its set, 2 per
    //     dirty line in its set, the read slot over its range) only falls,
    //     and each round ends with one of them released (u1);
    //   T2, a run of waits for a free victim entry: while it lasts no read
    //     takes the entry and no new walk starts, so only a walk already
    //     going can retake it, once per dirty line left in its range
    //     (phi2: the entry, 2 per line left, 1 for the current line once its
    //     dirty copy is out).
    // A run ends at a wait on owners, so tot <= (RC2 + 1) * rn1 + rnv + 1.
    localparam int RC1 = 8;          // max phi1: 2 MSHRs, 1 victim, 2 x 2 dirty, the read slot
    localparam int RC2 = 10;         // max phi2: 1 victim, 3 x 2 lines left, 3 (2 and the read slot's claim)
    localparam int RC_N = (RC2 + 1) * (RC1 + 1) + RC2 + 1;
    wire        w_pc_in  = w_ow && (x_ws_st[h_wb] == 3'd1);
    wire        w_pc_vd  = x_lk_c && (x_lk_kind == 2'd1) && (x_lk_ws == h_wb) && (x_act == 4'd1);
    wire        w_pc_cl  = x_wp[h_wb];
    wire [25:0] w_pc_lo  = x_ws_lo[h_wb];
    wire [25:0] w_pc_hi  = x_ws_hi[h_wb];
    wire [3:0]  w_pc_s   = w_pc_lo[3:0];
    // the read slot's walk: the current line's dirty copy has gone out; its
    // victim claim has been taken on the current line
    logic r_rsd, r_rslv;
    always_ff @(posedge clk)
        if (!aresetn || (x_rs_st != 2'd1)) r_rsd <= 1'b0;
        else if (x_lk_c && (x_lk_kind == 2'd2) && (x_act == 4'd7)) r_rsd <= 1'b1;
        else if (x_lk_c && (x_lk_kind == 2'd2) && ((x_act == 4'd6) || (x_act == 4'd8))) r_rsd <= 1'b0;
    always_ff @(posedge clk)
        if (!aresetn || (x_rs_st != 2'd1)) r_rslv <= 1'b0;
        else if (x_lk_c && (x_lk_kind == 2'd2) && (x_act == 4'd1) && x_why_vic) r_rslv <= 1'b1;
        else if (x_lk_c && (x_lk_kind == 2'd2) && ((x_act == 4'd6) || (x_act == 4'd8))) r_rslv <= 1'b0;
    // each write slot: its last verdict waited for a victim entry: none free
    // (why_vic), or one free but held by the read slot's claim (w_rs_vblk:
    // the verdict names the victim entry alone while it is free, which no
    // owner wait does with one entry)
    wire w_vv = x_why_vic || ((x_act == 4'd1) && (x_wv == FNB'(4)) && !x_busy[2]);
    logic [FWS-1:0] r_vwq;
    always_ff @(posedge clk)
        for (int q = 0; q < FWS; q++)
            if (!aresetn || (x_ws_st[q] == 3'd0)) r_vwq[q] <= 1'b0;
            else if (x_lk_c && (x_lk_kind == 2'd1) && (x_lk_ws == FWW'(q))) r_vwq[q] <= w_vv;
    wire r_vw = r_vwq[h_wb];
    logic w_vwq_bad;
    always_comb begin
        w_vwq_bad = 1'b0;
        for (int q = 0; q < FWS; q++)
            if (r_vwq[q] && ((x_ws_st[q] == 3'd1) || (x_ws_st[q] == 3'd2))
                && (!x_ws_wt[q] || (x_ws_wv[q] != FNB'(4)))) w_vwq_bad = 1'b1;
    end
    logic [3:0] w_phi1, w_phi2;
    wire  [1:0] w_pc_mw = (x_ws_wt[h_wb] && !r_vw) ? x_ws_wv[h_wb][1:0] : 2'b00;
    always_comb begin
        logic [2:0] d;
        d = 3'd0;
        for (int st = 0; st < 16; st++)
            if (4'(st) == w_pc_s) d = 3'(w_eff0[st][23] && w_eff0[st][22]) + 3'(w_eff1[st][23] && w_eff1[st][22]);
        // an MSHR counts while it owns in the set, or while the write still
        // waits on it (it may stop owning before it frees: an errored fill)
        w_phi1 = 4'((x_m_own[0] || (x_m_busy[0] && w_pc_mw[0])) && (x_m_set[0] == w_pc_s))
               + 4'((x_m_own[1] || (x_m_busy[1] && w_pc_mw[1])) && (x_m_set[1] == w_pc_s))
               + 4'(x_vic_busy && (x_vic_set == w_pc_s)) + 4'd2 * 4'(d)
               + 4'((x_rs_st != 2'd0) && (x_rs_lo <= w_pc_hi) && (w_pc_lo <= x_rs_hi));
        w_phi2 = 4'(x_vic_busy)
               + ((x_rs_st == 2'd1) ? (4'd3 * 4'(x_rs_hi - x_rs_cur) + (r_rsd ? 4'd1 : r_rslv ? 4'd2 : 4'd3)
                                       + 4'(x_rs_vc && x_rs_wt)) : 4'd0);
    end
    wire w_pc_unw = !x_ws_wk[h_wb] && !(|(x_ws_wv[h_wb] & ~x_busy));
    logic [7:0] r_tot;
    logic [3:0] r_rn1, r_rnv;
    always_ff @(posedge clk)
        if (!aresetn || !w_pc_in) begin r_tot <= '0; r_rn1 <= '0; r_rnv <= '0; end
        else if (w_pc_vd) begin
            if (r_tot != 8'hff) r_tot <= r_tot + 8'd1;
            if (w_pc_cl) begin
                if (w_vv) begin if (r_rnv != 4'hf) r_rnv <= r_rnv + 4'd1; end
                else begin r_rnv <= '0; if (r_rn1 != 4'hf) r_rn1 <= r_rn1 + 4'd1; end
            end else if (!w_vv) r_rnv <= '0;
        end
    wire w_u1 = w_pc_cl && !r_vw && w_pc_unw;
    // the walk's current line, once its dirty copy is out, is not held
    logic w_rsd_bad;
    always_comb begin
        w_rsd_bad = 1'b0;
        for (int st = 0; st < 16; st++)
            if (r_rsd && (x_rs_st == 2'd1) && (4'(st) == x_rs_cur[3:0])
                && ((w_eff0[st][23] && (w_eff0[st][21:0] == x_rs_cur[25:4]))
                 || (w_eff1[st][23] && (w_eff1[st][21:0] == x_rs_cur[25:4])))) w_rsd_bad = 1'b1;
    end
    // an unwoken wait on owners: every busy bit it names is a counted owner
    wire [FNB-1:0] w_pc_wv = x_ws_wv[h_wb];
    logic w_pc_own_bad;
    always_comb begin
        w_pc_own_bad = 1'b0;
        for (int q = 0; q < FWS; q++)
            if ((x_ws_st[q] == 3'd1) && x_ws_wt[q] && !x_ws_wk[q] && !r_vwq[q] && (
                   (x_ws_wv[q][0] && x_busy[0] && !(x_m_set[0] == x_ws_lo[q][3:0]))
                || (x_ws_wv[q][1] && x_busy[1] && !(x_m_set[1] == x_ws_lo[q][3:0]))
                || (x_ws_wv[q][2] && x_busy[2] && !(x_vic_set == x_ws_lo[q][3:0]))
                || (x_ws_wv[q][3 + FWS] && x_busy[3 + FWS]
                    && !((x_rs_lo <= x_ws_hi[q]) && (x_ws_lo[q] <= x_rs_hi)))))
                w_pc_own_bad = 1'b1;
    end
    wire w_u2 = w_pc_cl &&  r_vw && w_pc_unw;
    // the read slot's range: at most 3 lines, the walk inside it
    wire w_rs_rng_bad = (x_rs_st != 2'd0) && ((x_rs_hi < x_rs_lo) || (x_rs_hi - x_rs_lo > 26'd2)
                        || ((x_rs_st == 2'd1) && ((x_rs_cur < x_rs_lo) || (x_rs_cur > x_rs_hi))));
    always_ff @(posedge clk) if (aresetn) begin
        ab_p1h_rsr: assert(!w_rs_rng_bad);
        ab_p1c_own: assert(!w_pc_own_bad);
        // each slot's victim-wait flag matches its vector (the victim bit alone)
        ab_p1c_vw:  assert(!w_vwq_bad);
        ab_p1c_rsd: assert(!w_rsd_bad);
        // the read slot's claim is taken by a victim-full verdict on its line
        if ((x_rs_st == 2'd1) && x_rs_vc && x_rs_wt) ab_p1c_rsl: assert(r_rslv);
        if (w_pc_in) begin
            ab_p1c_cl:  assert((r_tot == 8'd0) || w_pc_cl);
            ab_p1c_rv:  assert((r_rnv == 4'd0) || r_vw);
            ab_p1c_cnt: assert(9'(r_rn1) + 9'(r_rnv) <= 9'(r_tot));
            ab_p1c_t1:  assert(!w_pc_cl || (5'(r_rn1) + 5'(w_phi1) <= 5'(RC1) + 5'(w_u1)));
            ab_p1c_t2:  assert(!(w_pc_cl && r_vw) || (5'(r_rnv) + 5'(w_phi2) <= 5'(RC2) + 5'(w_u2)));
            ab_p1c_tot: assert(12'(r_tot) <= 12'(RC2 + 1) * 12'(r_rn1) + 12'(r_rnv) + 12'd1);
            ab_p1c:     assert(r_tot <= 8'(RC_N));
        end
    end
    // L_L (the W_LOOK stage, from lemmas A, B and C): the oldest write is
    // in W_LOOK at most LL_N cycles of its phase. Each round costs at most
    // KR cycles: an unwoken wait (T_OWN + 1 - r_pb, B), one cycle while the
    // wake registers, ready (LA_N + 1 - r_pa, A), then its lookup (2); at
    // most RC_N rounds end in WAIT (C).
    localparam int KR   = T_OWN + LA_N + 6;
    localparam int LL_N = (RC_N + 1) * KR;
    logic [19:0] r_lt;
    always_ff @(posedge clk)
        if (!aresetn || !w_pc_in) r_lt <= '0;
        else if (r_lt != 20'hfffff) r_lt <= r_lt + 20'd1;
    wire [13:0] w_ll_c = (w_pa_own && x_lk_b) ? 14'd2
                       : w_pa_own              ? 14'd1
                       : w_pa_rdy              ? 14'(LA_N + 1) - 14'(r_pa) + 14'd2
                       : w_pb_wt               ? 14'(T_OWN + 1) - 14'(r_pb) + 14'(LA_N + 4)
                       :                         14'(LA_N + 4);
    wire [22:0] w_ll_cost = 23'(8'(RC_N) - r_tot) * 23'(KR) + 23'(w_ll_c);
    always_ff @(posedge clk) if (aresetn) begin
        if (w_pc_in) begin
            ab_p1l_rk: assert(23'(r_lt) + w_ll_cost <= 23'(LL_N));
            ab_p1l:    assert(r_lt <= 20'(LL_N));
        end
    end
    // L_W (W_ARR): the oldest write in W_ARR during its phase stays there at
    // most LW_N cycles. Each cycle there is one of: the fence (!go: a
    // read-hit job on its {set, way} still reading), a victim stall (go,
    // a beat in the W buffer, but the copy-out has not read that beat),
    // a W stall (go, the W buffer empty: none in the phase, which starts
    // at the WLAST), a loss (the request lost the
    // array's write port to a fill), or a grant (one beat written). The
    // counts: fence <= T_H (each matching hit job has been queued since
    // the write entered W_ARR; ap_own_hq), victim <= the victim entry's busy
    // age < T_V (ap_own_v), W 0, losses <= 8 (r_wp_cnt then
    // r_wp_prio), grants <= 8 (the burst). Hit jobs never stall (the hit
    // engine runs a beat a cycle, round robin), so ap_own_hq is for step 3
    // to discharge, with ap_own_*.
    localparam int T_H = PB_H;
    localparam int LW_N = T_H + T_V + 18 + 8 + 8 + 1;
    logic [7:0] r_hag [3];    // consecutive cycles each hit job has been queued, before this one
    always_ff @(posedge clk)
        for (int e = 0; e < 3; e++)
            if (!aresetn || !x_hq[e])  r_hag[e] <= '0;
            else if (r_hag[e] != 8'hff) r_hag[e] <= r_hag[e] + 8'd1;
    always_ff @(posedge clk) if (aresetn) begin
        if (x_hq[0]) ap_own_hq0: assume(r_hag[0] < 8'(T_H));
        if (x_hq[1]) ap_own_hq1: assume(r_hag[1] < 8'(T_H));
        if (x_hq[2]) ap_own_hq2: assume(r_hag[2] < 8'(T_H));
    end
    wire w_pw_in = w_ow && (w_ost == 3'd3);
    wire w_pw_go = x_ws_go[h_wb];
    wire w_pw_f  = !w_pw_go;
    wire w_pw_g  = x_gnt_ws;
    wire w_pw_l  = x_ws_wreq && !x_gnt_ws;
    wire w_pw_w  = w_pw_go && x_wb_empty;
    wire w_pw_v  = w_pw_go && !x_wb_empty && !x_ws_wreq;
    logic [7:0] r_nf, r_nv, r_nw;
    logic [1:0] r_wrun;       // W stall cycles since the last grant (or entry)
    always_ff @(posedge clk)
        if (!aresetn || !w_pw_in) begin r_nf <= '0; r_nv <= '0; r_nw <= '0; r_wrun <= '0; end
        else begin
            if (w_pw_f && (r_nf != 8'hff)) r_nf <= r_nf + 8'd1;
            if (w_pw_v && (r_nv != 8'hff)) r_nv <= r_nv + 8'd1;
            if (w_pw_w && (r_nw != 8'hff)) r_nw <= r_nw + 8'd1;
            if (w_pw_g)                    r_wrun <= '0;
            else if (w_pw_w && (r_wrun != 2'd3)) r_wrun <= r_wrun + 2'd1;
        end
    // the phase may start (the WLAST) with beats already written and fills
    // already won: both are counted from the first cycle in
    logic       r_pw_d;
    logic [2:0] r_k0;
    logic [3:0] r_nl0;
    wire  [3:0] w_pw_nla = x_wp_cnt + 4'(x_wp_prio);
    wire  [2:0] w_k0  = r_pw_d ? r_k0  : x_ws_k[h_wb];
    wire  [3:0] w_nl0 = r_pw_d ? r_nl0 : w_pw_nla;
    always_ff @(posedge clk)
        if (!aresetn) begin r_pw_d <= 1'b0; r_k0 <= '0; r_nl0 <= '0; end
        else begin r_pw_d <= w_pw_in; r_k0 <= w_k0; r_nl0 <= w_nl0; end
    wire [3:0] w_pw_nl = w_pw_nla - w_nl0;
    wire [3:0] w_pw_ng = 4'(x_ws_k[h_wb]) - 4'(w_k0);
    logic w_pw_fen_bad;
    always_comb begin
        w_pw_fen_bad = 1'b0;
        for (int e = 0; e < 3; e++)
            if (x_hq[e] && (x_hset[e] == x_ws_set[h_wb]) && (x_hway[e] == x_ws_way[h_wb])
                && (r_hag[e] < r_nf)) w_pw_fen_bad = 1'b1;
    end
    // a slot in W_ARR has written at most its last beat's index (its
    // WLAST beat takes it to W_B): with ap_inv_wbuf's head pointer (past
    // the fully consumed slots, in age order) the oldest in W_ARR is the head
    logic w_pw_k_bad;
    always_comb begin
        w_pw_k_bad = 1'b0;
        for (int q = 0; q < FWS; q++)
            if ((x_ws_st[q] == 3'd3) && (8'(x_ws_k[q]) > x_ws_len[q])) w_pw_k_bad = 1'b1;
    end
    always_ff @(posedge clk) if (aresetn) begin
        ab_p1w_kg: assert(!w_pw_k_bad);
        // the write port's loss count saturates at 7, then the priority
        ab_p1w_cnt: assert((x_wp_cnt <= 4'd7) && (!x_wp_prio || (x_wp_cnt == 4'd7)));
        if (w_pw_in) begin
            ab_p1w_wd:   assert(x_wd == h_wb);
            ab_p1w_sum:  assert(9'(r_nf) + 9'(r_nv) + 9'(r_nw) + 9'(w_pw_nl) + 9'(w_pw_ng) + 9'd1 == w_stc);
            ab_p1w_mono: assert((w_pw_nla >= w_nl0) && (x_ws_k[h_wb] >= w_k0));
            if (!w_pw_go) ab_p1w_fen: assert(!w_pw_fen_bad);
            // a matching job has age >= r_nf and < T_H; one more !go cycle
            // may follow the last one (go registers a cycle later)
            if (!w_pw_go) ab_p1w_nf0: assert(r_nf <= 8'(T_H));
            ab_p1w_nf:   assert(r_nf <= 8'(T_H + 1));
            if (x_ws_vh[h_wb] && !x_vic_copied) ab_p1w_vage: assert(x_vic_busy && (r_ag[2] >= r_nv));
            ab_p1w_nv:   assert(r_nv <= 8'(T_V));
            // the phase starts at the WLAST: every beat is in the W
            // buffer, so no W stall happens in the phase
            ab_p1w_nw:   assert(!x_wb_empty && (r_nw == 8'd0) && (r_wrun == 2'd0));
            ab_p1w_nl:   assert(w_pw_nla <= 4'd8);
            ab_p1w:      assert(w_stc <= 9'(LW_N));
        end
    end
    // Lemma K (walk rounds, ISSUE-001 W_WALK): the oldest write's verdicts
    // during its phase, in W_WALK, are at most RC_K. A walk owns its whole
    // range from its TAKE_EP on (ab_p1k_ovl: no other write slot owning, and
    // not the read slot, overlaps it), so no verdict makes a new owner of a
    // line in it: an allocation there waits on the walk, and a write to it
    // too. What is left of the walk is psi: per line from cur to hi, 1 for
    // the visit, 1 per MSHR and victim entry holding it, 2 if it is dirty in
    // the array. Every verdict but a victim wait spends psi: a step (CLEAN,
    // NEXT) its line's visit, a DIRTY its line's dirty copy (2) for the
    // victim entry it takes (1), a wait on owners one owner at its wake
    // (u1 until then: ab_p1k_own). Outside the walk's verdicts psi never
    // rises: an MSHR or a victim entry frees, a read's allocation evicts a
    // dirty line of the range into the victim entry (2 for 1), a fill
    // leaves its line clean. A run of victim waits is held to RC2 + 1 by
    // the claim, as lemma C's T2 (phi2: only the read slot's walk can
    // retake the entry). So kt <= (RC2 + 2) * kn + kv, kn <= PSI_MAX.
    localparam int PSI_MAX = 3 + 2 + 1 + 2 * 3;
    localparam int RC_K = (RC2 + 2) * PSI_MAX + RC2 + 1;
    wire        w_pk_in  = w_ow && (x_ws_st[h_wb] == 3'd2);
    wire        w_pk_vd  = x_lk_c && (x_lk_kind == 2'd1) && (x_lk_ws == h_wb);
    wire        w_pk_vv  = (x_act == 4'd1) && w_vv;
    wire [25:0] w_pk_cur = x_ws_cur[h_wb];
    wire [25:0] w_pk_hi  = x_ws_hi[h_wb];
    wire        w_pk_unw = x_ws_wt[h_wb] && !x_ws_wk[h_wb] && !(|(x_ws_wv[h_wb] & ~x_busy));
    wire        w_pk_u1  = w_pk_unw && !r_vw;
    wire        w_pk_u2  = w_pk_unw &&  r_vw;
    wire  [1:0] w_pk_mw  = w_pk_u1 ? x_ws_wv[h_wb][1:0] : 2'b00;
    logic [3:0] w_psi;
    always_comb begin
        logic [3:0] p;
        p = '0;
        for (int j = 0; j < 3; j++) begin
            logic [25:0] l;
            l = w_pk_cur + 26'(j);
            if ((26'(j) == 26'd0) || (l <= w_pk_hi)) begin
                p = p + 4'd1;
                for (int m = 0; m < 2; m++)
                    if ((x_m_own[m] || (x_m_busy[m] && w_pk_mw[m])) && (x_m_line[m] == l)) p = p + 4'd1;
                if (x_vic_busy && (x_vic_line == l)) p = p + 4'd1;
                for (int st = 0; st < 16; st++)
                    if ((4'(st) == l[3:0])
                        && ((w_eff0[st][23] && w_eff0[st][22] && (w_eff0[st][21:0] == l[25:4]))
                         || (w_eff1[st][23] && w_eff1[st][22] && (w_eff1[st][21:0] == l[25:4]))))
                        p = p + 4'd2;
            end
        end
        w_psi = p;
    end
    logic [7:0] r_kt;
    logic [3:0] r_kn, r_kv;
    always_ff @(posedge clk)
        if (!aresetn || !w_pk_in) begin r_kt <= '0; r_kn <= '0; r_kv <= '0; end
        else if (w_pk_vd) begin
            if (r_kt != 8'hff) r_kt <= r_kt + 8'd1;
            if (w_pk_vv) begin if (r_kv != 4'hf) r_kv <= r_kv + 4'd1; end
            else begin r_kv <= '0; if (r_kn != 4'hf) r_kn <= r_kn + 4'd1; end
        end
    // helpers. A write's range is at most 3 lines; a walk overlaps no other
    // owner; an owner wait of a walking slot (not woken, not a victim wait)
    // names only MSHRs and victim entries, each holding its cursor's line
    // while busy; a slot's lookup in flight was a candidate at its pick
    logic w_pk_rng_bad, w_pk_ovl_bad, w_pk_own_bad, w_pk_lk_bad;
    always_comb begin
        w_pk_rng_bad = 1'b0; w_pk_ovl_bad = 1'b0; w_pk_own_bad = 1'b0; w_pk_lk_bad = 1'b0;
        for (int q = 0; q < FWS; q++) begin
            if ((x_ws_st[q] != 3'd0) && ((x_ws_hi[q] < x_ws_lo[q]) || (x_ws_hi[q] - x_ws_lo[q] > 26'd2)))
                w_pk_rng_bad = 1'b1;
            if (x_ws_st[q] == 3'd2) begin
                for (int r = 0; r < FWS; r++)
                    if ((r != q) && (x_ws_st[r] >= 3'd2) && (x_ws_st[r] <= 3'd5)
                        && (x_ws_lo[r] <= x_ws_hi[q]) && (x_ws_lo[q] <= x_ws_hi[r])) w_pk_ovl_bad = 1'b1;
                if ((x_rs_st != 2'd0) && (x_rs_lo <= x_ws_hi[q]) && (x_ws_lo[q] <= x_rs_hi)) w_pk_ovl_bad = 1'b1;
                if (x_ws_wt[q] && !x_ws_wk[q] && !r_vwq[q]
                    && ((x_ws_wv[q][3 +: FWS + 1] != '0)
                        || (x_ws_wv[q][0] && x_m_busy[0] && (x_m_line[0] != x_ws_cur[q]))
                        || (x_ws_wv[q][1] && x_m_busy[1] && (x_m_line[1] != x_ws_cur[q]))
                        || (x_ws_wv[q][2] && x_vic_busy && (x_vic_line != x_ws_cur[q]))))
                    w_pk_own_bad = 1'b1;
            end
        end
        if ((x_lk_b || x_lk_c) && (x_lk_kind == 2'd1) && (x_ws_st[x_lk_ws] == 3'd2)
            && x_ws_wt[x_lk_ws] && !x_ws_wk[x_lk_ws] && !(|(x_ws_wv[x_lk_ws] & ~x_busy))) w_pk_lk_bad = 1'b1;
    end
    always_ff @(posedge clk) if (aresetn) begin
        ab_p1k_rng: assert(!w_pk_rng_bad);
        ab_p1k_ovl: assert(!w_pk_ovl_bad);
        ab_p1k_own: assert(!w_pk_own_bad);
        ab_p1k_lk:  assert(!w_pk_lk_bad);
        if (w_pk_in) begin
            ab_p1k_psi: assert(w_psi >= 4'd1);
            ab_p1k_rv:  assert((r_kv == 4'd0) || r_vw);
            ab_p1k_cnt: assert(9'(r_kn) + 9'(r_kv) <= 9'(r_kt));
            ab_p1k_t1:  assert(5'(r_kn) + 5'(w_psi) <= 5'(PSI_MAX) + 5'(w_pk_u1));
            if (r_vw) ab_p1k_t2: assert(5'(r_kv) + 5'(w_phi2) <= 5'(RC2 + 1) + 5'(w_pk_u2));
            ab_p1k_kv:  assert(r_kv <= 4'(RC2 + 1));
            ab_p1k_tot: assert(12'(r_kt) <= 12'(RC2 + 2) * 12'(r_kn) + 12'(r_kv));
            ab_p1k:     assert(r_kt <= 8'(RC_K));
        end
    end
    // L_K (the W_WALK stage, from lemmas A, B and K): the oldest write is in
    // W_WALK at most LK_N cycles of its phase, KR per round as L_L (an
    // unwoken wait, the wake, ready to pick, the lookup), at most RC_K + 1
    // rounds (K: RC_K verdicts that keep it walking, then the step out).
    localparam int LK_N = (RC_K + 1) * KR;
    logic [20:0] r_kc;
    always_ff @(posedge clk)
        if (!aresetn || !w_pk_in) r_kc <= '0;
        else if (r_kc != 21'h1fffff) r_kc <= r_kc + 21'd1;
    wire [22:0] w_lk_cost = 23'(8'(RC_K) - r_kt) * 23'(KR) + 23'(w_ll_c);
    always_ff @(posedge clk) if (aresetn) begin
        if (w_pk_in) begin
            ab_p1k_rk: assert(23'(r_kc) + w_lk_cost <= 23'(LK_N));
            ab_p1k_l:  assert(r_kc <= 21'(LK_N));
        end
    end
`ifdef BOUND_COMP
    // ------------------------------------------------------------------
    // P1 composed (BOUND_COMP). Within a phase the oldest write's state
    // only moves forward (ctrl:1361-1398, 1597-1631: LOOK -> WALK -> ARR or
    // ISSUE -> MEMB -> B; ARR goes straight to B), so its phase is the sum
    // of the cycles it spends in each state, each capped by that state's
    // lemma: L_L (r_lt), L_K (r_kc), L_W / L_I / L_B (w_stc) and L_M (the
    // three MEMB steps, w_mt). The stage lemmas are proven in b_p1a and
    // b_tail; this task assumes them (chformal -assert2assume) and proves
    // the sum. ab_red, which assumes P1, is not among them.
    // w_cc[s]: cycles of this phase in state s, this one included.
    // ------------------------------------------------------------------
    localparam int LM2_N = LM_G * LM_BEATS + LM_G;
    localparam int LM_N  = LM1_N + LM2_N + LM3_N;
    localparam int LT_N  = (LW_N > LI_N + LM_N) ? LW_N : (LI_N + LM_N);
    localparam int T1_C  = LL_N + LK_N + LT_N + LB_N;
    wire        w_cp_new = w_ow && !(r_ow_d && (h_wb == r_hwb_d));
    logic [20:0] r_cc [7];
    logic [20:0] w_cc [7];
    logic [7:0]  r_cm [4];
    logic [7:0]  w_cm [4];
    always_comb begin
        for (int s = 0; s < 7; s++)
            w_cc[s] = !w_ow ? 21'd0 : ((w_cp_new ? 21'd0 : r_cc[s]) + 21'(w_ost == 3'(s)));
        for (int s = 0; s < 4; s++)
            w_cm[s] = !w_ow ? 8'd0 : ((w_cp_new ? 8'd0 : r_cm[s]) + 8'((s != 0) && (w_ms == 2'(s))));
    end
    always_ff @(posedge clk) begin
        for (int s = 0; s < 7; s++) r_cc[s] <= !aresetn ? 21'd0 : w_cc[s];
        for (int s = 0; s < 4; s++) r_cm[s] <= !aresetn ? 8'd0 : w_cm[s];
    end
    wire [24:0] w_cc_sum = 25'(w_cc[0]) + 25'(w_cc[1]) + 25'(w_cc[2]) + 25'(w_cc[3])
                         + 25'(w_cc[4]) + 25'(w_cc[5]) + 25'(w_cc[6]);
    logic w_cp_fut_bad;
    always_comb begin
        w_cp_fut_bad = 1'b0;
        for (int s = 0; s < 7; s++) if ((3'(s) > w_ost) && (w_cc[s] != 21'd0)) w_cp_fut_bad = 1'b1;
        // the MEMB steps: none before MEMB; in MEMB, none past the present one
        for (int s = 1; s < 4; s++)
            if (((w_ost < 3'd5) || ((w_ost == 3'd5) && (2'(s) > w_ms))) && (w_cm[s] != 8'd0))
                w_cp_fut_bad = 1'b1;
    end
    always_ff @(posedge clk) if (aresetn) begin
        if (w_ow) begin
            ab_cp_sum:  assert(25'(r_ph) == w_cc_sum);
            ab_cp_fut:  assert(!w_cp_fut_bad);
            if (!w_cp_new) ab_cp_mono: assert(w_ost >= r_ost_d);
            if ((w_ost == 3'd5) && !w_cp_new && (r_ms_d != 2'd0)) ab_cp_mmono: assert(w_ms >= r_ms_d);
            ab_cp_path: assert((w_cc[3] == 21'd0) || ((w_cc[4] == 21'd0) && (w_cc[5] == 21'd0)));
            ab_cp_idle: assert(w_cc[0] == 21'd0);
            // the current state's count is its lemma's counter
            if (w_ost == 3'd1) ab_cp_t1: assert(w_cc[1] == 21'(r_lt) + 21'd1);
            if (w_ost == 3'd2) ab_cp_t2: assert(w_cc[2] == 21'(r_kc) + 21'd1);
            if (w_ost == 3'd3) ab_cp_t3: assert(w_cc[3] == 21'(w_stc));
            if (w_ost == 3'd4) ab_cp_t4: assert(w_cc[4] == 21'(w_stc));
            if (w_ost == 3'd6) ab_cp_t6: assert(w_cc[6] == 21'(w_stc));
            if (w_ost == 3'd5) ab_cp_t5: assert((w_cc[5] == 21'(w_cm[1]) + 21'(w_cm[2]) + 21'(w_cm[3]))
                                                && (w_cm[w_ms] == w_mt));
            // and every count within its lemma's bound
            ab_cp_c1: assert(w_cc[1] <= 21'(LL_N));
            ab_cp_c2: assert(w_cc[2] <= 21'(LK_N));
            ab_cp_c3: assert(w_cc[3] <= 21'(LW_N));
            ab_cp_c4: assert(w_cc[4] <= 21'(LI_N));
            ab_cp_c5: assert((w_cm[1] <= 8'(LM1_N)) && (w_cm[2] <= 8'(LM2_N)) && (w_cm[3] <= 8'(LM3_N))
                             && (w_cc[5] == 21'(w_cm[1]) + 21'(w_cm[2]) + 21'(w_cm[3])));
            ab_cp_c6: assert(w_cc[6] <= 21'(LB_N));
            // P1 at T1_C
            ab_cp_p1: assert(r_ph <= PHW'(T1_C));
            // the reduction's T1 (b_redc) is this one
            ab_cp_t1w: assert(T1_C == T1_W);
        end
    end
`endif
`ifdef COVER
    // non-vacuity: each lemma's counted state lasts several cycles
    always_ff @(posedge clk) if (aresetn) begin
        cp_p1w_fen:  cover(w_pw_in && (r_nf >= 8'd2));
        cp_p1w_vic:  cover(w_pw_in && (r_nv >= 8'd2));
        cp_p1w_loss: cover(w_pw_in && (w_pw_nl >= 4'd1));
        cp_p1a_long: cover(w_pa_rdy && (r_pa >= 6'd4));
        cp_p1b_long: cover(w_pb_wt && (r_pb >= 8'd4));
        cp_p1c_rn1:  cover(w_pc_in && (r_rn1 >= 4'd1));
        cp_p1c_vic:  cover(w_pc_in && (r_rnv >= 4'd1));
        cp_p1c_two:  cover(w_pc_in && (r_tot >= 8'd2));
        // the walk: two verdicts in its phase, and a ready walk held off
        // its pick for a while (lemma A on W_WALK)
        cp_p1k_two:  cover(w_pk_in && (r_kt >= 8'd2));
        cp_p1k_rdy:  cover(w_pk_in && w_pa_rdy && (r_pa >= 6'd2));
    end
`endif
`endif
`ifdef BOUND_OWN
    // ==================================================================
    // ISSUE-001 step 3: the owner bounds that P1's lemmas assume (ap_own_*,
    // ap_own_hq*), each proven here without them. Order: hit job (L_H),
    // then the victim entry, the MSHRs and the read slot.
    // ==================================================================
    // L_H: a hit job is queued (rtab r_hq) fewer than LH_N cycles. The hit
    // engine owns data-array port A, runs one job at a time, a beat a cycle,
    // and starts the next waiting job (round robin from r_he_ptr) the cycle
    // it is idle. A waiting job e has ahead of it at most: the running
    // job's beats still to present, and one job (8 beats) per entry
    // strictly between the pointer and e; then its own len + 1 beats and
    // the capture of its last. Its queued age plus that work never grows:
    // each cycle the engine presents a beat of it, or starts a job whose
    // beats are fewer than the 8 charged for it.
    localparam int LH_N = 26;
    logic [7:0] r_oh [3];     // consecutive cycles each hit job has been queued, before this one
    always_ff @(posedge clk)
        for (int e = 0; e < 3; e++)
            if (!aresetn || !x_hq[e])  r_oh[e] <= '0;
            else if (r_oh[e] != 8'hff) r_oh[e] <= r_oh[e] + 8'd1;
    wire [3:0] w_oh_run = x_he_act ? (4'(x_rt_len[x_he_e]) + 4'd1 - 4'(x_he_k)) : 4'd0;
    logic [5:0] w_oh_u [3];
    always_comb
        for (int e = 0; e < 3; e++) begin
            logic [1:0] d;
            d = (2'(e) >= x_he_ptr) ? 2'(e) - x_he_ptr : 2'(e) + 2'd3 - x_he_ptr;
            if (!x_rt_hs[e])
                w_oh_u[e] = 6'(w_oh_run) + 6'd8 * 6'(d) + 6'(x_rt_len[e]) + 6'd2;
            else if (x_he_act && (32'(x_he_e) == e))
                w_oh_u[e] = 6'(x_rt_len[e]) + 6'd2 - 6'(x_he_k);
            else
                w_oh_u[e] = 6'd1;
        end
    always_ff @(posedge clk) if (aresetn) begin
        ab_ow_hptr: assert((x_he_ptr <= 2'd2)
                           && (!x_he_act || (x_he_ptr == ((x_he_e == 2'd2) ? 2'd0 : x_he_e + 2'd1))));
        if (x_hq[0]) ab_ow_hu0: assert(9'(r_oh[0]) + 9'(w_oh_u[0]) <= 9'(LH_N));
        if (x_hq[0]) ab_ow_h0:  assert(r_oh[0] < 8'(PB_H));
        if (x_hq[1]) ab_ow_hu1: assert(9'(r_oh[1]) + 9'(w_oh_u[1]) <= 9'(LH_N));
        if (x_hq[1]) ab_ow_h1:  assert(r_oh[1] < 8'(PB_H));
        if (x_hq[2]) ab_ow_hu2: assert(9'(r_oh[2]) + 9'(w_oh_u[2]) <= 9'(LH_N));
        if (x_hq[2]) ab_ow_h2:  assert(r_oh[2] < 8'(PB_H));
    end
    // L_V: the victim entry (VICTIM_DEPTH 1) is busy fewer than LV_N
    // consecutive cycles. Its life is seven stages, in order (a stage may
    // be skipped, never revisited):
    //   1 C   copy: reserved, not yet copied (8 beats on port B, then the
    //         capture; the copy engine has no other work)          <= LV_C
    //   2 Q   copied, drain pending, not yet in the AW stage: behind at
    //         most one pass write's AW (drains and the pass write
    //         alternate on a tie)                                   <= LV_Q
    //   3 A   its AW in the sequencer's AW stage                    <= LV_A
    //   4 W   its burst in the sequencer's W queue: behind at most one
    //         pass burst (<= 16 beats; one pass write in flight), then
    //         its own 8. Counted in events, each within LV_G of the last:
    //         a beat at the sequencer port, a beat memory takes from the
    //         W skid, or memory taking an AW at or ahead of the drain's.
    //         At most LV_EV: each port beat is two (port, then memory),
    //         plus the W skid's beats and the AWs ahead     <= LV_W
    //   then W done at the sequencer (every beat it still owes memory is
    //   in the W skid):
    //   5 B1  its AW in the master AW skid (L_M's M1 for ID 0)     <= LV_B1
    //   6 B2  at memory, W beats owed: those of the burst ahead of it
    //         and its own, all in the W skid; one within LV_G2      <= LV_B2
    //   7 B3  W done at memory; its B owed or in the B skid (M3)   <= LV_B3
    localparam int LV_C = 9, LV_Q = 6, LV_A = 4, LV_G = 3, LV_EV = 54;
    localparam int LV_W = LV_G * LV_EV + LV_G;
    localparam int LV_B1 = 5, LV_G2 = 2, LV_BEATS2 = 4, LV_B3 = 7;
    localparam int LV_B2 = LV_G2 * LV_BEATS2 + LV_G2;
    localparam int LV_N = LV_C + LV_Q + LV_A + LV_W + LV_B1 + LV_B2 + LV_B3;
    logic w_v_b1;
    logic [1:0] w_v_awpos;      // the drain AW's place in the AW skid, 1 = head
    always_comb begin
        w_v_b1 = 1'b0; w_v_awpos = '0;
        for (int k = 1; k >= 0; k--)
            if ((4'(k) < x_sk_cnt[4]) && (x_awsk[k][63:62] == 2'd0)) begin
                w_v_b1 = 1'b1; w_v_awpos = 2'(k + 1);
            end
    end
    wire w_v_c = x_vic_busy && (x_vwr != x_vcp);
    wire w_v_q = x_vic_busy && (x_vwr == x_vcp) && (x_vcp != x_vdr);
    wire w_v_a = (x_sq == 2'd1) && !x_sq_pass;
    wire w_v_w = (x_wq_v[0] && !x_wq_pass[0]) || (x_wq_v[1] && !x_wq_pass[1]);
    wire w_v_b2 = r_mw_act[0] && !r_mw_wdone[0];
    wire [2:0] w_vs = !x_vic_busy ? 3'd0 : w_v_c ? 3'd1 : w_v_q ? 3'd2
                    : w_v_a ? 3'd3 : w_v_w ? 3'd4 : w_v_b1 ? 3'd5 : w_v_b2 ? 3'd6 : 3'd7;
    function automatic [8:0] f_v_pre(input logic [2:0] st);   // stage bounds before st
        case (st)
            3'd1:    f_v_pre = 9'd0;
            3'd2:    f_v_pre = 9'(LV_C);
            3'd3:    f_v_pre = 9'(LV_C + LV_Q);
            3'd4:    f_v_pre = 9'(LV_C + LV_Q + LV_A);
            3'd5:    f_v_pre = 9'(LV_C + LV_Q + LV_A + LV_W);
            3'd6:    f_v_pre = 9'(LV_C + LV_Q + LV_A + LV_W + LV_B1);
            default: f_v_pre = 9'(LV_C + LV_Q + LV_A + LV_W + LV_B1 + LV_B2);
        endcase
    endfunction
    logic [9:0] r_ov;         // consecutive cycles the victim entry has been busy, before this one
    logic [2:0] r_vs_d;
    logic [7:0] r_vt, r_vg, r_vgap;
    wire        w_vs_same = (w_vs != 3'd0) && (w_vs == r_vs_d);
    wire        w_v_gs = (w_vs == 3'd4) || (w_vs == 3'd6);   // stages counted in beats
    wire        w_v_ghs = (w_vs == 3'd4) ? ((x_f_wvalid && x_f_wready) || m_w_hs || (m_aw_hs && (w_v_awpos != 2'd0)))
                                         : m_w_hs;
    wire [7:0]  w_vt   = (w_vs == 3'd0) ? 8'd0 : w_vs_same ? ((r_vt == 8'hff) ? r_vt : r_vt + 8'd1) : 8'd1;
    wire [7:0]  w_vg   = !w_v_gs ? 8'd0 : w_vs_same ? r_vg : 8'd0;
    wire [7:0]  w_vgap = !w_v_gs ? 8'd0 : w_vs_same ? ((r_vgap == 8'hff) ? r_vgap : r_vgap + 8'd1) : 8'd1;
    always_ff @(posedge clk)
        if (!aresetn) begin r_ov <= '0; r_vs_d <= '0; r_vt <= '0; r_vg <= '0; r_vgap <= '0; end
        else begin
            r_ov   <= !x_vic_busy ? 10'd0 : (r_ov == 10'h3ff) ? r_ov : r_ov + 10'd1;
            r_vs_d <= w_vs;
            r_vt   <= w_vt;
            r_vg   <= w_vg + 8'(w_v_ghs && w_v_gs && (w_vg != 8'hff));
            r_vgap <= w_v_ghs ? 8'd0 : w_vgap;
        end
    // the pass burst's beats through the sequencer port so far: r_cons,
    // the beats its slot popped from the W line buffer (S10a; r_w_k is
    // 3 bits: it counts a drain's 8 beats and wraps on a pass burst of 16)
    wire [4:0] r_vpk = r_cons[x_wd];
    // W beats still owed at the sequencer port through the drain's last:
    // the burst on W ([0]) and, when the drain is [1], its 8
    wire [5:0] w_v_rem = (x_wq_v[0] ? (x_wq_pass[0] ? (6'(x_ws_len[x_wd]) + 6'd1 - 6'(r_vpk)) : (6'd8 - 6'(x_wk))) : 6'd0)
                       + ((x_wq_v[1] && !x_wq_pass[1]) ? 6'd8 : 6'd0);
    // ... and at memory (B2): the drain's and a pass burst's ahead of it
    wire [5:0] w_v_rem2 = 6'd8 - 6'(r_mw_k[0])
                        + (((r_wq_n == 2'd2) && (r_wq[0] == 1'b1)) ? (6'(r_mw_len[1]) + 6'd1 - 6'(r_mw_k[1])) : 6'd0);
    // B3's ranking (L_M's S8 for ID 0): a B in the B skid at place k
    // leaves in k cycles; a B memory owes comes within 1 - r_b_wait
    // cycles, the pass write's B ahead of it (AW order) first
    logic [3:0] w_v3_cost;
    always_comb begin
        logic bsk;
        bsk = 1'b0; w_v3_cost = 4'd0;
        for (int k = 1; k >= 0; k--)
            if ((4'(k) < x_sk_cnt[6]) && (x_bsk[k][4:3] == 2'd0)) begin bsk = 1'b1; w_v3_cost = 4'(k); end
        if (!bsk)
            w_v3_cost = 4'd1 - 4'(r_b_wait) + 4'd1 + x_sk_cnt[6]
                      + (((r_bq_n == 2'd2) && (r_bq[0] == 1'b1)) ? 4'd2 : 4'd0);
    end
    always_ff @(posedge clk) if (aresetn) begin
        if (x_vic_busy) begin
            ab_ow_vsum: assert(11'(r_ov) + 11'd1 <= 11'(f_v_pre(w_vs)) + 11'(w_vt));
            ab_ow_v:    assert(r_ov < 10'(PB_V));
        end
        if (x_vic_busy && (r_vs_d != 3'd0)) ab_ow_vmono: assert(w_vs >= r_vs_d);
        if (w_vs == 3'd1) begin
            ab_ow_vc: assert(w_vt <= 8'(LV_C));
            // the copy engine presents the entry's beats from its first
            // busy cycle on, one a cycle; then the capture of beat 7
            ab_ow_vck: assert((x_cpp != x_vwr) ? (w_vt == (x_ce_act ? 8'(x_ce_k) : 8'd0) + 8'd1)
                                               : (w_vt == 8'(LV_C)));
        end
        if (w_vs == 3'd2) ab_ow_vq: assert(w_vt <= 8'(LV_Q));
        if (w_vs == 3'd3) ab_ow_va: assert(w_vt <= 8'(LV_A));
        // the pass burst on W has sent fewer beats than its length
        if (x_wq_v[0] && x_wq_pass[0]) ab_ow_vpk: assert(8'(r_vpk) <= x_ws_len[x_wd]);
        if (w_vs == 3'd4) begin
            ab_ow_vgap:  assert(w_vgap <= 8'(LV_G));
            ab_ow_vsumw: assert(12'(w_vt) <= 12'(LV_G) * 12'(w_vg) + 12'(w_vgap));
            ab_ow_vbeats: assert(9'd2 * 9'(w_v_rem) + 9'(x_sk_cnt[5]) + 9'(w_v_awpos) + 9'(w_vg) <= 9'(LV_EV));
        end
        if (w_vs == 3'd5) begin
            ab_ow_vb1:   assert(w_vt <= 8'(LV_B1));
            ab_ow_vb1rk: assert(w_vt + 8'd2 * 8'(w_v_awpos) <= 8'd5 + 8'(r_aw_wait));
        end
        if (w_vs == 3'd6) begin
            ab_ow_vgap2:  assert(w_vgap <= 8'(LV_G2));
            ab_ow_vsum2:  assert(12'(w_vt) <= 12'(LV_G2) * 12'(w_vg) + 12'(w_vgap));
            ab_ow_vbeats2: assert(9'(w_v_rem2) + 9'(w_vg) <= 9'(LV_BEATS2));
            ab_ow_vrem2:  assert(4'(w_v_rem2) <= x_sk_cnt[5]);
        end
        if (w_vs == 3'd7) begin
            ab_ow_vb3:   assert(w_vt <= 8'(LV_B3));
            ab_ow_vb3rk: assert(w_vt + 8'(w_v3_cost) <= 8'd6);
        end
    end
    // L_R: a memory read (ID 0, 1: the MSHRs' bursts; 2: the pass read) is
    // outstanding fewer than LR_N consecutive cycles, from ctrl's AR
    // register to its RLAST at ctrl. Three stages, in order:
    //   1 its AR in ctrl's AR register (the AR skid takes it when not
    //     full; the skid drains at E = 1)                        <= LR_1
    //   2 its AR in the AR skid (L_M's M1 for reads)             <= LR_2
    //   3 at memory or its beats in the R skid: memory returns bursts in
    //     AR order, so every beat ctrl takes is one ahead of its last or
    //     its own; at most LR_BEATS of them (three IDs, 8 beats each: R8
    //     and the fills' 8), one within LR_G of the last (a fill's beat
    //     loses the write port to a write at most 8 cycles running,
    //     r_wp_cnt / r_wp_prio)                         <= LR_G * 25
    localparam int LR_1 = 4, LR_2 = 5, LR_G = 11, LR_BEATS = 24;
    localparam int LR_3 = LR_G * LR_BEATS + LR_G;
    localparam int LR_N = LR_1 + LR_2 + LR_3;
    logic [1:0] w_r_st [3];
    logic [1:0] w_r_arpos [3];     // the AR's place in the AR skid, 1 = head
    logic [5:0] w_r_ahead [3];     // beats ctrl takes up to and including the read's last
    always_comb
        for (int i = 0; i < 3; i++) begin
            logic reg_i, sk_i, mem_i, rsk_i;
            logic [5:0] a;
            logic       seen, done;
            reg_i = x_ar_vld && (x_ar_pass ? (i == 2) : ((i < 2) && (32'(x_ar_m) == i)));
            sk_i = 1'b0; w_r_arpos[i] = '0;
            for (int k = 1; k >= 0; k--)
                if ((4'(k) < x_sk_cnt[2]) && (32'(x_arsk[k][63:62]) == i)) begin
                    sk_i = 1'b1; w_r_arpos[i] = 2'(k + 1);
                end
            rsk_i = 1'b0;
            for (int k = 0; k < 4; k++)
                if ((4'(k) < x_sk_cnt[3]) && (32'(x_rsk[k][69:68]) == i)) rsk_i = 1'b1;
            mem_i = r_mr_act[i] || rsk_i;
            w_r_st[i] = reg_i ? 2'd1 : sk_i ? 2'd2 : mem_i ? 2'd3 : 2'd0;
            a = '0; seen = 1'b0; done = 1'b0;
            if (r_mr_act[i]) begin
                for (int j = 0; j < 3; j++)
                    if ((2'(j) < r_rq_n) && !seen) begin
                        a = a + 6'(r_mr_len[r_rq[j]]) + 6'd1 - 6'(r_mr_k[r_rq[j]]);
                        if (32'(r_rq[j]) == i) seen = 1'b1;
                    end
                a = a + 6'(x_sk_cnt[3]);
            end else begin
                for (int k = 0; k < 4; k++)
                    if ((4'(k) < x_sk_cnt[3]) && !done) begin
                        a = a + 6'd1;
                        if ((32'(x_rsk[k][69:68]) == i) && x_rsk[k][1]) done = 1'b1;
                    end
            end
            w_r_ahead[i] = a;
        end
    wire w_r_hs = x_f_rvalid && x_f_rready;    // ctrl takes a beat from the R skid
    // a write holding the write port's priority takes at most the rest of
    // its burst (<= 8 beats, r_ws_k written) before its last clears it
    wire [3:0] w_wprem = x_wp_prio ? (4'd8 - 4'(x_ws_k[x_wd])) : 4'd0;
    // R8 carried into the state: every read in the upstream AR skid, in the
    // read table and at memory is at most 8 beats
    always_ff @(posedge clk) if (aresetn) begin
        ab_ow_rlen:  assert(!(x_rt_vld[0] && (x_rt_len[0] > 8'd7)) && !(x_rt_vld[1] && (x_rt_len[1] > 8'd7))
                            && !(x_rt_vld[2] && (x_rt_len[2] > 8'd7)));
        ab_ow_rmlen: assert(!(r_mr_act[0] && (r_mr_len[0] > 8'd7)) && !(r_mr_act[1] && (r_mr_len[1] > 8'd7))
                            && !(r_mr_act[2] && (r_mr_len[2] > 8'd7)));
        // the write port's priority is set only at the eighth fill grant
        if (x_wp_prio) ab_ow_wpc: assert(x_wp_cnt == 4'd7);
        ab_ow_rulen: assert(!((4'd0 < x_sk_cnt[0]) && (x_uarsk[0][29:22] > 8'd7))
                            && !((4'd1 < x_sk_cnt[0]) && (x_uarsk[1][29:22] > 8'd7)));
    end
    logic [1:0] r_r_st_d [3];
    logic [9:0] r_ra [3];                      // consecutive cycles each read has been outstanding, before this one
    logic [9:0] r_rt [3];
    logic [7:0] r_rg [3], r_rgap [3];
    logic [9:0] w_rt [3];
    logic [7:0] w_rg [3], w_rgap [3];
    always_comb
        for (int i = 0; i < 3; i++) begin
            logic same;
            same = (w_r_st[i] != 2'd0) && (w_r_st[i] == r_r_st_d[i]);
            w_rt[i]   = (w_r_st[i] == 2'd0) ? 10'd0 : same ? ((r_rt[i] == 10'h3ff) ? r_rt[i] : r_rt[i] + 10'd1) : 10'd1;
            w_rg[i]   = (w_r_st[i] != 2'd3) ? 8'd0 : same ? r_rg[i] : 8'd0;
            w_rgap[i] = (w_r_st[i] != 2'd3) ? 8'd0 : same ? ((r_rgap[i] == 8'hff) ? r_rgap[i] : r_rgap[i] + 8'd1) : 8'd1;
        end
    always_ff @(posedge clk)
        for (int i = 0; i < 3; i++)
            if (!aresetn) begin r_r_st_d[i] <= '0; r_ra[i] <= '0; r_rt[i] <= '0; r_rg[i] <= '0; r_rgap[i] <= '0; end
            else begin
                r_r_st_d[i] <= w_r_st[i];
                r_ra[i]     <= (w_r_st[i] == 2'd0) ? 10'd0 : (r_ra[i] == 10'h3ff) ? r_ra[i] : r_ra[i] + 10'd1;
                r_rt[i]     <= w_rt[i];
                r_rg[i]     <= w_rg[i] + 8'(w_r_hs && (w_r_st[i] == 2'd3) && (w_rg[i] != 8'hff));
                r_rgap[i]   <= w_r_hs ? 8'd0 : w_rgap[i];
            end
    function automatic [9:0] f_r_pre(input logic [1:0] st);
        case (st)
            2'd1:    f_r_pre = 10'd0;
            2'd2:    f_r_pre = 10'(LR_1);
            default: f_r_pre = 10'(LR_1 + LR_2);
        endcase
    endfunction
        always_ff @(posedge clk) if (aresetn) begin
            if (w_r_st[0] != 2'd0) begin
                ab_ow_rsum0: assert(11'(r_ra[0]) + 11'd1 <= 11'(f_r_pre(w_r_st[0])) + 11'(w_rt[0]));
                ab_ow_r0:    assert(r_ra[0] < 10'(LR_N));
            end
            if ((w_r_st[0] != 2'd0) && (r_r_st_d[0] != 2'd0)) ab_ow_rmono0: assert(w_r_st[0] >= r_r_st_d[0]);
            if (w_r_st[0] == 2'd1) ab_ow_r10: assert(w_rt[0] <= 10'(LR_1));
            if (w_r_st[0] == 2'd2) begin
                ab_ow_r20:   assert(w_rt[0] <= 10'(LR_2));
                ab_ow_r2rk0: assert(w_rt[0] + 10'd2 * 10'(w_r_arpos[0]) <= 10'd5 + 10'(r_ar_wait));
            end
            if (w_r_st[0] == 2'd3) begin
                ab_ow_rgaprk0: assert(w_rgap[0] + 8'(w_wprem) <= 8'(LR_G));
                ab_ow_rgap0:   assert(w_rgap[0] <= 8'(LR_G));
                ab_ow_rsum30:  assert(12'(w_rt[0]) <= 12'(LR_G) * 12'(w_rg[0]) + 12'(w_rgap[0]));
                ab_ow_rbeats0: assert(9'(w_r_ahead[0]) + 9'(w_rg[0]) <= 9'(LR_BEATS));
            end
        end
        always_ff @(posedge clk) if (aresetn) begin
            if (w_r_st[1] != 2'd0) begin
                ab_ow_rsum1: assert(11'(r_ra[1]) + 11'd1 <= 11'(f_r_pre(w_r_st[1])) + 11'(w_rt[1]));
                ab_ow_r1:    assert(r_ra[1] < 10'(LR_N));
            end
            if ((w_r_st[1] != 2'd0) && (r_r_st_d[1] != 2'd0)) ab_ow_rmono1: assert(w_r_st[1] >= r_r_st_d[1]);
            if (w_r_st[1] == 2'd1) ab_ow_r11: assert(w_rt[1] <= 10'(LR_1));
            if (w_r_st[1] == 2'd2) begin
                ab_ow_r21:   assert(w_rt[1] <= 10'(LR_2));
                ab_ow_r2rk1: assert(w_rt[1] + 10'd2 * 10'(w_r_arpos[1]) <= 10'd5 + 10'(r_ar_wait));
            end
            if (w_r_st[1] == 2'd3) begin
                ab_ow_rgaprk1: assert(w_rgap[1] + 8'(w_wprem) <= 8'(LR_G));
                ab_ow_rgap1:   assert(w_rgap[1] <= 8'(LR_G));
                ab_ow_rsum31:  assert(12'(w_rt[1]) <= 12'(LR_G) * 12'(w_rg[1]) + 12'(w_rgap[1]));
                ab_ow_rbeats1: assert(9'(w_r_ahead[1]) + 9'(w_rg[1]) <= 9'(LR_BEATS));
            end
        end
        always_ff @(posedge clk) if (aresetn) begin
            if (w_r_st[2] != 2'd0) begin
                ab_ow_rsum2: assert(11'(r_ra[2]) + 11'd1 <= 11'(f_r_pre(w_r_st[2])) + 11'(w_rt[2]));
                ab_ow_r2:    assert(r_ra[2] < 10'(LR_N));
            end
            if ((w_r_st[2] != 2'd0) && (r_r_st_d[2] != 2'd0)) ab_ow_rmono2: assert(w_r_st[2] >= r_r_st_d[2]);
            if (w_r_st[2] == 2'd1) ab_ow_r12: assert(w_rt[2] <= 10'(LR_1));
            if (w_r_st[2] == 2'd2) begin
                ab_ow_r22:   assert(w_rt[2] <= 10'(LR_2));
                ab_ow_r2rk2: assert(w_rt[2] + 10'd2 * 10'(w_r_arpos[2]) <= 10'd5 + 10'(r_ar_wait));
            end
            if (w_r_st[2] == 2'd3) begin
                ab_ow_rgaprk2: assert(w_rgap[2] + 8'(w_wprem) <= 8'(LR_G));
                ab_ow_rgap2:   assert(w_rgap[2] <= 8'(LR_G));
                ab_ow_rsum32:  assert(12'(w_rt[2]) <= 12'(LR_G) * 12'(w_rg[2]) + 12'(w_rgap[2]));
                ab_ow_rbeats2: assert(9'(w_r_ahead[2]) + 9'(w_rg[2]) <= 9'(LR_BEATS));
            end
        end
    // L_F: an MSHR is busy fewer than LF_N consecutive cycles. Six stages,
    // in order (one may be skipped, none revisited):
    //   1 S  reserved at a pick (SPEC_EN), its verdict two cycles on  <= LF_1
    //   2 K  adopted, its speculative burst being skipped (the read's
    //        L_R age covers it: the burst left at the reservation)   <= LR_N
    //   3 V  owning, its victim job not done: the victim's copy starts
    //        the cycle after the verdict that reserved it, and a hit
    //        job on its {set, way} was queued before that verdict (no
    //        lookup hits a way an MSHR owns): L_H; a reservation of the
    //        drained entry for another line can delay it 2 more  <= LF_3
    //   4 P  victim job done, its AR not yet in ctrl's AR register: the
    //        register takes one AR at a time, round robin over the
    //        MSHRs and the read slot, a speculative AR first     <= LF_4
    //   5 R  its burst (or a dropped burst) outstanding: L_R      <= LR_N
    //   6 I  an errored fill's invalidation, first in the pick   <= LF_6
    localparam int LF_1 = 3, LF_3 = LH_N + 3, LF_4 = 18, LF_6 = 8;
    localparam int LF_N = LF_1 + LR_N + LF_3 + LF_4 + LR_N + LF_6;
    function automatic [11:0] f_f_pre(input logic [2:0] st);
        case (st)
            3'd1:    f_f_pre = 12'd0;
            3'd2:    f_f_pre = 12'(LF_1);
            3'd3:    f_f_pre = 12'(LF_1 + LR_N);
            3'd4:    f_f_pre = 12'(LF_1 + LR_N + LF_3);
            3'd5:    f_f_pre = 12'(LF_1 + LR_N + LF_3 + LF_4);
            default: f_f_pre = 12'(LF_1 + LR_N + LF_3 + LF_4 + LR_N);
        endcase
    endfunction
    // stage 6's ranking: the pick slot frees after the lookup in flight
    // (compare, verdict) and a registered tag write; no lookup is picked
    // while an invalidation waits; MSHR 0's goes first, and its own tag
    // write holds the slot a cycle. MSHR 0 goes first even when its fill
    // errors after MSHR 1's did (once: no lookup, so no allocation, while
    // an invalidation waits), so MSHR 1 is charged for a busy MSHR 0
    wire [3:0] w_f_slot = x_lk_b ? 4'd3 : x_lk_c ? 4'd2 : (x_tg_mask != 2'b00) ? 4'd1 : 4'd0;
    wire [3:0] w_f6c [2];
    assign w_f6c[0] = w_f_slot + 4'd1;
    assign w_f6c[1] = w_f_slot + (x_m_busy[0] ? 4'd2 : 4'd0) + 4'd1;
    // stage 4's ranking: ctrl's AR register takes one AR a cycle when
    // empty (round robin from r_ar_ptr over MSHR 0, 1 and the read slot;
    // a speculative AR, for a free MSHR, first); it empties into the AR
    // skid when the skid is not full; the skid drains at E = 1. Charge 3
    // for a full register, 2 per skid AR less the wait spent, and 4 for
    // each requester that can still load ahead of this MSHR: one ahead
    // in the round robin not yet past its AR, a free MSHR (speculation)
    wire [3:0] w_f4c [2];
    for (genvar m = 0; m < 2; m++) begin : g_f4c
        localparam int O = 1 - m;
        wire [1:0] d_m  = (2'(m) >= x_ar_ptr) ? 2'(m) - x_ar_ptr : 2'(m) + 2'd3 - x_ar_ptr;
        wire [1:0] d_o  = (2'(O) >= x_ar_ptr) ? 2'(O) - x_ar_ptr : 2'(O) + 2'd3 - x_ar_ptr;
        wire [1:0] d_rs = (2'd2 >= x_ar_ptr) ? 2'd2 - x_ar_ptr : 2'd2 + 2'd3 - x_ar_ptr;
        // the other MSHR can still load ahead: free (a speculative AR), or
        // waiting for its AR (not yet sent, not a skip, which has its AR
        // in flight already) and ahead in the round robin
        wire o_pot  = !x_m_busy[O] || (!x_m_ar[O] && !x_m_inv[O] && !x_m_skip[O] && (d_o < d_m));
        wire rs_pot = (x_rs_st != 2'd3) && (d_rs < d_m);
        assign w_f4c[m] = 4'd3 * 4'(x_ar_vld) + 4'd2 * x_sk_cnt[2] - ((x_sk_cnt[2] != 4'd0) ? 4'(r_ar_wait) : 4'd0)
                        + 4'd4 * 4'(o_pot) + 4'd4 * 4'(rs_pot);
    end
    // VICTIM_DEPTH 1: an MSHR with a victim job names entry 0 (r_m_vi has
    // no reset; every allocation that sets r_m_vh writes it from the free
    // entry's index, which is 0)
    always_ff @(posedge clk) if (aresetn) begin
        ab_ow_arptr: assert(x_ar_ptr <= 2'd2);
        ab_ow_mvi: assert(!(x_m_busy[0] && x_m_vh[0] && x_m_vi[0]) && !(x_m_busy[1] && x_m_vh[1] && x_m_vi[1]));
        // a victim job's entry was reserved: busy, or copied (r_copied
        // clears only at a reservation and sets before the release)
        ab_ow_mvh: assert(!(x_m_busy[0] && x_m_vh[0]) && !(x_m_busy[1] && x_m_vh[1]) || x_vic_busy || x_vic_copied);
    end
    // the victim's copy has presented a beat (vic_rd_n_o != 0), is done, or
    // is pending (it presents beat 0 next cycle). The entry may since have
    // been drained and reserved again for another line (a fence can
    // outlast the drain): its copy then counts the same way
    wire w_f_cpgo = x_vic_copied || x_ce_act || (x_ce_cap && (x_ce_cap_k == 3'd7)) || (x_vwr != x_cpp);
    logic [2:0] w_fs [2];
    always_comb
        for (int m = 0; m < 2; m++)
            w_fs[m] = !x_m_busy[m] ? 3'd0 : x_m_inv[m] ? 3'd6 : x_m_sp[m] ? 3'd1 : x_m_skip[m] ? 3'd2
                    : x_m_ar[m] ? 3'd5 : x_m_vd[m] ? 3'd4 : 3'd3;
    logic [2:0]  r_fs_d [2];
    logic [10:0] r_of [2];    // consecutive cycles each MSHR has been busy, before this one
    logic [9:0]  r_ft [2];
    logic [9:0]  w_ft [2];
    always_comb
        for (int m = 0; m < 2; m++)
            w_ft[m] = (w_fs[m] == 3'd0) ? 10'd0
                    : ((w_fs[m] == r_fs_d[m]) ? ((r_ft[m] == 10'h3ff) ? r_ft[m] : r_ft[m] + 10'd1) : 10'd1);
    always_ff @(posedge clk)
        for (int m = 0; m < 2; m++)
            if (!aresetn) begin r_fs_d[m] <= '0; r_of[m] <= '0; r_ft[m] <= '0; end
            else begin
                r_fs_d[m] <= w_fs[m];
                r_of[m]   <= !x_m_busy[m] ? 11'd0 : (r_of[m] == 11'h7ff) ? r_of[m] : r_of[m] + 11'd1;
                r_ft[m]   <= w_ft[m];
            end
        logic w_fen_bad0;
        always_comb begin
            w_fen_bad0 = 1'b0;
            for (int e = 0; e < 3; e++)
                if (x_hq[e] && (x_hset[e] == x_m_set[0]) && (x_hway[e] == x_m_way[0])
                    && (11'(w_ft[0]) > 11'(r_oh[e]) + 11'd1)) w_fen_bad0 = 1'b1;
        end
        always_ff @(posedge clk) if (aresetn) begin
            if (x_m_busy[0]) begin
                ab_ow_fsum0: assert(12'(r_of[0]) + 12'd1 <= f_f_pre(w_fs[0]) + 12'(w_ft[0]));
                ab_ow_f0:    assert(r_of[0] < 11'(PB_F));
            end
            if (x_m_busy[0] && (r_fs_d[0] != 3'd0)) ab_ow_fmono0: assert(w_fs[0] >= r_fs_d[0]);
            if (w_fs[0] == 3'd1) ab_ow_f10: assert(w_ft[0] <= 10'(LF_1));
            if ((w_fs[0] == 3'd2) || (w_fs[0] == 3'd5)) begin
                // the burst is out, and has been since the stage began
                ab_ow_fr0:  assert(w_r_st[0] != 2'd0);
                ab_ow_fra0: assert(11'(w_ft[0]) <= 11'(r_ra[0]) + 11'd1);
            end
            if (w_fs[0] == 3'd3) begin
                ab_ow_f30:   assert(w_ft[0] <= 10'(LF_3));
                ab_ow_ffen0: assert(!w_fen_bad0);
                if (x_m_vh[0]) ab_ow_fcp0: assert(w_f_cpgo || (w_ft[0] <= 10'd1));
            end
            if (w_fs[0] == 3'd4) begin
                ab_ow_f40:   assert(w_ft[0] <= 10'(LF_4));
                ab_ow_f4rk0: assert(11'(w_ft[0]) + 11'(w_f4c[0]) <= 11'(LF_4));
            end
            if (w_fs[0] == 3'd6) begin
                ab_ow_f60:   assert(w_ft[0] <= 10'(LF_6));
                ab_ow_f6rk0: assert(11'(w_ft[0]) + 11'(w_f6c[0]) <= 11'(LF_6));
            end
        end
        logic w_fen_bad1;
        always_comb begin
            w_fen_bad1 = 1'b0;
            for (int e = 0; e < 3; e++)
                if (x_hq[e] && (x_hset[e] == x_m_set[1]) && (x_hway[e] == x_m_way[1])
                    && (11'(w_ft[1]) > 11'(r_oh[e]) + 11'd1)) w_fen_bad1 = 1'b1;
        end
        always_ff @(posedge clk) if (aresetn) begin
            if (x_m_busy[1]) begin
                ab_ow_fsum1: assert(12'(r_of[1]) + 12'd1 <= f_f_pre(w_fs[1]) + 12'(w_ft[1]));
                ab_ow_f1:    assert(r_of[1] < 11'(PB_F));
            end
            if (x_m_busy[1] && (r_fs_d[1] != 3'd0)) ab_ow_fmono1: assert(w_fs[1] >= r_fs_d[1]);
            if (w_fs[1] == 3'd1) ab_ow_f11: assert(w_ft[1] <= 10'(LF_1));
            if ((w_fs[1] == 3'd2) || (w_fs[1] == 3'd5)) begin
                // the burst is out, and has been since the stage began
                ab_ow_fr1:  assert(w_r_st[1] != 2'd0);
                ab_ow_fra1: assert(11'(w_ft[1]) <= 11'(r_ra[1]) + 11'd1);
            end
            if (w_fs[1] == 3'd3) begin
                ab_ow_f31:   assert(w_ft[1] <= 10'(LF_3));
                ab_ow_ffen1: assert(!w_fen_bad1);
                if (x_m_vh[1]) ab_ow_fcp1: assert(w_f_cpgo || (w_ft[1] <= 10'd1));
            end
            if (w_fs[1] == 3'd4) begin
                ab_ow_f41:   assert(w_ft[1] <= 10'(LF_4));
                ab_ow_f4rk1: assert(11'(w_ft[1]) + 11'(w_f4c[1]) <= 11'(LF_4));
            end
            if (w_fs[1] == 3'd6) begin
                ab_ow_f61:   assert(w_ft[1] <= 10'(LF_6));
                ab_ow_f6rk1: assert(11'(w_ft[1]) + 11'(w_f6c[1]) <= 11'(LF_6));
            end
        end

    // ------------------------------------------------------------------
    // L_RS: the read slot is busy at most LS_N consecutive cycles. Stages,
    // in order (a PASS takes the slot straight to 2):
    //   1 W  the walk of its range (<= 3 lines)                  <= LS_W
    //   2 I  its AR waits for ctrl's AR register: the round robin over
    //        MSHR 0, 1 and the read slot, a speculative AR first <= LS_I
    //   3 D  its AR in the register, at memory, its beats in the R skid
    //        until the RLAST passes: L_R for ID 2                <= LR_N
    // The walk's cycles are of three kinds:
    //   A_m an unwoken wait naming an MSHR: every MSHR it names owned the
    //       walk's current line at the verdict, and no MSHR comes to own a
    //       line of the range after the take (a read of it waits on the
    //       read slot), so that MSHR has been busy the whole walk: the walk
    //       is <= LF_N cycles old in every such cycle
    //   V   an unwoken wait on the victim entry alone (an owner, the claim,
    //       or its own dirty line's copy): <= LV_N cycles each
    //   C   the rest: ready to be picked (lemma A's ranking, the read slot's
    //       turn kept against claimed writes) and its own lookup: at most
    //       LS_P + 3 cycles per verdict
    // So the walk is <= LF_N + (LV_N + LS_P + 3) * (verdicts + 1), and the
    // verdicts are <= LS_K per line (ab_ow_svl: verdicts on the line plus
    // its potential, the owners of the line, 3 for a dirty copy in the
    // tags (2 once the claim wait has been spent), 1 once its own copy is
    // out, 1 for the advance, never grows; an unwoken wait has 1 credit).
    // ------------------------------------------------------------------
    localparam int LS_P = 25, LS_K = 8, LS_VN = 3 * LS_K;
    localparam int LS_W = LF_N + (LV_N + LS_P + 3) * (LS_VN + 1);
    localparam int LS_I = 18;
    localparam int LS_N = LS_W + LS_I + LR_N;
    function automatic [13:0] f_s_pre(input logic [1:0] st);
        case (st)
            2'd1:    f_s_pre = 14'd0;
            2'd2:    f_s_pre = 14'(LS_W);
            default: f_s_pre = 14'(LS_W + LS_I);
        endcase
    endfunction
    wire w_s_lk  = (x_lk_b || x_lk_c) && (x_lk_kind == 2'd2);
    wire w_s_vd  = x_lk_c && (x_lk_kind == 2'd2);             // its verdict this cycle
    wire w_s_unw = (x_rs_st == 2'd1) && x_rs_wt && !x_rs_wk && !(|(x_rs_wv & ~x_busy)) && !w_s_lk;
    // the kind of its last walk verdict: 1 an owner wait, 2 a victim-entry
    // wait (the claim), 3 its own dirty line's copy (A_WALK_DIRTY), 0 else
    logic [1:0] r_svk;
    logic       r_srsd, r_slvc;   // the current line's copy is out; its claim wait is spent
    always_ff @(posedge clk)
        if (!aresetn || (x_rs_st != 2'd1)) begin r_svk <= '0; r_srsd <= 1'b0; r_slvc <= 1'b0; end
        else if (w_s_vd) begin
            r_svk  <= (x_act == 4'd7) ? 2'd3 : (x_act != 4'd1) ? 2'd0 : x_why_vic ? 2'd2 : 2'd1;
            r_srsd <= (x_act == 4'd7) ? 1'b1 : ((x_act == 4'd6) || (x_act == 4'd8)) ? 1'b0 : r_srsd;
            r_slvc <= ((x_act == 4'd6) || (x_act == 4'd8)) ? 1'b0 : (r_slvc || ((x_act == 4'd1) && x_why_vic));
        end
`ifdef BOUND_P1C
    // lemma C's copies of the walk's per-line flags (same updates) are these
    always_ff @(posedge clk) if (aresetn) ab_p1c_oweq: assert((r_rsd == r_srsd) && (r_rslv == r_slvc));
`endif
    wire w_s_am = w_s_unw && (r_svk == 2'd1) && (x_rs_wv[0] || x_rs_wv[1]);
    wire w_s_v  = w_s_unw && !w_s_am;
    wire w_s_c  = (x_rs_st == 2'd1) && !w_s_unw;
    // the current line's potential
    logic [3:0] w_s_phi;
    logic       w_s_d;    // the current line is dirty in the tags
    always_comb begin
        logic d;
        d = 1'b0;
        for (int st = 0; st < 16; st++)
            if (4'(st) == x_rs_cur[3:0])
                d = (w_eff0[st][23] && w_eff0[st][22] && (w_eff0[st][21:0] == x_rs_cur[25:4]))
                 || (w_eff1[st][23] && w_eff1[st][22] && (w_eff1[st][21:0] == x_rs_cur[25:4]));
        w_s_phi = 4'(x_m_own[0] && (x_m_line[0] == x_rs_cur)) + 4'(x_m_own[1] && (x_m_line[1] == x_rs_cur))
                + 4'(x_vic_busy && (x_vic_line == x_rs_cur) && !r_srsd)
                + (d ? (r_slvc ? 4'd2 : 4'd3) : 4'd0) + 4'(r_srsd) + 4'd1;
        w_s_d = d;
    end
    // the pick's ranking once ready (lemma A's, for the read slot)
    wire [2:0] w_s_g = x_lk_b ? 3'd3 : x_lk_c ? 3'd2 : (x_tg_mask != 2'b00) ? 3'd1 : 3'd0;
    wire [1:0] w_s_o = (x_rs_vc && x_rs_wt) ? 2'd0 : (x_lk_turn == 2'd2) ? 2'd0 : (x_lk_turn == 2'd1) ? 2'd1 : 2'd2;
    wire       w_s_rt = (x_lk_b || x_lk_c) && (x_lk_kind == 2'd0);
    wire [5:0] w_s_pc = w_s_lk ? (x_lk_b ? 6'd2 : 6'd1)
                      : 6'(w_s_g) + 6'd2 * (6'(x_m_busy[0]) + 6'(x_m_busy[1]) + 6'(w_s_rt)) + 6'd8 * 6'(w_s_o) + 6'd3;
    // the ISSUE stage's ranking (stage 4 of L_F, for the read slot)
    wire [1:0] w_s_dr = (2'd2 >= x_ar_ptr) ? 2'd2 - x_ar_ptr : 2'd2 + 2'd3 - x_ar_ptr;
    logic [4:0] w_s2c;
    always_comb begin
        w_s2c = 5'd3 * 5'(x_ar_vld) + 5'd2 * 5'(x_sk_cnt[2]) - ((x_sk_cnt[2] != 4'd0) ? 5'(r_ar_wait) : 5'd0);
        for (int m = 0; m < 2; m++) begin
            logic [1:0] d;
            d = (2'(m) >= x_ar_ptr) ? 2'(m) - x_ar_ptr : 2'(m) + 2'd3 - x_ar_ptr;
            if (!x_m_busy[m] || (!x_m_ar[m] && !x_m_inv[m] && !x_m_skip[m] && (d < w_s_dr))) w_s2c = w_s2c + 5'd4;
        end
    end
    logic [1:0]  r_ss_d;
    logic [13:0] r_os, r_st;
    logic [13:0] w_st;
    logic [13:0] r_sv;                        // V cycles
    logic [9:0]  r_sc, r_scp, r_svp;          // C cycles, this C stretch, this V period
    logic [5:0]  r_snv, r_snl;                // verdicts in the walk, on the current line
    always_comb w_st = (x_rs_st == 2'd0) ? 14'd0 : (x_rs_st == r_ss_d) ? ((r_st == 14'h3fff) ? r_st : r_st + 14'd1) : 14'd1;
    always_ff @(posedge clk)
        if (!aresetn) begin
            r_ss_d <= '0; r_os <= '0; r_st <= '0; r_sv <= '0; r_sc <= '0; r_scp <= '0; r_svp <= '0; r_snv <= '0; r_snl <= '0;
        end else begin
            r_ss_d <= x_rs_st;
            r_os   <= (x_rs_st == 2'd0) ? 14'd0 : (r_os == 14'h3fff) ? r_os : r_os + 14'd1;
            r_st   <= w_st;
            if (x_rs_st != 2'd1) begin
                r_sv <= '0; r_sc <= '0; r_scp <= '0; r_svp <= '0; r_snv <= '0; r_snl <= '0;
            end else begin
                if (w_s_v && (r_sv  != 14'h3fff)) r_sv <= r_sv + 14'd1;
                if (w_s_c && (r_sc  != 10'h3ff)) r_sc <= r_sc + 10'd1;
                r_svp <= w_s_v ? ((r_svp == 10'h3ff) ? r_svp : r_svp + 10'd1) : 10'd0;
                r_scp <= w_s_vd ? 10'd0 : (w_s_c && (r_scp != 10'h3ff)) ? r_scp + 10'd1 : r_scp;
                if (w_s_vd) begin
                    if (r_snv != 6'h3f) r_snv <= r_snv + 6'd1;
                    r_snl <= ((x_act == 4'd6) || (x_act == 4'd8)) ? 6'd0 : (r_snl == 6'h3f) ? r_snl : r_snl + 6'd1;
                end
            end
        end
    wire [14:0] w_sv = 15'(r_sv) + 15'(w_s_v);
    wire [10:0] w_sc = 11'(r_sc) + 11'(w_s_c);
    wire [10:0] w_svp = w_s_v ? 11'(r_svp) + 11'd1 : 11'd0;
    always_ff @(posedge clk) if (aresetn) begin
        if (x_rs_st != 2'd0) begin
            ab_ow_ssum: assert(15'(r_os) + 15'd1 <= 15'(f_s_pre(x_rs_st)) + 15'(w_st));
            ab_ow_s:    assert(r_os < 14'(PB_RS));
        end
        if ((x_rs_st != 2'd0) && (r_ss_d != 2'd0)) ab_ow_smono: assert(x_rs_st >= r_ss_d);
        if (x_rs_st == 2'd3) begin
            ab_ow_sd:  assert(w_r_st[2] != 2'd0);
            ab_ow_sda: assert(14'(w_st) <= 14'(r_ra[2]) + 14'd1);
        end
        if (x_rs_st == 2'd2) begin
            ab_ow_si:   assert(w_st <= 14'(LS_I));
            ab_ow_sirk: assert(15'(w_st) + 15'(w_s2c) <= 15'(LS_I));
        end
        if (x_rs_st == 2'd1) begin
            ab_ow_sw:    assert(w_st <= 14'(LS_W));
            // the walk's cycles by kind (A_m cycles are covered by LF_N)
            ab_ow_swsum: assert(16'(w_st) <= 16'(LF_N) + 16'(w_sv) + 16'(w_sc));
            ab_ow_swv:   assert(16'(w_sv) + 16'(LV_N) * 16'(w_s_v) <= 16'(LV_N) * 16'(r_snv) + 16'(w_svp));
            ab_ow_swc:   assert(16'(w_sc) <= 16'(LS_P + 3) * 16'(r_snv) + 16'(r_scp) + 16'(w_s_c));
            if (w_s_c) ab_ow_swcp: assert(12'(r_scp) + 12'd1 + 12'(w_s_pc) <= 12'(LS_P + 3));
            ab_ow_scpb: assert(r_scp <= 10'(LS_P + 3));
            if (w_s_v) ab_ow_swvp: assert(11'(w_svp) <= 11'(r_ov) + 11'd1);
            // a wait names something, and its verdict kind is recorded
            if (x_rs_wt) ab_ow_swt: assert((x_rs_wv != '0) && (r_svk != 2'd0));
            // an owner wait names owners only (MSHRs, the victim entry)
            if (x_rs_wt && (r_svk == 2'd1)) ab_ow_swk1: assert(x_rs_wv[FNB-1:3] == '0);
            if (x_rs_wt && (r_svk >= 2'd2)) ab_ow_swk2: assert(x_rs_wv == FNB'(4));
            // an owner wait's named entries, while still busy, still own the
            // current line (an MSHR or the victim entry keeps its line while
            // busy; the read slot's own verdict never takes the claim branch)
            if (x_rs_wt && !x_rs_wk && (r_svk == 2'd1)) begin
                if (x_rs_wv[0] && x_busy[0]) ab_ow_swo0: assert(x_m_own[0] && (x_m_line[0] == x_rs_cur));
                if (x_rs_wv[1] && x_busy[1]) ab_ow_swo1: assert(x_m_own[1] && (x_m_line[1] == x_rs_cur));
                if (x_rs_wv[2] && x_busy[2]) ab_ow_swo2: assert(x_vic_busy && (x_vic_line == x_rs_cur) && !r_srsd);
            end
            // the claim flag is the victim-full wait's; once that wait is
            // woken (or its lookup is in flight) the entry stays free to its
            // verdict: only a dirty ALLOC or a WALK_DIRTY takes one (w_rsv),
            // and the claim blocks both for every other lookup (w_rs_vblk)
            if (x_rs_wt) ab_ow_svc: assert(x_rs_vc == (r_svk == 2'd2));
            // its own copy out, the line is clean in the tags (a write to it
            // waits on the read slot); a victim-full wait is on a dirty line
            // (its claim blocks the eviction that could take it)
            if (r_srsd) ab_ow_ssd: assert(!w_s_d);
            if (x_rs_wt && (r_svk == 2'd2)) ab_ow_svd: assert(w_s_d && r_slvc && !r_srsd);
            // a victim-full wait had no owner at its verdict and none comes:
            // its next verdict is the line's A_WALK_DIRTY
            if (x_rs_wt && (r_svk == 2'd2)) begin
                ab_ow_svm0: assert(!(x_m_own[0] && (x_m_line[0] == x_rs_cur)));
                ab_ow_svm1: assert(!(x_m_own[1] && (x_m_line[1] == x_rs_cur)));
            end
            if (r_slvc) ab_ow_slv: assert(r_srsd || (x_rs_wt && (r_svk == 2'd2)));
            if (x_rs_wt && (r_svk == 2'd3)) ab_ow_svo: assert(r_srsd);
            if (x_rs_wt && (r_svk == 2'd3) && !x_rs_wk && x_busy[2]) ab_ow_svol: assert(x_vic_line == x_rs_cur);
            // while its own copy is in the victim entry the walk waits for it
            if (r_srsd && x_vic_busy && (x_vic_line == x_rs_cur))
                ab_ow_sro: assert(x_rs_wt && (r_svk == 2'd3) && !x_rs_wk && !w_s_lk);
            if (x_rs_wt && x_rs_vc && (x_rs_wk || w_s_lk)) ab_ow_svcf: assert(!x_busy[2]);
            // no C cycle between a verdict and its unwoken wait (the wake is sticky)
            if (w_s_unw) ab_ow_sunw: assert(r_scp == 10'd0);
            // verdicts: per line and in all
            ab_ow_svl:   assert(8'(r_snl) + 8'(w_s_phi) <= 8'(LS_K) + 8'(w_s_unw && (r_svk == 2'd1)));
            ab_ow_svn:   assert(9'(r_snv) <= 9'(LS_K) * 9'(x_rs_cur - x_rs_lo) + 9'(r_snl));
            ab_ow_srng:  assert((x_rs_hi >= x_rs_lo) && (x_rs_hi - x_rs_lo <= 26'd2) && (x_rs_cur >= x_rs_lo) && (x_rs_cur <= x_rs_hi));
        end
    end
    // no write slot owns a line of the walk's range: the take waits on any
    // that does (W_OWS_RT), and a write to the range after it waits on the
    // read slot (B_RS); so the walk's verdicts never name a write slot
    logic w_s_wsovl;
    always_comb begin
        w_s_wsovl = 1'b0;
        for (int q = 0; q < FWS; q++)
            if ((x_ws_st[q] >= 3'd2) && (x_ws_st[q] <= 3'd5)
                && (x_rs_lo <= x_ws_hi[q]) && (x_ws_lo[q] <= x_rs_hi)) w_s_wsovl = 1'b1;
    end
    always_ff @(posedge clk) if (aresetn) begin
        if (x_rs_st == 2'd1) ab_ow_swso: assert(!w_s_wsovl);
        // an MSHR owning a line of the walk's range has been busy since before the take
        if ((x_rs_st == 2'd1) && x_m_own[0] && (x_m_line[0] >= x_rs_lo) && (x_m_line[0] <= x_rs_hi))
            ab_ow_sown0: assert(14'(w_st) <= 14'(r_of[0]) + 14'd1);
        if (w_s_unw && x_rs_wv[0])
            ab_ow_sam0:  assert(x_busy[0] && (14'(w_st) <= 14'(r_of[0]) + 14'd1));
        // an MSHR owning a line of the walk's range has been busy since before the take
        if ((x_rs_st == 2'd1) && x_m_own[1] && (x_m_line[1] >= x_rs_lo) && (x_m_line[1] <= x_rs_hi))
            ab_ow_sown1: assert(14'(w_st) <= 14'(r_of[1]) + 14'd1);
        if (w_s_unw && x_rs_wv[1])
            ab_ow_sam1:  assert(x_busy[1] && (14'(w_st) <= 14'(r_of[1]) + 14'd1));
    end
`ifdef COVER
    always_ff @(posedge clk) if (aresetn) begin
        cp_ow_h2: cover(x_hq[0] && x_hq[1] && x_hq[2] && (r_oh[0] >= 8'd12));
        cp_ow_vw: cover((w_vs == 3'd4) && x_wq_v[0] && x_wq_pass[0]);
    end
    // the read slot's walk sent back to wait on the victim entry, then
    // again in the same walk: the entry was freed, the slot woken, and
    // another lookup's verdict took the entry first
    logic [2:0] r_rsvw;
    always_ff @(posedge clk)
        if (!aresetn || (x_rs_st == 2'd0)) r_rsvw <= '0;
        else if (x_lk_c && (x_lk_kind == 2'd2) && x_why_vic && (r_rsvw != 3'd7)) r_rsvw <= r_rsvw + 3'd1;
    always_ff @(posedge clk) if (aresetn) begin
        cp_ow_rsvic1: cover(r_rsvw >= 3'd1);
        cp_ow_rsvic2: cover(r_rsvw >= 3'd2);
    end
`endif
`endif
`ifdef BOUND_CLAIM
    // basalt ISSUE-001, the claim: a write sent back to WAIT on anything but
    // another write slot holds a claim (x_wp) from that verdict to its next
    // one. While it holds it, no read lookup allocates a way in its set --
    // the mechanism cp_ws_relost shows for unclaimed waits cannot re-block a
    // claimed write. Also: a claimed write that is a candidate wins the pick
    // (G1), and the claim is held only in W_LOOK after a WAIT, or in
    // W_WALK after a WAIT that names a victim entry (the walking claim,
    // b0580ca47: victim entries only, so the set rule is W_LOOK's). While
    // any claim is held no read verdict takes a victim entry, and while a
    // walking write holds one no younger write slot's verdict does.
    // age from the oldest (h_wb), for the write-verdict half of ab_claim_vic
    function automatic [2:0] f_cl_age(input logic [FWW-1:0] q);
        if (q >= h_wb) f_cl_age = 3'(q) - 3'(h_wb);
        else           f_cl_age = 3'(q) + 3'(FWS) - 3'(h_wb);
    endfunction
    logic w_claim_set_bad, w_claim_st_bad, w_claim_vic_bad;
    always_comb begin
        w_claim_set_bad = 1'b0; w_claim_st_bad = 1'b0; w_claim_vic_bad = 1'b0;
        for (int q = 0; q < FWS; q++) begin
            if (x_wp[q] && (x_ws_st[q] == 3'd1) && (x_act == 4'd3) && (x_lk_kind == 2'd0)
                && (x_lk_line[3:0] == x_ws_lo[q][3:0])) w_claim_set_bad = 1'b1;
            if (x_wp[q] && !((x_ws_st[q] == 3'd1)
                             || ((x_ws_st[q] == 3'd2) && x_ws_wt[q] && x_ws_wv[q][2])))
                w_claim_st_bad = 1'b1;
            if (x_wp[q] && (x_ws_st[q] == 3'd2) && (x_lk_kind == 2'd0)
                && (x_rsv_valid || (x_act == 4'd5))) w_claim_vic_bad = 1'b1;
            // nor a younger write slot's verdict (a dirty-victim ALLOC or a
            // walk's dirty line)
            if (x_wp[q] && (x_ws_st[q] == 3'd2) && (x_lk_kind == 2'd1) && x_rsv_valid
                && (f_cl_age(x_lk_ws) > f_cl_age(FWW'(q)))) w_claim_vic_bad = 1'b1;
        end
    end
    always_ff @(posedge clk) if (aresetn) begin
        ab_claim_set: assert(!w_claim_set_bad);
        ab_claim_st:  assert(!w_claim_st_bad);
        ab_claim_vic: assert(!w_claim_vic_bad);
    end
`endif
`ifdef COVER
    // a write that was told to wait loses the next lookup race: a read
    // allocates a way in the write's set between two WAIT verdicts of the
    // same write (the mechanism by which reads could re-block it)
    logic [FWS-1:0] r_cw1, r_cra;
    wire w_ws_wait_v = (x_act == 4'd1) && (x_lk_kind == 2'd1);
    always_ff @(posedge clk)
        for (int q = 0; q < FWS; q++)
            if (!aresetn || (x_ws_st[q] != 3'd1)) begin r_cw1[q] <= 1'b0; r_cra[q] <= 1'b0; end
            else begin
                if (w_ws_wait_v && (x_lk_ws == FWW'(q))) r_cw1[q] <= 1'b1;
                if (r_cw1[q] && (x_act == 4'd3) && (x_lk_kind == 2'd0)
                    && (x_lk_line[3:0] == r_uw_addr[q][9:6])) r_cra[q] <= 1'b1;
            end
    always_ff @(posedge clk) if (aresetn) begin
        cp_ws_relost: cover(w_ws_wait_v && r_cra[x_lk_ws]);
        // the stage lemmas' bounds are approached (each a cycle short of a
        // tightened bound, or the bound itself)
        cp_lb_max:   cover(w_ow && (w_ost == 3'd6) && (w_stc == 9'(LB_N)));
        cp_li_near:  cover(w_ow && (w_ost == 3'd4) && (w_stc >= 9'(LI_N - 2)));
        cp_lm_gap:   cover((w_ms == 2'd2) && (w_mgap == 8'(LM_G)));
        cp_lm3_near: cover((w_ms == 2'd3) && (w_mt >= 8'(LM3_N - 2)));
        cp_b_near: cover(s_b_hs && (r_bage[h_wb] >= PHW'(NB_W - 2)));
        cp_b_lat:  cover(s_b_hs && (r_bage[h_wb] >= PHW'(`COVER_LAT)));
    end
`endif
`endif

    // ==================================================================
    // covers
    // ==================================================================
`ifdef COVER
    // an ALLOC verdict of a lookup that speculated, a cycle ago
    logic r_sp_alloc_d, r_sp_sm_d;
    always_ff @(posedge clk) begin
        r_sp_alloc_d <= aresetn && x_lk_sp && (x_lk_kind == 2'd0) && (x_act == 4'd3);
        r_sp_sm_d    <= x_lk_sm;
    end
    logic w_ws_all;
    always_comb begin
        w_ws_all = 1'b1;
        for (int q = 0; q < FWS; q++) if (x_ws_st[q] == 3'd0) w_ws_all = 1'b0;
    end
    // act_t: A_NONE 0, A_WAIT 1, A_HIT 2, A_ALLOC 3, A_PASS 4, A_TAKE_EP 5,
    //        A_WALK_CLEAN 6, A_WALK_DIRTY 7, A_WALK_NEXT 8
    always_ff @(posedge clk) if (aresetn) begin
        cp_init:       cover(x_init_done);
`ifdef BASALT_FSPEC
        // speculation (basalt TASK-006): an MSHR reserved at a pick, a read
        // adopted by its verdict (reserved -> owner), one dropped, and a
        // dropped read's beat taken, and an adoption with a victim job (its
        // early burst is skipped: taken and discarded; the AR reissues)
        cp_sp_res:     cover(x_m_sp != 2'b00);
        cp_sp_adopt:   cover(r_sp_alloc_d && x_m_own[r_sp_sm_d]);
        cp_sp_drop:    cover(x_m_drop != 2'b00);
        cp_sp_dbeat:   cover(x_f_rvalid && x_f_rready && (x_f_rid < 2'd2) && x_m_drop[x_f_rid[0]]);
        cp_sp_skip:    cover(x_m_skip != 2'b00);
`endif
        cp_rt_hit:     cover(x_act == 4'd2 && x_lk_kind == 2'd0);
        cp_rt_alloc:   cover(x_act == 4'd3 && x_lk_kind == 2'd0);
        cp_ws_alloc:   cover(x_act == 4'd3 && x_lk_kind == 2'd1);
        cp_ws_hit:     cover(x_act == 4'd2 && x_lk_kind == 2'd1);
        cp_rt_pass:    cover(x_act == 4'd4 && x_lk_kind == 2'd0);
        cp_ws_pass:    cover(x_act == 4'd4 && x_lk_kind == 2'd1);
        // two write slots hold a write (ISSUE-005); every slot does, and the
        // oldest pointer wraps past the last slot (TASK-003)
        cp_ws_two:     cover((x_ws_st[0] != 3'd0) && (x_ws_st[1] != 3'd0));
        cp_ws_all:     cover(w_ws_all);
        cp_ws_wrap:    cover(s_b_hs && (h_wb == FWW'(FWS - 1)));
        // TASK-004: an allocating write's beat goes into its victim's way
        // while the victim is still being copied out
        cp_wr_follow:  cover(x_gnt_ws && x_vic_busy && !x_vic_copied && x_da_way[x_vic_way]
                             && (x_vic_set == x_da_addr[6:3]));
        cp_take_ep:    cover(x_act == 4'd5);
        cp_wait:       cover(x_act == 4'd1);
        cp_walk_clean: cover(x_act == 4'd6);
        cp_walk_dirty: cover(x_act == 4'd7);
        cp_walk_next:  cover(x_act == 4'd8);
        cp_b:          cover(s_b_hs);
        cp_m_b:        cover(m_b_hs);
        cp_vpend:      cover(g_vpend);
        cp_rt_full:    cover(x_rt_vld == 3'b111);
        cp_long_pass_hold: cover(r_lstall == 6'd9);
        cp_fallback:   cover(x_fallback);
        cp_ovt_max:    cover(r_ovt[0] == 4'(OVT_MAX) || r_ovt[1] == 4'(OVT_MAX) || r_ovt[2] == 4'(OVT_MAX));
        cp_dev_a:      cover(m_ar_hs && (m_arid == 2'd2) && f_touch_a(m_araddr, m_arlen, m_arsize, m_arburst));
        cp_fill_stall: cover(r_fstall == 5'd2);
        cp_fill_err:   cover(m_r_hs && (m_rid < 2'd2) && (m_rresp == 2'b10));
        cp_vict_err:   cover(m_b_hs && (m_bid == 2'd0) && (m_bresp == 2'b10));
    end
`endif
`ifdef INIT_TASK
    // the reset sweep leaves every tag entry invalid when the controller
    // first looks up (the warm-start tasks begin from that state). The tag
    // write is registered (basalt ISSUE-004), so the last set's write lands
    // the cycle after r_init_done rises, and that cycle takes no pick: the
    // first lookup is the cycle after the rise, which is where this checks.
    logic w_init_bad;
    always_comb begin
        w_init_bad = 1'b0;
        for (int st = 0; st < 16; st++)
            if (x_tag0[st][23] || x_tag1[st][23]) w_init_bad = 1'b1;
    end
    logic r_init_rose = 1'b0;
    always_ff @(posedge clk)
        r_init_rose <= aresetn && x_init_done && f_past_valid && !$past(x_init_done);
    always_ff @(posedge clk) if (aresetn && r_init_rose)
        ap_init_invalid: assert(!w_init_bad);
    always_ff @(posedge clk) if (aresetn) cp_init_rise: cover(x_init_done && !$past(x_init_done));
`endif
endmodule

// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// formal_basalt_top -- formal harness for basalt_top (basalt TASK-001 step 4;
// MAS 5.2). Properties live here, never in the RTL.
//
// Geometry (pinned in the flat by the Makefile): SETS 16, WAYS 2,
// MSHR_COUNT 2, VICTIM_DEPTH 1, RD_INFLIGHT 3, SLOT_PICK_T 2, AXI_ID_WIDTH 2,
// USE_MONITOR 0. 64-bit bus, 64-byte lines, eight beats per line.
//
// Data model: one symbolic tracked BYTE address A (anyconst) and three
// one-byte shadows of it:
//   mem_a  -- memory's byte at A. Starts at an anyconst value; a memory W
//             beat that strobes A overwrites it.
//   up_a   -- what an upstream read of A must return: memory's initial byte
//             at start (the cache starts empty), the strobed byte of each
//             upstream write to A once its BRESP is OKAY. An upstream write
//             to A that ends in an error makes up_a unknown (up_x) until the
//             next OKAY write that strobes A.
// A read beat of A is checked only if no upstream write to A's lines was in
// flight at any point between the read's AR and the beat (AXI does not order
// a read against a write it overlaps).
//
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
//     beat; no EXOKAY; A's byte returned from mem_a whenever no memory write
//     of A's line is in flight; ready signals free.
//
// Tasks (basalt_top.sby): prove (BMC), cover.
// ----------------------------------------------------------------------------

module formal_basalt_top (
    input logic clk
);
    localparam int IW = 2;
    localparam int AW = 32;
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
    (* anyconst *) logic [7:0]    mem_a0;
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
    logic       x_lk_b;
    logic [1:0] x_lk_kind;
    logic       x_lk_ws;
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
    logic [25:0] x_m_line [2];
    logic [3:0] x_m_set [2];
    logic       x_m_way [2];
    logic       x_vic_busy, x_vic_copied;
    logic [25:0] x_vic_line;
    logic [3:0] x_vic_set;
    logic       x_vic_way;
    logic [2:0] x_ws_st [2];
    logic [25:0] x_ws_lo [2];
    logic [25:0] x_ws_hi [2];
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
`ifdef INIT_TASK
    logic [23:0] x_tag0 [16], x_tag1 [16];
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
        .mon_cfg_addr_win_high('0),
        .cnt_clear(1'b0),
        .cnt_rd_hit(), .cnt_rd_miss(), .cnt_wr_alloc(), .cnt_wr_hit(), .cnt_wr_merge(),
        .cnt_pass_rd(), .cnt_pass_wr(), .cnt_evict_dev(), .cnt_mem_rd(), .cnt_mem_wr(),
        .cnt_mshr_full(), .cnt_vict_full(), .cnt_repl_fallback(), .cnt_vict_err(x_cnt_vict_err),
        .cnt_mshr_occ_sum(), .cnt_mshr_occ_max(),
        .\u_ctrl.w_act (x_act),
        .\u_ctrl.r_lk_b (x_lk_b),
        .\u_ctrl.r_lk_kind (x_lk_kind), .\u_ctrl.r_lk_ws (x_lk_ws),
        .\u_ctrl.r_init_done (x_init_done),
        .tg_wr_mask(x_tg_mask), .tg_wr_set(x_tg_set), .tg_wr_valid(x_tg_valid),
        .tg_wr_dirty(x_tg_dirty), .tg_wr_tag(x_tg_tag),
        .da_wr_en(x_da_en), .da_wr_way_onehot(x_da_way), .da_wr_addr(x_da_addr),
        .hq(x_hq),
        .\u_rtab.r_hset[0] (x_hset[0]), .\u_rtab.r_hset[1] (x_hset[1]), .\u_rtab.r_hset[2] (x_hset[2]),
        .\u_rtab.r_hway[0] (x_hway[0]), .\u_rtab.r_hway[1] (x_hway[1]), .\u_rtab.r_hway[2] (x_hway[2]),
        .\u_ctrl.r_m_busy (x_m_busy), .\u_ctrl.r_m_vh (x_m_vh), .\u_ctrl.r_m_ar (x_m_ar),
        .\u_ctrl.r_m_line[0] (x_m_line[0]), .\u_ctrl.r_m_line[1] (x_m_line[1]),
        .\u_ctrl.r_m_set[0] (x_m_set[0]), .\u_ctrl.r_m_set[1] (x_m_set[1]),
        .\u_ctrl.r_m_way[0] (x_m_way[0]), .\u_ctrl.r_m_way[1] (x_m_way[1]),
        .vic_busy(x_vic_busy), .vic_copied(x_vic_copied),
        .\u_victim.r_line[0] (x_vic_line), .\u_victim.r_set[0] (x_vic_set),
        .\u_victim.r_way[0] (x_vic_way),
        .\u_ctrl.r_ws_st[0] (x_ws_st[0]), .\u_ctrl.r_ws_st[1] (x_ws_st[1]),
        .\u_ctrl.r_ws_lo[0] (x_ws_lo[0]), .\u_ctrl.r_ws_lo[1] (x_ws_lo[1]),
        .\u_ctrl.r_ws_hi[0] (x_ws_hi[0]), .\u_ctrl.r_ws_hi[1] (x_ws_hi[1]),
        .\u_ctrl.r_rs_st (x_rs_st), .\u_ctrl.r_rs_lo (x_rs_lo), .\u_ctrl.r_rs_hi (x_rs_hi),
        .\u_ctrl.w_gnt_ws (x_gnt_ws), .\u_ctrl.r_lk_line (x_lk_line),
        .f_rvalid(x_f_rvalid), .f_rready(x_f_rready), .f_rid(x_f_rid), .f_rlast(x_f_rlast),
        .\u_ctrl.w_pick (x_pick), .\u_ctrl.w_pick_kind (x_pick_kind), .\u_ctrl.w_rt_e (x_rt_e),
        .elig(x_elig), .\u_rtab.r_vld (x_rt_vld), .ev_fallback(x_fallback),
        .rsv_valid(x_rsv_valid), .rsv_line(x_rsv_line)
`ifdef INIT_TASK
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

`ifdef T1_NARROW
    // p_t1_deep: a narrower environment for a deeper data proof -- one
    // upstream ID, full-width beats, cacheable write-back attributes, no
    // error responses (the full-environment p_t1 keeps all of these)
    always_comb begin
        if (s_arvalid) assume((s_arid == '0) && (s_arsize == 3'd3) && (s_arburst != 2'd0)
                              && (s_arcache == 4'b1111));
        if (s_awvalid) assume((s_awid == '0) && (s_awsize == 3'd3) && (s_awburst != 2'd0)
                              && (s_awcache == 4'b1111));
        if (m_rvalid) assume(m_rresp == 2'b00);
        if (m_bvalid) assume(m_bresp == 2'b00);
    end
`endif

    // the accepted writes: basalt takes two at a time (ISSUE-005; two write
    // slots), and AXI gives W in AW order; B is asserted in AW order
    // (ap_bid). h_wa / h_ww / h_wb: the tracker the next AW, the W beats and
    // the next B belong to, alternating.
    logic          h_wa, h_ww, h_wb;
    logic [1:0]    r_uw_open, r_uw_wdone, r_uw_a;
    logic [IW-1:0] r_uw_id    [2];
    logic [AW-1:0] r_uw_addr  [2];
    logic [7:0]    r_uw_len   [2];
    logic [7:0]    r_uw_k     [2];
    logic [2:0]    r_uw_size  [2];
    logic [1:0]    r_uw_burst [2];
    logic [1:0]    r_uw_pend;      // a W beat strobed A
    logic [7:0]    r_uw_byte  [2];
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
            r_uw_open <= '0; r_uw_wdone <= '0; r_uw_pend <= '0; r_uw_a <= '0;
            r_uw_k[0] <= '0; r_uw_k[1] <= '0;
            h_wa <= 1'b0; h_ww <= 1'b0; h_wb <= 1'b0;
        end else begin
            if (s_aw_hs) begin
                h_wa               <= !h_wa;
                r_uw_open[h_wa]    <= 1'b1;
                r_uw_wdone[h_wa]   <= 1'b0;
                r_uw_id[h_wa]      <= s_awid;
                r_uw_addr[h_wa]    <= s_awaddr;
                r_uw_len[h_wa]     <= s_awlen;
                r_uw_size[h_wa]    <= s_awsize;
                r_uw_burst[h_wa]   <= s_awburst;
                r_uw_k[h_wa]       <= '0;
                r_uw_pend[h_wa]    <= 1'b0;
                r_uw_a[h_wa]       <= f_touch_a(s_awaddr, s_awlen, s_awsize, s_awburst);
            end
            if (s_w_hs) begin
                r_uw_k[h_ww] <= r_uw_k[h_ww] + 8'd1;
                if (s_wlast) begin
                    r_uw_wdone[h_ww] <= 1'b1;
                    h_ww             <= !h_ww;
                end
                if (f_has(w_uw_beat, r_uw_size[h_ww]) && s_wstrb[A[2:0]]) begin
                    r_uw_pend[h_ww] <= 1'b1;
                    r_uw_byte[h_ww] <= s_wdata[8*A[2:0] +: 8];
                end
            end
            if (s_b_hs) begin
                r_uw_open[h_wb] <= 1'b0;
                h_wb            <= !h_wb;
            end
        end
    end

    // the upstream shadow of A (B in AW order, so the later write lands last)
    logic       r_up_x;
    logic [7:0] r_up_a;
    always_ff @(posedge clk) begin
        if (!aresetn) begin
            r_up_x <= 1'b0;
            r_up_a <= mem_a0;
        end else if (s_b_hs && r_uw_pend[h_wb]) begin
            r_up_x <= (s_bresp != 2'b00);
            r_up_a <= r_uw_byte[h_wb];
        end
    end
    // a write that may touch A's line is in flight (AW accepted .. B taken)
    wire w_up_wr_a = |(r_uw_open & r_uw_a);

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
    logic          r_tr_act, r_tr_void;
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
                r_tr_void  <= w_up_wr_a || s_aw_hs;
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
                if (s_aw_hs && f_touch_a(s_awaddr, s_awlen, s_awsize, s_awburst))
                    r_tr_void <= 1'b1;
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
    wire [AW-1:0] w_mr_beat = f_beat(r_mr_addr[m_rid], r_mr_len[m_rid], r_mr_size[m_rid],
                                     r_mr_burst[m_rid], r_mr_k[m_rid]);

    // write records per AWID (0: the victim entry; 1: the pass write)
    logic          r_mw_act [2], r_mw_wdone [2], r_mw_a [2];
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
    wire           w_mw_wr_a = (r_mw_act[0] && r_mw_a[0]) || (r_mw_act[1] && r_mw_a[1]);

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
                r_mw_a[m_awid[0]]     <= f_touch_a(m_awaddr, m_awlen, m_awsize, m_awburst);
                if (n == 2'd0) r_wq[0] <= m_awid[0];
                else           r_wq[1] <= m_awid[0];
                n = n + 2'd1;
            end
            if (m_b_hs) r_mw_act[m_bid[0]] <= 1'b0;
            r_wq_n <= n;
        end
    end

    // memory's byte at A
    logic [7:0] r_mem_a;
    always_ff @(posedge clk) begin
        if (!aresetn)
            r_mem_a <= mem_a0;
        else if (m_w_hs && f_has_lane(w_mw_beat, r_mw_size[w_wq_h], A[2:0])
                 && (w_mw_beat[AW-1:3] == A[AW-1:3]) && m_wstrb[A[2:0]])
            r_mem_a <= m_wdata[8*A[2:0] +: 8];
    end

    always_comb begin
        if (!aresetn) assume(!m_rvalid && !m_bvalid);
        if (m_rvalid) begin
            assume(m_rid <= IW'(2) && r_mr_act[m_rid]);
            assume(m_rlast == (r_mr_k[m_rid] == r_mr_len[m_rid]));
            assume(m_rresp != 2'b01);
            if (f_has(w_mr_beat, r_mr_size[m_rid]) && !w_mw_wr_a)
                assume(m_rdata[8*A[2:0] +: 8] == r_mem_a);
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
    logic [1:0] w_wsq_own, w_own_wsq;
    always_comb
        for (int q = 0; q < 2; q++) begin
            w_wsq_own[q] = (x_ws_st[q] == 3'd2) || (x_ws_st[q] == 3'd3)
                        || (x_ws_st[q] == 3'd4) || (x_ws_st[q] == 3'd5);
            w_own_wsq[q] = w_wsq_own[q] && (x_ws_lo[q] <= LA) && (LA <= x_ws_hi[q]);
        end
    wire w_rs_own = (x_rs_st != 2'd0);
    wire w_own_m0 = x_m_busy[0] && (x_m_line[0] == LA);
    wire w_own_m1 = x_m_busy[1] && (x_m_line[1] == LA);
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
        // two writes at most (ap_one_write keeps its name): AW is taken
        // only into a free tracker; B answers the oldest, in AW order
        if (s_awready) ap_one_write: assert(!r_uw_open[h_wa]);
        if (s_bvalid) begin
            ap_b_after_w: assert(r_uw_open[h_wb] && r_uw_wdone[h_wb]);
            ap_bid:       assert(s_bid == r_uw_id[h_wb]);
        end
        if (s_rvalid) ap_rid_out: assert(r_ur_out[s_rid] != 3'd0);
        ap_no_exokay: assert(!(s_rvalid && s_rresp == 2'b01) && !(s_bvalid && s_bresp == 2'b01));
        // T1: a read beat of A returns the last OKAY write's byte
        if (w_tr_mine && f_has(w_tr_beat, r_tr_size) && !r_tr_void && !r_up_x
            && (s_rresp == 2'b00))
            ap_t1_read: assert(s_rdata[8*A[2:0] +: 8] == r_up_a);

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
        // the two write slots never both own A's line (ISSUE-005)
        ap_t5_ww:   assert(!(w_own_wsq[0] && w_own_wsq[1]));
        if ((x_act == 4'd3) && (x_lk_line == LA))
            ap_t5_alloc: assert(!w_own_m0 && !w_own_m1 && !w_own_v && !w_own_rs
                                && !(w_own_wsq[0] && !((x_lk_kind == 2'd1) && !x_lk_ws))
                                && !(w_own_wsq[1] && !((x_lk_kind == 2'd1) &&  x_lk_ws)));
        // T2: a dirty copy of A's line that leaves the array is held by the
        // victim entry until its memory write is answered. The eviction's tag
        // write is registered (basalt ISSUE-004) and lands the cycle after
        // its verdict, which is where the victim entry was reserved.
        if (g_vpend) ap_t2_dirty: assert(w_own_v);
        if (|w_evict_dirty) ap_t2_rsv: assert(r_rsv_a);
        // a drain answered with an error is counted once (VICT_ERR), an
        // OKAY drain never; the count trails the port by the B skid
        ap_vict_err: assert((x_cnt_vict_err <= r_verr) && (r_verr - x_cnt_vict_err <= 32'd2));
        // a Device / pass access touching A's line reaches memory only when
        // no copy of the line is held anywhere
        if ((m_ar_hs && (m_arid == 2'd2) && f_touch_a(m_araddr, m_arlen, m_arsize, m_arburst))
            || (m_aw_hs && (m_awid == 2'd1) && f_touch_a(m_awaddr, m_awlen, m_awsize, m_awburst)))
            ap_dev_endpoint: assert((g_held == 2'b00) && !w_own_m0 && !w_own_m1 && !w_own_v);
        // the fence: no array write to {set, way} while a hit job naming it
        // has not finished reading
        ap_fence: assert(!w_fence_bad);
        // a fill never writes a way whose victim has not been copied out
        if (x_da_en && !x_gnt_ws && x_vic_busy && !x_vic_copied
            && (x_vic_set == x_da_addr[6:3]))
            ap_fill_after_vic: assert(!x_da_way[x_vic_way]);
        if (m_ar_hs && (m_arid < 2'd2) && x_m_vh[m_arid[0]])
            ap_fill_ar_after_vic: assert(!x_vic_busy || x_vic_copied);
        // memory R: behind the house R skid, a fill beat waits only on the
        // write slot's array write; at the port (the skid's ready lags its
        // drain by a cycle) a fill beat waits at most FILL_BEATS cycles,
        // except behind a pass read longer than 8 beats (the v1 limit)
        if (x_f_rvalid && (x_f_rid < 2'd2) && !x_f_rready) ap_mem_r_why: assert(x_gnt_ws);
        ap_mem_r_free: assert(r_fstall <= 5'd8);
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

    // ==================================================================
    // covers
    // ==================================================================
`ifdef COVER
    // act_t: A_NONE 0, A_WAIT 1, A_HIT 2, A_ALLOC 3, A_PASS 4, A_TAKE_EP 5,
    //        A_WALK_CLEAN 6, A_WALK_DIRTY 7, A_WALK_NEXT 8
    always_ff @(posedge clk) if (aresetn) begin
        cp_init:       cover(x_init_done);
        cp_rt_hit:     cover(x_act == 4'd2 && x_lk_kind == 2'd0);
        cp_rt_alloc:   cover(x_act == 4'd3 && x_lk_kind == 2'd0);
        cp_ws_alloc:   cover(x_act == 4'd3 && x_lk_kind == 2'd1);
        cp_ws_hit:     cover(x_act == 4'd2 && x_lk_kind == 2'd1);
        cp_rt_pass:    cover(x_act == 4'd4 && x_lk_kind == 2'd0);
        cp_ws_pass:    cover(x_act == 4'd4 && x_lk_kind == 2'd1);
        // both write slots hold a write (ISSUE-005)
        cp_ws_two:     cover((x_ws_st[0] != 3'd0) && (x_ws_st[1] != 3'd0));
        cp_take_ep:    cover(x_act == 4'd5);
        cp_wait:       cover(x_act == 4'd1);
        cp_walk_clean: cover(x_act == 4'd6);
        cp_walk_dirty: cover(x_act == 4'd7);
        cp_walk_next:  cover(x_act == 4'd8);
        cp_t1_beat:    cover(w_tr_mine && f_has(w_tr_beat, r_tr_size) && !r_tr_void);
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

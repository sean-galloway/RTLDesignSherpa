// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for mc_agg_wr -- the write side of the aggregation CAM
// (memory-controllers MC-044, common-ip/docs/mc_agg_cam.md section 9.1).
// The properties live in agg_wr_props.svh, spliced into the block's flat.
//
// Environment: host AW that holds valid and payload until accepted (AxLEN
// <= 3); host W beats only for accepted AWs, in AW order, the right count
// with WLAST on the last, holding until accepted; host B ready free. The
// memory side takes AW and W with free readies and answers one B per
// downstream AW (its id, in AW order) once that AW's W has ended. AGG.enable /
// age / idle free constants (age <= 6); backlog free; downstream AW ready held
// high under F_LIVE. 2 entries, 2-bit id, 2 beats per burst, 16-bit data,
// 8-bit address.
`timescale 1ns / 1ps
module formal_agg_wr #(
    parameter bit F_LIVE = 1'b0
) (
    input logic aclk
);
    localparam int IW = 2, AW = 8, DW = 16, SW = 2, BEATS = 2, QD = 4;
    (* anyseq *)   logic          f_awv, f_wv, f_bl, f_awr, f_wr, f_bv, f_br;
    (* anyseq *)   logic [IW-1:0] f_id;
    (* anyseq *)   logic [AW-1:0] f_addr;
    (* anyseq *)   logic [7:0]    f_len;
    (* anyseq *)   logic [2:0]    f_size;
    (* anyseq *)   logic [DW-1:0] f_wdata;
    (* anyseq *)   logic [SW-1:0] f_wstrb;
    (* anyconst *) logic          c_en;
    (* anyconst *) logic [5:0]    c_age;
    (* anyconst *) logic [3:0]    c_idle;

    logic aresetn = 1'b0;
    always @(posedge aclk) aresetn <= 1'b1;

    always_comb assume (c_age <= 6);
    always_comb assume (f_len <= 3);
    if (F_LIVE) begin : g_live
        always_comb assume (f_awr);
    end

    logic          s_awready, s_wready, s_bvalid, m_awvalid, m_wvalid, m_wlast, m_bready;
    logic [IW-1:0] s_bid, m_awid;
    logic [AW-1:0] m_awaddr;
    logic [7:0]    m_awlen;

    // ---- host AW: holds until taken ----
    logic          p_awv, p_awr;
    logic [IW-1:0] p_id; logic [AW-1:0] p_addr; logic [7:0] p_len; logic [2:0] p_size;
    always @(posedge aclk) begin
        p_awv <= aresetn && f_awv; p_awr <= s_awready;
        p_id <= f_id; p_addr <= f_addr; p_len <= f_len; p_size <= f_size;
    end
    always @(posedge aclk)
        if (aresetn && p_awv && !p_awr)
            assume (f_awv && f_id == p_id && f_addr == p_addr && f_len == p_len && f_size == p_size);

    // ---- host W: one beat count per accepted AW, in order ----
    logic [2:0] q_cnt [QD];
    logic [2:0] q_n, q_beat;
    wire        w_aw_hs = aresetn && f_awv && s_awready;
    wire        w_w_hs  = aresetn && w_valid_in && s_wready;
    wire [2:0]  w_nb    = (f_size == 3'd1) ? 3'(f_len) + 3'd1 : 3'd1;   // full width = 2 bytes
    wire        w_valid_in = f_wv && (q_n != 0);
    wire        w_wlast    = (q_beat == q_cnt[0] - 3'd1);
    always_comb assume (q_n < QD || !f_awv);
    always @(posedge aclk) begin
        if (!aresetn) begin q_n <= 0; q_beat <= 0; end
        else begin
            if (w_w_hs) q_beat <= w_wlast ? 3'd0 : q_beat + 3'd1;
            if (w_w_hs && w_wlast) begin
                for (int i = 0; i < QD - 1; i++) q_cnt[i] <= q_cnt[i + 1];
                if (w_aw_hs) q_cnt[q_n - 1] <= w_nb;
                q_n <= q_n + (w_aw_hs ? 3'd0 : -3'd1);
            end else if (w_aw_hs) begin
                q_cnt[q_n] <= w_nb;
                q_n <= q_n + 3'd1;
            end
        end
    end
    logic p_wv, p_wr; logic [DW-1:0] p_wd; logic [SW-1:0] p_ws;
    always @(posedge aclk) begin
        p_wv <= aresetn && w_valid_in; p_wr <= s_wready; p_wd <= f_wdata; p_ws <= f_wstrb;
    end
    always @(posedge aclk)
        if (aresetn && p_wv && !p_wr) assume (f_wv && f_wdata == p_wd && f_wstrb == p_ws);

    // ---- memory side: B per downstream AW after its W ended, in AW order ----
    logic [IW-1:0] b_id [QD];
    logic [2:0]    b_n, b_done;         // AWs taken, of which W ended
    wire m_aw_hs = aresetn && m_awvalid && f_awr;
    wire m_w_end = aresetn && m_wvalid && f_wr && m_wlast;
    wire m_bv    = f_bv && (b_done != 0);
    wire m_b_hs  = m_bv && m_bready;
    always_comb assume (b_n < QD || !m_awvalid);
    always @(posedge aclk) begin
        if (!aresetn) begin b_n <= 0; b_done <= 0; end
        else begin
            if (m_b_hs) for (int i = 0; i < QD - 1; i++) b_id[i] <= b_id[i + 1];
            if (m_aw_hs) b_id[b_n - (m_b_hs ? 3'd1 : 3'd0)] <= m_awid;
            b_n    <= b_n + (m_aw_hs ? 3'd1 : 3'd0) - (m_b_hs ? 3'd1 : 3'd0);
            b_done <= b_done + (m_w_end ? 3'd1 : 3'd0) - (m_b_hs ? 3'd1 : 3'd0);
        end
    end
    logic p_bv, p_bry;
    always @(posedge aclk) begin p_bv <= m_bv; p_bry <= m_bready; end
    always @(posedge aclk) if (aresetn && p_bv && !p_bry) assume (f_bv);

    mc_agg_wr #(
        .NUM_ENTRIES(2), .AXI_ID_WIDTH(IW), .AXI_ADDR_WIDTH(AW), .AXI_DATA_WIDTH(DW),
        .AXI_USER_WIDTH(1), .AXI_BEATS_PER_BURST(BEATS), .BQ_DEPTH(QD), .WQ_DEPTH(QD)
    ) dut (
        .aclk(aclk), .aresetn(aresetn),
        .cfg_enable_i(c_en), .cfg_age_i(c_age), .backlog_i(f_bl), .cfg_idle_i(c_idle),
        .s_axi_awid(f_id), .s_axi_awaddr(f_addr), .s_axi_awlen(f_len), .s_axi_awsize(f_size),
        .s_axi_awburst(2'b01), .s_axi_awlock(1'b0), .s_axi_awcache(4'd0), .s_axi_awprot(3'd0),
        .s_axi_awqos(4'd0), .s_axi_awregion(4'd0), .s_axi_awuser(1'b0),
        .s_axi_awvalid(aresetn && f_awv), .s_axi_awready(s_awready),
        .s_axi_wdata(f_wdata), .s_axi_wstrb(f_wstrb), .s_axi_wlast(w_wlast), .s_axi_wuser(1'b0),
        .s_axi_wvalid(aresetn && w_valid_in), .s_axi_wready(s_wready),
        .s_axi_bid(s_bid), .s_axi_bresp(), .s_axi_buser(), .s_axi_bvalid(s_bvalid),
        .s_axi_bready(f_br),
        .m_axi_awid(m_awid), .m_axi_awaddr(m_awaddr), .m_axi_awlen(m_awlen), .m_axi_awsize(),
        .m_axi_awburst(), .m_axi_awlock(), .m_axi_awcache(), .m_axi_awprot(), .m_axi_awqos(),
        .m_axi_awregion(), .m_axi_awuser(), .m_axi_awvalid(m_awvalid), .m_axi_awready(f_awr),
        .m_axi_wdata(), .m_axi_wstrb(), .m_axi_wlast(m_wlast), .m_axi_wuser(),
        .m_axi_wvalid(m_wvalid), .m_axi_wready(f_wr),
        .m_axi_bid(b_id[0]), .m_axi_bresp(2'b00), .m_axi_buser(1'b0), .m_axi_bvalid(m_bv),
        .m_axi_bready(m_bready),
        .dbg_merge_o(), .busy_o()
    );

    // downstream AW holds, unchanged, until taken
    logic q_v, q_r; logic [IW-1:0] q_id; logic [AW-1:0] q_addr; logic [7:0] q_len;
    always @(posedge aclk) begin
        q_v <= aresetn && m_awvalid; q_r <= f_awr; q_id <= m_awid; q_addr <= m_awaddr; q_len <= m_awlen;
    end
    always @(posedge aclk)
        if (aresetn && q_v && !q_r)
            a_hold: assert (m_awvalid && m_awid == q_id && m_awaddr == q_addr && m_awlen == q_len);

    always @(posedge aclk) if (aresetn) c_b: cover (s_bvalid && f_br);
endmodule

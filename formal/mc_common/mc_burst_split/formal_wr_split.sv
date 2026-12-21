// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// The old path's write front end, mc_wr_splitter -> mc_wr_intake, end to end
// (memory-controllers BUG-010; built by granite and gabbro).
//
// WHAT IS PROVED, against the host bursts themselves (four free descriptors,
// used round robin; W may run ahead of its AW, every ready is free):
//   * the store gets exactly the DRAM bursts the host burst touches, in order,
//     each at its burst-aligned address, with the host's id, agg set when
//     there is more than one, last on the final one, never err;
//   * each DRAM burst gets exactly AXI_BEATS_PER_BURST W beats with wlast on
//     the last: the host's data and strobes in their own beat, strobe 0 on
//     every beat the host did not send (in front of the start, past the end);
//   * a push or W beat, once valid, holds;
//   * no deadlock through the skip queue: once a host burst's own AW is
//     accepted its W beats flow whatever the push side does (a_wfree), and
//     with nothing stalling W moves within the AW backlog's drain (a_moves).
// The mapper is outside (it has its own unit): the address goes through the
// shared-mapper port and comes back as {row, col}, so the push is what is checked.
// NOT covered: the B channel.
`timescale 1ns / 1ps
module formal_wr_split #(
    parameter int BPB   = 2,     // AXI beats per DRAM burst
    parameter int WFIFO = 0      // mc_wr_intake WDATA_FIFO_DEPTH
) (
    input logic aclk,
    input logic aresetn
);
    localparam int AW = 8;       // 2-byte beats
    localparam int BO = $clog2(BPB);
    // sized masks: yosys reads ~7'(x) as (~7)'(x)
    localparam [6:0] M7 = BPB - 1;      // beat-in-burst bits of a beat address
    localparam [6:0] N7 = ~M7;
    localparam [5:0] M6 = BPB - 1;
    (* anyconst *) reg [4*AW-1:0] K_A;     // start addresses, any alignment
    (* anyconst *) reg [15:0]     K_L;     // AxLEN, 4 bits each
    (* anyconst *) reg [3:0]      K_ID;
    (* anyconst *) reg [1:0]      K_STB;
    (* anyseq *) reg f_awgo, f_wgo, f_prdy, f_wrdy;

    initial assume (!aresetn);
    reg r_past = 1'b0;
    always @(posedge aclk) r_past <= 1'b1;
    always @(*) if (r_past) assume (aresetn);
    // up to two whole DRAM bursts plus a beat: three sub-commands
    always @(*) begin
        assume (K_L[3:0] <= 4'(2*BPB)); assume (K_L[7:4]   <= 4'(2*BPB));
        assume (K_L[11:8] <= 4'(2*BPB)); assume (K_L[15:12] <= 4'(2*BPB));
    end
    function automatic [1:0] f_stb(input [3:0] b);
        f_stb = b[1:0] ^ K_STB;
    endfunction

    // ---- host -------------------------------------------------------------
    reg [1:0] r_ak, r_wk; reg [3:0] r_wb; reg r_av, r_wv;
    wire h_awv = r_av || f_awgo, h_wv = r_wv || f_wgo, h_awr, h_wr;
    wire [3:0] h_wl = K_L[4*r_wk +: 4];
    always @(posedge aclk)
        if (!aresetn) begin r_ak <= 0; r_wk <= 0; r_wb <= 0; r_av <= 0; r_wv <= 0; end
        else begin
            r_av <= h_awv && !h_awr; r_wv <= h_wv && !h_wr;
            if (h_awv && h_awr) r_ak <= r_ak + 2'd1;
            if (h_wv && h_wr) begin
                r_wb <= (r_wb == h_wl) ? 4'd0 : r_wb + 4'd1;
                if (r_wb == h_wl) r_wk <= r_wk + 2'd1;
            end
        end

    // ---- DUT --------------------------------------------------------------
    wire s_id, s_awv, s_awr, s_agg, s_lst, s_wl, s_wv, s_wr, s_lock, s_user, s_wuser;
    wire [AW-1:0] s_a; wire [7:0] s_len; wire [2:0] s_size, s_prot; wire [1:0] s_burst;
    wire [3:0] s_cache, s_qos, s_region; wire [15:0] s_d; wire [1:0] s_stb;
    mc_wr_splitter #(
        .AXI_ID_WIDTH(1), .AXI_ADDR_WIDTH(AW), .AXI_DATA_WIDTH(16), .AXI_BEATS_PER_BURST(BPB)
    ) u_split (
        .aclk(aclk), .aresetn(aresetn),
        .fub_awid(K_ID[r_ak]), .fub_awaddr(K_A[AW*r_ak +: AW]), .fub_awlen({4'd0, K_L[4*r_ak +: 4]}),
        .fub_awsize(3'd1), .fub_awburst(2'b01), .fub_awlock(1'b0), .fub_awcache(4'd0), .fub_awprot(3'd0),
        .fub_awqos(4'd0), .fub_awregion(4'd0), .fub_awuser(1'b0), .fub_awvalid(h_awv), .fub_awready(h_awr),
        .fub_wdata({10'd0, r_wk, r_wb}), .fub_wstrb(f_stb(r_wb)), .fub_wlast(r_wb == h_wl),
        .fub_wuser(1'b0), .fub_wvalid(h_wv), .fub_wready(h_wr),
        .m_awid(s_id), .m_awaddr(s_a), .m_awlen(s_len), .m_awsize(s_size), .m_awburst(s_burst),
        .m_awlock(s_lock), .m_awcache(s_cache), .m_awprot(s_prot), .m_awqos(s_qos), .m_awregion(s_region),
        .m_awuser(s_user), .m_awvalid(s_awv), .m_awready(s_awr),
        .m_wdata(s_d), .m_wstrb(s_stb), .m_wlast(s_wl), .m_wuser(s_wuser), .m_wvalid(s_wv), .m_wready(s_wr),
        .m_aw_agg(s_agg), .m_aw_last(s_lst)
    );
    wire p_v, p_id, p_err, p_agg, p_last, d_v, d_last; wire [AW-1:0] p_a, m_a;
    wire [15:0] d_d; wire [1:0] d_s;
    mc_wr_intake #(
        .AXI_ID_WIDTH(1), .AXI_ADDR_WIDTH(AW), .AXI_DATA_WIDTH(16), .AXI_BEATS_PER_BURST(BPB),
        .NUM_BANKS(2), .ROW_WIDTH(4), .COL_WIDTH(4), .BYTE_OFFSET_WIDTH(1), .RAGGED_ASSERT(0),
        .WDATA_FIFO_DEPTH(WFIFO), .SKID_DEPTH_W(2), .HAS_ADDR_MAP(1'b0)
    ) u_intake (
        .aclk(aclk), .aresetn(aresetn), .bank_lsb_i(5'd0), .hash_en_i(1'b0), .hash_seed_i(8'd0),
        .s_axi_awid(s_id), .s_axi_awaddr(s_a), .s_axi_awlen(s_len), .s_axi_awsize(s_size),
        .s_axi_awburst(s_burst), .s_axi_awlock(s_lock), .s_axi_awcache(s_cache), .s_axi_awprot(s_prot),
        .s_axi_awqos(s_qos), .s_axi_awregion(s_region), .s_axi_awuser(s_user),
        .s_axi_awvalid(s_awv), .s_axi_awready(s_awr), .aw_agg_i(s_agg), .aw_last_i(s_lst),
        .s_axi_wdata(s_d), .s_axi_wstrb(s_stb), .s_axi_wlast(s_wl), .s_axi_wuser(s_wuser),
        .s_axi_wvalid(s_wv), .s_axi_wready(s_wr),
        .s_axi_bid(), .s_axi_bresp(), .s_axi_buser(), .s_axi_bvalid(), .s_axi_bready(1'b1),
        .aw_push_valid_o(p_v), .aw_push_ready_i(f_prdy), .aw_push_rank_o(), .aw_push_bank_o(),
        .aw_push_row_o(p_a[7:4]), .aw_push_col_o(p_a[3:0]), .aw_push_id_o(p_id), .aw_push_qos_o(), .aw_push_err_o(p_err),
        .aw_push_agg_o(p_agg), .aw_push_last_o(p_last),
        .wdata_valid_o(d_v), .wdata_ready_i(f_wrdy), .wdata_o(d_d), .wstrb_o(d_s), .wlast_o(d_last),
        .wr_done_valid_i(1'b0), .wr_done_ready_o(), .wr_done_id_i(1'b0), .wr_done_resp_i(2'b00),
        .busy_o(), .map_req_o(), .map_addr_o(m_a), .map_grant_i(1'b1),
        .map_rank_i(1'b0), .map_bank_i(1'b0), .map_row_i(m_a[7:4]), .map_col_i(m_a[3:0])
    );

    // ---- what each host burst must become ----------------------------------
    // c_: the next push; w_: the next W beat (its beat index over the padded burst)
    reg [1:0] c_k, w_k; reg [2:0] c_j; reg [5:0] w_p;
    wire [AW-1:0] ca = K_A[AW*c_k +: AW], wa = K_A[AW*w_k +: AW];
    wire [5:0] c_skip = 6'(ca[AW-1:1]) & M6, w_skip = 6'(wa[AW-1:1]) & M6;
    wire [5:0] c_end = c_skip + 6'(K_L[4*c_k +: 4]);      // the last host beat's index
    wire [5:0] w_end = w_skip + 6'(K_L[4*w_k +: 4]);
    wire [2:0] c_n1 = 3'(c_end >> BO), w_n1 = 3'(w_end >> BO);  // DRAM bursts - 1
    wire       w_host = (w_p >= w_skip) && (w_p <= w_end);
    wire [5:0] w_hb   = w_p - w_skip;
    wire       w_done = (w_p == 6'((6'(w_n1) + 6'd1) << BO) - 6'd1);
    always @(posedge aclk)
        if (!aresetn) begin c_k <= 0; c_j <= 0; w_k <= 0; w_p <= 0; end
        else begin
            if (p_v && f_prdy) begin
                c_j <= (c_j == c_n1) ? 3'd0 : c_j + 3'd1;
                if (c_j == c_n1) c_k <= c_k + 2'd1;
            end
            if (d_v && f_wrdy) begin
                w_p <= w_done ? 6'd0 : w_p + 6'd1;
                if (w_done) w_k <= w_k + 2'd1;
            end
        end
    // f_ahead: host bursts whose AW is in and whose W is not complete. While
    // one is owed, an offered W beat reaches the store in a few cycles even
    // with every push refused
    reg [3:0] f_ahead, f_wst;
    wire w_awin = h_awv && h_awr, w_wfin = h_wv && h_wr && (r_wb == h_wl);
    always @(posedge aclk)
        if (!aresetn) begin f_ahead <= 0; f_wst <= 0; end
        else begin
            f_ahead <= f_ahead + 4'(w_awin) - 4'(w_wfin);
            if (d_v || !f_wrdy || !h_wv || (f_ahead == 0) || f_ahead[3]) f_wst <= 0;
            else f_wst <= f_wst + 4'd1;
        end
    // with nothing stalling, a W beat comes out once a stalled AW backlog has
    // drained (the W's own AW may sit behind it)
    reg [3:0] f_idle;
    always @(posedge aclk)
        if (!aresetn || !(h_awv && h_wv && f_prdy && f_wrdy) || d_v) f_idle <= 0;
        else f_idle <= f_idle + 4'd1;
    reg q_pv, q_dv; reg [AW+3:0] q_p; reg [18:0] q_d;
    always @(posedge aclk) begin
        q_pv <= aresetn && p_v && !f_prdy; q_p <= {p_a, p_id, p_err, p_agg, p_last};
        q_dv <= aresetn && d_v && !f_wrdy; q_d <= {d_d, d_s, d_last};
    end
    always @(posedge aclk) if (aresetn) begin
        if (p_v) begin
            a_addr: assert (p_a == {(ca[AW-1:1] & N7) + 7'(7'(c_j) << BO), 1'b0});
            a_id:   assert (p_id == K_ID[c_k]);
            a_agg:  assert (p_agg == (c_n1 != 3'd0));
            a_last: assert (p_last == (c_j == c_n1));
            a_err:  assert (!p_err);
        end
        if (d_v) begin
            a_wlast: assert (d_last == ((w_p & M6) == M6));
            if (w_host) begin
                a_data: assert (d_d == {10'd0, w_k, w_hb[3:0]});
                a_strb: assert (d_s == f_stb(w_hb[3:0]));
            end else
                a_pad:  assert (d_s == 2'b00);
        end
        if (q_pv) a_phold: assert (p_v && (q_p == {p_a, p_id, p_err, p_agg, p_last}));
        if (q_dv) a_dhold: assert (d_v && (q_d == {d_d, d_s, d_last}));
        a_moves: assert (f_idle <= 4'd10);
        a_wfree: assert (f_wst <= 4'd3);
        // non-vacuity
        c_three: cover (p_v && f_prdy && (c_j == 3'd2));
        c_wfree: cover (p_v && !f_prdy && d_v && f_wrdy && (w_k == 2'd2) && (c_k == 2'd0) && (c_j == 3'd0));
        c_wrap:  cover (d_v && f_wrdy && (w_k == 2'd2));
        if (BPB > 1) begin
            c_lead: cover (d_v && f_wrdy && (w_p < w_skip) && (w_k == 2'd1));
            c_tail: cover (d_v && f_wrdy && (w_p > w_end) && (w_skip != 6'd0));
        end
    end
endmodule

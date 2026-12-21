// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// The old path's read front end, mc_axi_burst_chopper -> mc_rd_intake, end to
// end (memory-controllers BUG-010; built by granite and gabbro).
//
// WHAT IS PROVED, against the host bursts themselves (four free descriptors,
// used round robin, every ready and the DRAM latency free):
//   * the store gets exactly the DRAM bursts the host burst touches, in order,
//     each at its burst-aligned address with the host's id;
//   * R returns, for each host burst, exactly AxLEN+1 beats with its id, beat
//     i carrying the data of address start + i, RLAST on the last only;
//   * an R beat, once valid, holds; and with nothing stalling, R moves.
// Environment: whole DRAM bursts return in push order, each beat tagged with
// its own address. PER_ID = 1 hands the read's metadata back with the data, as
// the per-id return ring does (its reordering across ids is that ring's unit).
// The mapper is outside (it has its own unit): the address goes through the
// shared-mapper port and comes back as {row, col}, so the push is what is
// checked. NOT covered: the snarf build.
`timescale 1ns / 1ps
module formal_rd_split #(
    parameter int BPB    = 2,
    parameter bit PER_ID = 1'b0,
    parameter bit STAGE  = 1'b1   // AR_STAGE_REG
) (
    input logic aclk,
    input logic aresetn
);
    localparam int AW = 8;
    localparam int BO = $clog2(BPB);
    // sized masks: yosys reads ~7'(x) as (~7)'(x)
    localparam [6:0] M7 = BPB - 1;      // beat-in-burst bits of a beat address
    localparam [6:0] N7 = ~M7;
    localparam [5:0] M6 = BPB - 1;
    localparam int MW = 3 + 16 + 1;
    (* anyconst *) reg [4*AW-1:0] K_A;
    (* anyconst *) reg [15:0]     K_L;
    (* anyconst *) reg [3:0]      K_ID;
    (* anyseq *) reg f_argo, f_prdy, f_ret, f_rrdy;

    initial assume (!aresetn);
    reg r_past = 1'b0;
    always @(posedge aclk) r_past <= 1'b1;
    always @(*) if (r_past) assume (aresetn);
    always @(*) begin
        assume (K_L[3:0] <= 4'(2*BPB)); assume (K_L[7:4]   <= 4'(2*BPB));
        assume (K_L[11:8] <= 4'(2*BPB)); assume (K_L[15:12] <= 4'(2*BPB));
    end

    reg [1:0] r_ak; reg r_av;
    wire h_arv = r_av || f_argo, h_arr;
    always @(posedge aclk)
        if (!aresetn) begin r_ak <= 0; r_av <= 0; end
        else begin
            r_av <= h_arv && !h_arr;
            if (h_arv && h_arr) r_ak <= r_ak + 2'd1;
        end

    wire s_id, s_v, s_r, s_agg, s_lst, s_lock, s_user;
    wire [AW-1:0] s_a; wire [7:0] s_len; wire [2:0] s_size, s_prot; wire [1:0] s_burst;
    wire [3:0] s_cache, s_qos, s_region;
    mc_axi_burst_chopper #(
        .AXI_ID_WIDTH(1), .AXI_ADDR_WIDTH(AW), .STRB_BYTES(2), .AXI_BEATS_PER_BURST(BPB)
    ) u_chop (
        .aclk(aclk), .aresetn(aresetn),
        .fub_axid(K_ID[r_ak]), .fub_axaddr(K_A[AW*r_ak +: AW]), .fub_axlen({4'd0, K_L[4*r_ak +: 4]}),
        .fub_axsize(3'd1), .fub_axburst(2'b01), .fub_axlock(1'b0), .fub_axcache(4'd0), .fub_axprot(3'd0),
        .fub_axqos(4'd0), .fub_axregion(4'd0), .fub_axuser(1'b0), .fub_axvalid(h_arv), .fub_axready(h_arr),
        .m_axid(s_id), .m_axaddr(s_a), .m_axlen(s_len), .m_axsize(s_size), .m_axburst(s_burst),
        .m_axlock(s_lock), .m_axcache(s_cache), .m_axprot(s_prot), .m_axqos(s_qos), .m_axregion(s_region),
        .m_axuser(s_user), .m_axvalid(s_v), .m_axready(s_r), .m_ax_agg(s_agg), .m_ax_last(s_lst)
    );

    wire p_v, p_id, r_id, r_last, r_v, d_r; wire [AW-1:0] p_a, m_a; wire [15:0] r_d; wire [1:0] r_resp;
    wire [MW-1:0] p_meta;
    // ---- DRAM: a queue of the pushed bursts, returned whole and in order ----
    reg [AW-2:0] q_a [0:3]; reg [MW-1:0] q_m [0:3]; reg [2:0] q_w, q_r; reg [1:0] q_b;
    reg r_dv;
    wire q_has = (q_w != q_r), q_room = ((q_w - q_r) != 3'd4);
    wire d_v = q_has && (r_dv || f_ret);
    wire [AW-2:0] d_beat = q_a[q_r[1:0]] + 7'(q_b);
    wire d_last = (q_b == 2'(BPB-1));
    wire p_r = f_prdy && q_room;
    always @(posedge aclk)
        if (!aresetn) begin q_w <= 0; q_r <= 0; q_b <= 0; r_dv <= 0; end
        else begin
            r_dv <= d_v && !d_r;
            if (p_v && p_r) begin q_a[q_w[1:0]] <= p_a[AW-1:1]; q_m[q_w[1:0]] <= p_meta; q_w <= q_w + 3'd1; end
            if (d_v && d_r) begin
                q_b <= d_last ? 2'd0 : q_b + 2'd1;
                if (d_last) q_r <= q_r + 3'd1;
            end
        end
    mc_rd_intake #(
        .AXI_ID_WIDTH(1), .AXI_ADDR_WIDTH(AW), .AXI_DATA_WIDTH(16), .AXI_BEATS_PER_BURST(BPB),
        .NUM_BANKS(2), .ROW_WIDTH(4), .COL_WIDTH(4), .BYTE_OFFSET_WIDTH(1), .ORDER_FIFO_DEPTH(4),
        .RD_FIFO_DEPTH(0), .SKID_DEPTH_R(2), .HAS_SNARF(1'b0), .AR_STAGE_REG(STAGE),
        .HAS_ADDR_MAP(1'b0), .RD_PER_ID(PER_ID)
    ) u_intake (
        .aclk(aclk), .aresetn(aresetn), .bank_lsb_i(5'd0), .hash_en_i(1'b0), .hash_seed_i(8'd0),
        .s_axi_arid(s_id), .s_axi_araddr(s_a), .s_axi_arlen(s_len), .s_axi_arsize(s_size),
        .s_axi_arburst(s_burst), .s_axi_arlock(s_lock), .s_axi_arcache(s_cache), .s_axi_arprot(s_prot),
        .s_axi_arqos(s_qos), .s_axi_arregion(s_region), .s_axi_aruser(s_user), .s_axi_arvalid(s_v),
        .s_axi_arready(s_r), .ar_agg_i(s_agg), .ar_last_i(s_lst),
        .s_axi_rid(r_id), .s_axi_rdata(r_d), .s_axi_rresp(r_resp), .s_axi_rlast(r_last), .s_axi_ruser(),
        .s_axi_rvalid(r_v), .s_axi_rready(f_rrdy),
        .ar_push_valid_o(p_v), .ar_push_ready_i(p_r), .ar_push_rank_o(), .ar_push_bank_o(),
        .ar_push_row_o(p_a[7:4]), .ar_push_col_o(p_a[3:0]), .ar_push_id_o(p_id), .ar_push_qos_o(),
        .snarf_probe_valid_o(), .snarf_probe_rank_o(), .snarf_probe_bank_o(), .snarf_probe_row_o(),
        .snarf_probe_col_o(), .snarf_probe_id_o(), .snarf_probe_len_o(), .snarf_hit_i(1'b0),
        .snarf_accept_o(), .snarf_rd_valid_i(1'b0), .snarf_rd_ready_o(), .snarf_rd_data_i(16'd0),
        .snarf_rd_last_i(1'b0),
        .dfi_rd_valid_i(d_v), .dfi_rd_ready_o(d_r), .dfi_rd_data_i({9'd0, d_beat}), .dfi_rd_last_i(d_last),
        .dfi_rd_resp_i(2'b00), .dfi_rd_meta_i(q_m[q_r[1:0]]), .ar_push_meta_o(p_meta),
        .busy_o(), .map_req_o(), .map_addr_o(m_a), .map_grant_i(1'b1),
        .map_rank_i(1'b0), .map_bank_i(1'b0), .map_row_i(m_a[7:4]), .map_col_i(m_a[3:0])
    );

    // ---- what each host burst must become ----------------------------------
    reg [1:0] c_k, w_k; reg [2:0] c_j; reg [3:0] w_i;   // next push; next R beat
    wire [AW-1:0] ca = K_A[AW*c_k +: AW], wa = K_A[AW*w_k +: AW];
    wire [5:0] c_end = (6'(ca[AW-1:1]) & M6) + 6'(K_L[4*c_k +: 4]);
    wire [2:0] c_n1  = 3'(c_end >> BO);                  // DRAM bursts - 1
    wire       w_end = (w_i == K_L[4*w_k +: 4]);
    always @(posedge aclk)
        if (!aresetn) begin c_k <= 0; c_j <= 0; w_k <= 0; w_i <= 0; end
        else begin
            if (p_v && p_r) begin
                c_j <= (c_j == c_n1) ? 3'd0 : c_j + 3'd1;
                if (c_j == c_n1) c_k <= c_k + 2'd1;
            end
            if (r_v && f_rrdy) begin
                w_i <= w_end ? 4'd0 : w_i + 4'd1;
                if (w_end) w_k <= w_k + 2'd1;
            end
        end
    // with nothing stalling, an R beat comes out within one DRAM burst of
    // dropped beats plus the pipe
    reg [4:0] f_idle;
    always @(posedge aclk)
        if (!aresetn || !(h_arv && f_prdy && f_ret && f_rrdy) || r_v) f_idle <= 0;
        else f_idle <= f_idle + 5'd1;
    reg q_rv; reg [18:0] q_rd;
    always @(posedge aclk) begin
        q_rv <= aresetn && r_v && !f_rrdy; q_rd <= {r_d, r_resp, r_last};
    end
    always @(posedge aclk) if (aresetn) begin
        if (p_v) begin
            a_addr: assert (p_a == {(ca[AW-1:1] & N7) + 7'(7'(c_j) << BO), 1'b0});
            a_id:   assert (p_id == K_ID[c_k]);
        end
        if (r_v) begin
            a_rdata: assert (r_d == {9'd0, wa[AW-1:1] + 7'(w_i)});
            a_rid:   assert (r_id == K_ID[w_k]);
            a_rlast: assert (r_last == w_end);
            a_resp:  assert (r_resp == 2'b00);
        end
        if (q_rv) a_rhold: assert (r_v && (q_rd == {r_d, r_resp, r_last}));
        a_moves: assert (f_idle <= 5'(6 + 2*BPB));
        // non-vacuity
        c_three: cover (p_v && p_r && (c_j == 3'd2));
        c_two:   cover (r_v && f_rrdy && (w_k == 2'd2));
        if (BPB > 1) c_skip: cover (r_v && f_rrdy && r_last && (w_k == 2'd1) && (c_j == 3'd0)
                                    && ((wa[AW-1:1] & M7) != 7'd0));
    end
endmodule

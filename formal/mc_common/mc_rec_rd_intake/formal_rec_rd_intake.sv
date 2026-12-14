// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for mc_rec_rd_intake -- the record store's read intake
// (memory-controllers MC-043, common-ip/docs/mc_record_store.md sections 2
// and 6), in the record plane's configuration (own mapper, RET_FRAMED: the
// return arrives framed by mc_rec_rd_return).
//
// A shadow queue of the ARs accepted at s_axi (AR order) is the reference.
//
// WHAT IS PROVED:
//   * RECORDS: AR by AR in order, the records tile exactly the good (INCR)
//     ARs' beats: each starts where the previous one of its AR ended (burst
//     address + skip), rec_first_o only on an AR's first record, rlast exactly
//     on the record holding its last beat, the AR's id and qos. A FIXED /
//     WRAP AR yields no record.
//   * R: a framed return beat reaches R unchanged (data, id, RLAST), OKAY;
//     a FIXED / WRAP AR is answered with exactly len+1 SLVERR beats under its
//     id, RLAST on the last only, and only once every earlier AR has had its
//     RLAST (no same-id overtaking); R holds valid and payload while stalled.
// Environment: AR obeys valid/ready stability, AxLEN 0..LMAX, at most QD ARs
// without RLAST; the framed return (mc_rec_rd_return's R) serves good ARs in
// AR order (the next AR only after the previous one's RLAST), only ARs
// whose first record is in, any number of beats, RLAST
// only once all its records are in; return stable until taken.
// Geometry as formal_rec_wr_intake: 2-byte beats, 2 beats per DRAM burst,
// 16-byte page, bank_lsb free (>= 1).
`timescale 1ns / 1ps
module formal_rec_rd_intake #(
    parameter int LMAX = 3,
    parameter int QD   = 4
) (
    input logic aclk,
    input logic aresetn
);
    localparam int IW = 1, AW = 10, DW = 16, BPB = 2, ABW = 1;
    localparam int NB = 2, RW = 5, CW = 3;
    localparam int QW = $clog2(QD);

    (* anyseq *)   logic          f_arvalid, f_rready, f_rec_rdy, f_ret_v, f_ret_last;
    (* anyseq *)   logic [IW-1:0] f_arid;
    (* anyseq *)   logic [AW-1:0] f_araddr;
    (* anyseq *)   logic [7:0]    f_arlen;
    (* anyseq *)   logic [1:0]    f_arburst;
    (* anyseq *)   logic [3:0]    f_arqos;
    (* anyconst *) logic [4:0]    blsb;

    logic s_arready, s_rvalid, s_rlast, rec_valid, rec_first, ret_ready, slverr, busy;
    logic [IW-1:0] s_rid;
    logic [DW-1:0] s_rdata;
    logic [1:0]    s_rresp;
    // the record port, unpacked by hand (mc_rec_pkg, packed MSB first: the
    // harness is read by yosys directly, which does not resolve package types)
    logic [73:0] rec;
    wire [3:0] rec_bank = rec[73:70];
    wire [17:0] rec_row = rec[69:52];
    wire [13:0] rec_col = rec[51:38];
    wire [15:0] rec_id = rec[37:22];
    wire [3:0] rec_qos = rec[21:18];
    wire [8:0] rec_left = rec[17:9];
    wire [3:0] rec_skip = rec[8:5];
    wire [3:0] rec_keep = rec[4:1];
    wire rec_rlast = rec[0];

    // ---- shadow of the ARs accepted at s_axi, retired at their RLAST on R
    logic [QW-1:0] q_h;
    logic [QW:0]   q_n;
    logic [IW-1:0] q_id   [QD];
    logic [AW-1:0] q_addr [QD];
    logic [7:0]    q_len  [QD];
    logic          q_err  [QD];
    logic [3:0]    q_qos  [QD];
    logic [8:0]    q_rcov [QD];
    logic          q_rdone[QD];
    logic [7:0]    q_rbeat[QD];         // R beats seen (error AR: SLVERR beats)
    logic          q_retd [QD];         // its framed return has delivered RLAST (error: at accept)
    logic [7:0]    s_rtag;              // return data tag

    function automatic logic [QW-1:0] ph(input logic [QW-1:0] h, input int i);
        ph = h + QW'(i);
    endfunction

    logic [QW:0] c_rec, c_ret;
    always_comb begin
        c_rec = QD; c_ret = QD;
        for (int i = QD - 1; i >= 0; i--) begin
            if (i < q_n && !q_rdone[ph(q_h, i)]) c_rec = (QW+1)'(i);
            if (i < q_n && !q_retd [ph(q_h, i)]) c_ret = (QW+1)'(i);
        end
    end
    wire [QW-1:0] p_rec = ph(q_h, c_rec);
    wire [QW-1:0] p_ret = ph(q_h, c_ret);

    // AR: stable while waiting
    logic r_ar_wait;
    logic [IW-1:0] r_arid; logic [AW-1:0] r_araddr; logic [7:0] r_arlen;
    logic [1:0] r_arburst; logic [3:0] r_arqos;
    always_comb begin
        assume (f_arlen <= 8'(LMAX));
        assume ({1'b0, f_araddr} + ({3'b0, f_arlen} + 11'd1) * 11'd2 <= 11'h400);
        if (f_arvalid) assume (q_n < (QW+1)'(QD));
        if (r_ar_wait) begin
            assume (f_arvalid);
            assume (f_arid == r_arid && f_araddr == r_araddr && f_arlen == r_arlen &&
                    f_arburst == r_arburst && f_arqos == r_arqos);
        end
        assume (blsb >= 5'd1);
    end

    // framed return: the oldest AR whose return has not delivered its RLAST,
    // if good and its first record is in; RLAST only once all its records are
    // in; stable until taken
    wire ret_ok  = (c_ret != QD) && !q_err[p_ret] && (q_rcov[p_ret] != 9'd0);
    wire ret_v   = f_ret_v && ret_ok;
    wire ret_lst = f_ret_last && q_rdone[p_ret];
    logic r_ret_wait, r_ret_last;
    always_comb if (r_ret_wait) begin
        assume (f_ret_v);
        assume (ret_lst == r_ret_last);
    end

    // the record's burst-aligned address: map_addr_o (the address the mapper
    // decodes; the decode itself is mc_addr_mapper's own proof)
    logic [AW-1:0] r_baddr;

    mc_rec_rd_intake #(
        .AXI_ID_WIDTH(IW), .AXI_ADDR_WIDTH(AW), .AXI_DATA_WIDTH(DW), .AXI_USER_WIDTH(1),
        .NUM_RANKS(1), .NUM_BANKS(NB), .ROW_WIDTH(RW), .COL_WIDTH(CW), .BYTE_OFFSET_WIDTH(1),
        .AXI_BEATS_PER_BURST(BPB), .SKID_DEPTH_AR(2), .SKID_DEPTH_R(2),
        .HAS_ADDR_MAP(1'b1), .OUTST_W(4), .RET_FRAMED(1'b1)
    ) dut (
        .aclk(aclk), .aresetn(aresetn),
        .bank_lsb_i(blsb), .hash_en_i(1'b0), .hash_seed_i(8'd0),
        .s_axi_arid(f_arid), .s_axi_araddr(f_araddr), .s_axi_arlen(f_arlen), .s_axi_arsize(3'd1),
        .s_axi_arburst(f_arburst), .s_axi_arlock(1'b0), .s_axi_arcache(4'd0), .s_axi_arprot(3'd0),
        .s_axi_arqos(f_arqos), .s_axi_arregion(4'd0), .s_axi_aruser(1'b0),
        .s_axi_arvalid(f_arvalid), .s_axi_arready(s_arready),
        .s_axi_rid(s_rid), .s_axi_rdata(s_rdata), .s_axi_rresp(s_rresp), .s_axi_rlast(s_rlast),
        .s_axi_ruser(), .s_axi_rvalid(s_rvalid), .s_axi_rready(f_rready),
        .rec_valid_o(rec_valid), .rec_ready_i(f_rec_rdy), .rec_o(rec), .rec_rank_o(),
        .rec_first_o(rec_first), .rec_mlast_o(),
        .ret_valid_i(ret_v), .ret_ready_o(ret_ready), .ret_data_i({s_rtag, 8'h5A}),
        .ret_resp_i(2'b00), .ret_id_i(q_id[p_ret]), .ret_lo_i(1'b0), .ret_hi_i(1'b1),
        .ret_rlast_i(ret_lst),
        .dbg_ar_slverr_o(slverr), .busy_o(busy),
        .map_req_o(), .map_addr_o(r_baddr), .map_grant_i(1'b0), .map_rank_i(1'b0),
        .map_bank_i(1'b0), .map_row_i('0), .map_col_i('0)
    );

    wire ar_f  = f_arvalid && s_arready;
    wire rec_f = rec_valid && f_rec_rdy;
    wire ret_f = ret_v && ret_ready;
    wire r_f   = s_rvalid && f_rready;
    wire ar_err = (f_arburst != 2'b01);

    wire [8:0] r_beats = 9'(rec_left) * 9'(BPB) - 9'(rec_skip) - 9'(BPB - 1 - rec_keep);
    wire [8:0] r_rem   = {1'b0, q_len[p_rec]} + 9'd1 - q_rcov[p_rec];
    wire [AW-1:0] r_start = q_addr[p_rec] + AW'({q_rcov[p_rec], 1'b0});

    // the R skid between the framer and s_axi: a queue of what the framer
    // handed it, so s_axi R is checked against the beats in order
    localparam int RQ = 4;
    logic [DW-1:0] rq_data [RQ]; logic [1:0] rq_resp [RQ];
    logic [IW-1:0] rq_id [RQ];   logic rq_last [RQ];
    logic [2:0] rq_n;

    // reset once, at the start, and never again
    initial assume (!aresetn);
    logic r_up = 1'b0;
    always @(posedge aclk) r_up <= r_up || aresetn;
    always_comb if (r_up) assume (aresetn);
    always @(posedge aclk) begin
        if (!aresetn) begin
            q_h <= '0; q_n <= '0; s_rtag <= '0;
            r_ar_wait <= 1'b0; r_ret_wait <= 1'b0;
            for (int j = 0; j < QD; j++) begin
                q_rdone[j] <= 1'b1; q_retd[j] <= 1'b1; q_err[j] <= 1'b0;
            end
        end else begin
            r_ar_wait <= f_arvalid && !s_arready;
            r_arid <= f_arid; r_araddr <= f_araddr; r_arlen <= f_arlen;
            r_arburst <= f_arburst; r_arqos <= f_arqos;
            r_ret_wait <= ret_v && !ret_ready; r_ret_last <= ret_lst;
            if (ar_f) begin
                q_id   [ph(q_h, q_n)] <= f_arid;
                q_addr [ph(q_h, q_n)] <= {f_araddr[AW-1:1], 1'b0};
                q_len  [ph(q_h, q_n)] <= f_arlen;
                q_err  [ph(q_h, q_n)] <= ar_err;
                q_qos  [ph(q_h, q_n)] <= f_arqos;
                q_rcov [ph(q_h, q_n)] <= 9'd0;
                q_rdone[ph(q_h, q_n)] <= ar_err;
                q_rbeat[ph(q_h, q_n)] <= 8'd0;
                q_retd [ph(q_h, q_n)] <= ar_err;
            end
            if (ret_f && ret_lst) q_retd[p_ret] <= 1'b1;
            if (rec_f) begin
                q_rcov[p_rec] <= q_rcov[p_rec] + r_beats;
                if (rec_rlast) q_rdone[p_rec] <= 1'b1;
            end
            if (ret_f) s_rtag <= s_rtag + 8'd1;
            if (r_f) begin
                q_rbeat[q_h] <= q_rbeat[q_h] + 8'd1;
                if (s_rlast) q_h <= q_h + QW'(1);
            end
            q_n <= q_n + (ar_f ? 1 : 0) - ((r_f && s_rlast) ? 1 : 0);
        end
    end

    // expected R stream at s_axi, in order: tracked as the beats owed by the
    // head AR. For a good AR every beat is a framed return beat, which are
    // tagged in order; for an error AR every beat is SLVERR.
    logic [7:0] s_rexp;                 // tag of the next good beat expected on R
    always @(posedge aclk)
        if (!aresetn) s_rexp <= '0;
        else if (r_f && s_rresp == 2'b00) s_rexp <= s_rexp + 8'd1;

    logic r_r_wait; logic [DW-1:0] r_rdata; logic [1:0] r_rresp; logic [IW-1:0] r_rid; logic r_rlast;
    always @(posedge aclk) begin
        r_r_wait <= aresetn && s_rvalid && !f_rready;
        r_rdata <= s_rdata; r_rresp <= s_rresp; r_rid <= s_rid; r_rlast <= s_rlast;
    end

    always @(posedge aclk) if (aresetn) begin
        if (rec_valid) begin
            assert (c_rec != QD);
            assert (!q_err[p_rec]);
            assert (r_baddr + AW'({rec_skip[0], 1'b0}) == r_start);
            assert (rec_left >= 1);
            assert (r_beats >= 9'd1 && r_beats <= r_rem);
            assert (rec_first == (q_rcov[p_rec] == 9'd0));
            assert (rec_rlast == (r_beats == r_rem));
            assert (rec_id[0] == q_id[p_rec] && rec_qos == q_qos[p_rec]);
        end
        if (s_rvalid) begin
            assert (q_n != 0);
            assert (s_rid == q_id[q_h]);
            if (q_err[q_h]) begin
                assert (s_rresp == 2'b10);
                assert (s_rlast == (q_rbeat[q_h] == q_len[q_h]));
            end else begin
                assert (s_rresp == 2'b00);
                assert (s_rdata == {s_rexp, 8'h5A});
            end
        end
        if (r_r_wait) begin
            assert (s_rvalid);
            assert (s_rdata == r_rdata && s_rresp == r_rresp && s_rid == r_rid && s_rlast == r_rlast);
        end
    end

    logic cv_good_done;
    always @(posedge aclk)
        if (!aresetn) cv_good_done <= 1'b0;
        else if (r_f && s_rlast) cv_good_done <= !q_err[q_h];
    always @(posedge aclk) if (aresetn) begin
        cover (rec_f && !rec_first && !rec_rlast);                       // 3-record AR
        cover (rec_f && rec_first && !rec_rlast && rec_skip != 0);       // unaligned, cut
        cover (r_f && s_rlast && q_err[q_h] && q_len[q_h] != 0 && cv_good_done); // SLVERR after a good AR
        cover (r_f && s_rlast && !q_err[q_h] && q_rbeat[q_h] != 0);      // multi-beat good R
    end
endmodule

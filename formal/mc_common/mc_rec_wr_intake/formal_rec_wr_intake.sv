// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for mc_rec_wr_intake -- the record store's write intake
// (memory-controllers MC-043, common-ip/docs/mc_record_store.md sections 2, 3
// and section 10 property 5).
//
// The DUT is driven from its AXI port by a legal host, its record port by a
// free consumer, its W-data port by a free consumer and its completion port
// by a store model that completes good AWs in AW order once their records
// and W beats are in. A shadow queue of the AWs accepted at s_axi (AW order)
// is the reference for everything below.
//
// WHAT IS PROVED:
//   * RECORDS: the record stream is, AW by AW in order, exactly the good
//     (INCR) AWs' beats: each record starts where the previous one of its AW
//     ended (burst address + skip), first only on an AW's first record, last
//     exactly on the record holding its last beat, the AW's id and qos. A
//     FIXED / WRAP AW yields no record.
//   * W GATED BY THE AW'S FIRST RECORD: a beat leaves on wd_* only once its
//     AW has pushed its first record, and the beats on wd_* are exactly the
//     good AWs' host beats, in order (data and strobe); an error AW's beats
//     never appear.
//   * ONE B PER AW, IN AW ORDER: every B names the oldest AW without one
//     (id), never more Bs than AWs, OKAY for a good AW and SLVERR exactly for
//     a FIXED / WRAP one (the ragged-AW check under records: section 2.3
//     withdrew the length rule, so non-INCR is the one SLVERR), and never
//     before that AW's last W beat was accepted (AXI).
// Environment: AW and W obey valid/ready stability; the host sends an AW's W
// only after the AW handshake (the W skid still lets a beat reach the intake
// before its AW's first record is pushed -- covered); at most QD AWs without
// a B; AxLEN 0..LMAX; the store completes good AWs in AW order (B_AW_ORDER),
// only after all their records and W beats, completion stable until taken.
// Geometry: 2-byte beats, 2 beats per DRAM burst, COL_WIDTH 3, 2-byte device
// word: a page is 16 B = 8 beats; bank_lsb free (>= 1, the mapper's rule), so
// a 4-beat AW can be cut into up to 3 records.
`timescale 1ns / 1ps
module formal_rec_wr_intake #(
    parameter int LMAX = 3,
    parameter int QD   = 4
) (
    input logic aclk,
    input logic aresetn
);
    localparam int IW = 1, AW = 10, DW = 16, SW = 2, BO = 1, BPB = 2, ABW = 1;
    localparam int NB = 2, RW = 5, CW = 3;
    localparam int QW = $clog2(QD);

    // ---------------------------------------------------------------- host
    (* anyseq *)   logic          f_awvalid, f_wvalid, f_bready, f_rec_rdy, f_wd_rdy, f_done_v;
    (* anyseq *)   logic [IW-1:0] f_awid;
    (* anyseq *)   logic [AW-1:0] f_awaddr;
    (* anyseq *)   logic [7:0]    f_awlen;
    (* anyseq *)   logic [1:0]    f_awburst;
    (* anyseq *)   logic [3:0]    f_awqos;
    (* anyconst *) logic [4:0]    blsb;

    logic s_awready, s_wready, s_bvalid, rec_valid, wd_valid, done_ready, slverr, busy;
    logic [IW-1:0] s_bid;
    logic [1:0]    s_bresp;
    // the record port, unpacked by hand (mc_rec_pkg, packed MSB first: the
    // harness is read by yosys directly, which does not resolve package types)
    logic [74:0] rec;
    wire [3:0] rec_bank = rec[74:71];
    wire [17:0] rec_row = rec[70:53];
    wire [13:0] rec_col = rec[52:39];
    wire [15:0] rec_id = rec[38:23];
    wire [3:0] rec_qos = rec[22:19];
    wire [8:0] rec_left = rec[18:10];
    wire [3:0] rec_skip = rec[9:6];
    wire [3:0] rec_keep = rec[5:2];
    wire rec_first = rec[1];
    wire rec_last = rec[0];
    logic [DW-1:0] wd_data;
    logic [SW-1:0] wd_strb;

    // ---- shadow of the AWs accepted at s_axi (AW order), retired by their B
    logic [QW-1:0] q_h;                 // head (oldest without a B)
    logic [QW:0]   q_n;
    logic [IW-1:0] q_id   [QD];
    logic [AW-1:0] q_addr [QD];         // beat-aligned start
    logic [7:0]    q_len  [QD];
    logic          q_err  [QD];
    logic [3:0]    q_qos  [QD];
    logic [2:0]    q_seq  [QD];         // data tag
    logic [8:0]    q_rcov [QD];         // beats covered by records so far
    logic          q_rdone[QD];         // all records pushed (error: at accept)
    logic [7:0]    q_wsent[QD];         // host W beats accepted at s_axi
    logic          q_wall [QD];         // ... all of them
    logic [7:0]    q_wdcnt[QD];         // beats out on wd_*
    logic          q_wddone[QD];        // all out on wd_* (error: at accept)
    logic          q_done [QD];         // store completion given
    logic [2:0]    s_seq;

    // logical index i -> physical slot
    function automatic logic [QW-1:0] ph(input logic [QW-1:0] h, input int i);
        ph = h + QW'(i);
    endfunction

    // the oldest entry (from the head) matching a predicate; QD = none
    logic [QW:0] c_rec, c_w, c_wd, c_done;
    always_comb begin
        c_rec = QD; c_w = QD; c_wd = QD; c_done = QD;
        for (int i = QD - 1; i >= 0; i--) begin
            if (i < q_n) begin
                if (!q_rdone [ph(q_h, i)]) c_rec = (QW+1)'(i);
                if (!q_wall  [ph(q_h, i)]) c_w   = (QW+1)'(i);
                if (!q_wddone[ph(q_h, i)]) c_wd  = (QW+1)'(i);
                if (!q_err[ph(q_h, i)] && !q_done[ph(q_h, i)]) c_done = (QW+1)'(i);
            end
        end
    end
    wire [QW-1:0] p_rec  = ph(q_h, c_rec);
    wire [QW-1:0] p_w    = ph(q_h, c_w);
    wire [QW-1:0] p_wd   = ph(q_h, c_wd);
    wire [QW-1:0] p_done = ph(q_h, c_done);

    // AW: stable while waiting; LMAX; no 1 KB wrap (the AXI 4 KB rule here);
    // only while the shadow has room
    logic r_aw_wait;
    logic [IW-1:0] r_awid; logic [AW-1:0] r_awaddr; logic [7:0] r_awlen;
    logic [1:0] r_awburst; logic [3:0] r_awqos;
    always_comb begin
        assume (f_awlen <= 8'(LMAX));
        assume ({1'b0, f_awaddr} + ({3'b0, f_awlen} + 11'd1) * 11'd2 <= 11'h400);
        if (f_awvalid) assume (q_n < (QW+1)'(QD));
        if (r_aw_wait) begin
            assume (f_awvalid);
            assume (f_awid == r_awid && f_awaddr == r_awaddr && f_awlen == r_awlen &&
                    f_awburst == r_awburst && f_awqos == r_awqos);
        end
        assume (blsb >= 5'd1);
    end

    // W: the head-most AW still owed host beats; data is a tag
    wire          w_has  = (c_w != QD);
    wire          w_wv   = f_wvalid && w_has;
    wire [7:0]    w_wb   = q_wsent[p_w];
    wire [DW-1:0] w_wdat = {5'b0, q_seq[p_w], w_wb};
    // the strobe is a function of the tag, so a strobe that does not travel
    // with its own beat is visible too
    function automatic logic [SW-1:0] strb_of(input logic [2:0] sq, input logic [7:0] b);
        strb_of = {sq[0] ^ b[1], b[0]};
    endfunction
    wire [SW-1:0] w_wstrb = strb_of(q_seq[p_w], w_wb);
    logic r_w_wait;
    always_comb if (r_w_wait) assume (f_wvalid);

    // store: completes the oldest good AW without a completion, once its
    // records and W beats are in; stable until taken
    wire          d_ok  = (c_done != QD) && q_rdone[p_done] && q_wddone[p_done];
    wire          d_v   = f_done_v && d_ok;
    logic r_d_wait;
    always_comb if (r_d_wait) assume (f_done_v);

    // the record's burst-aligned address: map_addr_o (the address the mapper
    // decodes; the decode itself is mc_addr_mapper's own proof)
    logic [AW-1:0] r_baddr;

    mc_rec_wr_intake #(
        .AXI_ID_WIDTH(IW), .AXI_ADDR_WIDTH(AW), .AXI_DATA_WIDTH(DW), .AXI_USER_WIDTH(1),
        .NUM_RANKS(1), .NUM_BANKS(NB), .ROW_WIDTH(RW), .COL_WIDTH(CW), .BYTE_OFFSET_WIDTH(1),
        .AXI_BEATS_PER_BURST(BPB), .WINFO_DEPTH(2), .SKID_DEPTH_AW(2), .SKID_DEPTH_W(2),
        .SKID_DEPTH_B(2), .HAS_ADDR_MAP(1'b1), .OUTST_W(4)
    ) dut (
        .aclk(aclk), .aresetn(aresetn),
        .bank_lsb_i(blsb), .hash_en_i(1'b0), .hash_seed_i(8'd0),
        .s_axi_awid(f_awid), .s_axi_awaddr(f_awaddr), .s_axi_awlen(f_awlen), .s_axi_awsize(3'd1),
        .s_axi_awburst(f_awburst), .s_axi_awlock(1'b0), .s_axi_awcache(4'd0), .s_axi_awprot(3'd0),
        .s_axi_awqos(f_awqos), .s_axi_awregion(4'd0), .s_axi_awuser(1'b0),
        .s_axi_awvalid(f_awvalid), .s_axi_awready(s_awready),
        .s_axi_wdata(w_wdat), .s_axi_wstrb(w_wstrb), .s_axi_wlast(w_wb == q_len[p_w]),
        .s_axi_wuser(1'b0), .s_axi_wvalid(w_wv), .s_axi_wready(s_wready),
        .s_axi_bid(s_bid), .s_axi_bresp(s_bresp), .s_axi_buser(), .s_axi_bvalid(s_bvalid),
        .s_axi_bready(f_bready),
        .rec_valid_o(rec_valid), .rec_ready_i(f_rec_rdy), .rec_o(rec), .rec_rank_o(),
        .wd_valid_o(wd_valid), .wd_ready_i(f_wd_rdy), .wd_data_o(wd_data), .wd_strb_o(wd_strb),
        .done_valid_i(d_v), .done_ready_o(done_ready), .done_id_i(q_id[p_done]), .done_resp_i(2'b00),
        .dbg_aw_slverr_o(slverr), .busy_o(busy),
        .map_req_o(), .map_addr_o(r_baddr), .map_grant_i(1'b0), .map_rank_i(1'b0),
        .map_bank_i(1'b0), .map_row_i('0), .map_col_i('0)
    );

    wire aw_f  = f_awvalid && s_awready;
    wire w_f   = w_wv && s_wready;
    wire rec_f = rec_valid && f_rec_rdy;
    wire wd_f  = wd_valid && f_wd_rdy;
    wire d_f   = d_v && done_ready;
    wire b_f   = s_bvalid && f_bready;
    wire aw_err = (f_awburst != 2'b01);

    // the record's beats: left x BPB minus the leading skip and trailing drop
    wire [8:0] r_beats = 9'(rec_left) * 9'(BPB) - 9'(rec_skip) - 9'(BPB - 1 - rec_keep);
    wire [8:0] r_rem   = {1'b0, q_len[p_rec]} + 9'd1 - q_rcov[p_rec];
    wire [AW-1:0] r_start = q_addr[p_rec] + AW'({q_rcov[p_rec], 1'b0});

    // reset once, at the start, and never again
    initial assume (!aresetn);
    logic r_up = 1'b0;
    always @(posedge aclk) r_up <= r_up || aresetn;
    always_comb if (r_up) assume (aresetn);
    always @(posedge aclk) begin
        if (!aresetn) begin
            q_h <= '0; q_n <= '0; s_seq <= '0;
            r_aw_wait <= 1'b0; r_w_wait <= 1'b0; r_d_wait <= 1'b0;
            for (int j = 0; j < QD; j++) begin
                q_rdone[j] <= 1'b1; q_wall[j] <= 1'b1; q_wddone[j] <= 1'b1; q_done[j] <= 1'b1;
                q_err[j] <= 1'b0;
            end
        end else begin
            r_aw_wait <= f_awvalid && !s_awready;
            r_awid <= f_awid; r_awaddr <= f_awaddr; r_awlen <= f_awlen;
            r_awburst <= f_awburst; r_awqos <= f_awqos;
            r_w_wait <= w_wv && !s_wready;
            r_d_wait <= d_v && !done_ready;
            if (aw_f) begin
                q_id   [ph(q_h, q_n)] <= f_awid;
                q_addr [ph(q_h, q_n)] <= {f_awaddr[AW-1:1], 1'b0};
                q_len  [ph(q_h, q_n)] <= f_awlen;
                q_err  [ph(q_h, q_n)] <= aw_err;
                q_qos  [ph(q_h, q_n)] <= f_awqos;
                q_seq  [ph(q_h, q_n)] <= s_seq;
                q_rcov [ph(q_h, q_n)] <= 9'd0;
                q_rdone[ph(q_h, q_n)] <= aw_err;
                q_wsent[ph(q_h, q_n)] <= 8'd0;
                q_wall [ph(q_h, q_n)] <= 1'b0;
                q_wdcnt[ph(q_h, q_n)] <= 8'd0;
                q_wddone[ph(q_h, q_n)] <= aw_err;
                q_done [ph(q_h, q_n)] <= 1'b0;
                s_seq <= s_seq + 3'd1;
            end
            if (rec_f) begin
                q_rcov[p_rec] <= q_rcov[p_rec] + r_beats;
                if (rec_last) q_rdone[p_rec] <= 1'b1;
            end
            if (w_f) begin
                q_wsent[p_w] <= q_wsent[p_w] + 8'd1;
                if (w_wb == q_len[p_w]) q_wall[p_w] <= 1'b1;
            end
            if (wd_f) begin
                q_wdcnt[p_wd] <= q_wdcnt[p_wd] + 8'd1;
                if (q_wdcnt[p_wd] == q_len[p_wd]) q_wddone[p_wd] <= 1'b1;
            end
            if (d_f) q_done[p_done] <= 1'b1;
            if (b_f) q_h <= q_h + QW'(1);
            q_n <= q_n + (aw_f ? 1 : 0) - (b_f ? 1 : 0);
        end
    end

    always @(posedge aclk) if (aresetn) begin
        // RECORDS tile the good AWs, in order
        if (rec_valid) begin
            assert (c_rec != QD);
            assert (!q_err[p_rec]);
            assert (r_baddr + AW'({rec_skip[0], 1'b0}) == r_start);
            assert (rec_left >= 1);
            assert (r_beats >= 9'd1 && r_beats <= r_rem);
            assert (rec_first == (q_rcov[p_rec] == 9'd0));
            assert (rec_last  == (r_beats == r_rem));
            assert (rec_id[0] == q_id[p_rec] && rec_qos == q_qos[p_rec]);
        end
        // W: only a good AW's host beats, in order, after its first record
        if (wd_valid) begin
            assert (c_wd != QD);
            assert (!q_err[p_wd]);
            assert (q_rcov[p_wd] != 9'd0);                       // first record pushed
            assert (q_wdcnt[p_wd] < q_wsent[p_wd] || q_wall[p_wd]);
            assert (wd_data == {5'b0, q_seq[p_wd], q_wdcnt[p_wd]});
            assert (wd_strb == strb_of(q_seq[p_wd], q_wdcnt[p_wd]));
        end
        // B: one per AW, AW order, SLVERR exactly for FIXED / WRAP, after the
        // AW's last W beat
        if (s_bvalid) begin
            assert (q_n != 0);
            assert (s_bid == q_id[q_h]);
            assert (s_bresp == (q_err[q_h] ? 2'b10 : 2'b00));
            assert (q_wall[q_h]);
            assert (q_err[q_h] || q_done[q_h] || (d_v && c_done == 0));
        end
    end

    // COVERS
    logic cv_err_b, cv_good_b;
    always @(posedge aclk)
        if (!aresetn) begin cv_err_b <= 0; cv_good_b <= 0; end
        else if (b_f) begin cv_err_b <= q_err[q_h]; cv_good_b <= !q_err[q_h]; end
    always @(posedge aclk) if (aresetn) begin
        // a W beat taken at s_axi before its AW's first record is pushed
        cover (w_f && q_rcov[p_w] == 9'd0 && !q_err[p_w]);
        // an AW cut into 3 records (middle one)
        cover (rec_f && !rec_first && !rec_last);
        // a burst-unaligned first record that is cut by a chunk end
        cover (rec_f && rec_first && !rec_last && rec_skip != 0);
        // an error AW's SLVERR right after a good AW's B, and the reverse
        cover (b_f && q_err[q_h] && cv_good_b);
        cover (b_f && !q_err[q_h] && cv_err_b);
        // a good AW's beats on wd_* right behind a dropped error AW's
        cover (wd_f && c_wd != 0 && q_err[q_h]);
    end
endmodule

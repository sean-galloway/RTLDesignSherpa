// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Formal wrapper for mc_axi4_rec_plane -- the record store's host plane, END
// TO END (memory-controllers MC-043, common-ip/docs/mc_record_store.md
// section 10 properties 5, 6, 7 at the plane's ports): host AXI4 on one side;
// on the other an ABSTRACT scheduler (issues / commits any slot the plane's
// contract allows, in any order, at any time) and an abstract DFI (read data
// returned in issue order after any delay; write drain taken at any rate).
// Data is an ADDRESS TAG: every DFI read beat carries the beat address its
// burst was issued for (rebuilt from the slot's bank / row / col at issue
// through the inverse of the mapper layout), and every host W beat carries
// its own beat address plus its AW's sequence number. A misplaced column, a
// wrong beat window, a lost / duplicated / reordered burst or beat is a wrong
// tag at a port.
//
// F_RD (reads only; AW / W idle):
//   * every R beat is the next beat its id owes: same-id ARs in AR order, each
//     AR's beats in address order, data = that beat's address (so the beats
//     come from the right DRAM burst, the right beat of it, skip / keep
//     dropped), RLAST exactly on the AR's last beat, OKAY; a FIXED / WRAP AR
//     gets len+1 SLVERR beats under its id (no tag);
//   * no R beat that no AR owes.
// F_WR (writes only; AR idle):
//   * every drained beat with a strobe carries the host beat of exactly the
//     address it is drained to (tag), every other drained beat has strobe 0
//     (the skip / keep padding); strobes are all-ones or zero;
//   * one B per AW in AW order, the AW's id, SLVERR exactly for FIXED / WRAP,
//     and a good AW's B only after every one of its len+1 beats has drained
//     exactly once (counted per AW);
// Scheduler contract assumed (the pick core's side, proved by mc_rec_pick):
// a read issue names a live slot whose same-id gate is open
// (rd_slot_x_o COLOK); a write commit names a schedulable slot.
// Geometry: 2 records per direction, 2 W pool slots, read return FIFO 2 bursts, 2
// banks, 2-byte beats, 2 beats per DRAM burst, 16-byte page (COL_WIDTH 3,
// 2-byte device word), bank_lsb free (>= 1); AxLEN <= LMAX; 1-bit id.
`timescale 1ns / 1ps
module formal_rec_plane #(
    parameter bit F_RD = 1'b0,
    parameter bit F_WR = 1'b0,
    parameter int LMAX = 3,
    parameter int QD   = 4
) (
    input logic aclk,
    input logic aresetn
);
    localparam int IW = 1, AW = 10, DW = 16, SW = 2, BPB = 2;
    localparam int NB = 2, BKW = 1, RW = 5, CW = 3, NE = 2, PTRW = 1, HXW = 5;   // = mc_common_pkg::MC_HX_W. yosys reads this harness without the package (the flat is sv2v'd, the package gone), so the reference never elaborated ("Non-constant range", every task ERROR since e16cf6c1d); if the package width moves, the DUT's rd_slot_x port moves with it and the connection below no longer fits
    localparam int QW = $clog2(QD);
    localparam int MC_HX_COLOK = 2;

    (* anyseq *) logic          f_awvalid, f_wvalid, f_bready, f_arvalid, f_rready;
    (* anyseq *) logic          f_iss, f_cmt, f_ret, f_drdy;
    (* anyseq *) logic [PTRW-1:0] f_iss_slot, f_cmt_slot;
    (* anyseq *) logic [IW-1:0] f_awid, f_arid;
    (* anyseq *) logic [AW-1:0] f_awaddr, f_araddr;
    (* anyseq *) logic [7:0]    f_awlen, f_arlen;
    (* anyseq *) logic [1:0]    f_awburst, f_arburst;
    (* anyconst *) logic [4:0]  blsb;

    // ---- reset once
    initial assume (!aresetn);
    logic r_up = 1'b0;
    always @(posedge aclk) r_up <= r_up || aresetn;
    always_comb if (r_up) assume (aresetn);
    always_comb assume (blsb >= 5'd1);

    // ---- DUT ports
    logic s_awready, s_wready, s_bvalid, s_arready, s_rvalid, s_rlast;
    logic [IW-1:0] s_bid, s_rid;
    logic [1:0]    s_bresp, s_rresp;
    logic [DW-1:0] s_rdata;
    logic [NE-1:0] wr_sch_valid, rd_sch_valid;
    logic [NE-1:0] wr_sch_pend;
    logic [NE*NE-1:0] wr_sch_older;
    // the write head records (mc_common_pkg mc_head_rec_t, 17 bits a bank,
    // MSB first: vld, slot[8], behind_empty, behind_same_row, age_exceed,
    // hit, gated, more, more2, gsoon)
    localparam int HRW = 17;
    logic [NB*HRW-1:0] wr_head;
    logic [NE*BKW-1:0] wr_sch_bank, rd_sch_bank;
    logic [NE*RW-1:0]  wr_sch_row, rd_sch_row;
    logic [NE*CW-1:0]  wr_sch_col, rd_sch_col;
    logic [NE*HXW-1:0] rd_slot_x;
    logic wr_cmt_ready, wr_cmt_now, rd_iss_ready;
    logic cm_valid, cm_last;
    logic [DW-1:0] cm_data;
    logic [SW-1:0] cm_strb;
    logic ret_ready, orphan, busy;

    // ---- host AW / AR: valid/ready stability, LMAX, 1 KB window, shadow room
    logic r_aw_wait, r_ar_wait;
    logic [IW-1:0] r_awid, r_arid; logic [AW-1:0] r_awaddr, r_araddr;
    logic [7:0] r_awlen, r_arlen; logic [1:0] r_awburst, r_arburst;
    logic [QW:0] aq_n, rq_n;
    always_comb begin
        assume (f_awlen <= 8'(LMAX) && f_arlen <= 8'(LMAX));
        assume ({1'b0, f_awaddr} + ({3'b0, f_awlen} + 11'd1) * 11'd2 <= 11'h400);
        assume ({1'b0, f_araddr} + ({3'b0, f_arlen} + 11'd1) * 11'd2 <= 11'h400);
        if (!F_WR) assume (!f_awvalid && !f_wvalid);
        if (!F_RD) assume (!f_arvalid && !f_iss);
        if (f_awvalid) assume (aq_n < (QW+1)'(QD));
        if (f_arvalid) assume (rq_n < (QW+1)'(QD));
        if (r_aw_wait) begin
            assume (f_awvalid);
            assume (f_awid == r_awid && f_awaddr == r_awaddr && f_awlen == r_awlen && f_awburst == r_awburst);
        end
        if (r_ar_wait) begin
            assume (f_arvalid);
            assume (f_arid == r_arid && f_araddr == r_araddr && f_arlen == r_arlen && f_arburst == r_arburst);
        end
    end

    // ---- the mapper layout, inverted: (bank, row, col) -> byte address
    wire [4:0] kc = (blsb > 5'(CW)) ? 5'(CW) : blsb;
    function automatic logic [AW-1:0] baddr(input logic [BKW-1:0] b, input logic [RW-1:0] r,
                                            input logic [CW-1:0] c, input logic [4:0] k);
        logic [8:0] wa;
        wa = (9'(r) << 4) | (9'(c >> k) << (k + 5'd1)) | (9'(b) << k) | (9'(c) & ((9'd1 << k) - 9'd1));
        baddr = {wa, 1'b0};
    endfunction

    function automatic logic [QW-1:0] ph(input logic [QW-1:0] h, input int i);
        ph = h + QW'(i);
    endfunction

    // =====================================================================
    // READ side
    // =====================================================================
    // AR shadow, AR order; an entry leaves at its RLAST on R
    logic [IW-1:0] rq_id [QD]; logic [8:0] rq_beat0 [QD]; logic [7:0] rq_len [QD];
    logic rq_err [QD]; logic [7:0] rq_got [QD]; logic rq_live [QD];
    logic [QW-1:0] rq_t;                        // allocation pointer (circular)
    // the oldest live entry of id d (QD = none)
    function automatic logic [QW:0] oldest_of(input logic d);
        oldest_of = QD;
        for (int i = QD - 1; i >= 0; i--)
            if (rq_live[ph(rq_t, i)] && rq_id[ph(rq_t, i)] == d) oldest_of = (QW+1)'(i);
    endfunction
    // read issue: a live slot with its gate open; return-FIFO room is the plane's ready
    wire iss_ok  = rd_sch_valid[f_iss_slot] && rd_slot_x[f_iss_slot*HXW + MC_HX_COLOK];
    wire iss_v   = f_iss && iss_ok;
    wire iss_f   = iss_v && rd_iss_ready;
    wire [AW-1:0] iss_addr = baddr(rd_sch_bank[f_iss_slot*BKW +: BKW], rd_sch_row[f_iss_slot*RW +: RW],
                                   rd_sch_col[f_iss_slot*CW +: CW], kc);
    // DFI return queue (issue order), from two cycles after the issue (a
    // conservative DFI: the return FIFO takes a beat from the cycle after the
    // issue; the real DFI return is many cycles later)
    localparam int DQ = 4;
    logic [AW-1:0] dq_addr [DQ]; logic [2:0] dq_n; logic dq_new; logic r_rbeat;
    wire ret_v = f_ret && (dq_n > (dq_new ? 3'd1 : 3'd0));
    wire ret_f = ret_v && ret_ready;
    wire [AW-1:0] ret_baddr = dq_addr[0] + AW'({r_rbeat, 1'b0});

    // =====================================================================
    // WRITE side
    // =====================================================================
    logic [IW-1:0] aq_id [QD]; logic [8:0] aq_beat0 [QD]; logic [7:0] aq_len [QD];
    logic aq_err [QD]; logic [7:0] aq_wsent [QD]; logic aq_wall [QD]; logic [8:0] aq_drn [QD];
    logic [QW-1:0] aq_h;                        // head = oldest without a B
    logic [2:0]    aq_seq [QD]; logic [2:0] s_aseq;
    logic [8:0]    drn_cnt [8];                 // strobed beats drained, per AW sequence number
    logic [QW:0] c_w;
    always_comb begin
        c_w = QD;
        for (int i = QD - 1; i >= 0; i--) if (i < aq_n && !aq_wall[ph(aq_h, i)]) c_w = (QW+1)'(i);
    end
    wire [QW-1:0] p_w   = ph(aq_h, c_w);
    wire          w_has = (c_w != QD);
    wire          w_wv  = f_wvalid && w_has;
    wire [7:0]    w_wb  = aq_wsent[p_w];
    wire [8:0]    w_ba  = aq_beat0[p_w] + 9'(w_wb);       // the beat's address / 2
    wire [DW-1:0] w_wd  = {4'b0, aq_seq[p_w], w_ba};
    logic r_w_wait;
    always_comb if (r_w_wait) assume (f_wvalid);

    // write commit: a schedulable slot; the drain queue in commit order
    wire cmt_v = f_cmt && wr_sch_valid[f_cmt_slot];
    wire cmt_f = cmt_v && wr_cmt_now;
    wire [AW-1:0] cmt_addr = baddr(wr_sch_bank[f_cmt_slot*BKW +: BKW], wr_sch_row[f_cmt_slot*RW +: RW],
                                   wr_sch_col[f_cmt_slot*CW +: CW], kc);
    logic [AW-1:0] cq_addr [DQ]; logic [2:0] cq_n; logic r_dbeat;
    wire drn_f = cm_valid && f_drdy;
    wire [AW-1:0] drn_baddr = cq_addr[0] + AW'({r_dbeat, 1'b0});

    mc_axi4_rec_plane #(
        .AXI_ID_WIDTH(IW), .AXI_ADDR_WIDTH(AW), .AXI_DATA_WIDTH(DW), .AXI_USER_WIDTH(1),
        .NUM_RANKS(1), .NUM_BANKS(NB), .ROW_WIDTH(RW), .COL_WIDTH(CW), .BYTE_OFFSET_WIDTH(1),
        .AXI_BEATS_PER_BURST(BPB), .COL_STRIDE(2), .NUM_ENTRIES(NE), .N_SRAM_SLOTS(2),
        .RD_RET_DEPTH(2), .AGE_WIDTH(3), .BANK_CNT(1'b0)
    ) dut (
        .aclk(aclk), .aresetn(aresetn), .bank_lsb_i(blsb), .hash_en_i(1'b0), .hash_seed_i(8'd0),
        .s_axi_awid(f_awid), .s_axi_awaddr(f_awaddr), .s_axi_awlen(f_awlen), .s_axi_awsize(3'd1),
        .s_axi_awburst(f_awburst), .s_axi_awlock(1'b0), .s_axi_awcache(4'd0), .s_axi_awprot(3'd0),
        .s_axi_awqos(4'd0), .s_axi_awregion(4'd0), .s_axi_awuser(1'b0),
        .s_axi_awvalid(f_awvalid), .s_axi_awready(s_awready),
        .s_axi_wdata(w_wd), .s_axi_wstrb(2'b11), .s_axi_wlast(w_wb == aq_len[p_w]), .s_axi_wuser(1'b0),
        .s_axi_wvalid(w_wv), .s_axi_wready(s_wready),
        .s_axi_bid(s_bid), .s_axi_bresp(s_bresp), .s_axi_buser(), .s_axi_bvalid(s_bvalid),
        .s_axi_bready(f_bready),
        .s_axi_arid(f_arid), .s_axi_araddr(f_araddr), .s_axi_arlen(f_arlen), .s_axi_arsize(3'd1),
        .s_axi_arburst(f_arburst), .s_axi_arlock(1'b0), .s_axi_arcache(4'd0), .s_axi_arprot(3'd0),
        .s_axi_arqos(4'd0), .s_axi_arregion(4'd0), .s_axi_aruser(1'b0),
        .s_axi_arvalid(f_arvalid), .s_axi_arready(s_arready),
        .s_axi_rid(s_rid), .s_axi_rdata(s_rdata), .s_axi_rresp(s_rresp), .s_axi_rlast(s_rlast),
        .s_axi_ruser(), .s_axi_rvalid(s_rvalid), .s_axi_rready(f_rready),
        .sched_age_thresh_i(8'd0),
        .wr_sch_valid_o(wr_sch_valid), .wr_sch_pend_o(wr_sch_pend), .wr_sch_bank_o(wr_sch_bank),
        .wr_sch_row_o(wr_sch_row), .wr_sch_col_o(wr_sch_col), .wr_sch_older_o(wr_sch_older),
        .wr_sch_age_exceed_o(), .wr_sch_qos_o(),
        .rd_sch_valid_o(rd_sch_valid), .rd_sch_bank_o(rd_sch_bank), .rd_sch_row_o(rd_sch_row),
        .rd_sch_col_o(rd_sch_col), .rd_sch_older_o(), .rd_sch_age_exceed_o(), .rd_sch_qos_o(),
        .rd_slot_x_o(rd_slot_x), .wr_slot_x_o(), .rd_push_id_o(), .wr_push_id_o(),
        .bank_row_active_i('0), .bank_open_row_i('0),
        .wr_head_o(wr_head), .wr_head2_o(), .rd_head_o(), .rd_head2_o(), .wr_lu_o(), .rd_lu_o(),
        .wr_bank_cnt_o(), .rd_bank_cnt_o(),
        .wr_sch_blk_i('0), .rd_sch_blk_i('0), .sch_blk_act_i(1'b0), .sch_blk_chg_i(1'b0),
        .wr_commit_valid_i(cmt_v), .wr_commit_slot_i(f_cmt_slot), .wr_commit_ready_o(wr_cmt_ready),
        .wr_commit_ready_now_o(wr_cmt_now),
        .rd_issue_valid_i(iss_v), .rd_issue_slot_i(f_iss_slot), .rd_issue_ready_o(rd_iss_ready),
        .wr_cm_rd_valid_o(cm_valid), .wr_cm_rd_ready_i(f_drdy), .wr_cm_rd_data_o(cm_data),
        .wr_cm_rd_strb_o(cm_strb), .wr_cm_rd_last_o(cm_last),
        .rd_dfi_ret_valid_i(ret_v), .rd_dfi_ret_ready_o(ret_ready),
        .rd_dfi_ret_data_i(DW'(ret_baddr >> 1)), .rd_dfi_ret_resp_i(2'b00),
        .rd_dfi_ret_last_i(r_rbeat == 1'b1),
        .ev_aw_stall_o(), .ev_ar_stall_o(), .ev_ring_full_o(), .dbg_aw_slverr_o(), .dbg_ar_slverr_o(),
        .dbg_ret_orphan_o(orphan), .busy_o(busy),
        .agg_wr_merge_o(), .agg_rd_merge_o()
    );

    wire aw_f = f_awvalid && s_awready;
    wire ar_f = f_arvalid && s_arready;
    wire w_f  = w_wv && s_wready;
    wire b_f  = s_bvalid && f_bready;
    wire r_f  = s_rvalid && f_rready;

    // R attribution: the oldest live AR of R's id
    wire [QW:0]   c_r = oldest_of(s_rid);
    wire [QW-1:0] p_r = ph(rq_t, c_r);

    always @(posedge aclk) begin
        if (!aresetn) begin
            r_aw_wait <= 0; r_ar_wait <= 0; r_w_wait <= 0;
            aq_n <= 0; aq_h <= 0; s_aseq <= 0; rq_n <= 0; rq_t <= 0;
            dq_n <= 0; dq_new <= 0; r_rbeat <= 0; cq_n <= 0; r_dbeat <= 0;
            for (int j = 0; j < QD; j++) begin rq_live[j] <= 0; aq_wall[j] <= 1; end
            for (int j = 0; j < 8; j++) drn_cnt[j] <= 0;
        end else begin
            r_aw_wait <= f_awvalid && !s_awready; r_ar_wait <= f_arvalid && !s_arready;
            r_awid <= f_awid; r_awaddr <= f_awaddr; r_awlen <= f_awlen; r_awburst <= f_awburst;
            r_arid <= f_arid; r_araddr <= f_araddr; r_arlen <= f_arlen; r_arburst <= f_arburst;
            r_w_wait <= w_wv && !s_wready;
            // ---- reads
            if (ar_f) begin
                // ARs are kept in age order from rq_t; a freed slot is reused
                // only once every older slot is free, so the ring stays ordered
                rq_id   [ph(rq_t, rq_n)] <= f_arid;
                rq_beat0[ph(rq_t, rq_n)] <= f_araddr[AW-1:1];
                rq_len  [ph(rq_t, rq_n)] <= f_arlen;
                rq_err  [ph(rq_t, rq_n)] <= (f_arburst != 2'b01);
                rq_got  [ph(rq_t, rq_n)] <= 0;
                rq_live [ph(rq_t, rq_n)] <= 1;
            end
            if (r_f) begin
                rq_got[p_r] <= rq_got[p_r] + 8'd1;
                if (s_rlast) rq_live[p_r] <= 0;
            end
            // compact: drop freed entries at the oldest end
            begin
                logic [QW:0] adv;
                adv = 0;
                for (int i = 0; i < QD; i++)
                    if (adv == (QW+1)'(i) && (QW+1)'(i) < rq_n &&
                        !(rq_live[ph(rq_t, i)] && !(r_f && s_rlast && c_r == (QW+1)'(i))))
                        adv = adv + 1;
                rq_t <= rq_t + QW'(adv);
                rq_n <= rq_n + (ar_f ? 1 : 0) - adv;
            end
            dq_new <= iss_f;
            if (ret_f) r_rbeat <= ~r_rbeat;
            begin
                logic pop; pop = ret_f && r_rbeat;
                if (pop) for (int i = 0; i < DQ - 1; i++) dq_addr[i] <= dq_addr[i+1];
                if (iss_f) dq_addr[dq_n - (pop ? 1 : 0)] <= iss_addr;
                dq_n <= dq_n + (iss_f ? 1 : 0) - (pop ? 1 : 0);
            end
            // ---- writes
            if (aw_f) begin
                aq_id   [ph(aq_h, aq_n)] <= f_awid;
                aq_beat0[ph(aq_h, aq_n)] <= f_awaddr[AW-1:1];
                aq_len  [ph(aq_h, aq_n)] <= f_awlen;
                aq_err  [ph(aq_h, aq_n)] <= (f_awburst != 2'b01);
                aq_wsent[ph(aq_h, aq_n)] <= 0;
                aq_wall [ph(aq_h, aq_n)] <= 0;
                aq_seq  [ph(aq_h, aq_n)] <= s_aseq;
                drn_cnt [s_aseq] <= 0;
                s_aseq <= s_aseq + 3'd1;
            end
            if (w_f) begin
                aq_wsent[p_w] <= aq_wsent[p_w] + 8'd1;
                if (w_wb == aq_len[p_w]) aq_wall[p_w] <= 1;
            end
            if (drn_f && cm_strb != 0) drn_cnt[cm_data[11:9]] <= drn_cnt[cm_data[11:9]] + 9'd1;
            if (drn_f) r_dbeat <= ~r_dbeat;
            begin
                logic pop; pop = drn_f && r_dbeat;
                if (pop) for (int i = 0; i < DQ - 1; i++) cq_addr[i] <= cq_addr[i+1];
                if (cmt_f) cq_addr[cq_n - (pop ? 1 : 0)] <= cmt_addr;
                cq_n <= cq_n + (cmt_f ? 1 : 0) - (pop ? 1 : 0);
            end
            if (b_f) aq_h <= aq_h + QW'(1);
            aq_n <= aq_n + (aw_f ? 1 : 0) - (b_f ? 1 : 0);
        end
    end

    // the seq number of a live AW (for the drain attribution)
    function automatic logic seq_live(input logic [2:0] s);
        seq_live = 1'b0;
        for (int i = 0; i < QD; i++)
            if ((QW+1)'(i) < aq_n && aq_seq[ph(aq_h, i)] == s && !aq_err[ph(aq_h, i)]) seq_live = 1'b1;
    endfunction

    always @(posedge aclk) if (aresetn) begin
        assert (!orphan);
        // ---------------- reads
        if (s_rvalid) begin
            assert (c_r != QD);                                    // owed
            if (rq_err[p_r]) begin
                assert (s_rresp == 2'b10);
            end else begin
                assert (s_rresp == 2'b00);
                assert (s_rdata == DW'(rq_beat0[p_r] + 9'(rq_got[p_r])));  // the right beat
            end
            assert (s_rlast == (rq_got[p_r] == rq_len[p_r]));      // RLAST once, on the last
        end
        // ---------------- writes
        if (cm_valid) begin
            assert (cq_n != 0);
            assert (cm_strb == 2'b00 || cm_strb == 2'b11);
            if (cm_strb != 0) begin
                assert (cm_data[8:0] == drn_baddr[AW-1:1]);         // lands at its own address
                assert (cm_data[15:12] == 4'd0 && seq_live(cm_data[11:9]));
            end
            assert (cm_last == r_dbeat);
        end
        if (s_bvalid) begin
            assert (aq_n != 0);
            assert (s_bid == aq_id[aq_h]);
            assert (s_bresp == (aq_err[aq_h] ? 2'b10 : 2'b00));
            assert (aq_wall[aq_h]);
            if (!aq_err[aq_h]) assert (drn_cnt[aq_seq[aq_h]] == {1'b0, aq_len[aq_h]} + 9'd1);
        end
    end

    // BSR (close-on-drain, MC-043 close_page half-burst group): a write head
    // whose bank holds a YOUNGER allocated record on its row -- schedulable or
    // still pending (admitted, data not in) -- reads behind_same_row, so the
    // column never carries the auto-precharge that would close the row under
    // that record (BUG-027 on records).
    genvar gb, gj;
    generate for (gb = 0; gb < NB; gb++) begin : g_bsr
        wire [HRW-1:0]  h  = wr_head[gb*HRW +: HRW];
        wire [PTRW-1:0] hs = h[8 +: PTRW];
        for (gj = 0; gj < NE; gj++) begin : g_j
            wire younger_same_row = (PTRW'(gj) != hs) && (wr_sch_valid[gj] || wr_sch_pend[gj])
                                 && (wr_sch_bank[gj*BKW +: BKW] == BKW'(gb))
                                 && (wr_sch_row[gj*RW +: RW] == wr_sch_row[hs*RW +: RW])
                                 && wr_sch_older[hs*NE + gj];
            always @(posedge aclk) if (aresetn && F_WR && h[16] && younger_same_row) assert (h[6]);
        end
    end endgenerate

    // COVERS
    always @(posedge aclk) if (aresetn) begin
        if (F_RD) begin
            cover (r_f && s_rlast && !rq_err[p_r] && rq_len[p_r] != 0 && rq_beat0[p_r][0]); // unaligned AR done
            cover (r_f && s_rlast && c_r != 0);                       // R of a younger id overtakes
            cover (r_f && s_rlast && rq_err[p_r]);                    // SLVERR R
        end
        if (F_WR) begin
            cover (b_f && !aq_err[aq_h] && aq_len[aq_h] != 0 && aq_beat0[aq_h][0]); // unaligned AW B
            cover (b_f && aq_err[aq_h]);
            cover (drn_f && cm_strb == 0);                            // a padded beat
            // BSR reached: a head with a younger same-row record still pending
            cover (wr_head[HRW-1] && wr_head[6] && |wr_sch_pend && !wr_head[HRW-9 +: 1]
                   && wr_sch_pend[1] && wr_sch_bank[BKW +: BKW] == 0
                   && wr_sch_row[RW +: RW] == wr_sch_row[0 +: RW] && wr_sch_older[1]);
        end
    end
endmodule

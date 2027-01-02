// SPDX-License-Identifier: MIT
// SPDX-FileCopyrightText: 2026 sean galloway
//
// Port-level handshake proof for amber_pair_fabric (amber ISSUE-001 / jet ISSUE-006).
// Every input is free; the environment is held only to the AXI/ACE source
// rules (VALID and payload stable until READY, a response only when one is
// owed) and to the fabric header's snoop-responder contract (CR with
// DataTransfer only after the whole line went out on CD). No assumption
// about the attached cache's internal behavior.

`default_nettype none

module formal_amber_pair_fabric (
    input wire clk
);
    reg rst_n = 1'b0;
    reg f_past = 1'b0;
    always @(posedge clk) begin
        rst_n  <= 1'b1;
        f_past <= 1'b1;
    end

    (* anyseq *) wire [2:0] c0_arid;
    (* anyseq *) wire [7:0] c0_araddr;
    (* anyseq *) wire [7:0] c0_arlen;
    (* anyseq *) wire [2:0] c0_arsize;
    (* anyseq *) wire [1:0] c0_arburst;
    (* anyseq *) wire c0_arlock;
    (* anyseq *) wire [3:0] c0_arcache;
    (* anyseq *) wire [2:0] c0_arprot;
    (* anyseq *) wire [3:0] c0_arqos;
    (* anyseq *) wire [3:0] c0_arregion;
    (* anyseq *) wire c0_aruser;
    (* anyseq *) wire c0_arvalid;
    wire c0_arready;
    wire [2:0] c0_rid;
    wire [31:0] c0_rdata;
    wire [1:0] c0_rresp;
    wire c0_rlast;
    wire c0_ruser;
    wire c0_rvalid;
    (* anyseq *) wire c0_rready;
    (* anyseq *) wire [2:0] c0_awid;
    (* anyseq *) wire [7:0] c0_awaddr;
    (* anyseq *) wire [7:0] c0_awlen;
    (* anyseq *) wire [2:0] c0_awsize;
    (* anyseq *) wire [1:0] c0_awburst;
    (* anyseq *) wire c0_awlock;
    (* anyseq *) wire [3:0] c0_awcache;
    (* anyseq *) wire [2:0] c0_awprot;
    (* anyseq *) wire [3:0] c0_awqos;
    (* anyseq *) wire [3:0] c0_awregion;
    (* anyseq *) wire c0_awuser;
    (* anyseq *) wire c0_awvalid;
    wire c0_awready;
    (* anyseq *) wire [31:0] c0_wdata;
    (* anyseq *) wire [3:0] c0_wstrb;
    (* anyseq *) wire c0_wlast;
    (* anyseq *) wire c0_wuser;
    (* anyseq *) wire c0_wvalid;
    wire c0_wready;
    wire [2:0] c0_bid;
    wire [1:0] c0_bresp;
    wire c0_buser;
    wire c0_bvalid;
    (* anyseq *) wire c0_bready;
    (* anyseq *) wire [2:0] c1_arid;
    (* anyseq *) wire [7:0] c1_araddr;
    (* anyseq *) wire [7:0] c1_arlen;
    (* anyseq *) wire [2:0] c1_arsize;
    (* anyseq *) wire [1:0] c1_arburst;
    (* anyseq *) wire c1_arlock;
    (* anyseq *) wire [3:0] c1_arcache;
    (* anyseq *) wire [2:0] c1_arprot;
    (* anyseq *) wire [3:0] c1_arqos;
    (* anyseq *) wire [3:0] c1_arregion;
    (* anyseq *) wire c1_aruser;
    (* anyseq *) wire c1_arvalid;
    wire c1_arready;
    wire [2:0] c1_rid;
    wire [31:0] c1_rdata;
    wire [1:0] c1_rresp;
    wire c1_rlast;
    wire c1_ruser;
    wire c1_rvalid;
    (* anyseq *) wire c1_rready;
    (* anyseq *) wire [2:0] c1_awid;
    (* anyseq *) wire [7:0] c1_awaddr;
    (* anyseq *) wire [7:0] c1_awlen;
    (* anyseq *) wire [2:0] c1_awsize;
    (* anyseq *) wire [1:0] c1_awburst;
    (* anyseq *) wire c1_awlock;
    (* anyseq *) wire [3:0] c1_awcache;
    (* anyseq *) wire [2:0] c1_awprot;
    (* anyseq *) wire [3:0] c1_awqos;
    (* anyseq *) wire [3:0] c1_awregion;
    (* anyseq *) wire c1_awuser;
    (* anyseq *) wire c1_awvalid;
    wire c1_awready;
    (* anyseq *) wire [31:0] c1_wdata;
    (* anyseq *) wire [3:0] c1_wstrb;
    (* anyseq *) wire c1_wlast;
    (* anyseq *) wire c1_wuser;
    (* anyseq *) wire c1_wvalid;
    wire c1_wready;
    wire [2:0] c1_bid;
    wire [1:0] c1_bresp;
    wire c1_buser;
    wire c1_bvalid;
    (* anyseq *) wire c1_bready;
    wire [7:0] s0_acaddr;
    wire [3:0] s0_acsnoop;
    wire [2:0] s0_acprot;
    wire s0_acvalid;
    (* anyseq *) wire s0_acready;
    (* anyseq *) wire [4:0] s0_crresp;
    (* anyseq *) wire s0_crvalid;
    wire s0_crready;
    (* anyseq *) wire [31:0] s0_cddata;
    (* anyseq *) wire s0_cdlast;
    (* anyseq *) wire s0_cdvalid;
    wire s0_cdready;
    wire [7:0] s1_acaddr;
    wire [3:0] s1_acsnoop;
    wire [2:0] s1_acprot;
    wire s1_acvalid;
    (* anyseq *) wire s1_acready;
    (* anyseq *) wire [4:0] s1_crresp;
    (* anyseq *) wire s1_crvalid;
    wire s1_crready;
    (* anyseq *) wire [31:0] s1_cddata;
    (* anyseq *) wire s1_cdlast;
    (* anyseq *) wire s1_cdvalid;
    wire s1_cdready;
    (* anyseq *) wire c0_coh_req_valid;
    (* anyseq *) wire [7:0] c0_coh_req_addr;
    (* anyseq *) wire [2:0] c0_coh_req_type;
    (* anyseq *) wire c1_coh_req_valid;
    (* anyseq *) wire [7:0] c1_coh_req_addr;
    (* anyseq *) wire [2:0] c1_coh_req_type;
    (* anyseq *) wire [3:0] peer0_state;
    (* anyseq *) wire [3:0] peer1_state;
    wire [2:0] mem_arid;
    wire [7:0] mem_araddr;
    wire [7:0] mem_arlen;
    wire [2:0] mem_arsize;
    wire [1:0] mem_arburst;
    wire mem_arlock;
    wire [3:0] mem_arcache;
    wire [2:0] mem_arprot;
    wire [3:0] mem_arqos;
    wire [3:0] mem_arregion;
    wire mem_aruser;
    wire mem_arvalid;
    (* anyseq *) wire mem_arready;
    (* anyseq *) wire [2:0] mem_rid;
    (* anyseq *) wire [31:0] mem_rdata;
    (* anyseq *) wire [1:0] mem_rresp;
    (* anyseq *) wire mem_rlast;
    (* anyseq *) wire mem_ruser;
    (* anyseq *) wire mem_rvalid;
    wire mem_rready;
    wire [2:0] mem_awid;
    wire [7:0] mem_awaddr;
    wire [7:0] mem_awlen;
    wire [2:0] mem_awsize;
    wire [1:0] mem_awburst;
    wire mem_awlock;
    wire [3:0] mem_awcache;
    wire [2:0] mem_awprot;
    wire [3:0] mem_awqos;
    wire [3:0] mem_awregion;
    wire mem_awuser;
    wire mem_awvalid;
    (* anyseq *) wire mem_awready;
    wire [31:0] mem_wdata;
    wire [3:0] mem_wstrb;
    wire mem_wlast;
    wire mem_wuser;
    wire mem_wvalid;
    (* anyseq *) wire mem_wready;
    (* anyseq *) wire [2:0] mem_bid;
    (* anyseq *) wire [1:0] mem_bresp;
    (* anyseq *) wire mem_buser;
    (* anyseq *) wire mem_bvalid;
    wire mem_bready;
    wire [3:0] dbg_state;
    wire dbg_grant_dir;
    wire [1:0] dbg_pend_vld;
    wire [1:0] dbg_buf_vld;
    wire [1:0] dbg_abs_pend;
    wire dbg_kill;
    wire [3:0] dbg_acsnoop;
    wire [7:0] dbg_grant_addr;

    amber_pair_fabric u_dut (
        .clk(clk),
        .rst_n(rst_n),
        .c0_arid(c0_arid),
        .c0_araddr(c0_araddr),
        .c0_arlen(c0_arlen),
        .c0_arsize(c0_arsize),
        .c0_arburst(c0_arburst),
        .c0_arlock(c0_arlock),
        .c0_arcache(c0_arcache),
        .c0_arprot(c0_arprot),
        .c0_arqos(c0_arqos),
        .c0_arregion(c0_arregion),
        .c0_aruser(c0_aruser),
        .c0_arvalid(c0_arvalid),
        .c0_arready(c0_arready),
        .c0_rid(c0_rid),
        .c0_rdata(c0_rdata),
        .c0_rresp(c0_rresp),
        .c0_rlast(c0_rlast),
        .c0_ruser(c0_ruser),
        .c0_rvalid(c0_rvalid),
        .c0_rready(c0_rready),
        .c0_awid(c0_awid),
        .c0_awaddr(c0_awaddr),
        .c0_awlen(c0_awlen),
        .c0_awsize(c0_awsize),
        .c0_awburst(c0_awburst),
        .c0_awlock(c0_awlock),
        .c0_awcache(c0_awcache),
        .c0_awprot(c0_awprot),
        .c0_awqos(c0_awqos),
        .c0_awregion(c0_awregion),
        .c0_awuser(c0_awuser),
        .c0_awvalid(c0_awvalid),
        .c0_awready(c0_awready),
        .c0_wdata(c0_wdata),
        .c0_wstrb(c0_wstrb),
        .c0_wlast(c0_wlast),
        .c0_wuser(c0_wuser),
        .c0_wvalid(c0_wvalid),
        .c0_wready(c0_wready),
        .c0_bid(c0_bid),
        .c0_bresp(c0_bresp),
        .c0_buser(c0_buser),
        .c0_bvalid(c0_bvalid),
        .c0_bready(c0_bready),
        .c1_arid(c1_arid),
        .c1_araddr(c1_araddr),
        .c1_arlen(c1_arlen),
        .c1_arsize(c1_arsize),
        .c1_arburst(c1_arburst),
        .c1_arlock(c1_arlock),
        .c1_arcache(c1_arcache),
        .c1_arprot(c1_arprot),
        .c1_arqos(c1_arqos),
        .c1_arregion(c1_arregion),
        .c1_aruser(c1_aruser),
        .c1_arvalid(c1_arvalid),
        .c1_arready(c1_arready),
        .c1_rid(c1_rid),
        .c1_rdata(c1_rdata),
        .c1_rresp(c1_rresp),
        .c1_rlast(c1_rlast),
        .c1_ruser(c1_ruser),
        .c1_rvalid(c1_rvalid),
        .c1_rready(c1_rready),
        .c1_awid(c1_awid),
        .c1_awaddr(c1_awaddr),
        .c1_awlen(c1_awlen),
        .c1_awsize(c1_awsize),
        .c1_awburst(c1_awburst),
        .c1_awlock(c1_awlock),
        .c1_awcache(c1_awcache),
        .c1_awprot(c1_awprot),
        .c1_awqos(c1_awqos),
        .c1_awregion(c1_awregion),
        .c1_awuser(c1_awuser),
        .c1_awvalid(c1_awvalid),
        .c1_awready(c1_awready),
        .c1_wdata(c1_wdata),
        .c1_wstrb(c1_wstrb),
        .c1_wlast(c1_wlast),
        .c1_wuser(c1_wuser),
        .c1_wvalid(c1_wvalid),
        .c1_wready(c1_wready),
        .c1_bid(c1_bid),
        .c1_bresp(c1_bresp),
        .c1_buser(c1_buser),
        .c1_bvalid(c1_bvalid),
        .c1_bready(c1_bready),
        .s0_acaddr(s0_acaddr),
        .s0_acsnoop(s0_acsnoop),
        .s0_acprot(s0_acprot),
        .s0_acvalid(s0_acvalid),
        .s0_acready(s0_acready),
        .s0_crresp(s0_crresp),
        .s0_crvalid(s0_crvalid),
        .s0_crready(s0_crready),
        .s0_cddata(s0_cddata),
        .s0_cdlast(s0_cdlast),
        .s0_cdvalid(s0_cdvalid),
        .s0_cdready(s0_cdready),
        .s1_acaddr(s1_acaddr),
        .s1_acsnoop(s1_acsnoop),
        .s1_acprot(s1_acprot),
        .s1_acvalid(s1_acvalid),
        .s1_acready(s1_acready),
        .s1_crresp(s1_crresp),
        .s1_crvalid(s1_crvalid),
        .s1_crready(s1_crready),
        .s1_cddata(s1_cddata),
        .s1_cdlast(s1_cdlast),
        .s1_cdvalid(s1_cdvalid),
        .s1_cdready(s1_cdready),
        .c0_coh_req_valid(c0_coh_req_valid),
        .c0_coh_req_addr(c0_coh_req_addr),
        .c0_coh_req_type(c0_coh_req_type),
        .c1_coh_req_valid(c1_coh_req_valid),
        .c1_coh_req_addr(c1_coh_req_addr),
        .c1_coh_req_type(c1_coh_req_type),
        .peer0_state(peer0_state),
        .peer1_state(peer1_state),
        .mem_arid(mem_arid),
        .mem_araddr(mem_araddr),
        .mem_arlen(mem_arlen),
        .mem_arsize(mem_arsize),
        .mem_arburst(mem_arburst),
        .mem_arlock(mem_arlock),
        .mem_arcache(mem_arcache),
        .mem_arprot(mem_arprot),
        .mem_arqos(mem_arqos),
        .mem_arregion(mem_arregion),
        .mem_aruser(mem_aruser),
        .mem_arvalid(mem_arvalid),
        .mem_arready(mem_arready),
        .mem_rid(mem_rid),
        .mem_rdata(mem_rdata),
        .mem_rresp(mem_rresp),
        .mem_rlast(mem_rlast),
        .mem_ruser(mem_ruser),
        .mem_rvalid(mem_rvalid),
        .mem_rready(mem_rready),
        .mem_awid(mem_awid),
        .mem_awaddr(mem_awaddr),
        .mem_awlen(mem_awlen),
        .mem_awsize(mem_awsize),
        .mem_awburst(mem_awburst),
        .mem_awlock(mem_awlock),
        .mem_awcache(mem_awcache),
        .mem_awprot(mem_awprot),
        .mem_awqos(mem_awqos),
        .mem_awregion(mem_awregion),
        .mem_awuser(mem_awuser),
        .mem_awvalid(mem_awvalid),
        .mem_awready(mem_awready),
        .mem_wdata(mem_wdata),
        .mem_wstrb(mem_wstrb),
        .mem_wlast(mem_wlast),
        .mem_wuser(mem_wuser),
        .mem_wvalid(mem_wvalid),
        .mem_wready(mem_wready),
        .mem_bid(mem_bid),
        .mem_bresp(mem_bresp),
        .mem_buser(mem_buser),
        .mem_bvalid(mem_bvalid),
        .mem_bready(mem_bready),
        .dbg_state(dbg_state),
        .dbg_grant_dir(dbg_grant_dir),
        .dbg_pend_vld(dbg_pend_vld),
        .dbg_buf_vld(dbg_buf_vld),
        .dbg_abs_pend(dbg_abs_pend),
        .dbg_kill(dbg_kill),
        .dbg_acsnoop(dbg_acsnoop),
        .dbg_grant_addr(dbg_grant_addr)
    );

    // Which source owns the memory write burst, seen at the pins only:
    // 0/1 = that cache's AW handshook with it, 2 = fabric absorption.
    reg [1:0] r_wsrc = 2'd2;
    reg       r_b_owed = 1'b0;   // mem AW taken, B not yet transferred
    reg       r_w_done = 1'b0;   // mem WLAST taken, B not yet transferred
    reg       r_rd_owed = 1'b0;  // mem AR taken, RLAST not yet transferred
    reg [1:0] r_sn_owed = 2'b0;  // AC taken, CR not yet transferred

    // CD beats sent for the outstanding snoop (four per line at this geometry)
    reg [2:0] r_cd_n [2];
    wire [1:0] w_cd_hs = {s1_cdvalid && s1_cdready, s0_cdvalid && s0_cdready};
    wire [1:0] w_ac_hs = {s1_acvalid && s1_acready, s0_acvalid && s0_acready};
    always @(posedge clk) begin
        for (int i = 0; i < 2; i++) begin
            if (!rst_n || w_ac_hs[i]) r_cd_n[i] <= 3'd0;
            else if (w_cd_hs[i])      r_cd_n[i] <= r_cd_n[i] + 3'd1;
        end
    end

    wire w_mem_aw = mem_awvalid && mem_awready;
    wire w_mem_w  = mem_wvalid  && mem_wready;
    wire w_mem_b  = mem_bvalid  && mem_bready;

    always @(posedge clk) begin
        if (!rst_n) begin
            r_wsrc <= 2'd2; r_b_owed <= 0; r_w_done <= 0; r_rd_owed <= 0; r_sn_owed <= 0;
        end else begin
            if (w_mem_aw) begin
                r_b_owed <= 1'b1;
                r_wsrc <= (c0_awvalid && c0_awready) ? 2'd0 :
                          (c1_awvalid && c1_awready) ? 2'd1 : 2'd2;
            end
            if (w_mem_w && mem_wlast) r_w_done <= 1'b1;
            if (w_mem_b) begin r_b_owed <= 0; r_w_done <= 0; end
            if (mem_arvalid && mem_arready) r_rd_owed <= 1'b1;
            if (mem_rvalid && mem_rready && mem_rlast) r_rd_owed <= 1'b0;
            if (s0_acvalid && s0_acready) r_sn_owed[0] <= 1'b1;
            else if (s0_crvalid && s0_crready) r_sn_owed[0] <= 1'b0;
            if (s1_acvalid && s1_acready) r_sn_owed[1] <= 1'b1;
            else if (s1_crvalid && s1_crready) r_sn_owed[1] <= 1'b0;
        end
    end

    // ---- environment ------------------------------------------------
    always @(*) begin
        if (mem_bvalid) assume (r_w_done);
        if (mem_rvalid) assume (r_rd_owed);
        if (s0_crvalid || s0_cdvalid) assume (r_sn_owed[0]);
        if (s1_crvalid || s1_cdvalid) assume (r_sn_owed[1]);
        // the responder contract in the fabric header: a DataTransfer answer
        // presents CR only after the full line has gone out on CD
        if (s0_cdvalid) assume (r_cd_n[0] < 3'd4 && s0_cdlast == (r_cd_n[0] == 3'd3));
        if (s1_cdvalid) assume (r_cd_n[1] < 3'd4 && s1_cdlast == (r_cd_n[1] == 3'd3));
        if (s0_crvalid) assume (s0_crresp[0] ? r_cd_n[0] == 3'd4 : r_cd_n[0] == 3'd0);
        if (s1_crvalid) assume (s1_crresp[0] ? r_cd_n[1] == 3'd4 : r_cd_n[1] == 3'd0);
    end
    always @(posedge clk) begin
        if (f_past && rst_n && $past(rst_n)) begin
            if ($past(c0_arvalid && !c0_arready)) begin
                assume (c0_arvalid);
                assume ($stable(c0_araddr) && $stable(c0_arid) && $stable(c0_arlen));
            end
            if ($past(c0_awvalid && !c0_awready)) begin
                assume (c0_awvalid);
                assume ($stable(c0_awaddr) && $stable(c0_awid) && $stable(c0_awlen));
            end
            if ($past(c0_wvalid && !c0_wready)) begin
                assume (c0_wvalid);
                assume ($stable(c0_wdata) && $stable(c0_wstrb) && $stable(c0_wlast));
            end
            if ($past(c1_arvalid && !c1_arready)) begin
                assume (c1_arvalid);
                assume ($stable(c1_araddr) && $stable(c1_arid) && $stable(c1_arlen));
            end
            if ($past(c1_awvalid && !c1_awready)) begin
                assume (c1_awvalid);
                assume ($stable(c1_awaddr) && $stable(c1_awid) && $stable(c1_awlen));
            end
            if ($past(c1_wvalid && !c1_wready)) begin
                assume (c1_wvalid);
                assume ($stable(c1_wdata) && $stable(c1_wstrb) && $stable(c1_wlast));
            end
            if ($past(mem_rvalid && !mem_rready)) begin
                assume (mem_rvalid);
                assume ($stable(mem_rdata) && $stable(mem_rid) && $stable(mem_rlast) && $stable(mem_rresp));
            end
            if ($past(mem_bvalid && !mem_bready)) begin
                assume (mem_bvalid);
                assume ($stable(mem_bid) && $stable(mem_bresp));
            end
            if ($past(s0_crvalid && !s0_crready)) begin
                assume (s0_crvalid);
                assume ($stable(s0_crresp));
            end
            if ($past(s0_cdvalid && !s0_cdready)) begin
                assume (s0_cdvalid);
                assume ($stable(s0_cddata) && $stable(s0_cdlast));
            end
            if ($past(s1_crvalid && !s1_crready)) begin
                assume (s1_crvalid);
                assume ($stable(s1_crresp));
            end
            if ($past(s1_cdvalid && !s1_cdready)) begin
                assume (s1_cdvalid);
                assume ($stable(s1_cddata) && $stable(s1_cdlast));
            end
        end
    end

    // ---- properties -------------------------------------------------
    always @(posedge clk) begin
        if (rst_n) begin
            // AR: a pass-through AR transfers on both sides or on neither
            if (dbg_state == 4'd5) begin
                ap_ar_xfer0: assert (!(c0_arvalid && c0_arready) || (mem_arvalid && mem_arready));
                ap_ar_xfer1: assert (!(c1_arvalid && c1_arready) || (mem_arvalid && mem_arready));
            end
            // W: a write-back beat at memory is a beat at its cache
            if (w_mem_w && r_wsrc == 2'd0)
                ap_w_xfer0: assert (c0_wvalid && c0_wready && mem_wdata == c0_wdata);
            if (w_mem_w && r_wsrc == 2'd1)
                ap_w_xfer1: assert (c1_wvalid && c1_wready && mem_wdata == c1_wdata);
            if (c0_wvalid && c0_wready) ap_w_back0: assert (w_mem_w);
            if (c1_wvalid && c1_wready) ap_w_back1: assert (w_mem_w);
            // B: transfers on both sides together; no new AW while B is owed
            if (r_wsrc == 2'd0) ap_b_xfer0: assert (w_mem_b == (c0_bvalid && c0_bready));
            if (r_wsrc == 2'd1) ap_b_xfer1: assert (w_mem_b == (c1_bvalid && c1_bready));
            if (r_b_owed) ap_b_owed: assert (!mem_awvalid);
        end
        if (f_past && rst_n && $past(rst_n)) begin
            // VALID and payload of every fabric-driven channel hold until READY
            if ($past(mem_arvalid && !mem_arready))
                ap_ar_stable: assert (mem_arvalid && $stable(mem_araddr) && $stable(mem_arid));
            if ($past(mem_awvalid && !mem_awready))
                ap_aw_stable: assert (mem_awvalid && $stable(mem_awaddr) && $stable(mem_awid));
            if ($past(mem_wvalid && !mem_wready))
                ap_w_stable: assert (mem_wvalid && $stable(mem_wdata) && $stable(mem_wlast));
            if ($past(c0_bvalid && !c0_bready)) ap_b_stable0: assert (c0_bvalid);
            if ($past(c1_bvalid && !c1_bready)) ap_b_stable1: assert (c1_bvalid);
            if ($past(s0_acvalid && !s0_acready))
                ap_ac_stable0: assert (s0_acvalid && $stable(s0_acaddr) && $stable(s0_acsnoop));
            if ($past(s1_acvalid && !s1_acready))
                ap_ac_stable1: assert (s1_acvalid && $stable(s1_acaddr) && $stable(s1_acsnoop));
        end
    end

    // ---- covers: each stall of the finding is reachable, then completes
    reg r_seen_ar = 0, r_seen_w = 0, r_seen_b = 0, r_seen_ac = 0;
    always @(posedge clk) begin
        if (rst_n) begin
            if (mem_arvalid && !mem_arready) r_seen_ar <= 1'b1;
            if (r_b_owed && !r_w_done && r_wsrc != 2'd2 && mem_wready && !mem_wvalid) r_seen_w <= 1'b1;
            if (mem_bvalid && !mem_bready) r_seen_b <= 1'b1;
            if ((s0_acvalid && !s0_acready) || (s1_acvalid && !s1_acready)) r_seen_ac <= 1'b1;
            cp_ar_stall: cover (r_seen_ar && mem_arvalid && mem_arready);
            cp_w_late:   cover (r_seen_w && w_mem_w);
            cp_b_stall:  cover (r_seen_b && w_mem_b);
            cp_ac_stall: cover (r_seen_ac && ((s0_acvalid && s0_acready) || (s1_acvalid && s1_acready)));
        end
    end
endmodule

`default_nettype wire

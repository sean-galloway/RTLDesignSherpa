module arbiter_priority_encoder (
	requests_masked,
	requests_unmasked,
	any_masked_requests,
	winner,
	winner_valid
);
	reg _sv2v_0;
	parameter signed [31:0] CLIENTS = 4;
	parameter signed [31:0] N = (CLIENTS > 1 ? $clog2(CLIENTS) : 1);
	input wire [CLIENTS - 1:0] requests_masked;
	input wire [CLIENTS - 1:0] requests_unmasked;
	input wire any_masked_requests;
	output reg [N - 1:0] winner;
	output reg winner_valid;
	wire [CLIENTS - 1:0] w_priority_requests;
	assign w_priority_requests = (any_masked_requests ? requests_masked : requests_unmasked);
	generate
		if (CLIENTS == 4) begin : gen_pe_4
			always @(*) begin
				if (_sv2v_0)
					;
				casez (w_priority_requests)
					4'bzzz1: begin
						winner = 2'd0;
						winner_valid = 1'b1;
					end
					4'bzz10: begin
						winner = 2'd1;
						winner_valid = 1'b1;
					end
					4'bz100: begin
						winner = 2'd2;
						winner_valid = 1'b1;
					end
					4'b1000: begin
						winner = 2'd3;
						winner_valid = 1'b1;
					end
					default: begin
						winner = 2'd0;
						winner_valid = 1'b0;
					end
				endcase
			end
		end
		else if (CLIENTS == 8) begin : gen_pe_8
			always @(*) begin
				if (_sv2v_0)
					;
				casez (w_priority_requests)
					8'bzzzzzzz1: begin
						winner = 3'd0;
						winner_valid = 1'b1;
					end
					8'bzzzzzz10: begin
						winner = 3'd1;
						winner_valid = 1'b1;
					end
					8'bzzzzz100: begin
						winner = 3'd2;
						winner_valid = 1'b1;
					end
					8'bzzzz1000: begin
						winner = 3'd3;
						winner_valid = 1'b1;
					end
					8'bzzz10000: begin
						winner = 3'd4;
						winner_valid = 1'b1;
					end
					8'bzz100000: begin
						winner = 3'd5;
						winner_valid = 1'b1;
					end
					8'bz1000000: begin
						winner = 3'd6;
						winner_valid = 1'b1;
					end
					8'b10000000: begin
						winner = 3'd7;
						winner_valid = 1'b1;
					end
					default: begin
						winner = 3'd0;
						winner_valid = 1'b0;
					end
				endcase
			end
		end
		else if (CLIENTS == 16) begin : gen_pe_16
			always @(*) begin
				if (_sv2v_0)
					;
				casez (w_priority_requests)
					16'bzzzzzzzzzzzzzzz1: begin
						winner = 4'd0;
						winner_valid = 1'b1;
					end
					16'bzzzzzzzzzzzzzz10: begin
						winner = 4'd1;
						winner_valid = 1'b1;
					end
					16'bzzzzzzzzzzzzz100: begin
						winner = 4'd2;
						winner_valid = 1'b1;
					end
					16'bzzzzzzzzzzzz1000: begin
						winner = 4'd3;
						winner_valid = 1'b1;
					end
					16'bzzzzzzzzzzz10000: begin
						winner = 4'd4;
						winner_valid = 1'b1;
					end
					16'bzzzzzzzzzz100000: begin
						winner = 4'd5;
						winner_valid = 1'b1;
					end
					16'bzzzzzzzzz1000000: begin
						winner = 4'd6;
						winner_valid = 1'b1;
					end
					16'bzzzzzzzz10000000: begin
						winner = 4'd7;
						winner_valid = 1'b1;
					end
					16'bzzzzzzz100000000: begin
						winner = 4'd8;
						winner_valid = 1'b1;
					end
					16'bzzzzzz1000000000: begin
						winner = 4'd9;
						winner_valid = 1'b1;
					end
					16'bzzzzz10000000000: begin
						winner = 4'd10;
						winner_valid = 1'b1;
					end
					16'bzzzz100000000000: begin
						winner = 4'd11;
						winner_valid = 1'b1;
					end
					16'bzzz1000000000000: begin
						winner = 4'd12;
						winner_valid = 1'b1;
					end
					16'bzz10000000000000: begin
						winner = 4'd13;
						winner_valid = 1'b1;
					end
					16'bz100000000000000: begin
						winner = 4'd14;
						winner_valid = 1'b1;
					end
					16'b1000000000000000: begin
						winner = 4'd15;
						winner_valid = 1'b1;
					end
					default: begin
						winner = 4'd0;
						winner_valid = 1'b0;
					end
				endcase
			end
		end
		else if (CLIENTS == 32) begin : gen_pe_32
			always @(*) begin
				if (_sv2v_0)
					;
				casez (w_priority_requests)
					32'bzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz1: begin
						winner = 5'd0;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz10: begin
						winner = 5'd1;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzzzzzzzzzzzzzz100: begin
						winner = 5'd2;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzzzzzzzzzzzzz1000: begin
						winner = 5'd3;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzzzzzzzzzzzz10000: begin
						winner = 5'd4;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzzzzzzzzzzz100000: begin
						winner = 5'd5;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzzzzzzzzzz1000000: begin
						winner = 5'd6;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzzzzzzzzz10000000: begin
						winner = 5'd7;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzzzzzzzz100000000: begin
						winner = 5'd8;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzzzzzzz1000000000: begin
						winner = 5'd9;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzzzzzz10000000000: begin
						winner = 5'd10;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzzzzz100000000000: begin
						winner = 5'd11;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzzzz1000000000000: begin
						winner = 5'd12;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzzz10000000000000: begin
						winner = 5'd13;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzzz100000000000000: begin
						winner = 5'd14;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzzz1000000000000000: begin
						winner = 5'd15;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzzz10000000000000000: begin
						winner = 5'd16;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzzz100000000000000000: begin
						winner = 5'd17;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzzz1000000000000000000: begin
						winner = 5'd18;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzzz10000000000000000000: begin
						winner = 5'd19;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzzz100000000000000000000: begin
						winner = 5'd20;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzzz1000000000000000000000: begin
						winner = 5'd21;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzzz10000000000000000000000: begin
						winner = 5'd22;
						winner_valid = 1'b1;
					end
					32'bzzzzzzzz100000000000000000000000: begin
						winner = 5'd23;
						winner_valid = 1'b1;
					end
					32'bzzzzzzz1000000000000000000000000: begin
						winner = 5'd24;
						winner_valid = 1'b1;
					end
					32'bzzzzzz10000000000000000000000000: begin
						winner = 5'd25;
						winner_valid = 1'b1;
					end
					32'bzzzzz100000000000000000000000000: begin
						winner = 5'd26;
						winner_valid = 1'b1;
					end
					32'bzzzz1000000000000000000000000000: begin
						winner = 5'd27;
						winner_valid = 1'b1;
					end
					32'bzzz10000000000000000000000000000: begin
						winner = 5'd28;
						winner_valid = 1'b1;
					end
					32'bzz100000000000000000000000000000: begin
						winner = 5'd29;
						winner_valid = 1'b1;
					end
					32'bz1000000000000000000000000000000: begin
						winner = 5'd30;
						winner_valid = 1'b1;
					end
					32'b10000000000000000000000000000000: begin
						winner = 5'd31;
						winner_valid = 1'b1;
					end
					default: begin
						winner = 5'd0;
						winner_valid = 1'b0;
					end
				endcase
			end
		end
		else begin : gen_pe_generic
			always @(*) begin
				if (_sv2v_0)
					;
				winner = 1'sb0;
				winner_valid = 1'b0;
				begin : sv2v_autoblock_1
					reg signed [31:0] i;
					for (i = 0; i < CLIENTS; i = i + 1)
						if (w_priority_requests[i] && !winner_valid) begin
							winner = i[N - 1:0];
							winner_valid = 1'b1;
						end
				end
			end
		end
	endgenerate
	initial _sv2v_0 = 0;
endmodule
module arbiter_round_robin (
	clk,
	rst_n,
	block_arb,
	request,
	grant_ack,
	grant_valid,
	grant,
	grant_id,
	last_grant
);
	reg _sv2v_0;
	parameter signed [31:0] CLIENTS = 4;
	parameter signed [31:0] WAIT_GNT_ACK = 0;
	parameter signed [31:0] N = (CLIENTS > 1 ? $clog2(CLIENTS) : 1);
	input wire clk;
	input wire rst_n;
	input wire block_arb;
	input wire [CLIENTS - 1:0] request;
	input wire [CLIENTS - 1:0] grant_ack;
	output reg grant_valid;
	output reg [CLIENTS - 1:0] grant;
	output reg [N - 1:0] grant_id;
	output reg [CLIENTS - 1:0] last_grant;
	wire [CLIENTS - 1:0] w_requests_gated;
	wire w_any_requests;
	assign w_requests_gated = (block_arb ? {CLIENTS {1'sb0}} : request);
	assign w_any_requests = |w_requests_gated;
	function automatic signed [CLIENTS - 1:0] sv2v_cast_6D6F8_signed;
		input reg signed [CLIENTS - 1:0] inp;
		sv2v_cast_6D6F8_signed = inp;
	endfunction
	generate
		if (CLIENTS == 1) begin : gen_single_client
			wire [CLIENTS:1] sv2v_tmp_14D78;
			assign sv2v_tmp_14D78 = w_requests_gated;
			always @(*) grant = sv2v_tmp_14D78;
			wire [1:1] sv2v_tmp_6195E;
			assign sv2v_tmp_6195E = w_requests_gated[0];
			always @(*) grant_valid = sv2v_tmp_6195E;
			wire [N:1] sv2v_tmp_E4D73;
			assign sv2v_tmp_E4D73 = 1'sb0;
			always @(*) grant_id = sv2v_tmp_E4D73;
			always @(posedge clk or negedge rst_n)
				if (!rst_n)
					last_grant <= 1'sb0;
				else
					last_grant <= grant;
		end
		else begin : gen_multi_client
			wire [CLIENTS - 1:0] w_mask_decode [0:CLIENTS - 1];
			wire [CLIENTS - 1:0] w_win_mask_decode [0:CLIENTS - 1];
			genvar _gv_i_1;
			for (_gv_i_1 = 0; _gv_i_1 < CLIENTS; _gv_i_1 = _gv_i_1 + 1) begin : gen_mask_lut
				localparam i = _gv_i_1;
				assign w_mask_decode[i] = (sv2v_cast_6D6F8_signed(1) << i) - sv2v_cast_6D6F8_signed(1);
				assign w_win_mask_decode[i] = ~((sv2v_cast_6D6F8_signed(1) << (i + 1)) - sv2v_cast_6D6F8_signed(1));
			end
			reg [N - 1:0] r_last_grant_id;
			reg r_last_valid;
			reg r_pending_ack;
			reg [N - 1:0] r_pending_client;
			wire [CLIENTS - 1:0] w_requests_masked;
			wire [CLIENTS - 1:0] w_requests_unmasked;
			wire w_any_masked_requests;
			wire [CLIENTS - 1:0] w_curr_mask_decode;
			assign w_curr_mask_decode = (grant_valid ? w_win_mask_decode[grant_id] : (r_last_valid ? w_win_mask_decode[r_last_grant_id] : sv2v_cast_6D6F8_signed(1)));
			assign w_requests_masked = w_requests_gated & w_curr_mask_decode;
			assign w_requests_unmasked = w_requests_gated;
			assign w_any_masked_requests = |w_requests_masked;
			wire [N - 1:0] w_winner;
			wire w_winner_valid;
			arbiter_priority_encoder #(
				.CLIENTS(CLIENTS),
				.N(N)
			) u_priority_encoder(
				.requests_masked(w_requests_masked),
				.requests_unmasked(w_requests_unmasked),
				.any_masked_requests(w_any_masked_requests),
				.winner(w_winner),
				.winner_valid(w_winner_valid)
			);
			wire w_ack_received;
			wire w_can_grant;
			wire [CLIENTS - 1:0] w_other_requests;
			if (WAIT_GNT_ACK == 1) begin : gen_ack_optimized
				assign w_ack_received = r_pending_ack && grant_ack[r_pending_client];
				assign w_other_requests = w_requests_gated & ~(sv2v_cast_6D6F8_signed(1) << r_pending_client);
				assign w_can_grant = !r_pending_ack || w_ack_received;
			end
			else begin : gen_no_ack_optimized
				assign w_ack_received = 1'b0;
				assign w_can_grant = 1'b1;
				assign w_other_requests = 1'sb0;
			end
			wire w_should_grant;
			reg [CLIENTS - 1:0] w_next_grant;
			reg [N - 1:0] w_next_grant_id;
			wire w_next_grant_valid;
			assign w_should_grant = (w_winner_valid && w_any_requests) && w_can_grant;
			always @(*) begin
				if (_sv2v_0)
					;
				w_next_grant = 1'sb0;
				w_next_grant_id = 1'sb0;
				if (w_should_grant) begin
					w_next_grant[w_winner] = 1'b1;
					w_next_grant_id = w_winner;
				end
			end
			assign w_next_grant_valid = w_should_grant;
			always @(posedge clk or negedge rst_n)
				if (!rst_n) begin
					grant <= 1'sb0;
					grant_id <= 1'sb0;
					grant_valid <= 1'b0;
					last_grant <= 1'sb0;
					r_last_grant_id <= 1'sb0;
					r_last_valid <= 1'sb0;
					r_pending_ack <= 1'b0;
					r_pending_client <= 1'sb0;
				end
				else begin
					r_last_valid <= grant_valid;
					if (WAIT_GNT_ACK == 0) begin
						grant <= w_next_grant;
						grant_id <= w_next_grant_id;
						grant_valid <= w_next_grant_valid;
						last_grant <= grant;
						r_last_grant_id <= grant_id;
					end
					else if (grant_valid == 1'b0) begin
						grant <= w_next_grant;
						grant_id <= w_next_grant_id;
						grant_valid <= w_next_grant_valid;
						last_grant <= grant;
						r_last_grant_id <= grant_id;
						if (w_next_grant_valid) begin
							r_pending_ack <= 1'b1;
							r_pending_client <= w_next_grant_id;
						end
					end
					else if ((grant_valid == 1'b1) && !w_ack_received)
						;
					else if (((grant_valid == 1'b1) && w_ack_received) && (w_other_requests == {CLIENTS {1'sb0}})) begin
						grant <= 1'sb0;
						grant_id <= 1'sb0;
						grant_valid <= 1'b0;
						last_grant <= grant;
						r_last_grant_id <= grant_id;
						r_pending_ack <= 1'b0;
						r_pending_client <= 1'sb0;
					end
					else if (((grant_valid == 1'b1) && w_ack_received) && (w_other_requests != {CLIENTS {1'sb0}})) begin
						if (w_next_grant_valid) begin
							grant <= w_next_grant;
							grant_id <= w_next_grant_id;
							grant_valid <= w_next_grant_valid;
							last_grant <= grant;
							r_last_grant_id <= grant_id;
							r_pending_ack <= 1'b1;
							r_pending_client <= w_next_grant_id;
						end
						else begin
							grant <= 1'sb0;
							grant_id <= 1'sb0;
							grant_valid <= 1'b0;
							r_pending_ack <= 1'b0;
							r_pending_client <= 1'sb0;
						end
					end
				end
		end
	endgenerate
	initial _sv2v_0 = 0;
endmodule
module jet_pair_fabric (
	clk,
	rst_n,
	c0_arid,
	c0_araddr,
	c0_arlen,
	c0_arsize,
	c0_arburst,
	c0_arlock,
	c0_arcache,
	c0_arprot,
	c0_arqos,
	c0_arregion,
	c0_aruser,
	c0_arvalid,
	c0_arready,
	c0_rid,
	c0_rdata,
	c0_rresp,
	c0_rlast,
	c0_ruser,
	c0_rvalid,
	c0_rready,
	c0_awid,
	c0_awaddr,
	c0_awlen,
	c0_awsize,
	c0_awburst,
	c0_awlock,
	c0_awcache,
	c0_awprot,
	c0_awqos,
	c0_awregion,
	c0_awuser,
	c0_awvalid,
	c0_awready,
	c0_wdata,
	c0_wstrb,
	c0_wlast,
	c0_wuser,
	c0_wvalid,
	c0_wready,
	c0_bid,
	c0_bresp,
	c0_buser,
	c0_bvalid,
	c0_bready,
	c1_arid,
	c1_araddr,
	c1_arlen,
	c1_arsize,
	c1_arburst,
	c1_arlock,
	c1_arcache,
	c1_arprot,
	c1_arqos,
	c1_arregion,
	c1_aruser,
	c1_arvalid,
	c1_arready,
	c1_rid,
	c1_rdata,
	c1_rresp,
	c1_rlast,
	c1_ruser,
	c1_rvalid,
	c1_rready,
	c1_awid,
	c1_awaddr,
	c1_awlen,
	c1_awsize,
	c1_awburst,
	c1_awlock,
	c1_awcache,
	c1_awprot,
	c1_awqos,
	c1_awregion,
	c1_awuser,
	c1_awvalid,
	c1_awready,
	c1_wdata,
	c1_wstrb,
	c1_wlast,
	c1_wuser,
	c1_wvalid,
	c1_wready,
	c1_bid,
	c1_bresp,
	c1_buser,
	c1_bvalid,
	c1_bready,
	s0_acaddr,
	s0_acsnoop,
	s0_acprot,
	s0_acvalid,
	s0_acready,
	s0_crresp,
	s0_crvalid,
	s0_crready,
	s0_cddata,
	s0_cdlast,
	s0_cdvalid,
	s0_cdready,
	s1_acaddr,
	s1_acsnoop,
	s1_acprot,
	s1_acvalid,
	s1_acready,
	s1_crresp,
	s1_crvalid,
	s1_crready,
	s1_cddata,
	s1_cdlast,
	s1_cdvalid,
	s1_cdready,
	c0_coh_req_valid,
	c0_coh_req_addr,
	c0_coh_req_type,
	c1_coh_req_valid,
	c1_coh_req_addr,
	c1_coh_req_type,
	peer0_state,
	peer1_state,
	mem_arid,
	mem_araddr,
	mem_arlen,
	mem_arsize,
	mem_arburst,
	mem_arlock,
	mem_arcache,
	mem_arprot,
	mem_arqos,
	mem_arregion,
	mem_aruser,
	mem_arvalid,
	mem_arready,
	mem_rid,
	mem_rdata,
	mem_rresp,
	mem_rlast,
	mem_ruser,
	mem_rvalid,
	mem_rready,
	mem_awid,
	mem_awaddr,
	mem_awlen,
	mem_awsize,
	mem_awburst,
	mem_awlock,
	mem_awcache,
	mem_awprot,
	mem_awqos,
	mem_awregion,
	mem_awuser,
	mem_awvalid,
	mem_awready,
	mem_wdata,
	mem_wstrb,
	mem_wlast,
	mem_wuser,
	mem_wvalid,
	mem_wready,
	mem_bid,
	mem_bresp,
	mem_buser,
	mem_bvalid,
	mem_bready,
	dbg_state,
	dbg_grant_dir,
	dbg_pend_vld,
	dbg_buf_vld,
	dbg_abs_pend,
	dbg_kill,
	dbg_acsnoop,
	dbg_grant_addr
);
	reg _sv2v_0;
	localparam signed [31:0] l1_pkg_AMBER_ADDR_WIDTH = 32;
	localparam signed [31:0] l1_pkg_AMBER_SETS = 128;
	localparam signed [31:0] l1_pkg_AMBER_WAYS = 4;
	localparam signed [31:0] l1_pkg_AMBER_LINE_BYTES = 64;
	localparam signed [31:0] l1_pkg_AMBER_BUS_WIDTH = 64;
	localparam signed [31:0] STRB_W = 32 / 8;
	localparam signed [31:0] FILL_BEATS = 16 / STRB_W;
	localparam signed [31:0] BEAT_INDEX_WIDTH = $clog2(FILL_BEATS);
	localparam signed [31:0] IW = 3;
	localparam signed [31:0] UW = 1;
	input wire clk;
	input wire rst_n;
	input wire [IW - 1:0] c0_arid;
	input wire [8 - 1:0] c0_araddr;
	input wire [7:0] c0_arlen;
	input wire [2:0] c0_arsize;
	input wire [1:0] c0_arburst;
	input wire c0_arlock;
	input wire [3:0] c0_arcache;
	input wire [2:0] c0_arprot;
	input wire [3:0] c0_arqos;
	input wire [3:0] c0_arregion;
	input wire [UW - 1:0] c0_aruser;
	input wire c0_arvalid;
	output wire c0_arready;
	output wire [IW - 1:0] c0_rid;
	output wire [32 - 1:0] c0_rdata;
	output wire [1:0] c0_rresp;
	output wire c0_rlast;
	output wire [UW - 1:0] c0_ruser;
	output wire c0_rvalid;
	input wire c0_rready;
	input wire [IW - 1:0] c0_awid;
	input wire [8 - 1:0] c0_awaddr;
	input wire [7:0] c0_awlen;
	input wire [2:0] c0_awsize;
	input wire [1:0] c0_awburst;
	input wire c0_awlock;
	input wire [3:0] c0_awcache;
	input wire [2:0] c0_awprot;
	input wire [3:0] c0_awqos;
	input wire [3:0] c0_awregion;
	input wire [UW - 1:0] c0_awuser;
	input wire c0_awvalid;
	output wire c0_awready;
	input wire [32 - 1:0] c0_wdata;
	input wire [STRB_W - 1:0] c0_wstrb;
	input wire c0_wlast;
	input wire [UW - 1:0] c0_wuser;
	input wire c0_wvalid;
	output wire c0_wready;
	output wire [IW - 1:0] c0_bid;
	output wire [1:0] c0_bresp;
	output wire [UW - 1:0] c0_buser;
	output wire c0_bvalid;
	input wire c0_bready;
	input wire [IW - 1:0] c1_arid;
	input wire [8 - 1:0] c1_araddr;
	input wire [7:0] c1_arlen;
	input wire [2:0] c1_arsize;
	input wire [1:0] c1_arburst;
	input wire c1_arlock;
	input wire [3:0] c1_arcache;
	input wire [2:0] c1_arprot;
	input wire [3:0] c1_arqos;
	input wire [3:0] c1_arregion;
	input wire [UW - 1:0] c1_aruser;
	input wire c1_arvalid;
	output wire c1_arready;
	output wire [IW - 1:0] c1_rid;
	output wire [32 - 1:0] c1_rdata;
	output wire [1:0] c1_rresp;
	output wire c1_rlast;
	output wire [UW - 1:0] c1_ruser;
	output wire c1_rvalid;
	input wire c1_rready;
	input wire [IW - 1:0] c1_awid;
	input wire [8 - 1:0] c1_awaddr;
	input wire [7:0] c1_awlen;
	input wire [2:0] c1_awsize;
	input wire [1:0] c1_awburst;
	input wire c1_awlock;
	input wire [3:0] c1_awcache;
	input wire [2:0] c1_awprot;
	input wire [3:0] c1_awqos;
	input wire [3:0] c1_awregion;
	input wire [UW - 1:0] c1_awuser;
	input wire c1_awvalid;
	output wire c1_awready;
	input wire [32 - 1:0] c1_wdata;
	input wire [STRB_W - 1:0] c1_wstrb;
	input wire c1_wlast;
	input wire [UW - 1:0] c1_wuser;
	input wire c1_wvalid;
	output wire c1_wready;
	output wire [IW - 1:0] c1_bid;
	output wire [1:0] c1_bresp;
	output wire [UW - 1:0] c1_buser;
	output wire c1_bvalid;
	input wire c1_bready;
	output wire [8 - 1:0] s0_acaddr;
	output wire [3:0] s0_acsnoop;
	output wire [2:0] s0_acprot;
	output wire s0_acvalid;
	input wire s0_acready;
	localparam signed [31:0] l1_pkg_AMBER_CRRESP_WIDTH = 5;
	input wire [4:0] s0_crresp;
	input wire s0_crvalid;
	output wire s0_crready;
	input wire [32 - 1:0] s0_cddata;
	input wire s0_cdlast;
	input wire s0_cdvalid;
	output wire s0_cdready;
	output wire [8 - 1:0] s1_acaddr;
	output wire [3:0] s1_acsnoop;
	output wire [2:0] s1_acprot;
	output wire s1_acvalid;
	input wire s1_acready;
	input wire [4:0] s1_crresp;
	input wire s1_crvalid;
	output wire s1_crready;
	input wire [32 - 1:0] s1_cddata;
	input wire s1_cdlast;
	input wire s1_cdvalid;
	output wire s1_cdready;
	input wire c0_coh_req_valid;
	input wire [8 - 1:0] c0_coh_req_addr;
	input wire [2:0] c0_coh_req_type;
	input wire c1_coh_req_valid;
	input wire [8 - 1:0] c1_coh_req_addr;
	input wire [2:0] c1_coh_req_type;
	input wire [3:0] peer0_state;
	input wire [3:0] peer1_state;
	output wire [IW - 1:0] mem_arid;
	output wire [8 - 1:0] mem_araddr;
	output wire [7:0] mem_arlen;
	output wire [2:0] mem_arsize;
	output wire [1:0] mem_arburst;
	output wire mem_arlock;
	output wire [3:0] mem_arcache;
	output wire [2:0] mem_arprot;
	output wire [3:0] mem_arqos;
	output wire [3:0] mem_arregion;
	output wire [UW - 1:0] mem_aruser;
	output wire mem_arvalid;
	input wire mem_arready;
	input wire [IW - 1:0] mem_rid;
	input wire [32 - 1:0] mem_rdata;
	input wire [1:0] mem_rresp;
	input wire mem_rlast;
	input wire [UW - 1:0] mem_ruser;
	input wire mem_rvalid;
	output wire mem_rready;
	output wire [IW - 1:0] mem_awid;
	output wire [8 - 1:0] mem_awaddr;
	output wire [7:0] mem_awlen;
	output wire [2:0] mem_awsize;
	output wire [1:0] mem_awburst;
	output wire mem_awlock;
	output wire [3:0] mem_awcache;
	output wire [2:0] mem_awprot;
	output wire [3:0] mem_awqos;
	output wire [3:0] mem_awregion;
	output wire [UW - 1:0] mem_awuser;
	output wire mem_awvalid;
	input wire mem_awready;
	output wire [32 - 1:0] mem_wdata;
	output wire [STRB_W - 1:0] mem_wstrb;
	output wire mem_wlast;
	output wire [UW - 1:0] mem_wuser;
	output wire mem_wvalid;
	input wire mem_wready;
	input wire [IW - 1:0] mem_bid;
	input wire [1:0] mem_bresp;
	input wire [UW - 1:0] mem_buser;
	input wire mem_bvalid;
	output wire mem_bready;
	output wire [3:0] dbg_state;
	output wire dbg_grant_dir;
	output wire [1:0] dbg_pend_vld;
	output wire [1:0] dbg_buf_vld;
	output wire [1:0] dbg_abs_pend;
	output wire dbg_kill;
	output wire [3:0] dbg_acsnoop;
	output wire [8 - 1:0] dbg_grant_addr;
	initial begin
		if ((16 & (16 - 1)) != 0)
			$display("Error [%0t] /tmp/rds-canonical-repo-root/projects/components/cache-ip/jet-mesi-l1/rtl/top/jet_pair_fabric.sv:372:13 - jet_pair_fabric.<unnamed_block>.<unnamed_block>\n msg: ", $time, "jet_pair_fabric: 16 must be a power of two");
		if (((FILL_BEATS & (FILL_BEATS - 1)) != 0) || (FILL_BEATS < 2))
			$display("Error [%0t] /tmp/rds-canonical-repo-root/projects/components/cache-ip/jet-mesi-l1/rtl/top/jet_pair_fabric.sv:374:13 - jet_pair_fabric.<unnamed_block>.<unnamed_block>\n msg: ", $time, "jet_pair_fabric: 16 / 32*8 must be a power of two >= 2");
		if ((32 % 8) != 0)
			$display("Error [%0t] /tmp/rds-canonical-repo-root/projects/components/cache-ip/jet-mesi-l1/rtl/top/jet_pair_fabric.sv:376:13 - jet_pair_fabric.<unnamed_block>.<unnamed_block>\n msg: ", $time, "jet_pair_fabric: 32 must be a multiple of 8");
	end
	localparam [3:0] ACSNOOP_READ_SHARED = 4'h1;
	localparam [3:0] ACSNOOP_READ_UNIQUE = 4'h7;
	localparam [3:0] ACSNOOP_MAKE_INVALID = 4'hd;
	localparam [3:0] ACSNOOP_CLEAN_INVALID = 4'h9;
	localparam [3:0] ST_IDLE = 4'h0;
	localparam [3:0] ST_LOOKUP = 4'h2;
	localparam [3:0] ST_HIT_RD = 4'h3;
	localparam [3:0] ST_HIT_WR = 4'h4;
	localparam [3:0] ST_INIT = 4'h1;
	localparam [3:0] ST_MISS_VICTIM = 4'h5;
	localparam [3:0] ST_MISS_DRAIN = 4'h6;
	localparam [3:0] ST_MISS_FILL = 4'h7;
	localparam [3:0] ST_FILL_WRITE = 4'h8;
	localparam [3:0] ST_REPLAY = 4'h9;
	function automatic [3:0] map_snoop;
		input reg [2:0] req_type;
		case (req_type)
			3'b000, 3'b110: map_snoop = ACSNOOP_READ_SHARED;
			3'b001: map_snoop = ACSNOOP_READ_UNIQUE;
			3'b010: map_snoop = ACSNOOP_CLEAN_INVALID;
			default: map_snoop = ACSNOOP_MAKE_INVALID;
		endcase
	endfunction
	localparam signed [31:0] PEND_DEPTH = 4;
	reg [2:0] pend_cnt_q [0:1];
	reg [8 - 1:0] pend_line_q [0:1][0:3];
	reg [2:0] pend_type_q [0:1][0:3];
	reg [1:0] pend_ovf_q;
	reg [1:0] drain_vld_q;
	reg [8 - 1:0] drain_line_q [0:1];
	wire [1:0] coh_pulse_vld;
	assign coh_pulse_vld[0] = c0_coh_req_valid && (c0_coh_req_type != 3'b100);
	assign coh_pulse_vld[1] = c1_coh_req_valid && (c1_coh_req_type != 3'b100);
	reg rr_q;
	reg [1:0] buf_vld_q;
	reg g_take [0:1];
	reg g_dir;
	reg g_up [0:1];
	function automatic [0:0] sv2v_cast_1;
		input reg [0:0] inp;
		sv2v_cast_1 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_1
			reg signed [31:0] i;
			for (i = 0; i < 2; i = i + 1)
				begin
					g_take[i] = (pend_cnt_q[i] != 3'd0) && !buf_vld_q[i];
					g_up[i] = g_take[i] && (pend_type_q[i][0] == 3'b010);
				end
		end
		if (g_up[rr_q])
			g_dir = rr_q;
		else if (g_up[sv2v_cast_1(1 - rr_q)])
			g_dir = 1 - rr_q;
		else if (g_take[rr_q])
			g_dir = rr_q;
		else if (g_take[sv2v_cast_1(1 - rr_q)])
			g_dir = 1 - rr_q;
		else
			g_dir = rr_q;
	end
	wire g_valid = g_take[0] || g_take[1];
	wire g_peer = 1 - g_dir;
	function automatic peer_pending_true_miss_match;
		input reg [0:0] dir;
		input reg [8 - 1:0] addr;
		begin
			peer_pending_true_miss_match = 1'b0;
			begin : sv2v_autoblock_2
				reg signed [31:0] k;
				for (k = 0; k < PEND_DEPTH; k = k + 1)
					if (((k < pend_cnt_q[dir]) && (pend_line_q[dir][k] == addr)) && (((pend_type_q[dir][k] == 3'b000) || (pend_type_q[dir][k] == 3'b110)) || (pend_type_q[dir][k] == 3'b001)))
						peer_pending_true_miss_match = 1'b1;
			end
		end
	endfunction
	wire g_kill = peer_pending_true_miss_match(g_peer, pend_line_q[g_dir][0]);
	localparam [3:0] F_IDLE = 4'd0;
	localparam [3:0] F_AC = 4'd1;
	localparam [3:0] F_RESP = 4'd2;
	localparam [3:0] F_REPLAY_AR = 4'd3;
	localparam [3:0] F_REPLAY_R = 4'd4;
	localparam [3:0] F_PASS_AR = 4'd5;
	localparam [3:0] F_PASS_R = 4'd6;
	localparam [3:0] F_DONE = 4'd7;
	localparam [3:0] F_NODATA_AR = 4'd8;
	localparam [3:0] F_NODATA_R = 4'd9;
	reg [3:0] state_q;
	reg grant_q;
	reg [8 - 1:0] grant_addr_q;
	reg [2:0] grant_type_q;
	reg no_data_txn_q;
	reg kill_q;
	reg [3:0] acsnoop_q;
	reg [(16 * 8) - 1:0] line_buf_q [0:1];
	reg [1:0] abs_pend_vld_q;
	reg [8 - 1:0] abs_pend_addr_q [0:1];
	reg [1:0] abs_req_q;
	reg [BEAT_INDEX_WIDTH - 1:0] beat_q;
	reg [IW - 1:0] replay_rid_q;
	reg [4:0] crresp_q;
	reg r_owner_q;
	reg [7:0] beat_count_q;
	localparam [2:0] W_IDLE = 3'd0;
	localparam [2:0] W_AW = 3'd1;
	localparam [2:0] W_W = 3'd2;
	localparam [2:0] W_B = 3'd3;
	reg [2:0] wstate_q;
	reg [BEAT_INDEX_WIDTH - 1:0] w_beat_q;
	wire [1:0] c_arvalid;
	wire [1:0] c_arready;
	wire [1:0] c_rready;
	wire [IW - 1:0] c_arid [0:1];
	wire [8 - 1:0] c_araddr [0:1];
	wire [7:0] c_arlen [0:1];
	wire [2:0] c_arsize [0:1];
	wire [1:0] c_arburst [0:1];
	wire c_arlock [0:1];
	wire [3:0] c_arcache [0:1];
	wire [2:0] c_arprot [0:1];
	wire [3:0] c_arqos [0:1];
	wire [3:0] c_arregion [0:1];
	wire [UW - 1:0] c_aruser [0:1];
	assign c_arvalid = {c1_arvalid, c0_arvalid};
	assign c_rready = {c1_rready, c0_rready};
	assign c_arid[0] = c0_arid;
	assign c_arid[1] = c1_arid;
	assign c_araddr[0] = c0_araddr;
	assign c_araddr[1] = c1_araddr;
	assign c_arlen[0] = c0_arlen;
	assign c_arlen[1] = c1_arlen;
	assign c_arsize[0] = c0_arsize;
	assign c_arsize[1] = c1_arsize;
	assign c_arburst[0] = c0_arburst;
	assign c_arburst[1] = c1_arburst;
	assign c_arlock[0] = c0_arlock;
	assign c_arlock[1] = c1_arlock;
	assign c_arcache[0] = c0_arcache;
	assign c_arcache[1] = c1_arcache;
	assign c_arprot[0] = c0_arprot;
	assign c_arprot[1] = c1_arprot;
	assign c_arqos[0] = c0_arqos;
	assign c_arqos[1] = c1_arqos;
	assign c_arregion[0] = c0_arregion;
	assign c_arregion[1] = c1_arregion;
	assign c_aruser[0] = c0_aruser;
	assign c_aruser[1] = c1_aruser;
	wire [1:0] c_awvalid;
	wire [1:0] c_awready;
	wire [1:0] c_wvalid;
	wire [1:0] c_wready;
	wire [1:0] c_bready;
	wire [IW - 1:0] c_awid [0:1];
	wire [8 - 1:0] c_awaddr [0:1];
	wire [7:0] c_awlen [0:1];
	wire [2:0] c_awsize [0:1];
	wire [1:0] c_awburst [0:1];
	wire c_awlock [0:1];
	wire [3:0] c_awcache [0:1];
	wire [2:0] c_awprot [0:1];
	wire [3:0] c_awqos [0:1];
	wire [3:0] c_awregion [0:1];
	wire [UW - 1:0] c_awuser [0:1];
	wire [32 - 1:0] c_wdata [0:1];
	wire [STRB_W - 1:0] c_wstrb [0:1];
	wire c_wlast [0:1];
	wire [UW - 1:0] c_wuser [0:1];
	assign c_awvalid = {c1_awvalid, c0_awvalid};
	assign c_wvalid = {c1_wvalid, c0_wvalid};
	assign c_bready = {c1_bready, c0_bready};
	assign c_awid[0] = c0_awid;
	assign c_awid[1] = c1_awid;
	assign c_awaddr[0] = c0_awaddr;
	assign c_awaddr[1] = c1_awaddr;
	assign c_awlen[0] = c0_awlen;
	assign c_awlen[1] = c1_awlen;
	assign c_awsize[0] = c0_awsize;
	assign c_awsize[1] = c1_awsize;
	assign c_awburst[0] = c0_awburst;
	assign c_awburst[1] = c1_awburst;
	assign c_awlock[0] = c0_awlock;
	assign c_awlock[1] = c1_awlock;
	assign c_awcache[0] = c0_awcache;
	assign c_awcache[1] = c1_awcache;
	assign c_awprot[0] = c0_awprot;
	assign c_awprot[1] = c1_awprot;
	assign c_awqos[0] = c0_awqos;
	assign c_awqos[1] = c1_awqos;
	assign c_awregion[0] = c0_awregion;
	assign c_awregion[1] = c1_awregion;
	assign c_awuser[0] = c0_awuser;
	assign c_awuser[1] = c1_awuser;
	assign c_wdata[0] = c0_wdata;
	assign c_wdata[1] = c1_wdata;
	assign c_wstrb[0] = c0_wstrb;
	assign c_wstrb[1] = c1_wstrb;
	assign c_wlast[0] = c0_wlast;
	assign c_wlast[1] = c1_wlast;
	assign c_wuser[0] = c0_wuser;
	assign c_wuser[1] = c1_wuser;
	function automatic abs_match;
		input reg [8 - 1:0] addr;
		abs_match = (abs_pend_vld_q[0] && (abs_pend_addr_q[0] == addr)) || (abs_pend_vld_q[1] && (abs_pend_addr_q[1] == addr));
	endfunction
	reg [3:0] peer0_state_q;
	reg [3:0] peer1_state_q;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			peer0_state_q <= ST_INIT;
			peer1_state_q <= ST_INIT;
		end
		else begin
			peer0_state_q <= peer0_state;
			peer1_state_q <= peer1_state;
		end
	reg [3:0] peer_state_now;
	reg peer_pend_now;
	always @(*) begin
		if (_sv2v_0)
			;
		if (grant_q == 1'b0) begin
			peer_state_now = peer1_state_q;
			peer_pend_now = (pend_cnt_q[1] != 3'd0) || coh_pulse_vld[1];
		end
		else begin
			peer_state_now = peer0_state_q;
			peer_pend_now = (pend_cnt_q[0] != 3'd0) || coh_pulse_vld[0];
		end
	end
	function automatic peer_unsafe;
		input reg [3:0] st;
		peer_unsafe = (((((st == ST_INIT) || (st == ST_MISS_VICTIM)) || (st == ST_MISS_DRAIN)) || (st == ST_MISS_FILL)) || (st == ST_FILL_WRITE)) || (st == ST_REPLAY);
	endfunction
	wire peer_drain_grant = drain_vld_q[sv2v_cast_1(1 - grant_q)] && (drain_line_q[sv2v_cast_1(1 - grant_q)] == grant_addr_q);
	wire peer_safe_data = !peer_unsafe(peer_state_now) || (peer_pend_now && !peer_drain_grant);
	wire [1:0] issue_pulse = coh_pulse_vld;
	wire issue_peer_pulse_same = (issue_pulse[sv2v_cast_1(1 - grant_q)] && (((1 - grant_q) == 1'b0 ? c0_coh_req_addr : c1_coh_req_addr) == grant_addr_q)) && (((((1 - grant_q) == 1'b0 ? c0_coh_req_type : c1_coh_req_type) == 3'b000) || (((1 - grant_q) == 1'b0 ? c0_coh_req_type : c1_coh_req_type) == 3'b110)) || (((1 - grant_q) == 1'b0 ? c0_coh_req_type : c1_coh_req_type) == 3'b001));
	wire issue_kill = peer_pending_true_miss_match(sv2v_cast_1(1 - grant_q), grant_addr_q) || issue_peer_pulse_same;
	wire [3:0] issue_acsnoop = (issue_kill ? ACSNOOP_MAKE_INVALID : map_snoop(grant_type_q));
	wire peer_safe = (issue_kill && !peer_drain_grant) || peer_safe_data;
	wire [1:0] acready;
	wire [1:0] crvalid;
	wire [1:0] cdvalid;
	wire [1:0] cdlast;
	wire [9:0] crresp_w;
	wire [(2 * 32) - 1:0] cddata_w;
	assign acready = {s1_acready, s0_acready};
	assign crvalid = {s1_crvalid, s0_crvalid};
	assign cdvalid = {s1_cdvalid, s0_cdvalid};
	assign cdlast = {s1_cdlast, s0_cdlast};
	assign crresp_w = {s1_crresp, s0_crresp};
	assign cddata_w = {s1_cddata, s0_cddata};
	reg ac_held_q;
	reg [3:0] ac_snoop_q;
	wire ac_present = (state_q == F_AC) && (ac_held_q || peer_safe);
	wire [3:0] ac_snoop = (ac_held_q ? ac_snoop_q : issue_acsnoop);
	wire snoop_ac_accept = acready[sv2v_cast_1(1 - grant_q)] && ac_present;
	wire snoop_cd_beat = cdvalid[sv2v_cast_1(1 - grant_q)] && (state_q == F_RESP);
	wire snoop_cd_last = cdlast[sv2v_cast_1(1 - grant_q)];
	wire snoop_cr_accept = crvalid[sv2v_cast_1(1 - grant_q)] && (state_q == F_RESP);
	assign s0_acaddr = grant_addr_q;
	assign s1_acaddr = grant_addr_q;
	assign s0_acsnoop = ac_snoop;
	assign s1_acsnoop = ac_snoop;
	assign s0_acprot = 3'b000;
	assign s1_acprot = 3'b000;
	assign s0_acvalid = ac_present && (grant_q == 1'b1);
	assign s1_acvalid = ac_present && (grant_q == 1'b0);
	assign s0_crready = state_q == F_RESP;
	assign s1_crready = state_q == F_RESP;
	assign s0_cdready = state_q == F_RESP;
	assign s1_cdready = state_q == F_RESP;
	assign c_arready[0] = (((state_q == F_REPLAY_AR) && (grant_q == 1'b0)) || ((((state_q == F_PASS_AR) && (grant_q == 1'b0)) && !abs_match(c0_araddr)) && mem_arready)) || ((state_q == F_NODATA_AR) && (grant_q == 1'b0));
	assign c_arready[1] = (((state_q == F_REPLAY_AR) && (grant_q == 1'b1)) || ((((state_q == F_PASS_AR) && (grant_q == 1'b1)) && !abs_match(c1_araddr)) && mem_arready)) || ((state_q == F_NODATA_AR) && (grant_q == 1'b1));
	assign c0_arready = c_arready[0];
	assign c1_arready = c_arready[1];
	assign mem_arid = c_arid[grant_q];
	assign mem_araddr = c_araddr[grant_q];
	assign mem_arlen = c_arlen[grant_q];
	assign mem_arsize = c_arsize[grant_q];
	assign mem_arburst = c_arburst[grant_q];
	assign mem_arlock = c_arlock[grant_q];
	assign mem_arcache = c_arcache[grant_q];
	assign mem_arprot = c_arprot[grant_q];
	assign mem_arqos = c_arqos[grant_q];
	assign mem_arregion = c_arregion[grant_q];
	assign mem_aruser = c_aruser[grant_q];
	assign mem_arvalid = ((state_q == F_PASS_AR) && c_arvalid[grant_q]) && !abs_match(c_araddr[grant_q]);
	reg [IW - 1:0] r_rid;
	reg [32 - 1:0] r_rdata;
	reg [1:0] r_rresp;
	reg r_rlast;
	reg [UW - 1:0] r_ruser;
	reg r_rvalid;
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	function automatic signed [BEAT_INDEX_WIDTH - 1:0] sv2v_cast_9FF7F_signed;
		input reg signed [BEAT_INDEX_WIDTH - 1:0] inp;
		sv2v_cast_9FF7F_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		if (state_q == F_REPLAY_R) begin
			r_rid = replay_rid_q;
			r_rdata = line_buf_q[grant_q][sv2v_cast_32(beat_q) * 32+:32];
			r_rresp = 2'b00;
			r_rlast = beat_q == sv2v_cast_9FF7F_signed(FILL_BEATS - 1);
			r_ruser = 1'sb0;
			r_rvalid = 1'b1;
		end
		else if (state_q == F_PASS_R) begin
			r_rid = mem_rid;
			r_rdata = mem_rdata;
			r_rresp = mem_rresp;
			r_rlast = mem_rlast;
			r_ruser = mem_ruser;
			r_rvalid = mem_rvalid;
		end
		else if (state_q == F_NODATA_R) begin
			r_rid = replay_rid_q;
			r_rdata = 1'sb0;
			r_rresp = 2'b00;
			r_rlast = 1'b1;
			r_ruser = 1'sb0;
			r_rvalid = 1'b1;
		end
		else begin
			r_rid = 1'sb0;
			r_rdata = 1'sb0;
			r_rresp = 1'sb0;
			r_rlast = 1'b0;
			r_ruser = 1'sb0;
			r_rvalid = 1'b0;
		end
	end
	assign c0_rid = r_rid;
	assign c1_rid = r_rid;
	assign c0_rdata = r_rdata;
	assign c1_rdata = r_rdata;
	assign c0_rresp = r_rresp;
	assign c1_rresp = r_rresp;
	assign c0_rlast = r_rlast;
	assign c1_rlast = r_rlast;
	assign c0_ruser = r_ruser;
	assign c1_ruser = r_ruser;
	assign c0_rvalid = r_rvalid && (grant_q == 1'b0);
	assign c1_rvalid = r_rvalid && (grant_q == 1'b1);
	assign mem_rready = (state_q == F_PASS_R) && c_rready[r_owner_q];
	localparam signed [31:0] WB_OFFSET_W = $clog2(16);
	reg [1:0] aw_pres_q;
	reg [1:0] aw_yield_q;
	wire aw_same_line;
	wire [1:0] aw_younger;
	assign aw_same_line = (c_awvalid[0] && c_awvalid[1]) && (c_awaddr[0][8 - 1:WB_OFFSET_W] == c_awaddr[1][8 - 1:WB_OFFSET_W]);
	assign aw_younger[0] = aw_same_line && (aw_yield_q[0] || (aw_pres_q[1] && !aw_pres_q[0]));
	assign aw_younger[1] = aw_same_line && (aw_yield_q[1] || (aw_pres_q[0] && !aw_pres_q[1]));
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			aw_pres_q <= 1'sb0;
			aw_yield_q <= 1'sb0;
		end
		else begin
			aw_pres_q <= c_awvalid & ~{c1_awready, c0_awready};
			aw_yield_q <= aw_younger;
		end
	localparam signed [31:0] l1_pkg_AMBER_CRRESP_DT = 0;
	localparam signed [31:0] l1_pkg_AMBER_CRRESP_PD = 2;
	wire w_abs_kick = (snoop_cr_accept && crresp_w[(sv2v_cast_1(1 - grant_q) * l1_pkg_AMBER_CRRESP_WIDTH) + l1_pkg_AMBER_CRRESP_DT]) && crresp_w[(sv2v_cast_1(1 - grant_q) * l1_pkg_AMBER_CRRESP_WIDTH) + l1_pkg_AMBER_CRRESP_PD];
	function automatic abs_kick_match;
		input reg [8 - 1:0] addr;
		abs_kick_match = w_abs_kick && (grant_addr_q == addr);
	endfunction
	wire [1:0] wb_blocked;
	assign wb_blocked[0] = c0_awvalid && ((abs_match(c0_awaddr) || abs_kick_match(c0_awaddr)) || aw_younger[0]);
	assign wb_blocked[1] = c1_awvalid && ((abs_match(c1_awaddr) || abs_kick_match(c1_awaddr)) || aw_younger[1]);
	wire [3:0] w_cand;
	assign w_cand = {abs_req_q[1], abs_req_q[0], c1_awvalid && !wb_blocked[1], c0_awvalid && !wb_blocked[0]};
	wire w_gnt_valid;
	wire [3:0] w_gnt;
	wire [1:0] w_gnt_id;
	wire [3:0] w_gnt_ack;
	wire w_burst_done = ((wstate_q == W_B) && mem_bvalid) && mem_bready;
	assign w_gnt_ack = (w_burst_done ? w_gnt : 4'b0000);
	arbiter_round_robin #(
		.CLIENTS(4),
		.WAIT_GNT_ACK(1)
	) u_w_arb(
		.clk(clk),
		.rst_n(rst_n),
		.block_arb(1'b0),
		.request(w_cand),
		.grant_ack(w_gnt_ack),
		.grant_valid(w_gnt_valid),
		.grant(w_gnt),
		.grant_id(w_gnt_id),
		.last_grant()
	);
	wire w_wr_is_abs = w_gnt_id[1];
	wire [1:0] w_wr_owner = {1'b0, w_gnt_id[0]};
	function automatic [7:0] sv2v_cast_8;
		input reg [7:0] inp;
		sv2v_cast_8 = inp;
	endfunction
	function automatic [IW - 1:0] sv2v_cast_83959;
		input reg [IW - 1:0] inp;
		sv2v_cast_83959 = inp;
	endfunction
	assign mem_awid = (w_wr_is_abs ? sv2v_cast_83959(8'ha0 | sv2v_cast_8(w_wr_owner)) : c_awid[sv2v_cast_1(w_wr_owner)]);
	assign mem_awaddr = (w_wr_is_abs ? abs_pend_addr_q[sv2v_cast_1(w_wr_owner)] : c_awaddr[sv2v_cast_1(w_wr_owner)]);
	function automatic signed [7:0] sv2v_cast_8_signed;
		input reg signed [7:0] inp;
		sv2v_cast_8_signed = inp;
	endfunction
	assign mem_awlen = (w_wr_is_abs ? sv2v_cast_8_signed(FILL_BEATS - 1) : c_awlen[sv2v_cast_1(w_wr_owner)]);
	function automatic signed [2:0] sv2v_cast_3_signed;
		input reg signed [2:0] inp;
		sv2v_cast_3_signed = inp;
	endfunction
	assign mem_awsize = (w_wr_is_abs ? sv2v_cast_3_signed($clog2(STRB_W)) : c_awsize[sv2v_cast_1(w_wr_owner)]);
	assign mem_awburst = (w_wr_is_abs ? 2'b01 : c_awburst[sv2v_cast_1(w_wr_owner)]);
	assign mem_awlock = (w_wr_is_abs ? 1'b0 : c_awlock[sv2v_cast_1(w_wr_owner)]);
	assign mem_awcache = (w_wr_is_abs ? 4'b0000 : c_awcache[sv2v_cast_1(w_wr_owner)]);
	assign mem_awprot = (w_wr_is_abs ? 3'b000 : c_awprot[sv2v_cast_1(w_wr_owner)]);
	assign mem_awqos = (w_wr_is_abs ? 4'b0000 : c_awqos[sv2v_cast_1(w_wr_owner)]);
	assign mem_awregion = (w_wr_is_abs ? 4'b0000 : c_awregion[sv2v_cast_1(w_wr_owner)]);
	assign mem_awuser = (w_wr_is_abs ? {UW {1'sb0}} : c_awuser[sv2v_cast_1(w_wr_owner)]);
	assign mem_awvalid = wstate_q == W_AW;
	wire [32 - 1:0] w_data;
	wire [STRB_W - 1:0] w_strb;
	wire w_last;
	assign w_data = (w_wr_is_abs ? line_buf_q[sv2v_cast_1(w_wr_owner)][sv2v_cast_32(w_beat_q) * 32+:32] : c_wdata[sv2v_cast_1(w_wr_owner)]);
	assign w_strb = (w_wr_is_abs ? {STRB_W {1'b1}} : c_wstrb[sv2v_cast_1(w_wr_owner)]);
	assign w_last = (w_wr_is_abs ? w_beat_q == sv2v_cast_9FF7F_signed(FILL_BEATS - 1) : c_wlast[sv2v_cast_1(w_wr_owner)]);
	assign mem_wdata = w_data;
	assign mem_wstrb = w_strb;
	assign mem_wlast = w_last;
	assign mem_wuser = 1'sb0;
	assign mem_wvalid = (wstate_q == W_W) && (w_wr_is_abs || c_wvalid[sv2v_cast_1(w_wr_owner)]);
	assign c0_awready = (((wstate_q == W_AW) && !w_wr_is_abs) && (w_wr_owner == 2'd0)) && mem_awready;
	assign c1_awready = (((wstate_q == W_AW) && !w_wr_is_abs) && (w_wr_owner == 2'd1)) && mem_awready;
	assign c0_wready = (((wstate_q == W_W) && !w_wr_is_abs) && (w_wr_owner == 2'd0)) && mem_wready;
	assign c1_wready = (((wstate_q == W_W) && !w_wr_is_abs) && (w_wr_owner == 2'd1)) && mem_wready;
	assign c0_bvalid = (((wstate_q == W_B) && !w_wr_is_abs) && (w_wr_owner == 2'd0)) && mem_bvalid;
	assign c1_bvalid = (((wstate_q == W_B) && !w_wr_is_abs) && (w_wr_owner == 2'd1)) && mem_bvalid;
	assign c0_bid = mem_bid;
	assign c1_bid = mem_bid;
	assign c0_bresp = mem_bresp;
	assign c1_bresp = mem_bresp;
	assign c0_buser = mem_buser;
	assign c1_buser = mem_buser;
	assign mem_bready = (wstate_q == W_B) && (w_wr_is_abs || c_bready[sv2v_cast_1(w_wr_owner)]);
	function automatic [1:0] sv2v_cast_2;
		input reg [1:0] inp;
		sv2v_cast_2 = inp;
	endfunction
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			state_q <= F_IDLE;
			grant_q <= 1'b0;
			grant_addr_q <= 1'sb0;
			grant_type_q <= 1'sb0;
			no_data_txn_q <= 1'b0;
			kill_q <= 1'b0;
			ac_held_q <= 1'b0;
			ac_snoop_q <= 1'sb0;
			acsnoop_q <= 1'sb0;
			rr_q <= 1'b0;
			pend_cnt_q[0] <= 1'sb0;
			pend_cnt_q[1] <= 1'sb0;
			pend_ovf_q <= 1'sb0;
			drain_vld_q <= 1'sb0;
			drain_line_q[0] <= 1'sb0;
			drain_line_q[1] <= 1'sb0;
			buf_vld_q <= 1'sb0;
			line_buf_q[0] <= 1'sb0;
			line_buf_q[1] <= 1'sb0;
			abs_pend_vld_q <= 1'sb0;
			abs_pend_addr_q[0] <= 1'sb0;
			abs_pend_addr_q[1] <= 1'sb0;
			abs_req_q <= 1'sb0;
			beat_q <= 1'sb0;
			replay_rid_q <= 1'sb0;
			crresp_q <= 1'sb0;
			r_owner_q <= 1'b0;
			beat_count_q <= 1'sb0;
		end
		else begin
			begin : sv2v_autoblock_3
				reg signed [31:0] i;
				for (i = 0; i < 2; i = i + 1)
					begin : sv2v_autoblock_4
						reg push;
						reg pop;
						push = coh_pulse_vld[i];
						pop = (g_valid && (g_dir == 1'b0 ? i == 0 : i == 1)) && (state_q == F_IDLE);
						if (push && pop) begin
							begin : sv2v_autoblock_5
								reg signed [31:0] k;
								for (k = 0; k < 3; k = k + 1)
									begin
										pend_line_q[i][k] <= pend_line_q[i][k + 1];
										pend_type_q[i][k] <= pend_type_q[i][k + 1];
									end
							end
							if (pend_cnt_q[i] == sv2v_cast_3_signed(PEND_DEPTH)) begin
								pend_line_q[i][3] <= (i == 0 ? c0_coh_req_addr : c1_coh_req_addr);
								pend_type_q[i][3] <= (i == 0 ? c0_coh_req_type : c1_coh_req_type);
							end
							else begin
								pend_line_q[i][3] <= 1'sb0;
								pend_type_q[i][3] <= 1'sb0;
								pend_line_q[i][sv2v_cast_2(pend_cnt_q[i]) - 2'd1] <= (i == 0 ? c0_coh_req_addr : c1_coh_req_addr);
								pend_type_q[i][sv2v_cast_2(pend_cnt_q[i]) - 2'd1] <= (i == 0 ? c0_coh_req_type : c1_coh_req_type);
							end
						end
						else if (push) begin
							if (pend_cnt_q[i] < sv2v_cast_3_signed(PEND_DEPTH)) begin
								pend_line_q[i][sv2v_cast_2(pend_cnt_q[i])] <= (i == 0 ? c0_coh_req_addr : c1_coh_req_addr);
								pend_type_q[i][sv2v_cast_2(pend_cnt_q[i])] <= (i == 0 ? c0_coh_req_type : c1_coh_req_type);
								pend_cnt_q[i] <= pend_cnt_q[i] + 3'd1;
							end
							else
								pend_ovf_q[i] <= 1'b1;
						end
						else if (pop) begin
							begin : sv2v_autoblock_6
								reg signed [31:0] k;
								for (k = 0; k < 3; k = k + 1)
									begin
										pend_line_q[i][k] <= pend_line_q[i][k + 1];
										pend_type_q[i][k] <= pend_type_q[i][k + 1];
									end
							end
							pend_line_q[i][3] <= 1'sb0;
							pend_type_q[i][3] <= 1'sb0;
							pend_cnt_q[i] <= pend_cnt_q[i] - 3'd1;
						end
					end
			end
			if (((wstate_q == W_B) && w_wr_is_abs) && mem_bvalid)
				abs_pend_vld_q[sv2v_cast_1(w_wr_owner)] <= 1'b0;
			if (state_q == F_DONE) begin
				drain_vld_q[grant_q] <= 1'b1;
				drain_line_q[grant_q] <= grant_addr_q;
			end
			else begin
				if (drain_vld_q[0] && ((((peer0_state_q == ST_IDLE) || (peer0_state_q == ST_LOOKUP)) || (peer0_state_q == ST_HIT_RD)) || (peer0_state_q == ST_HIT_WR)))
					drain_vld_q[0] <= 1'b0;
				if (drain_vld_q[1] && ((((peer1_state_q == ST_IDLE) || (peer1_state_q == ST_LOOKUP)) || (peer1_state_q == ST_HIT_RD)) || (peer1_state_q == ST_HIT_WR)))
					drain_vld_q[1] <= 1'b0;
			end
			if (((state_q == F_DONE) && buf_vld_q[grant_q]) && !abs_pend_vld_q[grant_q])
				buf_vld_q[grant_q] <= 1'b0;
			else if ((((((wstate_q == W_B) && w_wr_is_abs) && mem_bvalid) && buf_vld_q[sv2v_cast_1(w_wr_owner)]) && !((state_q == F_REPLAY_R) && (sv2v_cast_2(grant_q) == w_wr_owner))) && !((state_q == F_REPLAY_AR) && (sv2v_cast_2(grant_q) == w_wr_owner)))
				buf_vld_q[sv2v_cast_1(w_wr_owner)] <= 1'b0;
			(* full_case, parallel_case *)
			case (state_q)
				F_IDLE:
					if (g_valid) begin
						grant_q <= g_dir;
						grant_addr_q <= pend_line_q[g_dir][0];
						grant_type_q <= pend_type_q[g_dir][0];
						no_data_txn_q <= (pend_type_q[g_dir][0] == 3'b010) || (pend_type_q[g_dir][0] == 3'b011);
						kill_q <= g_kill;
						acsnoop_q <= (g_kill ? ACSNOOP_MAKE_INVALID : map_snoop(pend_type_q[g_dir][0]));
						rr_q <= 1 - rr_q;
						beat_count_q <= 1'sb0;
						state_q <= F_AC;
					end
				F_AC: begin
					ac_held_q <= ac_present && !snoop_ac_accept;
					ac_snoop_q <= ac_snoop;
					if (snoop_ac_accept) begin
						state_q <= F_RESP;
						beat_count_q <= 1'sb0;
					end
				end
				F_RESP: begin
					if (snoop_cd_beat) begin
						line_buf_q[grant_q][sv2v_cast_32(beat_count_q) * 32+:32] <= cddata_w[sv2v_cast_1(1 - grant_q) * 32+:32];
						beat_count_q <= beat_count_q + 8'd1;
						if (snoop_cd_last)
							buf_vld_q[grant_q] <= 1'b1;
					end
					if (snoop_cr_accept) begin
						crresp_q <= crresp_w[sv2v_cast_1(1 - grant_q) * l1_pkg_AMBER_CRRESP_WIDTH+:l1_pkg_AMBER_CRRESP_WIDTH];
						if (no_data_txn_q) begin
							if (crresp_w[(sv2v_cast_1(1 - grant_q) * l1_pkg_AMBER_CRRESP_WIDTH) + l1_pkg_AMBER_CRRESP_DT] && crresp_w[(sv2v_cast_1(1 - grant_q) * l1_pkg_AMBER_CRRESP_WIDTH) + l1_pkg_AMBER_CRRESP_PD]) begin
								abs_req_q[grant_q] <= 1'b1;
								abs_pend_vld_q[grant_q] <= 1'b1;
								abs_pend_addr_q[grant_q] <= grant_addr_q;
							end
							state_q <= F_NODATA_AR;
						end
						else if (crresp_w[(sv2v_cast_1(1 - grant_q) * l1_pkg_AMBER_CRRESP_WIDTH) + l1_pkg_AMBER_CRRESP_DT]) begin
							if (crresp_w[(sv2v_cast_1(1 - grant_q) * l1_pkg_AMBER_CRRESP_WIDTH) + l1_pkg_AMBER_CRRESP_PD]) begin
								abs_req_q[grant_q] <= 1'b1;
								abs_pend_vld_q[grant_q] <= 1'b1;
								abs_pend_addr_q[grant_q] <= grant_addr_q;
							end
							state_q <= F_REPLAY_AR;
						end
						else
							state_q <= F_PASS_AR;
					end
				end
				F_REPLAY_AR:
					if (c_arvalid[grant_q]) begin
						replay_rid_q <= c_arid[grant_q];
						beat_q <= 1'sb0;
						state_q <= F_REPLAY_R;
					end
				F_REPLAY_R:
					if (c_rready[grant_q]) begin
						if (beat_q == sv2v_cast_9FF7F_signed(FILL_BEATS - 1))
							state_q <= F_DONE;
						else
							beat_q <= beat_q + sv2v_cast_9FF7F_signed(1);
					end
				F_PASS_AR:
					if (mem_arvalid && mem_arready) begin
						r_owner_q <= grant_q;
						state_q <= F_PASS_R;
					end
				F_PASS_R:
					if ((mem_rvalid && c_rready[r_owner_q]) && mem_rlast)
						state_q <= F_DONE;
				F_NODATA_AR:
					if (c_arvalid[grant_q]) begin
						replay_rid_q <= c_arid[grant_q];
						state_q <= F_NODATA_R;
					end
				F_NODATA_R:
					if (c_rready[grant_q])
						state_q <= F_DONE;
				F_DONE: state_q <= F_IDLE;
				default: state_q <= F_IDLE;
			endcase
			if (((wstate_q == W_AW) && w_wr_is_abs) && mem_awready)
				abs_req_q[sv2v_cast_1(w_wr_owner)] <= 1'b0;
		end
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			wstate_q <= W_IDLE;
			w_beat_q <= 1'sb0;
		end
		else
			(* full_case, parallel_case *)
			case (wstate_q)
				W_IDLE:
					if (w_gnt_valid) begin
						w_beat_q <= 1'sb0;
						wstate_q <= W_AW;
					end
				W_AW:
					if (mem_awready)
						wstate_q <= W_W;
				W_W:
					if (mem_wvalid && mem_wready) begin
						if (w_last)
							wstate_q <= W_B;
						else
							w_beat_q <= w_beat_q + sv2v_cast_9FF7F_signed(1);
					end
				W_B:
					if (w_burst_done)
						wstate_q <= W_IDLE;
				default: wstate_q <= W_IDLE;
			endcase
	assign dbg_state = state_q;
	assign dbg_grant_dir = grant_q;
	assign dbg_pend_vld = {pend_cnt_q[1] != 3'd0, pend_cnt_q[0] != 3'd0};
	assign dbg_buf_vld = buf_vld_q;
	assign dbg_abs_pend = abs_pend_vld_q;
	assign dbg_kill = issue_kill;
	assign dbg_acsnoop = ac_snoop;
	assign dbg_grant_addr = grant_addr_q;
	initial _sv2v_0 = 0;
endmodule

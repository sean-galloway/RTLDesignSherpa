module counter_bin (
	clk,
	rst_n,
	enable,
	counter_bin_curr,
	counter_bin_next
);
	reg _sv2v_0;
	parameter signed [31:0] WIDTH = 5;
	parameter signed [31:0] MAX = 10;
	input wire clk;
	input wire rst_n;
	input wire enable;
	output reg [WIDTH - 1:0] counter_bin_curr;
	output reg [WIDTH - 1:0] counter_bin_next;
	wire [WIDTH - 2:0] w_max_val;
	function automatic signed [((WIDTH - 2) >= 0 ? WIDTH - 1 : 3 - WIDTH) - 1:0] sv2v_cast_00F62_signed;
		input reg signed [((WIDTH - 2) >= 0 ? WIDTH - 1 : 3 - WIDTH) - 1:0] inp;
		sv2v_cast_00F62_signed = inp;
	endfunction
	assign w_max_val = sv2v_cast_00F62_signed(MAX - 1);
	always @(*) begin
		if (_sv2v_0)
			;
		if (enable) begin
			if (counter_bin_curr[WIDTH - 2:0] == w_max_val)
				counter_bin_next = {~counter_bin_curr[WIDTH - 1], {WIDTH - 1 {1'b0}}};
			else
				counter_bin_next = counter_bin_curr + 1;
		end
		else
			counter_bin_next = counter_bin_curr;
	end
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			counter_bin_curr <= 'b0;
		else
			counter_bin_curr <= counter_bin_next;
	initial _sv2v_0 = 0;
endmodule
module fifo_control (
	wr_clk,
	wr_rst_n,
	rd_clk,
	rd_rst_n,
	wr_ptr_bin,
	wdom_rd_ptr_bin,
	rd_ptr_bin,
	rdom_wr_ptr_bin,
	count,
	wr_full,
	wr_almost_full,
	rd_empty,
	rd_almost_empty
);
	parameter signed [31:0] ADDR_WIDTH = 3;
	parameter signed [31:0] DEPTH = 8;
	parameter signed [31:0] ALMOST_WR_MARGIN = 1;
	parameter signed [31:0] ALMOST_RD_MARGIN = 1;
	parameter signed [31:0] REGISTERED = 0;
	input wire wr_clk;
	input wire wr_rst_n;
	input wire rd_clk;
	input wire rd_rst_n;
	input wire [ADDR_WIDTH:0] wr_ptr_bin;
	input wire [ADDR_WIDTH:0] wdom_rd_ptr_bin;
	input wire [ADDR_WIDTH:0] rd_ptr_bin;
	input wire [ADDR_WIDTH:0] rdom_wr_ptr_bin;
	output wire [ADDR_WIDTH:0] count;
	output reg wr_full;
	output reg wr_almost_full;
	output reg rd_empty;
	output reg rd_almost_empty;
	localparam signed [31:0] D = DEPTH;
	localparam signed [31:0] AW = ADDR_WIDTH;
	localparam signed [31:0] AFULL = ALMOST_WR_MARGIN;
	localparam signed [31:0] AEMPTY = ALMOST_RD_MARGIN;
	localparam signed [31:0] AFT = D - AFULL;
	localparam signed [31:0] AET = AEMPTY;
	wire w_wdom_ptr_xor;
	wire w_rdom_ptr_xor;
	wire w_wr_full_d;
	wire w_wr_almost_full_d;
	wire w_rd_empty_d;
	wire w_rd_almost_empty_d;
	wire [AW:0] w_almost_full_count;
	wire [AW:0] w_almost_empty_count;
	assign w_wdom_ptr_xor = wr_ptr_bin[AW] ^ wdom_rd_ptr_bin[AW];
	assign w_rdom_ptr_xor = rd_ptr_bin[AW] ^ rdom_wr_ptr_bin[AW];
	assign w_wr_full_d = w_wdom_ptr_xor && (wr_ptr_bin[AW - 1:0] == wdom_rd_ptr_bin[AW - 1:0]);
	function automatic signed [((AW + 0) >= 0 ? AW + 1 : 1 - (AW + 0)) - 1:0] sv2v_cast_2BB65_signed;
		input reg signed [((AW + 0) >= 0 ? AW + 1 : 1 - (AW + 0)) - 1:0] inp;
		sv2v_cast_2BB65_signed = inp;
	endfunction
	assign w_almost_full_count = (w_wdom_ptr_xor ? (sv2v_cast_2BB65_signed(D) - wdom_rd_ptr_bin[AW - 1:0]) + wr_ptr_bin[AW - 1:0] : wr_ptr_bin[AW - 1:0] - wdom_rd_ptr_bin[AW - 1:0]);
	assign w_wr_almost_full_d = w_almost_full_count >= sv2v_cast_2BB65_signed(AFT);
	always @(posedge wr_clk or negedge wr_rst_n)
		if (!wr_rst_n) begin
			wr_full <= 'b0;
			wr_almost_full <= 'b0;
		end
		else begin
			wr_full <= w_wr_full_d;
			wr_almost_full <= w_wr_almost_full_d;
		end
	wire [ADDR_WIDTH:0] w_wr_ptr_for_empty;
	wire w_rdom_ptr_xor_for_empty;
	generate
		if (REGISTERED == 1) begin : gen_flop_mode
			reg [ADDR_WIDTH:0] r_rdom_wr_ptr_bin_delayed;
			always @(posedge rd_clk or negedge rd_rst_n)
				if (!rd_rst_n)
					r_rdom_wr_ptr_bin_delayed <= 1'sb0;
				else
					r_rdom_wr_ptr_bin_delayed <= rdom_wr_ptr_bin;
			assign w_wr_ptr_for_empty = r_rdom_wr_ptr_bin_delayed;
		end
		else begin : gen_mux_mode
			assign w_wr_ptr_for_empty = rdom_wr_ptr_bin;
		end
	endgenerate
	assign w_rdom_ptr_xor_for_empty = rd_ptr_bin[AW] ^ w_wr_ptr_for_empty[AW];
	assign w_rd_empty_d = !w_rdom_ptr_xor_for_empty && (rd_ptr_bin[AW:0] == w_wr_ptr_for_empty[AW:0]);
	assign w_almost_empty_count = (w_rdom_ptr_xor ? (sv2v_cast_2BB65_signed(D) - rd_ptr_bin[AW - 1:0]) + rdom_wr_ptr_bin[AW - 1:0] : rdom_wr_ptr_bin[AW - 1:0] - rd_ptr_bin[AW - 1:0]);
	assign w_rd_almost_empty_d = w_almost_empty_count <= sv2v_cast_2BB65_signed(AET);
	wire [ADDR_WIDTH:0] w_count;
	reg [ADDR_WIDTH:0] r_count;
	assign w_count = (w_rdom_ptr_xor ? (rdom_wr_ptr_bin[AW - 1:0] - rd_ptr_bin[AW - 1:0]) + sv2v_cast_2BB65_signed(D) : rdom_wr_ptr_bin[AW - 1:0] - rd_ptr_bin[AW - 1:0]);
	assign count = (REGISTERED == 1 ? r_count : w_count);
	always @(posedge rd_clk or negedge rd_rst_n)
		if (!rd_rst_n) begin
			rd_empty <= 'b1;
			rd_almost_empty <= 'b0;
			r_count <= 'b0;
		end
		else begin
			rd_empty <= w_rd_empty_d;
			rd_almost_empty <= w_rd_almost_empty_d;
			r_count <= w_count;
		end
endmodule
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
module gaxi_skid_buffer (
	axi_aclk,
	axi_aresetn,
	wr_valid,
	wr_ready,
	wr_data,
	count,
	rd_valid,
	rd_ready,
	rd_count,
	rd_data
);
	parameter signed [31:0] DATA_WIDTH = 32;
	parameter signed [31:0] DEPTH = 2;
	parameter [0:0] DATA_RST = 1'b0;
	parameter signed [31:0] DW = DATA_WIDTH;
	input wire axi_aclk;
	input wire axi_aresetn;
	input wire wr_valid;
	output reg wr_ready;
	input wire [DW - 1:0] wr_data;
	output wire [3:0] count;
	output reg rd_valid;
	input wire rd_ready;
	output wire [3:0] rd_count;
	output wire [DW - 1:0] rd_data;
	localparam signed [31:0] SLOTS = (DEPTH == 0 ? 1 : DEPTH);
	reg [DW - 1:0] r_data [0:SLOTS - 1];
	reg [3:0] r_data_count;
	wire w_wr_xfer;
	wire w_rd_xfer;
	assign w_wr_xfer = wr_valid & wr_ready;
	assign w_rd_xfer = rd_valid & rd_ready;
	generate
		if ((DEPTH != 0) && ((DEPTH < 2) || (DEPTH > 8))) begin : gen_depth_guard
			initial $display("Error [elaboration] /tmp/rds-canonical-repo-root/rtl/amba/gaxi/gaxi_skid_buffer.sv:129:13 - gaxi_skid_buffer.gen_depth_guard\n msg: ", "gaxi_skid_buffer: DEPTH=%0d unsupported -- must be 2..8 inclusive, or 0 (pass-through)", DEPTH);
		end
	endgenerate
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	generate
		if (DEPTH == 0) begin : g_bypass
			wire [1:1] sv2v_tmp_B1958;
			assign sv2v_tmp_B1958 = rd_ready;
			always @(*) wr_ready = sv2v_tmp_B1958;
			wire [1:1] sv2v_tmp_00E98;
			assign sv2v_tmp_00E98 = wr_valid;
			always @(*) rd_valid = sv2v_tmp_00E98;
			assign rd_data = wr_data;
			wire [4:1] sv2v_tmp_953DA;
			assign sv2v_tmp_953DA = 1'sb0;
			always @(*) r_data_count = sv2v_tmp_953DA;
			wire [DW:1] sv2v_tmp_D35D5;
			assign sv2v_tmp_D35D5 = 1'sb0;
			always @(*) r_data[0] = sv2v_tmp_D35D5;
			assign rd_count = 1'sb0;
			assign count = 1'sb0;
			wire w_bypass_unused;
			assign w_bypass_unused = &{1'b0, axi_aclk, axi_aresetn, r_data[0], r_data_count, w_wr_xfer, w_rd_xfer};
		end
		else begin : g_skid
			genvar _gv_gi_1;
			for (_gv_gi_1 = 0; _gv_gi_1 < DEPTH; _gv_gi_1 = _gv_gi_1 + 1) begin : g_slot
				localparam gi = _gv_gi_1;
				if (DATA_RST) begin : g_rst
					always @(posedge axi_aclk or negedge axi_aresetn)
						if (!axi_aresetn)
							r_data[gi] <= 1'sb0;
						else
							(* full_case, parallel_case *)
							case ({w_wr_xfer, w_rd_xfer})
								2'b10:
									if (r_data_count == gi[3:0])
										r_data[gi] <= wr_data;
								2'b01:
									if (gi < (DEPTH - 1))
										r_data[gi] <= r_data[gi + 1];
									else
										r_data[gi] <= 1'sb0;
								2'b11:
									if ((r_data_count >= 1) && (gi[3:0] == (r_data_count - 4'd1)))
										r_data[gi] <= wr_data;
									else if (gi < (DEPTH - 1))
										r_data[gi] <= r_data[gi + 1];
									else
										r_data[gi] <= 1'sb0;
								default:
									;
							endcase
				end
				else begin : g_norst
					always @(posedge axi_aclk)
						(* full_case, parallel_case *)
						case ({w_wr_xfer, w_rd_xfer})
							2'b10:
								if (r_data_count == gi[3:0])
									r_data[gi] <= wr_data;
							2'b01:
								if (gi < (DEPTH - 1))
									r_data[gi] <= r_data[gi + 1];
							2'b11:
								if ((r_data_count >= 1) && (gi[3:0] == (r_data_count - 4'd1)))
									r_data[gi] <= wr_data;
								else if (gi < (DEPTH - 1))
									r_data[gi] <= r_data[gi + 1];
							default:
								;
						endcase
				end
			end
			always @(posedge axi_aclk or negedge axi_aresetn)
				if (!axi_aresetn)
					r_data_count <= 1'sb0;
				else
					(* full_case, parallel_case *)
					case ({w_wr_xfer, w_rd_xfer})
						2'b10: r_data_count <= r_data_count + 4'd1;
						2'b01: r_data_count <= r_data_count - 4'd1;
						default:
							;
					endcase
			always @(posedge axi_aclk or negedge axi_aresetn)
				if (!axi_aresetn) begin
					wr_ready <= 1'b0;
					rd_valid <= 1'b0;
				end
				else begin
					wr_ready <= ((sv2v_cast_32(r_data_count) <= (DEPTH - 2)) || ((sv2v_cast_32(r_data_count) == (DEPTH - 1)) && (~w_wr_xfer || w_rd_xfer))) || ((sv2v_cast_32(r_data_count) == DEPTH) && w_rd_xfer);
					rd_valid <= ((r_data_count >= 2) || ((r_data_count == 4'b0001) && (~w_rd_xfer || w_wr_xfer))) || ((r_data_count == 4'b0000) && w_wr_xfer);
				end
			assign rd_data = r_data[0];
			assign rd_count = r_data_count;
			assign count = r_data_count;
		end
	endgenerate
endmodule
module monbus_arbiter (
	axi_aclk,
	axi_aresetn,
	block_arb,
	monbus_valid_in,
	monbus_ready_in,
	monbus_packet_in,
	monbus_timestamp_in,
	monbus_valid,
	monbus_ready,
	monbus_packet,
	monbus_timestamp,
	grant_valid,
	grant,
	grant_id,
	last_grant
);
	reg _sv2v_0;
	parameter signed [31:0] CLIENTS = 4;
	parameter signed [31:0] INPUT_SKID_ENABLE = 1;
	parameter signed [31:0] OUTPUT_SKID_ENABLE = 1;
	parameter signed [31:0] INPUT_SKID_DEPTH = 2;
	parameter signed [31:0] OUTPUT_SKID_DEPTH = 2;
	parameter signed [31:0] N = (CLIENTS > 1 ? $clog2(CLIENTS) : 1);
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	parameter signed [31:0] SKID_DATA_WIDTH = ocelus_common_pkg_MONBUS_PKT_WIDTH + ocelus_common_pkg_MONBUS_TS_WIDTH;
	input wire axi_aclk;
	input wire axi_aresetn;
	input wire block_arb;
	input wire [0:CLIENTS - 1] monbus_valid_in;
	output wire [0:CLIENTS - 1] monbus_ready_in;
	input wire [(CLIENTS * ocelus_common_pkg_MONBUS_PKT_WIDTH) - 1:0] monbus_packet_in;
	input wire [(CLIENTS * ocelus_common_pkg_MONBUS_TS_WIDTH) - 1:0] monbus_timestamp_in;
	output wire monbus_valid;
	input wire monbus_ready;
	output wire [127:0] monbus_packet;
	output wire [63:0] monbus_timestamp;
	output wire grant_valid;
	output wire [CLIENTS - 1:0] grant;
	output wire [N - 1:0] grant_id;
	output wire [CLIENTS - 1:0] last_grant;
	localparam [0:0] INPUT_SKID_EN = INPUT_SKID_ENABLE != 0;
	localparam [0:0] OUTPUT_SKID_EN = OUTPUT_SKID_ENABLE != 0;
	wire int_monbus_valid_in [0:CLIENTS - 1];
	reg int_monbus_ready_in [0:CLIENTS - 1];
	wire [127:0] int_monbus_packet_in [0:CLIENTS - 1];
	wire [63:0] int_monbus_timestamp_in [0:CLIENTS - 1];
	reg int_monbus_valid;
	wire int_monbus_ready;
	reg [127:0] int_monbus_packet;
	reg [63:0] int_monbus_timestamp;
	genvar _gv_i_2;
	generate
		for (_gv_i_2 = 0; _gv_i_2 < CLIENTS; _gv_i_2 = _gv_i_2 + 1) begin : gen_input_skid
			localparam i = _gv_i_2;
			if (INPUT_SKID_EN == 1'b1) begin : gen_input_skid_enabled
				wire [SKID_DATA_WIDTH - 1:0] skid_wr_data;
				wire [SKID_DATA_WIDTH - 1:0] skid_rd_data;
				assign skid_wr_data = {monbus_timestamp_in[((CLIENTS - 1) - i) * ocelus_common_pkg_MONBUS_TS_WIDTH+:ocelus_common_pkg_MONBUS_TS_WIDTH], monbus_packet_in[((CLIENTS - 1) - i) * ocelus_common_pkg_MONBUS_PKT_WIDTH+:ocelus_common_pkg_MONBUS_PKT_WIDTH]};
				assign int_monbus_packet_in[i] = skid_rd_data[127:0];
				assign int_monbus_timestamp_in[i] = skid_rd_data[SKID_DATA_WIDTH - 1:ocelus_common_pkg_MONBUS_PKT_WIDTH];
				gaxi_skid_buffer #(
					.DATA_WIDTH(SKID_DATA_WIDTH),
					.DEPTH(INPUT_SKID_DEPTH)
				) u_input_skid(
					.axi_aclk(axi_aclk),
					.axi_aresetn(axi_aresetn),
					.wr_valid(monbus_valid_in[i]),
					.wr_ready(monbus_ready_in[i]),
					.wr_data(skid_wr_data),
					.rd_valid(int_monbus_valid_in[i]),
					.rd_ready(int_monbus_ready_in[i]),
					.rd_data(skid_rd_data),
					.count(),
					.rd_count()
				);
			end
			else begin : gen_input_skid_disabled
				assign int_monbus_valid_in[i] = monbus_valid_in[i];
				assign monbus_ready_in[i] = int_monbus_ready_in[i];
				assign int_monbus_packet_in[i] = monbus_packet_in[((CLIENTS - 1) - i) * ocelus_common_pkg_MONBUS_PKT_WIDTH+:ocelus_common_pkg_MONBUS_PKT_WIDTH];
				assign int_monbus_timestamp_in[i] = monbus_timestamp_in[((CLIENTS - 1) - i) * ocelus_common_pkg_MONBUS_TS_WIDTH+:ocelus_common_pkg_MONBUS_TS_WIDTH];
			end
		end
	endgenerate
	reg [CLIENTS - 1:0] request;
	reg [CLIENTS - 1:0] grant_ack;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_1
			reg signed [31:0] i;
			for (i = 0; i < CLIENTS; i = i + 1)
				request[i] = int_monbus_valid_in[i];
		end
	end
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_2
			reg signed [31:0] i;
			for (i = 0; i < CLIENTS; i = i + 1)
				grant_ack[i] = (grant[i] && int_monbus_valid_in[i]) && int_monbus_ready;
		end
	end
	arbiter_round_robin #(
		.CLIENTS(CLIENTS),
		.WAIT_GNT_ACK(1)
	) u_arbiter(
		.clk(axi_aclk),
		.rst_n(axi_aresetn),
		.block_arb(block_arb),
		.request(request),
		.grant_ack(grant_ack),
		.grant_valid(grant_valid),
		.grant(grant),
		.grant_id(grant_id),
		.last_grant(last_grant)
	);
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_3
			reg signed [31:0] i;
			for (i = 0; i < CLIENTS; i = i + 1)
				int_monbus_ready_in[i] = grant[i] && int_monbus_ready;
		end
	end
	always @(*) begin
		if (_sv2v_0)
			;
		int_monbus_valid = grant_valid;
		int_monbus_packet = 1'sb0;
		int_monbus_timestamp = 1'sb0;
		if (grant_valid) begin
			int_monbus_packet = int_monbus_packet_in[grant_id];
			int_monbus_timestamp = int_monbus_timestamp_in[grant_id];
		end
	end
	generate
		if (OUTPUT_SKID_EN == 1'b1) begin : gen_output_skid_enabled
			wire [SKID_DATA_WIDTH - 1:0] out_skid_wr_data;
			wire [SKID_DATA_WIDTH - 1:0] out_skid_rd_data;
			assign out_skid_wr_data = {int_monbus_timestamp, int_monbus_packet};
			assign monbus_packet = out_skid_rd_data[127:0];
			assign monbus_timestamp = out_skid_rd_data[SKID_DATA_WIDTH - 1:ocelus_common_pkg_MONBUS_PKT_WIDTH];
			gaxi_skid_buffer #(
				.DATA_WIDTH(SKID_DATA_WIDTH),
				.DEPTH(OUTPUT_SKID_DEPTH)
			) u_output_skid(
				.axi_aclk(axi_aclk),
				.axi_aresetn(axi_aresetn),
				.wr_valid(int_monbus_valid),
				.wr_ready(int_monbus_ready),
				.wr_data(out_skid_wr_data),
				.rd_valid(monbus_valid),
				.rd_ready(monbus_ready),
				.rd_data(out_skid_rd_data),
				.count(),
				.rd_count()
			);
		end
		else begin : gen_output_skid_disabled
			assign monbus_valid = int_monbus_valid;
			assign int_monbus_ready = monbus_ready;
			assign monbus_packet = int_monbus_packet;
			assign monbus_timestamp = int_monbus_timestamp;
		end
	endgenerate
	initial _sv2v_0 = 0;
endmodule
module gaxi_fifo_sync (
	axi_aclk,
	axi_aresetn,
	wr_valid,
	wr_ready,
	wr_data,
	rd_ready,
	count,
	rd_valid,
	rd_data
);
	parameter signed [31:0] MEM_STYLE = 32'sd0;
	parameter signed [31:0] REGISTERED = 0;
	parameter signed [31:0] DATA_WIDTH = 4;
	parameter signed [31:0] DEPTH = 4;
	parameter signed [31:0] ALMOST_WR_MARGIN = 1;
	parameter signed [31:0] ALMOST_RD_MARGIN = 1;
	parameter signed [31:0] DW = DATA_WIDTH;
	parameter signed [31:0] D = DEPTH;
	parameter signed [31:0] AW = $clog2(DEPTH);
	input wire axi_aclk;
	input wire axi_aresetn;
	input wire wr_valid;
	output wire wr_ready;
	input wire [DW - 1:0] wr_data;
	input wire rd_ready;
	output wire [AW:0] count;
	output wire rd_valid;
	output wire [DW - 1:0] rd_data;
	wire [AW - 1:0] r_wr_addr;
	wire [AW - 1:0] r_rd_addr;
	wire [AW:0] r_wr_ptr_bin;
	wire [AW:0] r_rd_ptr_bin;
	wire [AW:0] w_wr_ptr_bin_next;
	wire [AW:0] w_rd_ptr_bin_next;
	wire r_wr_full;
	wire r_wr_almost_full;
	wire r_rd_empty;
	wire r_rd_almost_empty;
	wire w_write;
	wire w_read;
	assign w_write = wr_valid && wr_ready;
	assign w_read = rd_valid && rd_ready;
	counter_bin #(
		.WIDTH(AW + 1),
		.MAX(D)
	) write_pointer_inst(
		.clk(axi_aclk),
		.rst_n(axi_aresetn),
		.enable(w_write && !r_wr_full),
		.counter_bin_curr(r_wr_ptr_bin),
		.counter_bin_next(w_wr_ptr_bin_next)
	);
	counter_bin #(
		.WIDTH(AW + 1),
		.MAX(D)
	) read_pointer_inst(
		.clk(axi_aclk),
		.rst_n(axi_aresetn),
		.enable(w_read && !r_rd_empty),
		.counter_bin_curr(r_rd_ptr_bin),
		.counter_bin_next(w_rd_ptr_bin_next)
	);
	fifo_control #(
		.DEPTH(D),
		.ADDR_WIDTH(AW),
		.ALMOST_RD_MARGIN(ALMOST_RD_MARGIN),
		.ALMOST_WR_MARGIN(ALMOST_WR_MARGIN),
		.REGISTERED(REGISTERED)
	) fifo_control_inst(
		.wr_clk(axi_aclk),
		.wr_rst_n(axi_aresetn),
		.rd_clk(axi_aclk),
		.rd_rst_n(axi_aresetn),
		.wr_ptr_bin(w_wr_ptr_bin_next),
		.wdom_rd_ptr_bin(w_rd_ptr_bin_next),
		.rd_ptr_bin(w_rd_ptr_bin_next),
		.rdom_wr_ptr_bin(w_wr_ptr_bin_next),
		.count(count),
		.wr_full(r_wr_full),
		.wr_almost_full(r_wr_almost_full),
		.rd_empty(r_rd_empty),
		.rd_almost_empty(r_rd_almost_empty)
	);
	assign wr_ready = !r_wr_full;
	assign rd_valid = !r_rd_empty;
	assign r_wr_addr = r_wr_ptr_bin[AW - 1:0];
	assign r_rd_addr = r_rd_ptr_bin[AW - 1:0];
	generate
		if (MEM_STYLE == 32'sd1) begin : gen_srl
			(* shreg_extract = "yes", ram_style = "distributed" *) reg [DATA_WIDTH - 1:0] mem [0:DEPTH - 1];
			always @(posedge axi_aclk)
				if (w_write && !r_wr_full)
					mem[r_wr_addr] <= wr_data;
			if (REGISTERED != 0) begin : g_flop
				reg [DATA_WIDTH - 1:0] r_rd_data;
				always @(posedge axi_aclk or negedge axi_aresetn)
					if (!axi_aresetn)
						r_rd_data <= 1'sb0;
					else
						r_rd_data <= mem[r_rd_addr];
				assign rd_data = r_rd_data;
			end
			else begin : g_mux
				assign rd_data = mem[r_rd_addr];
			end
		end
		else if (MEM_STYLE == 32'sd2) begin : gen_bram
			(* ram_style = "block" *) reg [DATA_WIDTH - 1:0] mem [0:DEPTH - 1];
			always @(posedge axi_aclk)
				if (w_write && !r_wr_full)
					mem[r_wr_addr] <= wr_data;
			reg [DATA_WIDTH - 1:0] r_rd_data;
			always @(posedge axi_aclk or negedge axi_aresetn)
				if (!axi_aresetn)
					r_rd_data <= 1'sb0;
				else
					r_rd_data <= mem[r_rd_addr];
			assign rd_data = r_rd_data;
		end
		else begin : gen_auto
			reg [DATA_WIDTH - 1:0] mem [0:DEPTH - 1];
			always @(posedge axi_aclk)
				if (w_write && !r_wr_full)
					mem[r_wr_addr] <= wr_data;
			if (REGISTERED != 0) begin : g_flop
				reg [DATA_WIDTH - 1:0] r_rd_data;
				always @(posedge axi_aclk or negedge axi_aresetn)
					if (!axi_aresetn)
						r_rd_data <= 1'sb0;
					else
						r_rd_data <= mem[r_rd_addr];
				assign rd_data = r_rd_data;
			end
			else begin : g_mux
				assign rd_data = mem[r_rd_addr];
			end
		end
	endgenerate
	always @(posedge axi_aclk) begin
		if (w_write && r_wr_full)
			;
		if (w_read && r_rd_empty)
			;
	end
endmodule
module descriptor_engine (
	clk,
	rst_n,
	apb_valid,
	apb_ready,
	apb_addr,
	channel_idle,
	descriptor_valid,
	descriptor_ready,
	descriptor_packet,
	descriptor_ext_packet,
	descriptor_error,
	descriptor_eos,
	descriptor_eol,
	descriptor_eod,
	descriptor_type,
	ar_valid,
	ar_ready,
	ar_addr,
	ar_len,
	ar_size,
	ar_burst,
	ar_id,
	ar_lock,
	ar_cache,
	ar_prot,
	ar_qos,
	ar_region,
	r_valid,
	r_ready,
	r_data,
	r_resp,
	r_last,
	r_id,
	cfg_prefetch_enable,
	cfg_fifo_threshold,
	cfg_addr0_base,
	cfg_addr0_limit,
	cfg_addr1_base,
	cfg_addr1_limit,
	cfg_channel_reset,
	descriptor_engine_idle,
	i_mon_time,
	mon_valid,
	mon_ready,
	mon_packet,
	mon_timestamp
);
	reg _sv2v_0;
	parameter signed [31:0] CHANNEL_ID = 0;
	parameter [0:0] GEN_MON = 1'b1;
	parameter signed [31:0] NUM_CHANNELS = 32;
	parameter signed [31:0] CHAN_WIDTH = (NUM_CHANNELS > 1 ? $clog2(NUM_CHANNELS) : 1);
	parameter signed [31:0] ADDR_WIDTH = 64;
	parameter signed [31:0] AXI_ID_WIDTH = 8;
	parameter signed [31:0] FIFO_DEPTH = 8;
	parameter signed [31:0] DESC_ADDR_FIFO_DEPTH = 2;
	parameter signed [31:0] USE_ROW_COL_MAJOR_ADDRESSING = 1;
	parameter signed [31:0] TIMEOUT_CYCLES = 1000;
	parameter [15:0] MON_AGENT_ID = 16'h0010;
	parameter [7:0] MON_UNIT_ID = 8'h01;
	parameter [8:0] MON_CHANNEL_ID = 9'h000;
	input wire clk;
	input wire rst_n;
	input wire apb_valid;
	output wire apb_ready;
	input wire [ADDR_WIDTH - 1:0] apb_addr;
	input wire channel_idle;
	output wire descriptor_valid;
	input wire descriptor_ready;
	output wire [255:0] descriptor_packet;
	output wire [255:0] descriptor_ext_packet;
	output wire descriptor_error;
	output wire descriptor_eos;
	output wire descriptor_eol;
	output wire descriptor_eod;
	output wire [1:0] descriptor_type;
	output wire ar_valid;
	input wire ar_ready;
	output wire [ADDR_WIDTH - 1:0] ar_addr;
	output wire [7:0] ar_len;
	output wire [2:0] ar_size;
	output wire [1:0] ar_burst;
	output wire [AXI_ID_WIDTH - 1:0] ar_id;
	output wire ar_lock;
	output wire [3:0] ar_cache;
	output wire [2:0] ar_prot;
	output wire [3:0] ar_qos;
	output wire [3:0] ar_region;
	input wire r_valid;
	output wire r_ready;
	input wire [255:0] r_data;
	input wire [1:0] r_resp;
	input wire r_last;
	input wire [AXI_ID_WIDTH - 1:0] r_id;
	input wire cfg_prefetch_enable;
	input wire [3:0] cfg_fifo_threshold;
	input wire [ADDR_WIDTH - 1:0] cfg_addr0_base;
	input wire [ADDR_WIDTH - 1:0] cfg_addr0_limit;
	input wire [ADDR_WIDTH - 1:0] cfg_addr1_base;
	input wire [ADDR_WIDTH - 1:0] cfg_addr1_limit;
	input wire cfg_channel_reset;
	output wire descriptor_engine_idle;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	output wire mon_valid;
	input wire mon_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] mon_packet;
	output wire [63:0] mon_timestamp;
	initial if (AXI_ID_WIDTH < CHAN_WIDTH) begin
		$display("Fatal [%0t] /tmp/rds-canonical-repo-root/projects/components/dma-ip/stream/rtl/fub/descriptor_engine.sv:153:13 - descriptor_engine.<unnamed_block>.<unnamed_block>\n msg: ", $time, "AXI_ID_WIDTH (%0d) must be >= CHAN_WIDTH (%0d)", AXI_ID_WIDTH, CHAN_WIDTH);
		$finish(1);
	end
	reg [2:0] r_current_state;
	reg [2:0] w_next_state;
	reg r_channel_reset_active;
	wire w_safe_to_reset;
	wire w_fifos_empty;
	wire w_no_active_operations;
	wire w_apb_skid_valid_in;
	wire w_apb_skid_ready_in;
	wire w_apb_skid_valid_out;
	wire w_apb_skid_ready_out;
	wire [ADDR_WIDTH - 1:0] w_apb_skid_dout;
	reg w_desc_addr_fifo_wr_valid;
	wire w_desc_addr_fifo_wr_ready;
	wire w_desc_addr_fifo_rd_valid;
	wire w_desc_addr_fifo_rd_ready;
	reg [ADDR_WIDTH - 1:0] w_desc_addr_fifo_wr_data;
	wire [ADDR_WIDTH - 1:0] w_desc_addr_fifo_rd_data;
	wire w_desc_addr_fifo_empty;
	wire w_desc_fifo_wr_valid;
	wire w_desc_fifo_wr_ready;
	wire w_desc_fifo_rd_valid;
	wire w_desc_fifo_rd_ready;
	reg [260:0] w_desc_fifo_wr_data;
	wire [260:0] w_desc_fifo_rd_data;
	reg r_apb_operation_active;
	reg r_axi_read_active;
	reg [ADDR_WIDTH - 1:0] r_axi_read_addr;
	reg [1:0] r_axi_read_resp;
	reg [255:0] r_descriptor_data;
	reg [255:0] r_descriptor_ext_data;
	reg r_is_ext;
	wire w_want_ext;
	reg [ADDR_WIDTH - 1:0] r_saved_next_addr;
	wire w_chain_condition;
	wire w_next_addr_valid;
	wire w_chain_eligible;
	wire w_should_chain;
	wire w_desc_committed;
	localparam signed [31:0] DFC_W = $clog2(FIFO_DEPTH) + 1;
	wire [DFC_W - 1:0] w_desc_fifo_count;
	reg [DFC_W - 1:0] w_prefetch_limit;
	wire w_prefetch_allows;
	reg r_chain_pending;
	reg [ADDR_WIDTH - 1:0] r_pending_chain_addr;
	wire w_pending_push_fire;
	reg w_desc_eos;
	reg w_desc_eol;
	reg w_desc_eod;
	reg w_desc_last;
	reg w_desc_valid;
	reg [1:0] w_desc_type;
	reg [31:0] w_next_addr;
	wire w_addr_range_valid;
	wire w_our_axi_response;
	wire w_axi_response_ok;
	reg r_descriptor_error;
	reg r_apb_ip;
	reg r_channel_idle_prev;
	reg r_mon_valid;
	reg [127:0] r_mon_packet;
	reg [63:0] r_mon_timestamp;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_channel_reset_active <= 1'b0;
		else
			r_channel_reset_active <= cfg_channel_reset;
	assign w_fifos_empty = (!w_apb_skid_valid_out && !w_desc_addr_fifo_rd_valid) && !w_desc_fifo_rd_valid;
	assign w_no_active_operations = !r_apb_operation_active && !r_axi_read_active;
	assign w_safe_to_reset = (w_fifos_empty && w_no_active_operations) && (r_current_state == 3'b000);
	assign descriptor_engine_idle = ((r_current_state == 3'b000) && !r_channel_reset_active) && w_fifos_empty;
	wire w_apb_addr_valid;
	assign w_apb_addr_valid = apb_addr != {ADDR_WIDTH {1'sb0}};
	assign w_apb_skid_valid_in = (((apb_valid && !r_channel_reset_active) && w_desc_addr_fifo_empty) && channel_idle) && !r_apb_ip;
	assign apb_ready = (((w_apb_skid_ready_in && !r_channel_reset_active) && w_desc_addr_fifo_empty) && channel_idle) && !r_apb_ip;
	gaxi_skid_buffer #(
		.DATA_WIDTH(ADDR_WIDTH),
		.DEPTH(2)
	) i_apb_skid_buffer(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(w_apb_skid_valid_in),
		.wr_ready(w_apb_skid_ready_in),
		.wr_data(apb_addr),
		.rd_valid(w_apb_skid_valid_out),
		.rd_ready(w_apb_skid_ready_out),
		.rd_data(w_apb_skid_dout),
		.count(),
		.rd_count()
	);
	assign w_apb_skid_ready_out = ((r_current_state == 3'b000) && w_desc_addr_fifo_wr_ready) && !r_channel_reset_active;
	gaxi_fifo_sync #(
		.DATA_WIDTH(ADDR_WIDTH),
		.DEPTH(DESC_ADDR_FIFO_DEPTH)
	) i_desc_addr_fifo(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(w_desc_addr_fifo_wr_valid),
		.wr_ready(w_desc_addr_fifo_wr_ready),
		.wr_data(w_desc_addr_fifo_wr_data),
		.rd_valid(w_desc_addr_fifo_rd_valid),
		.rd_ready(w_desc_addr_fifo_rd_ready),
		.rd_data(w_desc_addr_fifo_rd_data),
		.count()
	);
	assign w_desc_addr_fifo_empty = !w_desc_addr_fifo_rd_valid;
	assign w_desc_addr_fifo_rd_ready = (r_current_state == 3'b000) && !r_channel_reset_active;
	always @(*) begin
		if (_sv2v_0)
			;
		w_desc_addr_fifo_wr_valid = 1'b0;
		w_desc_addr_fifo_wr_data = 1'sb0;
		if (w_apb_skid_valid_out && w_apb_skid_ready_out) begin
			w_desc_addr_fifo_wr_valid = 1'b1;
			w_desc_addr_fifo_wr_data = w_apb_skid_dout;
		end
		else if (w_should_chain) begin
			w_desc_addr_fifo_wr_valid = 1'b1;
			w_desc_addr_fifo_wr_data = {{ADDR_WIDTH - 32 {1'b0}}, w_next_addr};
		end
		else if (w_pending_push_fire) begin
			w_desc_addr_fifo_wr_valid = 1'b1;
			w_desc_addr_fifo_wr_data = r_pending_chain_addr;
		end
	end
	wire [ADDR_WIDTH - 1:0] w_next_addr_extended;
	assign w_next_addr_extended = {{ADDR_WIDTH - 32 {1'b0}}, w_next_addr};
	assign w_next_addr_valid = ((w_next_addr_extended >= cfg_addr0_base) && (w_next_addr_extended <= cfg_addr0_limit)) || ((w_next_addr_extended >= cfg_addr1_base) && (w_next_addr_extended <= cfg_addr1_limit));
	assign w_chain_condition = ((w_next_addr != {32 {1'sb0}}) && !w_desc_last) && w_desc_valid;
	assign w_chain_eligible = (w_chain_condition && w_next_addr_valid) && !r_descriptor_error;
	assign w_desc_committed = (r_current_state == 3'b011) && w_desc_fifo_wr_ready;
	function automatic [DFC_W - 1:0] sv2v_cast_E6249;
		input reg [DFC_W - 1:0] inp;
		sv2v_cast_E6249 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		if (!cfg_prefetch_enable)
			w_prefetch_limit = {{DFC_W - 1 {1'b0}}, 1'b1};
		else if (cfg_fifo_threshold == 4'h0)
			w_prefetch_limit = {{DFC_W - 1 {1'b0}}, 1'b1};
		else
			w_prefetch_limit = sv2v_cast_E6249(cfg_fifo_threshold);
	end
	assign w_prefetch_allows = w_desc_fifo_count < w_prefetch_limit;
	assign w_should_chain = ((w_chain_eligible && w_desc_committed) && w_prefetch_allows) && w_desc_addr_fifo_wr_ready;
	assign w_pending_push_fire = ((r_chain_pending && w_prefetch_allows) && w_desc_addr_fifo_wr_ready) && !w_desc_committed;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_chain_pending <= 1'b0;
			r_pending_chain_addr <= 1'sb0;
		end
		else if (r_channel_reset_active)
			r_chain_pending <= 1'b0;
		else if (((w_desc_committed && w_chain_eligible) && !w_should_chain) && !r_chain_pending) begin
			r_chain_pending <= 1'b1;
			r_pending_chain_addr <= {{ADDR_WIDTH - 32 {1'b0}}, w_next_addr};
		end
		else if (w_pending_push_fire)
			r_chain_pending <= 1'b0;
	assign w_desc_fifo_wr_valid = (r_current_state == 3'b011) && !r_channel_reset_active;
	assign w_desc_fifo_rd_ready = descriptor_ready && !r_channel_reset_active;
	gaxi_fifo_sync #(
		.DATA_WIDTH(261),
		.DEPTH(FIFO_DEPTH)
	) i_descriptor_fifo(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(w_desc_fifo_wr_valid),
		.wr_ready(w_desc_fifo_wr_ready),
		.wr_data(w_desc_fifo_wr_data),
		.rd_valid(w_desc_fifo_rd_valid),
		.rd_ready(w_desc_fifo_rd_ready),
		.rd_data(w_desc_fifo_rd_data),
		.count(w_desc_fifo_count)
	);
	generate
		if (USE_ROW_COL_MAJOR_ADDRESSING != 0) begin : g_ext_fifo
			wire [255:0] w_desc_ext_fifo_rd_data;
			gaxi_fifo_sync #(
				.DATA_WIDTH(256),
				.DEPTH(FIFO_DEPTH)
			) i_descriptor_ext_fifo(
				.axi_aclk(clk),
				.axi_aresetn(rst_n),
				.wr_valid(w_desc_fifo_wr_valid),
				.wr_ready(),
				.wr_data(r_descriptor_ext_data),
				.rd_valid(),
				.rd_ready(w_desc_fifo_rd_ready),
				.rd_data(w_desc_ext_fifo_rd_data),
				.count()
			);
			assign descriptor_ext_packet = w_desc_ext_fifo_rd_data;
		end
		else begin : g_no_ext
			assign descriptor_ext_packet = 1'sb0;
		end
	endgenerate
	always @(*) begin
		if (_sv2v_0)
			;
		w_desc_eos = 1'b0;
		w_desc_eol = 1'b0;
		w_desc_eod = 1'b0;
		w_desc_last = 1'b0;
		w_desc_type = 2'b00;
		w_next_addr = 32'h00000000;
		w_next_addr = r_descriptor_data[191:160];
		w_desc_last = r_descriptor_data[194];
		w_desc_valid = r_descriptor_data[192];
		w_desc_eos = 1'b0;
		w_desc_eol = 1'b0;
		w_desc_eod = 1'b0;
		w_desc_type = 2'b00;
	end
	assign w_addr_range_valid = ((r_axi_read_addr >= cfg_addr0_base) && (r_axi_read_addr <= cfg_addr0_limit)) || ((r_axi_read_addr >= cfg_addr1_base) && (r_axi_read_addr <= cfg_addr1_limit));
	assign w_our_axi_response = r_valid && (r_id[CHAN_WIDTH - 1:0] == CHANNEL_ID[CHAN_WIDTH - 1:0]);
	assign w_axi_response_ok = r_resp == 2'b00;
	assign w_want_ext = (USE_ROW_COL_MAJOR_ADDRESSING != 0) && (r_data[210:208] == 3'd1);
	assign r_ready = ((r_current_state == 3'b010) || (r_current_state == 3'b110)) && w_our_axi_response;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_current_state <= 3'b000;
		else
			r_current_state <= w_next_state;
	reg w_pkt_error;
	reg w_pkt_last;
	reg w_pkt_gen_irq;
	reg w_pkt_valid;
	reg [31:0] w_pkt_next_descriptor_ptr;
	reg [31:0] w_pkt_length;
	reg [63:0] w_pkt_dst_addr;
	reg [63:0] w_pkt_src_addr;
	always @(*) begin
		if (_sv2v_0)
			;
		w_pkt_error = r_data[195];
		w_pkt_last = r_data[194];
		w_pkt_gen_irq = r_data[193];
		w_pkt_valid = r_data[192];
		w_pkt_next_descriptor_ptr = r_data[191:160];
		w_pkt_length = r_data[159:128];
		w_pkt_dst_addr = r_data[127:64];
		w_pkt_src_addr = r_data[63:0];
	end
	always @(*) begin
		if (_sv2v_0)
			;
		w_next_state = r_current_state;
		case (r_current_state)
			3'b000:
				if (r_channel_reset_active)
					w_next_state = 3'b000;
				else if (w_desc_addr_fifo_rd_valid && w_desc_addr_fifo_rd_ready)
					w_next_state = 3'b001;
			3'b001:
				if (r_channel_reset_active)
					w_next_state = 3'b000;
				else if (!w_addr_range_valid)
					w_next_state = 3'b100;
				else if (ar_valid && ar_ready)
					w_next_state = 3'b010;
			3'b010:
				if (r_channel_reset_active)
					w_next_state = 3'b000;
				else if (w_our_axi_response && r_valid) begin
					if (!w_axi_response_ok)
						w_next_state = 3'b100;
					else if (w_want_ext)
						w_next_state = 3'b101;
					else
						w_next_state = 3'b011;
				end
			3'b101:
				if (r_channel_reset_active)
					w_next_state = 3'b000;
				else if (ar_ready)
					w_next_state = 3'b110;
			3'b110:
				if (r_channel_reset_active)
					w_next_state = 3'b000;
				else if (w_our_axi_response && r_valid)
					w_next_state = (w_axi_response_ok ? 3'b011 : 3'b100);
			3'b011:
				if (w_desc_fifo_wr_ready)
					w_next_state = 3'b000;
			3'b100: w_next_state = 3'b000;
			default: w_next_state = 3'b000;
		endcase
	end
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_apb_operation_active <= 1'b0;
			r_axi_read_active <= 1'b0;
			r_axi_read_addr <= 1'sb0;
			r_axi_read_resp <= 2'b00;
			r_descriptor_data <= 1'sb0;
			r_descriptor_ext_data <= 1'sb0;
			r_is_ext <= 1'b0;
			r_saved_next_addr <= 1'sb0;
			r_descriptor_error <= 1'b0;
		end
		else begin
			case (r_current_state)
				3'b000: begin
					if (w_desc_addr_fifo_rd_valid && w_desc_addr_fifo_rd_ready) begin
						r_apb_operation_active <= 1'b1;
						r_axi_read_addr <= w_desc_addr_fifo_rd_data;
					end
					r_descriptor_error <= 1'b0;
				end
				3'b001:
					if (ar_valid && ar_ready)
						r_axi_read_active <= 1'b1;
				3'b010:
					if (w_our_axi_response && r_valid) begin
						r_descriptor_data <= r_data;
						r_axi_read_resp <= r_resp;
						r_saved_next_addr <= {{ADDR_WIDTH - 32 {1'b0}}, w_next_addr};
						r_is_ext <= w_want_ext;
						if (w_want_ext && w_axi_response_ok)
							r_axi_read_active <= 1'b0;
						if (!r_data[192])
							r_descriptor_error <= 1'b1;
					end
				3'b101:
					if (ar_ready)
						r_axi_read_active <= 1'b1;
				3'b110:
					if (w_our_axi_response && r_valid) begin
						r_descriptor_ext_data <= r_data;
						r_axi_read_resp <= r_resp;
					end
				3'b011:
					if (w_desc_fifo_wr_ready) begin
						r_apb_operation_active <= 1'b0;
						r_axi_read_active <= 1'b0;
						r_is_ext <= 1'b0;
					end
				3'b100: begin
					r_descriptor_error <= 1'b1;
					r_apb_operation_active <= 1'b0;
					r_axi_read_active <= 1'b0;
				end
				default:
					;
			endcase
			if (r_channel_reset_active) begin
				r_apb_operation_active <= 1'b0;
				r_axi_read_active <= 1'b0;
				r_descriptor_error <= 1'b0;
			end
			if (apb_valid && !w_apb_addr_valid)
				r_descriptor_error <= 1'b1;
		end
	always @(*) begin
		if (_sv2v_0)
			;
		w_desc_fifo_wr_data = 1'sb0;
		if (r_current_state == 3'b011) begin
			w_desc_fifo_wr_data[260-:256] = r_descriptor_data;
			w_desc_fifo_wr_data[4] = w_desc_eos;
			w_desc_fifo_wr_data[3] = w_desc_eol;
			w_desc_fifo_wr_data[2] = w_desc_eod;
			w_desc_fifo_wr_data[1-:2] = w_desc_type;
		end
	end
	assign ar_valid = (((r_current_state == 3'b001) && w_addr_range_valid) || (r_current_state == 3'b101)) && !r_axi_read_active;
	function automatic signed [ADDR_WIDTH - 1:0] sv2v_cast_A5DC5_signed;
		input reg signed [ADDR_WIDTH - 1:0] inp;
		sv2v_cast_A5DC5_signed = inp;
	endfunction
	assign ar_addr = (r_current_state == 3'b101 ? r_axi_read_addr + sv2v_cast_A5DC5_signed(32) : r_axi_read_addr);
	assign ar_len = 8'h00;
	assign ar_size = 3'b101;
	assign ar_burst = 2'b01;
	assign ar_id = {{AXI_ID_WIDTH - CHAN_WIDTH {1'b0}}, CHANNEL_ID[CHAN_WIDTH - 1:0]};
	assign ar_lock = 1'b0;
	assign ar_cache = 4'b0010;
	assign ar_prot = 3'b000;
	assign ar_qos = 4'h0;
	assign ar_region = 4'h0;
	localparam [3:0] ocelus_common_pkg_PktTypeCompletion = 4'h1;
	localparam [3:0] ocelus_common_pkg_PktTypeError = 4'h0;
	function automatic [127:0] ocelus_common_pkg_create_monitor_packet;
		input reg [3:0] packet_type;
		input reg [3:0] protocol;
		input reg [7:0] event_code;
		input reg [8:0] channel_id;
		input reg [7:0] unit_id;
		input reg [15:0] agent_id;
		input reg [63:0] event_data;
		ocelus_common_pkg_create_monitor_packet = {packet_type, 15'h0000, protocol, event_code, channel_id, agent_id, unit_id, event_data};
	endfunction
	function automatic [63:0] sv2v_cast_64;
		input reg [63:0] inp;
		sv2v_cast_64 = inp;
	endfunction
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_mon_valid <= 1'b0;
			r_mon_packet <= 1'sb0;
			r_mon_timestamp <= 1'sb0;
		end
		else begin
			r_mon_valid <= 1'b0;
			r_mon_packet <= 1'sb0;
			case (r_current_state)
				3'b011: begin
					r_mon_valid <= 1'b1;
					r_mon_timestamp <= i_mon_time;
					r_mon_packet <= ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeCompletion, 4'h4, 8'h00, MON_CHANNEL_ID, MON_UNIT_ID, MON_AGENT_ID, sv2v_cast_64(r_axi_read_addr));
				end
				3'b100: begin
					r_mon_valid <= 1'b1;
					r_mon_timestamp <= i_mon_time;
					r_mon_packet <= ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeError, 4'h4, 8'h06, MON_CHANNEL_ID, MON_UNIT_ID, MON_AGENT_ID, {46'h000000000000, r_axi_read_resp, 16'h0000});
				end
				default:
					;
			endcase
		end
	wire w_channel_idle_falling = r_channel_idle_prev && !channel_idle;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_apb_ip <= 1'b0;
			r_channel_idle_prev <= 1'b1;
		end
		else begin
			r_channel_idle_prev <= channel_idle;
			if (r_channel_reset_active)
				r_apb_ip <= 1'b0;
			else if (w_apb_skid_valid_in && w_apb_skid_ready_in)
				r_apb_ip <= 1'b1;
			else if (w_channel_idle_falling && r_apb_ip)
				r_apb_ip <= 1'b0;
		end
	assign descriptor_valid = w_desc_fifo_rd_valid && !r_descriptor_error;
	assign descriptor_packet = w_desc_fifo_rd_data[260-:256];
	assign descriptor_error = r_descriptor_error;
	assign descriptor_eos = w_desc_fifo_rd_data[4];
	assign descriptor_eol = w_desc_fifo_rd_data[3];
	assign descriptor_eod = w_desc_fifo_rd_data[2];
	assign descriptor_type = w_desc_fifo_rd_data[1-:2];
	assign mon_valid = (GEN_MON ? r_mon_valid : 1'b0);
	assign mon_packet = (GEN_MON ? r_mon_packet : {128 {1'sb0}});
	assign mon_timestamp = (GEN_MON ? r_mon_timestamp : {64 {1'sb0}});
	initial _sv2v_0 = 0;
endmodule
module scheduler_core (
	clk,
	rst_n,
	cfg_channel_enable,
	cfg_channel_reset,
	cfg_sched_timeout_cycles,
	cfg_sched_timeout_limit,
	cfg_sched_timeout_enable,
	cfg_rd_prefetch_enable,
	scheduler_idle,
	descriptor_valid,
	descriptor_ready,
	descriptor_packet,
	descriptor_ext_packet,
	descriptor_error,
	sched_rd_valid,
	sched_rd_addr,
	sched_rd_beats,
	sched_wr_valid,
	sched_wr_ready,
	sched_wr_addr,
	sched_wr_beats,
	sched_rd_done_strobe,
	sched_rd_beats_done,
	sched_wr_done_strobe,
	sched_wr_beats_done,
	sched_wr_commit_strobe,
	sched_wr_commit_beats,
	sched_rd_error,
	sched_wr_error,
	sched_error,
	dbg_descriptor_error,
	dbg_read_error_sticky,
	dbg_write_error_sticky,
	dbg_timeout_expired,
	i_mon_time,
	mon_valid,
	mon_ready,
	mon_packet,
	mon_timestamp,
	state,
	desc_take,
	launch,
	desc_alg_max,
	rd_beats_total,
	wr_beats_total,
	head_ok,
	rd_base_valid,
	rd_base_addr,
	rd_base_ready,
	wr_base_valid,
	wr_base_addr,
	wr_base_ready,
	addrgen_start,
	desc_head_valid,
	desc_head_packet,
	desc_latched,
	desc_ext_latched,
	desc_is_ext,
	desc_alg,
	desc_rd_per_beat,
	desc_wr_per_beat,
	wr_advance,
	rd_ahead,
	exec_complete,
	write_complete,
	hard_error,
	timeout_escalate,
	channel_reset_active
);
	reg _sv2v_0;
	parameter signed [31:0] CHANNEL_ID = 0;
	parameter [0:0] GEN_MON = 1'b1;
	parameter signed [31:0] NUM_CHANNELS = 8;
	parameter signed [31:0] CHAN_WIDTH = (NUM_CHANNELS > 1 ? $clog2(NUM_CHANNELS) : 1);
	parameter signed [31:0] ADDR_WIDTH = 64;
	parameter signed [31:0] DATA_WIDTH = 512;
	parameter [15:0] MON_AGENT_ID = 16'h0040;
	parameter [7:0] MON_UNIT_ID = 8'h01;
	parameter [8:0] MON_CHANNEL_ID = 9'h000;
	parameter signed [31:0] DESC_WIDTH = 256;
	parameter signed [31:0] USE_ROW_COL_MAJOR_ADDRESSING = 1;
	input wire clk;
	input wire rst_n;
	input wire cfg_channel_enable;
	input wire cfg_channel_reset;
	input wire [31:0] cfg_sched_timeout_cycles;
	input wire [7:0] cfg_sched_timeout_limit;
	input wire cfg_sched_timeout_enable;
	input wire cfg_rd_prefetch_enable;
	output wire scheduler_idle;
	input wire descriptor_valid;
	output wire descriptor_ready;
	input wire [DESC_WIDTH - 1:0] descriptor_packet;
	input wire [255:0] descriptor_ext_packet;
	input wire descriptor_error;
	output wire sched_rd_valid;
	output wire [ADDR_WIDTH - 1:0] sched_rd_addr;
	output wire [31:0] sched_rd_beats;
	output wire sched_wr_valid;
	input wire sched_wr_ready;
	output wire [ADDR_WIDTH - 1:0] sched_wr_addr;
	output wire [31:0] sched_wr_beats;
	input wire sched_rd_done_strobe;
	input wire [31:0] sched_rd_beats_done;
	input wire sched_wr_done_strobe;
	input wire [31:0] sched_wr_beats_done;
	input wire sched_wr_commit_strobe;
	input wire [31:0] sched_wr_commit_beats;
	input wire sched_rd_error;
	input wire sched_wr_error;
	output wire sched_error;
	output wire dbg_descriptor_error;
	output wire dbg_read_error_sticky;
	output wire dbg_write_error_sticky;
	output wire dbg_timeout_expired;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	output wire mon_valid;
	input wire mon_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] mon_packet;
	output wire [63:0] mon_timestamp;
	input wire [6:0] state;
	input wire desc_take;
	input wire launch;
	input wire [7:0] desc_alg_max;
	input wire [31:0] rd_beats_total;
	input wire [31:0] wr_beats_total;
	input wire head_ok;
	input wire rd_base_valid;
	input wire [ADDR_WIDTH - 1:0] rd_base_addr;
	output wire rd_base_ready;
	input wire wr_base_valid;
	input wire [ADDR_WIDTH - 1:0] wr_base_addr;
	output wire wr_base_ready;
	output wire addrgen_start;
	output wire desc_head_valid;
	output wire [DESC_WIDTH - 1:0] desc_head_packet;
	output wire [271:0] desc_latched;
	output wire [255:0] desc_ext_latched;
	output wire desc_is_ext;
	output wire [7:0] desc_alg;
	output wire desc_rd_per_beat;
	output wire desc_wr_per_beat;
	output wire wr_advance;
	output wire rd_ahead;
	output wire exec_complete;
	output wire write_complete;
	output wire hard_error;
	output wire timeout_escalate;
	output wire channel_reset_active;
	initial if (DESC_WIDTH != 256) begin
		$display("Fatal [%0t] /tmp/rds-canonical-repo-root/projects/components/dma-ip/stream/rtl/fub/scheduler_core.sv:226:13 - scheduler_core.<unnamed_block>.<unnamed_block>\n msg: ", $time, "scheduler (STREAM): DESC_WIDTH must be 256, got %0d. For RAPIDS, use rapids_scheduler.", DESC_WIDTH);
		$finish(1);
	end
	localparam signed [31:0] DESC_SRC_ADDR_LO = 0;
	localparam signed [31:0] DESC_SRC_ADDR_HI = 63;
	localparam signed [31:0] DESC_DST_ADDR_LO = 64;
	localparam signed [31:0] DESC_DST_ADDR_HI = 127;
	localparam signed [31:0] DESC_LENGTH_LO = 128;
	localparam signed [31:0] DESC_LENGTH_HI = 159;
	localparam signed [31:0] DESC_NEXT_PTR_LO = 160;
	localparam signed [31:0] DESC_NEXT_PTR_HI = 191;
	localparam signed [31:0] DESC_VALID_BIT = 192;
	localparam signed [31:0] DESC_GEN_IRQ = 193;
	localparam signed [31:0] DESC_LAST = 194;
	wire w_pkt_error;
	reg w_pkt_last;
	reg w_pkt_gen_irq;
	reg w_pkt_valid;
	reg [31:0] w_pkt_next_descriptor_ptr;
	reg [31:0] w_pkt_length;
	reg [63:0] w_pkt_dst_addr;
	reg [63:0] w_pkt_src_addr;
	wire w_state_idle = state == 7'b0000001;
	wire w_state_fetch_desc = state == 7'b0000010;
	wire w_state_xfer_data = state == 7'b0000100;
	wire w_state_complete = state == 7'b0001000;
	wire w_state_next_desc = state == 7'b0010000;
	wire w_state_error = state == 7'b0100000;
	reg r_channel_reset_active;
	localparam signed [31:0] DESC_SKID_DW = (1 + DESC_WIDTH) + 256;
	wire w_desc_take;
	wire w_desc_valid;
	wire [DESC_WIDTH - 1:0] w_desc_packet;
	wire [255:0] w_desc_ext_packet;
	wire w_desc_skid_valid;
	wire w_desc_skid_stale;
	wire [DESC_SKID_DW - 1:0] w_desc_skid_out;
	reg r_desc_epoch;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_desc_epoch <= 1'b0;
		else if (cfg_channel_reset && !r_channel_reset_active)
			r_desc_epoch <= !r_desc_epoch;
	gaxi_skid_buffer #(
		.DATA_WIDTH(DESC_SKID_DW),
		.DEPTH(2)
	) u_desc_skid(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(descriptor_valid),
		.wr_ready(descriptor_ready),
		.wr_data({r_desc_epoch, descriptor_packet, descriptor_ext_packet}),
		.count(),
		.rd_valid(w_desc_skid_valid),
		.rd_ready((w_desc_take || r_channel_reset_active) || w_desc_skid_stale),
		.rd_count(),
		.rd_data(w_desc_skid_out)
	);
	assign w_desc_skid_stale = w_desc_skid_valid && (w_desc_skid_out[DESC_SKID_DW - 1] != r_desc_epoch);
	assign w_desc_valid = (w_desc_skid_valid && !w_desc_skid_stale) && !r_channel_reset_active;
	assign w_desc_packet = w_desc_skid_out[DESC_WIDTH + 255:256];
	assign w_desc_ext_packet = w_desc_skid_out[255:0];
	reg [271:0] r_descriptor;
	reg r_descriptor_loaded;
	reg [ADDR_WIDTH - 1:0] r_src_addr;
	reg [ADDR_WIDTH - 1:0] r_dst_addr;
	reg [31:0] r_beats_remaining;
	reg [31:0] r_read_beats_remaining;
	reg [31:0] r_write_beats_remaining;
	reg [31:0] r_write_beats_to_commit;
	reg [255:0] r_descriptor_ext;
	reg r_is_ext;
	wire w_is_ext;
	assign w_is_ext = r_is_ext;
	wire [255:0] w_descriptor_ext_in;
	wire w_is_ext_in;
	assign w_descriptor_ext_in = w_desc_ext_packet;
	assign w_is_ext_in = (USE_ROW_COL_MAJOR_ADDRESSING != 0) && (w_desc_packet[210:208] == 3'd1);
	localparam signed [31:0] DESC_ALG_LO = 217;
	localparam signed [31:0] DESC_ALG_HI = 224;
	reg [7:0] r_desc_alg;
	wire w_head_alg_ok;
	assign w_head_alg_ok = (w_desc_packet[DESC_ALG_HI:DESC_ALG_LO] == 8'd0) || (w_is_ext_in && (w_desc_packet[DESC_ALG_HI:DESC_ALG_LO] <= desc_alg_max));
	reg [31:0] r_rd_run_remaining;
	reg [31:0] r_wr_run_remaining;
	wire w_rd_base_valid;
	wire w_rd_base_ready;
	wire [ADDR_WIDTH - 1:0] w_rd_base_addr;
	wire w_wr_base_valid;
	wire w_wr_base_ready;
	wire [ADDR_WIDTH - 1:0] w_wr_base_addr;
	wire w_addrgen_start;
	assign w_rd_base_valid = rd_base_valid;
	assign w_rd_base_addr = rd_base_addr;
	assign w_wr_base_valid = wr_base_valid;
	assign w_wr_base_addr = wr_base_addr;
	assign rd_base_ready = w_rd_base_ready;
	assign wr_base_ready = w_wr_base_ready;
	assign addrgen_start = w_addrgen_start;
	wire w_rd_need_base;
	wire w_wr_need_base;
	assign w_rd_need_base = (w_is_ext && (r_rd_run_remaining == 32'h00000000)) && (r_read_beats_remaining != 32'h00000000);
	assign w_wr_need_base = (w_is_ext && (r_wr_run_remaining == 32'h00000000)) && (r_write_beats_remaining != 32'h00000000);
	assign w_rd_base_ready = w_rd_need_base;
	assign w_wr_base_ready = w_wr_need_base;
	reg r_fetch_desc_d;
	assign w_addrgen_start = (w_state_fetch_desc && !r_fetch_desc_d) && w_is_ext;
	localparam signed [31:0] stream_pkg_STREAM_ADDRGEN_STRIDE_WIDTH = 32;
	function automatic signed [31:0] sv2v_cast_32_signed;
		input reg signed [31:0] inp;
		sv2v_cast_32_signed = inp;
	endfunction
	localparam signed [31:0] BEAT_BYTES = sv2v_cast_32_signed(DATA_WIDTH / 8);
	reg r_rd_per_beat;
	reg r_wr_per_beat;
	wire w_rd_per_beat;
	wire w_wr_per_beat;
	assign w_rd_per_beat = r_rd_per_beat;
	assign w_wr_per_beat = r_wr_per_beat;
	wire [31:0] w_rd_inner_beats;
	wire [31:0] w_wr_inner_beats;
	assign w_rd_inner_beats = (r_descriptor_ext[79-:16] == {16 {1'sb0}} ? 32'd1 : {16'h0000, r_descriptor_ext[79-:16]});
	assign w_wr_inner_beats = (r_descriptor_ext[175-:16] == {16 {1'sb0}} ? 32'd1 : {16'h0000, r_descriptor_ext[175-:16]});
	wire [31:0] w_rd_run_size;
	wire [31:0] w_wr_run_size;
	assign w_rd_run_size = (w_rd_per_beat ? 32'd1 : w_rd_inner_beats);
	assign w_wr_run_size = (w_wr_per_beat ? 32'd1 : w_wr_inner_beats);
	wire [31:0] w_rd_run_init;
	wire [31:0] w_wr_run_init;
	assign w_rd_run_init = (!w_is_ext ? r_descriptor[159-:32] : (w_rd_run_size < r_descriptor[159-:32] ? w_rd_run_size : r_descriptor[159-:32]));
	assign w_wr_run_init = (!w_is_ext ? r_descriptor[159-:32] : (w_wr_run_size < r_descriptor[159-:32] ? w_wr_run_size : r_descriptor[159-:32]));
	reg [31:0] r_timeout_counter;
	wire w_timeout_expired;
	reg [7:0] r_timeout_strikes;
	wire w_hard_error;
	wire w_timeout_escalate;
	reg r_read_error_sticky;
	reg r_write_error_sticky;
	reg r_descriptor_error;
	reg r_mon_valid;
	reg [127:0] r_mon_packet;
	reg [63:0] r_mon_timestamp;
	reg r_error_pkt_sent;
	wire w_read_complete;
	wire w_write_issued;
	wire w_write_complete;
	wire w_transfer_complete;
	wire w_desc_launch;
	reg [31:0] w_ctc_next;
	wire w_ctc_add_en;
	wire [31:0] w_ctc_add_len;
	reg [31:0] r_ctc_pending_add;
	reg r_rd_ahead;
	wire w_desc_chained;
	reg r_desc_chained;
	wire w_rd_prefetch_en;
	wire w_rd_peek;
	wire w_wr_advance;
	wire [63:0] w_next_src_addr;
	wire [63:0] w_next_dst_addr;
	wire [31:0] w_next_length;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_channel_reset_active <= 1'b0;
		else
			r_channel_reset_active <= cfg_channel_reset;
	always @(*) begin
		if (_sv2v_0)
			;
		w_pkt_last = r_descriptor[194];
		w_pkt_gen_irq = r_descriptor[193];
		w_pkt_valid = r_descriptor[192];
		w_pkt_next_descriptor_ptr = r_descriptor[191-:32];
		w_pkt_length = r_descriptor[159-:32];
		w_pkt_dst_addr = r_descriptor[127-:64];
		w_pkt_src_addr = r_descriptor[63-:64];
	end
	function automatic [ADDR_WIDTH - 1:0] sv2v_cast_A5DC5;
		input reg [ADDR_WIDTH - 1:0] inp;
		sv2v_cast_A5DC5 = inp;
	endfunction
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_descriptor <= 1'sb0;
			r_descriptor_ext <= 1'sb0;
			r_descriptor_loaded <= 1'b0;
			r_src_addr <= 1'sb0;
			r_dst_addr <= 1'sb0;
			r_beats_remaining <= 32'h00000000;
			r_read_beats_remaining <= 32'h00000000;
			r_write_beats_remaining <= 32'h00000000;
			r_rd_run_remaining <= 32'h00000000;
			r_wr_run_remaining <= 32'h00000000;
			r_is_ext <= 1'b0;
			r_rd_per_beat <= 1'b0;
			r_wr_per_beat <= 1'b0;
			r_fetch_desc_d <= 1'b0;
			r_rd_ahead <= 1'b0;
			r_desc_chained <= 1'b0;
			r_desc_alg <= 8'h00;
		end
		else begin
			r_fetch_desc_d <= w_state_fetch_desc;
			if ((((state == 7'b0000001) || (state == 7'b0010000)) && w_desc_valid) && w_desc_take) begin
				r_descriptor[63-:64] <= w_desc_packet[DESC_SRC_ADDR_HI:DESC_SRC_ADDR_LO];
				r_descriptor[127-:64] <= w_desc_packet[DESC_DST_ADDR_HI:DESC_DST_ADDR_LO];
				r_descriptor[159-:32] <= w_desc_packet[DESC_LENGTH_HI:DESC_LENGTH_LO];
				r_descriptor[191-:32] <= w_desc_packet[DESC_NEXT_PTR_HI:DESC_NEXT_PTR_LO];
				r_descriptor[192] <= w_desc_packet[DESC_VALID_BIT] && w_head_alg_ok;
				r_descriptor[193] <= w_desc_packet[DESC_GEN_IRQ];
				r_descriptor[194] <= w_desc_packet[DESC_LAST];
				r_desc_alg <= w_desc_packet[DESC_ALG_HI:DESC_ALG_LO];
				r_descriptor[210-:3] <= w_desc_packet[210:208];
				r_descriptor_ext <= w_desc_ext_packet;
				r_is_ext <= w_is_ext_in;
				r_desc_chained <= (w_desc_packet[DESC_NEXT_PTR_HI:DESC_NEXT_PTR_LO] != 32'h00000000) && !w_desc_packet[DESC_LAST];
				r_rd_per_beat <= w_is_ext_in && ($signed(w_descriptor_ext_in[31-:32]) != BEAT_BYTES);
				r_wr_per_beat <= w_is_ext_in && ($signed(w_descriptor_ext_in[127-:32]) != BEAT_BYTES);
				r_descriptor_loaded <= 1'b1;
			end
			case (state)
				7'b0000010: begin
					r_src_addr <= r_descriptor[ADDR_WIDTH - 1:0];
					r_dst_addr <= r_descriptor[63 + ADDR_WIDTH:64];
					r_beats_remaining <= r_descriptor[159-:32];
					r_read_beats_remaining <= rd_beats_total;
					r_write_beats_remaining <= wr_beats_total;
					r_rd_run_remaining <= w_rd_run_init;
					r_wr_run_remaining <= w_wr_run_init;
				end
				7'b0000100: begin
					if (sched_rd_done_strobe) begin
						r_read_beats_remaining <= (r_read_beats_remaining >= sched_rd_beats_done ? r_read_beats_remaining - sched_rd_beats_done : 32'h00000000);
						r_src_addr <= r_src_addr + (sv2v_cast_A5DC5(sched_rd_beats_done) << $clog2(DATA_WIDTH / 8));
						if (w_is_ext)
							r_rd_run_remaining <= (r_rd_run_remaining >= sched_rd_beats_done ? r_rd_run_remaining - sched_rd_beats_done : 32'h00000000);
					end
					if (w_rd_need_base && w_rd_base_valid) begin
						r_src_addr <= w_rd_base_addr;
						r_rd_run_remaining <= (r_read_beats_remaining >= w_rd_run_size ? w_rd_run_size : r_read_beats_remaining);
					end
					if (sched_wr_done_strobe) begin
						r_write_beats_remaining <= (r_write_beats_remaining >= sched_wr_beats_done ? r_write_beats_remaining - sched_wr_beats_done : 32'h00000000);
						r_dst_addr <= r_dst_addr + (sv2v_cast_A5DC5(sched_wr_beats_done) << $clog2(DATA_WIDTH / 8));
						if (w_is_ext)
							r_wr_run_remaining <= (r_wr_run_remaining >= sched_wr_beats_done ? r_wr_run_remaining - sched_wr_beats_done : 32'h00000000);
					end
					if (w_wr_need_base && w_wr_base_valid) begin
						r_dst_addr <= w_wr_base_addr;
						r_wr_run_remaining <= (r_write_beats_remaining >= w_wr_run_size ? w_wr_run_size : r_write_beats_remaining);
					end
				end
				7'b0001000: r_descriptor_loaded <= 1'b0;
				default:
					;
			endcase
			if (w_rd_peek) begin
				r_src_addr <= w_next_src_addr[ADDR_WIDTH - 1:0];
				r_read_beats_remaining <= w_next_length;
				r_rd_run_remaining <= w_next_length;
				r_rd_ahead <= 1'b1;
			end
			if (w_wr_advance) begin
				r_dst_addr <= w_next_dst_addr[ADDR_WIDTH - 1:0];
				r_write_beats_remaining <= w_next_length;
				r_wr_run_remaining <= w_next_length;
				r_descriptor[63-:64] <= w_next_src_addr;
				r_descriptor[127-:64] <= w_next_dst_addr;
				r_descriptor[159-:32] <= w_next_length;
				r_descriptor[191-:32] <= w_desc_packet[DESC_NEXT_PTR_HI:DESC_NEXT_PTR_LO];
				r_descriptor[192] <= w_desc_packet[DESC_VALID_BIT] && w_head_alg_ok;
				r_descriptor[193] <= w_desc_packet[DESC_GEN_IRQ];
				r_descriptor[194] <= w_desc_packet[DESC_LAST];
				r_descriptor[210-:3] <= w_desc_packet[210:208];
				r_desc_alg <= w_desc_packet[DESC_ALG_HI:DESC_ALG_LO];
				r_is_ext <= w_is_ext_in;
				r_desc_chained <= (w_desc_packet[DESC_NEXT_PTR_HI:DESC_NEXT_PTR_LO] != 32'h00000000) && !w_desc_packet[DESC_LAST];
				if (!r_rd_ahead) begin
					r_src_addr <= w_next_src_addr[ADDR_WIDTH - 1:0];
					r_read_beats_remaining <= w_next_length;
					r_rd_run_remaining <= w_next_length;
				end
				r_rd_ahead <= 1'b0;
			end
			if (r_channel_reset_active) begin
				r_descriptor_loaded <= 1'b0;
				r_read_beats_remaining <= 32'h00000000;
				r_write_beats_remaining <= 32'h00000000;
				r_rd_ahead <= 1'b0;
			end
		end
	assign w_read_complete = r_read_beats_remaining == 32'h00000000;
	assign w_desc_launch = launch;
	assign w_ctc_add_en = w_desc_launch || w_wr_advance;
	assign w_ctc_add_len = (w_desc_launch ? r_descriptor[159-:32] : w_next_length);
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_ctc_pending_add <= 32'h00000000;
		else if (r_channel_reset_active)
			r_ctc_pending_add <= 32'h00000000;
		else
			r_ctc_pending_add <= (w_ctc_add_en ? w_ctc_add_len : 32'h00000000);
	always @(*) begin
		if (_sv2v_0)
			;
		w_ctc_next = r_write_beats_to_commit + r_ctc_pending_add;
		if (sched_wr_commit_strobe)
			w_ctc_next = (w_ctc_next >= sched_wr_commit_beats ? w_ctc_next - sched_wr_commit_beats : 32'h00000000);
	end
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_write_beats_to_commit <= 32'h00000000;
		else if (r_channel_reset_active)
			r_write_beats_to_commit <= 32'h00000000;
		else
			r_write_beats_to_commit <= w_ctc_next;
	assign w_write_issued = r_write_beats_remaining == 32'h00000000;
	assign w_write_complete = r_write_beats_to_commit == 32'h00000000;
	assign w_transfer_complete = w_read_complete && w_write_issued;
	assign w_next_src_addr = w_desc_packet[DESC_SRC_ADDR_HI:DESC_SRC_ADDR_LO];
	assign w_next_dst_addr = w_desc_packet[DESC_DST_ADDR_HI:DESC_DST_ADDR_LO];
	assign w_next_length = w_desc_packet[DESC_LENGTH_HI:DESC_LENGTH_LO];
	assign w_desc_chained = r_desc_chained;
	assign w_rd_prefetch_en = ((cfg_rd_prefetch_enable && head_ok) && !w_is_ext) && !w_is_ext_in;
	assign w_rd_peek = (((((w_rd_prefetch_en && w_state_xfer_data) && !r_rd_ahead) && (r_read_beats_remaining == 32'h00000000)) && !w_write_issued) && w_desc_chained) && w_desc_valid;
	assign w_wr_advance = (((w_rd_prefetch_en && w_state_xfer_data) && w_write_issued) && w_desc_chained) && w_desc_valid;
	wire w_sched_rd_completing_this_cycle;
	wire w_sched_wr_completing_this_cycle;
	assign w_sched_rd_completing_this_cycle = sched_rd_done_strobe && (r_read_beats_remaining <= sched_rd_beats_done);
	assign w_sched_wr_completing_this_cycle = sched_wr_done_strobe && (r_write_beats_remaining <= sched_wr_beats_done);
	assign sched_rd_valid = (((state == 7'b0000100) && !w_read_complete) && !w_sched_rd_completing_this_cycle) && !w_rd_need_base;
	assign sched_rd_addr = r_src_addr;
	assign sched_rd_beats = (w_is_ext ? r_rd_run_remaining : r_read_beats_remaining);
	assign sched_wr_valid = ((((state == 7'b0000100) && (r_write_beats_remaining != 32'h00000000)) && !w_write_complete) && !w_sched_wr_completing_this_cycle) && !w_wr_need_base;
	assign sched_wr_addr = r_dst_addr;
	assign sched_wr_beats = (w_is_ext ? r_wr_run_remaining : r_write_beats_remaining);
	assign w_desc_take = desc_take || w_wr_advance;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_timeout_counter <= 32'h00000000;
			r_timeout_strikes <= 8'h00;
			r_read_error_sticky <= 1'b0;
			r_write_error_sticky <= 1'b0;
			r_descriptor_error <= 1'b0;
		end
		else begin
			if (sched_wr_done_strobe || sched_wr_commit_strobe)
				r_timeout_counter <= 32'h00000000;
			else if (w_timeout_expired)
				r_timeout_counter <= 32'h00000000;
			else if (sched_wr_valid && !sched_wr_ready)
				r_timeout_counter <= r_timeout_counter + 1;
			else
				r_timeout_counter <= 32'h00000000;
			if (r_channel_reset_active || (state == 7'b0000001))
				r_timeout_strikes <= 8'h00;
			else if (sched_wr_done_strobe || sched_wr_commit_strobe)
				r_timeout_strikes <= 8'h00;
			else if (w_timeout_expired && !(&r_timeout_strikes))
				r_timeout_strikes <= r_timeout_strikes + 8'h01;
			if (descriptor_error)
				r_descriptor_error <= 1'b1;
			if (sched_rd_error)
				r_read_error_sticky <= 1'b1;
			if (sched_wr_error)
				r_write_error_sticky <= 1'b1;
			if ((sched_rd_error || sched_wr_error) || w_timeout_escalate)
				r_descriptor_error <= 1'b1;
			if (state == 7'b0000001) begin
				r_read_error_sticky <= 1'b0;
				r_write_error_sticky <= 1'b0;
				r_descriptor_error <= 1'b0;
			end
		end
	assign w_timeout_expired = cfg_sched_timeout_enable && (r_timeout_counter >= cfg_sched_timeout_cycles);
	assign w_timeout_escalate = (cfg_sched_timeout_limit != 8'd0) && (r_timeout_strikes >= cfg_sched_timeout_limit);
	assign w_hard_error = (((descriptor_error || sched_rd_error) || sched_wr_error) || r_read_error_sticky) || r_write_error_sticky;
	reg r_complete_d;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_complete_d <= 1'b0;
		else
			r_complete_d <= w_state_complete;
	wire w_enter_fetch = w_state_fetch_desc && !r_fetch_desc_d;
	wire w_enter_complete = w_state_complete && !r_complete_d;
	localparam [3:0] ocelus_common_pkg_PktTypeCompletion = 4'h1;
	localparam [3:0] ocelus_common_pkg_PktTypeError = 4'h0;
	function automatic [127:0] ocelus_common_pkg_create_monitor_packet;
		input reg [3:0] packet_type;
		input reg [3:0] protocol;
		input reg [7:0] event_code;
		input reg [8:0] channel_id;
		input reg [7:0] unit_id;
		input reg [15:0] agent_id;
		input reg [63:0] event_data;
		ocelus_common_pkg_create_monitor_packet = {packet_type, 15'h0000, protocol, event_code, channel_id, agent_id, unit_id, event_data};
	endfunction
	localparam [7:0] stream_pkg_STREAM_EVENT_DESC_COMPLETE = 8'h01;
	localparam [7:0] stream_pkg_STREAM_EVENT_DESC_START = 8'h00;
	localparam [7:0] stream_pkg_STREAM_EVENT_ERROR = 8'h0f;
	localparam [7:0] stream_pkg_STREAM_EVENT_IRQ = 8'h07;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_mon_valid <= 1'b0;
			r_mon_packet <= 1'sb0;
			r_mon_timestamp <= 1'sb0;
			r_error_pkt_sent <= 1'b0;
		end
		else begin
			r_mon_valid <= 1'b0;
			r_mon_packet <= 1'sb0;
			if (state == 7'b0000001)
				r_error_pkt_sent <= 1'b0;
			case (state)
				7'b0000010:
					if (w_enter_fetch) begin
						r_mon_valid <= 1'b1;
						r_mon_timestamp <= i_mon_time;
						r_mon_packet <= ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeCompletion, 4'h4, stream_pkg_STREAM_EVENT_DESC_START, MON_CHANNEL_ID, MON_UNIT_ID, MON_AGENT_ID, {32'h00000000, r_descriptor[159-:32]});
					end
				7'b0000100:
					if (w_wr_advance) begin
						r_mon_valid <= 1'b1;
						r_mon_timestamp <= i_mon_time;
						if (r_descriptor[193])
							r_mon_packet <= ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeCompletion, 4'h4, stream_pkg_STREAM_EVENT_IRQ, MON_CHANNEL_ID, MON_UNIT_ID, MON_AGENT_ID, {32'h00000000, r_descriptor[159-:32]});
						else
							r_mon_packet <= ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeCompletion, 4'h4, stream_pkg_STREAM_EVENT_DESC_COMPLETE, MON_CHANNEL_ID, MON_UNIT_ID, MON_AGENT_ID, {32'h00000000, r_descriptor[159-:32]});
					end
				7'b0001000:
					if (w_enter_complete) begin
						r_mon_valid <= 1'b1;
						r_mon_timestamp <= i_mon_time;
						if (r_descriptor[193])
							r_mon_packet <= ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeCompletion, 4'h4, stream_pkg_STREAM_EVENT_IRQ, MON_CHANNEL_ID, MON_UNIT_ID, MON_AGENT_ID, {32'h00000000, r_descriptor[159-:32]});
						else
							r_mon_packet <= ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeCompletion, 4'h4, stream_pkg_STREAM_EVENT_DESC_COMPLETE, MON_CHANNEL_ID, MON_UNIT_ID, MON_AGENT_ID, {32'h00000000, r_descriptor[159-:32]});
					end
				7'b0100000:
					if (!r_error_pkt_sent) begin
						r_mon_valid <= 1'b1;
						r_mon_timestamp <= i_mon_time;
						r_mon_packet <= ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeError, 4'h4, stream_pkg_STREAM_EVENT_ERROR, MON_CHANNEL_ID, MON_UNIT_ID, MON_AGENT_ID, {29'h00000000, r_write_error_sticky, r_read_error_sticky, 33'h000000000});
						r_error_pkt_sent <= 1'b1;
					end
				default:
					;
			endcase
		end
	assign scheduler_idle = ((state == 7'b0000001) && !r_channel_reset_active) && !w_desc_skid_valid;
	assign sched_error = w_state_error;
	assign desc_head_valid = w_desc_valid;
	assign desc_head_packet = w_desc_packet;
	assign desc_latched = r_descriptor;
	assign desc_ext_latched = r_descriptor_ext;
	assign desc_is_ext = w_is_ext;
	assign desc_alg = r_desc_alg;
	assign desc_rd_per_beat = w_rd_per_beat;
	assign desc_wr_per_beat = w_wr_per_beat;
	assign wr_advance = w_wr_advance;
	assign rd_ahead = r_rd_ahead;
	assign exec_complete = w_transfer_complete && !r_rd_ahead;
	assign write_complete = w_write_complete;
	assign hard_error = w_hard_error;
	assign timeout_escalate = w_timeout_escalate;
	assign channel_reset_active = r_channel_reset_active;
	assign dbg_descriptor_error = r_descriptor_error;
	assign dbg_read_error_sticky = r_read_error_sticky;
	assign dbg_write_error_sticky = r_write_error_sticky;
	assign dbg_timeout_expired = w_timeout_expired;
	assign mon_valid = (GEN_MON ? r_mon_valid : 1'b0);
	assign mon_packet = (GEN_MON ? r_mon_packet : {128 {1'sb0}});
	assign mon_timestamp = (GEN_MON ? r_mon_timestamp : {64 {1'sb0}});
	initial _sv2v_0 = 0;
endmodule
module dma_address_gen (
	i_clk,
	i_rst_n,
	i_cfg_base_addr,
	i_cfg_stride_0,
	i_cfg_stride_1,
	i_cfg_wrap_mask_0,
	i_cfg_wrap_mask_1,
	i_req_valid,
	o_req_ready,
	i_req_index_0,
	i_req_index_1,
	i_req_tag,
	o_result_valid,
	i_result_ready,
	o_result_addr,
	o_result_tag
);
	reg _sv2v_0;
	parameter signed [31:0] ADDR_WIDTH = 40;
	parameter signed [31:0] INDEX_WIDTH = 16;
	parameter signed [31:0] STRIDE_WIDTH = 24;
	parameter signed [31:0] TAG_WIDTH = 8;
	parameter [0:0] INPUT_REG = 1'b0;
	input wire i_clk;
	input wire i_rst_n;
	input wire [ADDR_WIDTH - 1:0] i_cfg_base_addr;
	input wire signed [STRIDE_WIDTH - 1:0] i_cfg_stride_0;
	input wire signed [STRIDE_WIDTH - 1:0] i_cfg_stride_1;
	input wire [ADDR_WIDTH - 1:0] i_cfg_wrap_mask_0;
	input wire [ADDR_WIDTH - 1:0] i_cfg_wrap_mask_1;
	input wire i_req_valid;
	output wire o_req_ready;
	input wire [INDEX_WIDTH - 1:0] i_req_index_0;
	input wire [INDEX_WIDTH - 1:0] i_req_index_1;
	input wire [TAG_WIDTH - 1:0] i_req_tag;
	output wire o_result_valid;
	input wire i_result_ready;
	output wire [ADDR_WIDTH - 1:0] o_result_addr;
	output wire [TAG_WIDTH - 1:0] o_result_tag;
	localparam signed [31:0] PRODUCT_WIDTH = INDEX_WIDTH + STRIDE_WIDTH;
	wire w_s1_ready;
	wire w_s2_ready;
	wire w_s0_valid;
	wire [INDEX_WIDTH - 1:0] w_s0_index_0;
	wire [INDEX_WIDTH - 1:0] w_s0_index_1;
	wire [TAG_WIDTH - 1:0] w_s0_tag;
	generate
		if (INPUT_REG) begin : g_input_reg
			reg r_s0_valid;
			reg [INDEX_WIDTH - 1:0] r_s0_index_0;
			reg [INDEX_WIDTH - 1:0] r_s0_index_1;
			reg [TAG_WIDTH - 1:0] r_s0_tag;
			wire w_s0_ready;
			assign w_s0_ready = !r_s0_valid || w_s1_ready;
			assign o_req_ready = w_s0_ready;
			always @(posedge i_clk or negedge i_rst_n)
				if (!i_rst_n) begin
					r_s0_valid <= 1'b0;
					r_s0_index_0 <= 1'sb0;
					r_s0_index_1 <= 1'sb0;
					r_s0_tag <= 1'sb0;
				end
				else if (i_req_valid && w_s0_ready) begin
					r_s0_valid <= 1'b1;
					r_s0_index_0 <= i_req_index_0;
					r_s0_index_1 <= i_req_index_1;
					r_s0_tag <= i_req_tag;
				end
				else if (w_s1_ready)
					r_s0_valid <= 1'b0;
			assign w_s0_valid = r_s0_valid;
			assign w_s0_index_0 = r_s0_index_0;
			assign w_s0_index_1 = r_s0_index_1;
			assign w_s0_tag = r_s0_tag;
		end
		else begin : g_input_live
			assign o_req_ready = w_s1_ready;
			assign w_s0_valid = i_req_valid;
			assign w_s0_index_0 = i_req_index_0;
			assign w_s0_index_1 = i_req_index_1;
			assign w_s0_tag = i_req_tag;
		end
	endgenerate
	wire signed [PRODUCT_WIDTH:0] w_s1_raw_offset_0;
	wire signed [PRODUCT_WIDTH:0] w_s1_raw_offset_1;
	assign w_s1_raw_offset_0 = $signed({1'b0, w_s0_index_0}) * i_cfg_stride_0;
	assign w_s1_raw_offset_1 = $signed({1'b0, w_s0_index_1}) * i_cfg_stride_1;
	reg [ADDR_WIDTH - 1:0] w_s1_offset_0;
	reg [ADDR_WIDTH - 1:0] w_s1_offset_1;
	function automatic signed [ADDR_WIDTH - 1:0] sv2v_cast_A5DC5_signed;
		input reg signed [ADDR_WIDTH - 1:0] inp;
		sv2v_cast_A5DC5_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		if (i_cfg_wrap_mask_0 != {ADDR_WIDTH {1'sb0}})
			w_s1_offset_0 = sv2v_cast_A5DC5_signed(w_s1_raw_offset_0) & i_cfg_wrap_mask_0;
		else
			w_s1_offset_0 = sv2v_cast_A5DC5_signed(w_s1_raw_offset_0);
	end
	always @(*) begin
		if (_sv2v_0)
			;
		if (i_cfg_wrap_mask_1 != {ADDR_WIDTH {1'sb0}})
			w_s1_offset_1 = sv2v_cast_A5DC5_signed(w_s1_raw_offset_1) & i_cfg_wrap_mask_1;
		else
			w_s1_offset_1 = sv2v_cast_A5DC5_signed(w_s1_raw_offset_1);
	end
	reg r_s1_valid;
	reg [ADDR_WIDTH - 1:0] r_s1_offset_0;
	reg [ADDR_WIDTH - 1:0] r_s1_offset_1;
	reg [ADDR_WIDTH - 1:0] r_s1_base_addr;
	reg [TAG_WIDTH - 1:0] r_s1_tag;
	assign w_s1_ready = !r_s1_valid || w_s2_ready;
	always @(posedge i_clk or negedge i_rst_n)
		if (!i_rst_n) begin
			r_s1_valid <= 1'b0;
			r_s1_offset_0 <= 1'sb0;
			r_s1_offset_1 <= 1'sb0;
			r_s1_base_addr <= 1'sb0;
			r_s1_tag <= 1'sb0;
		end
		else if (w_s0_valid && w_s1_ready) begin
			r_s1_valid <= 1'b1;
			r_s1_offset_0 <= w_s1_offset_0;
			r_s1_offset_1 <= w_s1_offset_1;
			r_s1_base_addr <= i_cfg_base_addr;
			r_s1_tag <= w_s0_tag;
		end
		else if (w_s2_ready)
			r_s1_valid <= 1'b0;
	wire [ADDR_WIDTH - 1:0] w_s2_addr;
	assign w_s2_addr = (r_s1_base_addr + r_s1_offset_0) + r_s1_offset_1;
	reg r_s2_valid;
	reg [ADDR_WIDTH - 1:0] r_s2_addr;
	reg [TAG_WIDTH - 1:0] r_s2_tag;
	assign w_s2_ready = !r_s2_valid || i_result_ready;
	always @(posedge i_clk or negedge i_rst_n)
		if (!i_rst_n) begin
			r_s2_valid <= 1'b0;
			r_s2_addr <= 1'sb0;
			r_s2_tag <= 1'sb0;
		end
		else if (r_s1_valid && w_s2_ready) begin
			r_s2_valid <= 1'b1;
			r_s2_addr <= w_s2_addr;
			r_s2_tag <= r_s1_tag;
		end
		else if (i_result_ready)
			r_s2_valid <= 1'b0;
	assign o_result_valid = r_s2_valid;
	assign o_result_addr = r_s2_addr;
	assign o_result_tag = r_s2_tag;
	initial _sv2v_0 = 0;
endmodule
module gaxi_drop_fifo_sync (
	axi_aclk,
	axi_aresetn,
	wr_valid,
	wr_ready,
	wr_data,
	rd_ready,
	count,
	rd_valid,
	rd_data,
	drop_valid,
	drop_ready,
	drop_count,
	drop_all
);
	reg _sv2v_0;
	parameter signed [31:0] MEM_STYLE = 32'sd0;
	parameter signed [31:0] REGISTERED = 0;
	parameter signed [31:0] DATA_WIDTH = 4;
	parameter signed [31:0] DEPTH = 4;
	parameter signed [31:0] ALMOST_WR_MARGIN = 1;
	parameter signed [31:0] ALMOST_RD_MARGIN = 1;
	parameter signed [31:0] DW = DATA_WIDTH;
	parameter signed [31:0] D = DEPTH;
	parameter signed [31:0] AW = $clog2(DEPTH);
	input wire axi_aclk;
	input wire axi_aresetn;
	input wire wr_valid;
	output wire wr_ready;
	input wire [DW - 1:0] wr_data;
	input wire rd_ready;
	output wire [AW:0] count;
	output wire rd_valid;
	output reg [DW - 1:0] rd_data;
	input wire drop_valid;
	output wire drop_ready;
	input wire [AW:0] drop_count;
	input wire drop_all;
	reg [1:0] r_drop_state;
	reg [1:0] w_drop_state_next;
	wire [AW - 1:0] r_wr_addr;
	wire [AW - 1:0] r_rd_addr;
	wire [AW:0] r_wr_ptr_bin;
	wire [AW:0] r_rd_ptr_bin;
	wire [AW:0] w_wr_ptr_bin_next;
	wire [AW:0] w_rd_ptr_bin_next;
	wire r_wr_full;
	wire r_wr_almost_full;
	wire r_rd_empty;
	wire r_rd_almost_empty;
	wire w_drop_active;
	wire w_use_drop_ptr;
	reg [DW - 1:0] w_rd_data;
	always @(posedge axi_aclk or negedge axi_aresetn)
		if (!axi_aresetn)
			r_drop_state <= 2'b00;
		else
			r_drop_state <= w_drop_state_next;
	always @(*) begin
		if (_sv2v_0)
			;
		w_drop_state_next = r_drop_state;
		case (r_drop_state)
			2'b00:
				if (drop_valid)
					w_drop_state_next = 2'b01;
			2'b01: w_drop_state_next = 2'b10;
			2'b10: w_drop_state_next = 2'b11;
			2'b11:
				if (!drop_valid)
					w_drop_state_next = 2'b00;
			default: w_drop_state_next = 2'b00;
		endcase
	end
	assign w_drop_active = (r_drop_state == 2'b01) || (r_drop_state == 2'b10);
	assign w_use_drop_ptr = r_drop_state == 2'b01;
	assign drop_ready = r_drop_state == 2'b11;
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	always @(posedge axi_aclk)
		if ((((axi_aresetn && (r_drop_state == 2'b00)) && drop_valid) && !drop_all) && (sv2v_cast_32(drop_count) > sv2v_cast_32(count)))
			$display("Error [%0t] /tmp/rds-canonical-repo-root/rtl/amba/gaxi/gaxi_drop_fifo_sync.sv:270:13 - gaxi_drop_fifo_sync.<unnamed_block>.<unnamed_block>\n msg: ", $time, "gaxi_drop_fifo_sync: drop_count=%0d exceeds occupancy count=%0d -- read pointer will overrun and count will wrap", drop_count, count);
	wire w_write;
	wire w_wr_load;
	assign w_write = wr_valid && wr_ready;
	assign w_wr_load = w_use_drop_ptr && drop_all;
	localparam signed [31:0] sv2v_uu_write_pointer_inst_WIDTH = AW + 1;
	localparam [sv2v_uu_write_pointer_inst_WIDTH - 1:0] sv2v_uu_write_pointer_inst_ext_add_value_0 = 1'sb0;
	counter_bin_load #(
		.WIDTH(AW + 1),
		.MAX(D)
	) write_pointer_inst(
		.clk(axi_aclk),
		.rst_n(axi_aresetn),
		.enable(w_write && !r_wr_full),
		.add_enable(1'b0),
		.add_value(sv2v_uu_write_pointer_inst_ext_add_value_0),
		.load(w_wr_load),
		.load_value(r_wr_ptr_bin),
		.counter_bin_curr(r_wr_ptr_bin),
		.counter_bin_next(w_wr_ptr_bin_next)
	);
	wire w_read;
	wire w_rd_add_enable;
	wire w_rd_load;
	assign w_read = rd_valid && rd_ready;
	assign w_rd_add_enable = w_use_drop_ptr && !drop_all;
	assign w_rd_load = w_use_drop_ptr && drop_all;
	counter_bin_load #(
		.WIDTH(AW + 1),
		.MAX(D)
	) read_pointer_inst(
		.clk(axi_aclk),
		.rst_n(axi_aresetn),
		.enable(w_read && !r_rd_empty),
		.add_enable(w_rd_add_enable),
		.add_value(drop_count),
		.load(w_rd_load),
		.load_value(r_wr_ptr_bin),
		.counter_bin_curr(r_rd_ptr_bin),
		.counter_bin_next(w_rd_ptr_bin_next)
	);
	wire [AW:0] w_rd_ptr_selected;
	assign w_rd_ptr_selected = w_rd_ptr_bin_next;
	fifo_control #(
		.DEPTH(D),
		.ADDR_WIDTH(AW),
		.ALMOST_RD_MARGIN(ALMOST_RD_MARGIN),
		.ALMOST_WR_MARGIN(ALMOST_WR_MARGIN),
		.REGISTERED(REGISTERED)
	) fifo_control_inst(
		.wr_clk(axi_aclk),
		.wr_rst_n(axi_aresetn),
		.rd_clk(axi_aclk),
		.rd_rst_n(axi_aresetn),
		.wr_ptr_bin(w_wr_ptr_bin_next),
		.wdom_rd_ptr_bin(w_rd_ptr_selected),
		.rd_ptr_bin(w_rd_ptr_selected),
		.rdom_wr_ptr_bin(w_wr_ptr_bin_next),
		.count(count),
		.wr_full(r_wr_full),
		.wr_almost_full(r_wr_almost_full),
		.rd_empty(r_rd_empty),
		.rd_almost_empty(r_rd_almost_empty)
	);
	assign wr_ready = !r_wr_full && !w_drop_active;
	assign rd_valid = !r_rd_empty && !w_drop_active;
	assign r_wr_addr = r_wr_ptr_bin[AW - 1:0];
	assign r_rd_addr = r_rd_ptr_bin[AW - 1:0];
	generate
		if (MEM_STYLE == 32'sd1) begin : gen_srl
			(* shreg_extract = "yes", ram_style = "distributed" *) reg [DATA_WIDTH - 1:0] mem [0:DEPTH - 1];
			always @(posedge axi_aclk)
				if (w_write && !r_wr_full)
					mem[r_wr_addr] <= wr_data;
			always @(*) begin
				if (_sv2v_0)
					;
				w_rd_data = mem[r_rd_addr];
			end
		end
		else if (MEM_STYLE == 32'sd2) begin : gen_bram
			(* ram_style = "block" *) reg [DATA_WIDTH - 1:0] mem [0:DEPTH - 1];
			always @(posedge axi_aclk)
				if (w_write && !r_wr_full)
					mem[r_wr_addr] <= wr_data;
			reg [DATA_WIDTH - 1:0] r_rd_data;
			always @(posedge axi_aclk or negedge axi_aresetn)
				if (!axi_aresetn)
					r_rd_data <= 1'sb0;
				else
					r_rd_data <= mem[r_rd_addr];
			wire [DW:1] sv2v_tmp_7B1E8;
			assign sv2v_tmp_7B1E8 = r_rd_data;
			always @(*) w_rd_data = sv2v_tmp_7B1E8;
		end
		else begin : gen_auto
			reg [DATA_WIDTH - 1:0] mem [0:DEPTH - 1];
			always @(posedge axi_aclk)
				if (w_write && !r_wr_full)
					mem[r_wr_addr] <= wr_data;
			always @(*) begin
				if (_sv2v_0)
					;
				w_rd_data = mem[r_rd_addr];
			end
		end
		if (REGISTERED != 0) begin : gen_flop_mode
			always @(posedge axi_aclk or negedge axi_aresetn)
				if (!axi_aresetn)
					rd_data <= 'b0;
				else
					rd_data <= w_rd_data;
		end
		else begin : gen_mux_mode
			wire [DW:1] sv2v_tmp_2F913;
			assign sv2v_tmp_2F913 = w_rd_data;
			always @(*) rd_data = sv2v_tmp_2F913;
		end
	endgenerate
	initial _sv2v_0 = 0;
endmodule
module counter_bin_load (
	clk,
	rst_n,
	enable,
	add_enable,
	add_value,
	load,
	load_value,
	counter_bin_curr,
	counter_bin_next
);
	reg _sv2v_0;
	parameter signed [31:0] WIDTH = 5;
	parameter signed [31:0] MAX = 10;
	input wire clk;
	input wire rst_n;
	input wire enable;
	input wire add_enable;
	input wire [WIDTH - 1:0] add_value;
	input wire load;
	input wire [WIDTH - 1:0] load_value;
	output reg [WIDTH - 1:0] counter_bin_curr;
	output reg [WIDTH - 1:0] counter_bin_next;
	localparam signed [31:0] WRAP_BOUNDARY = 2 * MAX;
	wire [WIDTH - 2:0] w_max_val;
	function automatic signed [((WIDTH - 2) >= 0 ? WIDTH - 1 : 3 - WIDTH) - 1:0] sv2v_cast_00F62_signed;
		input reg signed [((WIDTH - 2) >= 0 ? WIDTH - 1 : 3 - WIDTH) - 1:0] inp;
		sv2v_cast_00F62_signed = inp;
	endfunction
	assign w_max_val = sv2v_cast_00F62_signed(MAX - 1);
	reg [WIDTH:0] w_sum_ext;
	function automatic signed [((WIDTH + 0) >= 0 ? WIDTH + 1 : 1 - (WIDTH + 0)) - 1:0] sv2v_cast_5A5B2_signed;
		input reg signed [((WIDTH + 0) >= 0 ? WIDTH + 1 : 1 - (WIDTH + 0)) - 1:0] inp;
		sv2v_cast_5A5B2_signed = inp;
	endfunction
	function automatic signed [WIDTH - 1:0] sv2v_cast_6B8D6_signed;
		input reg signed [WIDTH - 1:0] inp;
		sv2v_cast_6B8D6_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		counter_bin_next = counter_bin_curr;
		w_sum_ext = 1'sb0;
		if (load)
			counter_bin_next = load_value;
		else if (add_enable) begin
			w_sum_ext = {1'b0, counter_bin_curr} + {1'b0, add_value};
			if (w_sum_ext >= sv2v_cast_5A5B2_signed(WRAP_BOUNDARY))
				counter_bin_next = w_sum_ext[WIDTH - 1:0] - sv2v_cast_6B8D6_signed(WRAP_BOUNDARY);
			else
				counter_bin_next = w_sum_ext[WIDTH - 1:0];
		end
		else if (enable) begin
			if (counter_bin_curr[WIDTH - 2:0] == w_max_val)
				counter_bin_next = {~counter_bin_curr[WIDTH - 1], {WIDTH - 1 {1'b0}}};
			else
				counter_bin_next = counter_bin_curr + 1;
		end
	end
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			counter_bin_curr <= 'b0;
		else
			counter_bin_curr <= counter_bin_next;
	initial _sv2v_0 = 0;
endmodule
module stream_run_addr_gen (
	clk,
	rst_n,
	start,
	flush,
	cfg_per_beat,
	cfg_base_addr,
	cfg_stride_0,
	cfg_stride_1,
	cfg_wrap_mask_0,
	cfg_wrap_mask_1,
	cfg_inner_count,
	cfg_total_beats,
	o_base_valid,
	i_base_ready,
	o_base_addr
);
	parameter signed [31:0] ADDR_WIDTH = 64;
	parameter signed [31:0] STRIDE_WIDTH = 32;
	parameter signed [31:0] INDEX_WIDTH = 16;
	parameter signed [31:0] FIFO_DEPTH = 4;
	parameter signed [31:0] BEATS_WIDTH = 32;
	input wire clk;
	input wire rst_n;
	input wire start;
	input wire flush;
	input wire cfg_per_beat;
	input wire [ADDR_WIDTH - 1:0] cfg_base_addr;
	input wire signed [STRIDE_WIDTH - 1:0] cfg_stride_0;
	input wire signed [STRIDE_WIDTH - 1:0] cfg_stride_1;
	input wire [ADDR_WIDTH - 1:0] cfg_wrap_mask_0;
	input wire [ADDR_WIDTH - 1:0] cfg_wrap_mask_1;
	input wire [INDEX_WIDTH - 1:0] cfg_inner_count;
	input wire [BEATS_WIDTH - 1:0] cfg_total_beats;
	output wire o_base_valid;
	input wire i_base_ready;
	output wire [ADDR_WIDTH - 1:0] o_base_addr;
	reg r_per_beat;
	reg [ADDR_WIDTH - 1:0] r_base_addr;
	reg signed [STRIDE_WIDTH - 1:0] r_stride_0;
	reg signed [STRIDE_WIDTH - 1:0] r_stride_1;
	reg [ADDR_WIDTH - 1:0] r_wrap_mask_0;
	reg [ADDR_WIDTH - 1:0] r_wrap_mask_1;
	reg [BEATS_WIDTH - 1:0] r_total_beats;
	reg [INDEX_WIDTH - 1:0] r_inner_count;
	reg [INDEX_WIDTH - 1:0] r_i0;
	reg [INDEX_WIDTH - 1:0] r_i1;
	reg [BEATS_WIDTH - 1:0] r_gen_beats;
	reg r_gen_active;
	wire [INDEX_WIDTH - 1:0] w_start_inner;
	function automatic signed [INDEX_WIDTH - 1:0] sv2v_cast_5F989_signed;
		input reg signed [INDEX_WIDTH - 1:0] inp;
		sv2v_cast_5F989_signed = inp;
	endfunction
	assign w_start_inner = (cfg_inner_count == {INDEX_WIDTH {1'sb0}} ? sv2v_cast_5F989_signed(1) : cfg_inner_count);
	wire [BEATS_WIDTH - 1:0] w_step;
	function automatic signed [BEATS_WIDTH - 1:0] sv2v_cast_DF906_signed;
		input reg signed [BEATS_WIDTH - 1:0] inp;
		sv2v_cast_DF906_signed = inp;
	endfunction
	function automatic [BEATS_WIDTH - 1:0] sv2v_cast_DF906;
		input reg [BEATS_WIDTH - 1:0] inp;
		sv2v_cast_DF906 = inp;
	endfunction
	assign w_step = (r_per_beat ? sv2v_cast_DF906_signed(1) : sv2v_cast_DF906(r_inner_count));
	wire w_more;
	assign w_more = r_gen_active && (r_gen_beats < r_total_beats);
	reg r_discard;
	reg [2:0] r_inflight;
	wire w_discard_now;
	wire w_req_fire;
	wire w_res_fire;
	assign w_discard_now = flush || r_discard;
	wire w_req_valid;
	wire w_req_ready;
	wire w_res_valid;
	wire w_res_ready;
	wire [ADDR_WIDTH - 1:0] w_res_addr;
	assign w_req_valid = w_more && !w_discard_now;
	dma_address_gen #(
		.ADDR_WIDTH(ADDR_WIDTH),
		.INDEX_WIDTH(INDEX_WIDTH),
		.STRIDE_WIDTH(STRIDE_WIDTH),
		.TAG_WIDTH(1)
	) u_addr_gen(
		.i_clk(clk),
		.i_rst_n(rst_n),
		.i_cfg_base_addr(r_base_addr),
		.i_cfg_stride_0(r_stride_0),
		.i_cfg_stride_1(r_stride_1),
		.i_cfg_wrap_mask_0(r_wrap_mask_0),
		.i_cfg_wrap_mask_1(r_wrap_mask_1),
		.i_req_valid(w_req_valid),
		.o_req_ready(w_req_ready),
		.i_req_index_0(r_i0),
		.i_req_index_1(r_i1),
		.i_req_tag(1'b0),
		.o_result_valid(w_res_valid),
		.i_result_ready(w_res_ready),
		.o_result_addr(w_res_addr),
		.o_result_tag()
	);
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_per_beat <= 1'b0;
			r_base_addr <= 1'sb0;
			r_stride_0 <= 1'sb0;
			r_stride_1 <= 1'sb0;
			r_wrap_mask_0 <= 1'sb0;
			r_wrap_mask_1 <= 1'sb0;
			r_total_beats <= 1'sb0;
			r_inner_count <= sv2v_cast_5F989_signed(1);
			r_i0 <= 1'sb0;
			r_i1 <= 1'sb0;
			r_gen_beats <= 1'sb0;
			r_gen_active <= 1'b0;
		end
		else if (flush)
			r_gen_active <= 1'b0;
		else if (start) begin
			r_per_beat <= cfg_per_beat;
			r_base_addr <= cfg_base_addr;
			r_stride_0 <= cfg_stride_0;
			r_stride_1 <= cfg_stride_1;
			r_wrap_mask_0 <= cfg_wrap_mask_0;
			r_wrap_mask_1 <= cfg_wrap_mask_1;
			r_total_beats <= cfg_total_beats;
			r_inner_count <= w_start_inner;
			r_gen_active <= 1'b1;
			if (cfg_per_beat) begin
				r_gen_beats <= sv2v_cast_DF906_signed(1);
				if (w_start_inner > sv2v_cast_5F989_signed(1)) begin
					r_i0 <= sv2v_cast_5F989_signed(1);
					r_i1 <= 1'sb0;
				end
				else begin
					r_i0 <= 1'sb0;
					r_i1 <= sv2v_cast_5F989_signed(1);
				end
			end
			else begin
				r_gen_beats <= sv2v_cast_DF906(w_start_inner);
				r_i0 <= 1'sb0;
				r_i1 <= sv2v_cast_5F989_signed(1);
			end
		end
		else if (w_req_valid && w_req_ready) begin
			r_gen_beats <= r_gen_beats + w_step;
			if (r_per_beat) begin
				if (r_i0 == (r_inner_count - sv2v_cast_5F989_signed(1))) begin
					r_i0 <= 1'sb0;
					r_i1 <= r_i1 + sv2v_cast_5F989_signed(1);
				end
				else
					r_i0 <= r_i0 + sv2v_cast_5F989_signed(1);
			end
			else
				r_i1 <= r_i1 + sv2v_cast_5F989_signed(1);
		end
	assign w_req_fire = w_req_valid && w_req_ready;
	assign w_res_fire = w_res_valid && w_res_ready;
	function automatic [2:0] sv2v_cast_3;
		input reg [2:0] inp;
		sv2v_cast_3 = inp;
	endfunction
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_inflight <= 3'd0;
			r_discard <= 1'b0;
		end
		else begin
			r_inflight <= (r_inflight + sv2v_cast_3(w_req_fire)) - sv2v_cast_3(w_res_fire);
			if (flush)
				r_discard <= 1'b1;
			else if ((r_inflight - sv2v_cast_3(w_res_fire)) == 3'd0)
				r_discard <= 1'b0;
		end
	wire w_fifo_wr_ready;
	reg r_flush_d;
	reg r_drop_req;
	wire w_drop_ready;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_flush_d <= 1'b0;
			r_drop_req <= 1'b0;
		end
		else begin
			r_flush_d <= flush;
			r_drop_req <= (flush && !r_flush_d) || (r_drop_req && !w_drop_ready);
		end
	assign w_res_ready = (w_discard_now ? 1'b1 : w_fifo_wr_ready);
	localparam signed [31:0] sv2v_uu_i_addr_fifo_DEPTH = FIFO_DEPTH;
	localparam signed [31:0] sv2v_uu_i_addr_fifo_AW = $clog2(sv2v_uu_i_addr_fifo_DEPTH);
	localparam [sv2v_uu_i_addr_fifo_AW:0] sv2v_uu_i_addr_fifo_ext_drop_count_0 = 1'sb0;
	gaxi_drop_fifo_sync #(
		.DATA_WIDTH(ADDR_WIDTH),
		.DEPTH(FIFO_DEPTH)
	) i_addr_fifo(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(w_res_valid && !w_discard_now),
		.wr_ready(w_fifo_wr_ready),
		.wr_data(w_res_addr),
		.rd_valid(o_base_valid),
		.rd_ready(i_base_ready),
		.rd_data(o_base_addr),
		.count(),
		.drop_valid(r_drop_req),
		.drop_ready(w_drop_ready),
		.drop_count(sv2v_uu_i_addr_fifo_ext_drop_count_0),
		.drop_all(1'b1)
	);
endmodule
module scheduler (
	clk,
	rst_n,
	cfg_channel_enable,
	cfg_channel_reset,
	cfg_sched_timeout_cycles,
	cfg_sched_timeout_limit,
	cfg_sched_timeout_enable,
	cfg_rd_prefetch_enable,
	scheduler_idle,
	scheduler_state,
	descriptor_valid,
	descriptor_ready,
	descriptor_packet,
	descriptor_ext_packet,
	descriptor_error,
	sched_rd_valid,
	sched_rd_addr,
	sched_rd_beats,
	sched_wr_valid,
	sched_wr_ready,
	sched_wr_addr,
	sched_wr_beats,
	sched_rd_done_strobe,
	sched_rd_beats_done,
	sched_wr_done_strobe,
	sched_wr_beats_done,
	sched_wr_commit_strobe,
	sched_wr_commit_beats,
	sched_rd_error,
	sched_wr_error,
	sched_error,
	dbg_descriptor_error,
	dbg_read_error_sticky,
	dbg_write_error_sticky,
	dbg_timeout_expired,
	i_mon_time,
	mon_valid,
	mon_ready,
	mon_packet,
	mon_timestamp
);
	reg _sv2v_0;
	parameter signed [31:0] CHANNEL_ID = 0;
	parameter [0:0] GEN_MON = 1'b1;
	parameter signed [31:0] NUM_CHANNELS = 8;
	parameter signed [31:0] CHAN_WIDTH = (NUM_CHANNELS > 1 ? $clog2(NUM_CHANNELS) : 1);
	parameter signed [31:0] ADDR_WIDTH = 64;
	parameter signed [31:0] DATA_WIDTH = 512;
	parameter [15:0] MON_AGENT_ID = 16'h0040;
	parameter [7:0] MON_UNIT_ID = 8'h01;
	parameter [8:0] MON_CHANNEL_ID = 9'h000;
	parameter signed [31:0] DESC_WIDTH = 256;
	parameter signed [31:0] USE_ROW_COL_MAJOR_ADDRESSING = 1;
	input wire clk;
	input wire rst_n;
	input wire cfg_channel_enable;
	input wire cfg_channel_reset;
	input wire [31:0] cfg_sched_timeout_cycles;
	input wire [7:0] cfg_sched_timeout_limit;
	input wire cfg_sched_timeout_enable;
	input wire cfg_rd_prefetch_enable;
	output wire scheduler_idle;
	output wire [6:0] scheduler_state;
	input wire descriptor_valid;
	output wire descriptor_ready;
	input wire [DESC_WIDTH - 1:0] descriptor_packet;
	input wire [255:0] descriptor_ext_packet;
	input wire descriptor_error;
	output wire sched_rd_valid;
	output wire [ADDR_WIDTH - 1:0] sched_rd_addr;
	output wire [31:0] sched_rd_beats;
	output wire sched_wr_valid;
	input wire sched_wr_ready;
	output wire [ADDR_WIDTH - 1:0] sched_wr_addr;
	output wire [31:0] sched_wr_beats;
	input wire sched_rd_done_strobe;
	input wire [31:0] sched_rd_beats_done;
	input wire sched_wr_done_strobe;
	input wire [31:0] sched_wr_beats_done;
	input wire sched_wr_commit_strobe;
	input wire [31:0] sched_wr_commit_beats;
	input wire sched_rd_error;
	input wire sched_wr_error;
	output wire sched_error;
	output wire dbg_descriptor_error;
	output wire dbg_read_error_sticky;
	output wire dbg_write_error_sticky;
	output wire dbg_timeout_expired;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	output wire mon_valid;
	input wire mon_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] mon_packet;
	output wire [63:0] mon_timestamp;
	reg [6:0] r_current_state;
	reg [6:0] w_next_state;
	wire [271:0] w_desc;
	wire [255:0] w_desc_ext;
	wire w_desc_head_valid;
	wire w_desc_is_ext;
	wire w_rd_per_beat;
	wire w_wr_per_beat;
	wire w_wr_advance;
	wire w_rd_ahead;
	wire w_exec_complete;
	wire w_write_complete;
	wire w_hard_error;
	wire w_timeout_escalate;
	wire w_channel_reset_active;
	wire w_desc_take;
	wire w_launch;
	wire w_addrgen_start;
	wire w_rd_base_valid;
	wire w_rd_base_ready;
	wire w_wr_base_valid;
	wire w_wr_base_ready;
	wire [ADDR_WIDTH - 1:0] w_rd_base_addr;
	wire [ADDR_WIDTH - 1:0] w_wr_base_addr;
	scheduler_core #(
		.CHANNEL_ID(CHANNEL_ID),
		.GEN_MON(GEN_MON),
		.NUM_CHANNELS(NUM_CHANNELS),
		.CHAN_WIDTH(CHAN_WIDTH),
		.ADDR_WIDTH(ADDR_WIDTH),
		.DATA_WIDTH(DATA_WIDTH),
		.MON_AGENT_ID(MON_AGENT_ID),
		.MON_UNIT_ID(MON_UNIT_ID),
		.MON_CHANNEL_ID(MON_CHANNEL_ID),
		.DESC_WIDTH(DESC_WIDTH),
		.USE_ROW_COL_MAJOR_ADDRESSING(USE_ROW_COL_MAJOR_ADDRESSING)
	) u_core(
		.clk(clk),
		.rst_n(rst_n),
		.cfg_channel_enable(cfg_channel_enable),
		.cfg_channel_reset(cfg_channel_reset),
		.cfg_sched_timeout_cycles(cfg_sched_timeout_cycles),
		.cfg_sched_timeout_limit(cfg_sched_timeout_limit),
		.cfg_sched_timeout_enable(cfg_sched_timeout_enable),
		.cfg_rd_prefetch_enable(cfg_rd_prefetch_enable),
		.scheduler_idle(scheduler_idle),
		.descriptor_valid(descriptor_valid),
		.descriptor_ready(descriptor_ready),
		.descriptor_packet(descriptor_packet),
		.descriptor_ext_packet(descriptor_ext_packet),
		.descriptor_error(descriptor_error),
		.sched_rd_valid(sched_rd_valid),
		.sched_rd_addr(sched_rd_addr),
		.sched_rd_beats(sched_rd_beats),
		.sched_wr_valid(sched_wr_valid),
		.sched_wr_ready(sched_wr_ready),
		.sched_wr_addr(sched_wr_addr),
		.sched_wr_beats(sched_wr_beats),
		.sched_rd_done_strobe(sched_rd_done_strobe),
		.sched_rd_beats_done(sched_rd_beats_done),
		.sched_wr_done_strobe(sched_wr_done_strobe),
		.sched_wr_beats_done(sched_wr_beats_done),
		.sched_wr_commit_strobe(sched_wr_commit_strobe),
		.sched_wr_commit_beats(sched_wr_commit_beats),
		.sched_rd_error(sched_rd_error),
		.sched_wr_error(sched_wr_error),
		.sched_error(sched_error),
		.dbg_descriptor_error(dbg_descriptor_error),
		.dbg_read_error_sticky(dbg_read_error_sticky),
		.dbg_write_error_sticky(dbg_write_error_sticky),
		.dbg_timeout_expired(dbg_timeout_expired),
		.i_mon_time(i_mon_time),
		.mon_valid(mon_valid),
		.mon_ready(mon_ready),
		.mon_packet(mon_packet),
		.mon_timestamp(mon_timestamp),
		.state(r_current_state),
		.desc_take(w_desc_take),
		.launch(w_launch),
		.desc_alg_max(8'd0),
		.rd_beats_total(w_desc[159-:32]),
		.wr_beats_total(w_desc[159-:32]),
		.head_ok(1'b1),
		.rd_base_valid(w_rd_base_valid),
		.rd_base_addr(w_rd_base_addr),
		.rd_base_ready(w_rd_base_ready),
		.wr_base_valid(w_wr_base_valid),
		.wr_base_addr(w_wr_base_addr),
		.wr_base_ready(w_wr_base_ready),
		.addrgen_start(w_addrgen_start),
		.desc_head_valid(w_desc_head_valid),
		.desc_head_packet(),
		.desc_latched(w_desc),
		.desc_ext_latched(w_desc_ext),
		.desc_is_ext(w_desc_is_ext),
		.desc_alg(),
		.desc_rd_per_beat(w_rd_per_beat),
		.desc_wr_per_beat(w_wr_per_beat),
		.wr_advance(w_wr_advance),
		.rd_ahead(w_rd_ahead),
		.exec_complete(w_exec_complete),
		.write_complete(w_write_complete),
		.hard_error(w_hard_error),
		.timeout_escalate(w_timeout_escalate),
		.channel_reset_active(w_channel_reset_active)
	);
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_current_state <= 7'b0000001;
		else
			r_current_state <= w_next_state;
	always @(*) begin
		if (_sv2v_0)
			;
		w_next_state = r_current_state;
		if (w_channel_reset_active)
			w_next_state = 7'b0000001;
		else if (w_hard_error || w_timeout_escalate)
			w_next_state = 7'b0100000;
		else
			case (r_current_state)
				7'b0000001:
					if (w_desc_head_valid && cfg_channel_enable)
						w_next_state = 7'b0000010;
				7'b0000010:
					if (w_desc[192])
						w_next_state = 7'b0000100;
					else
						w_next_state = 7'b0100000;
				7'b0000100:
					if (w_wr_advance)
						w_next_state = 7'b0000100;
					else if (w_exec_complete)
						w_next_state = 7'b0001000;
				7'b0001000:
					if ((w_desc[191-:32] != 32'h00000000) && !w_desc[194])
						w_next_state = 7'b0010000;
					else if (w_write_complete)
						w_next_state = 7'b0000001;
				7'b0010000:
					if (w_desc_head_valid)
						w_next_state = 7'b0000010;
				7'b0100000: w_next_state = 7'b0100000;
				default: w_next_state = 7'b0100000;
			endcase
	end
	assign w_desc_take = ((r_current_state == 7'b0000001) && cfg_channel_enable) || (r_current_state == 7'b0010000);
	assign w_launch = (r_current_state == 7'b0000010) && (w_next_state == 7'b0000100);
	assign scheduler_state = r_current_state;
	localparam signed [31:0] stream_pkg_STREAM_ADDRGEN_INDEX_WIDTH = 16;
	localparam signed [31:0] stream_pkg_STREAM_ADDRGEN_STRIDE_WIDTH = 32;
	localparam signed [31:0] stream_pkg_STREAM_ADDR_WIDTH = 64;
	function automatic [63:0] stream_pkg_wrap_log2_to_mask;
		input reg [5:0] wrap_log2;
		stream_pkg_wrap_log2_to_mask = (wrap_log2 == 6'd0 ? {64 {1'sb0}} : (64'h0000000000000001 << wrap_log2) - 64'h0000000000000001);
	endfunction
	function automatic [ADDR_WIDTH - 1:0] sv2v_cast_A5DC5;
		input reg [ADDR_WIDTH - 1:0] inp;
		sv2v_cast_A5DC5 = inp;
	endfunction
	generate
		if (USE_ROW_COL_MAJOR_ADDRESSING != 0) begin : g_addrgen
			stream_run_addr_gen #(
				.ADDR_WIDTH(ADDR_WIDTH),
				.STRIDE_WIDTH(stream_pkg_STREAM_ADDRGEN_STRIDE_WIDTH),
				.INDEX_WIDTH(stream_pkg_STREAM_ADDRGEN_INDEX_WIDTH),
				.FIFO_DEPTH(4),
				.BEATS_WIDTH(32)
			) u_rd_addr_gen(
				.clk(clk),
				.rst_n(rst_n),
				.start(w_addrgen_start),
				.flush(w_channel_reset_active),
				.cfg_per_beat(w_rd_per_beat),
				.cfg_base_addr(w_desc[ADDR_WIDTH - 1:0]),
				.cfg_stride_0($signed(w_desc_ext[31-:32])),
				.cfg_stride_1($signed(w_desc_ext[63-:32])),
				.cfg_wrap_mask_0(sv2v_cast_A5DC5(stream_pkg_wrap_log2_to_mask(w_desc_ext[85-:6]))),
				.cfg_wrap_mask_1(sv2v_cast_A5DC5(stream_pkg_wrap_log2_to_mask(w_desc_ext[91-:6]))),
				.cfg_inner_count(w_desc_ext[79-:16]),
				.cfg_total_beats(w_desc[159-:32]),
				.o_base_valid(w_rd_base_valid),
				.i_base_ready(w_rd_base_ready),
				.o_base_addr(w_rd_base_addr)
			);
			stream_run_addr_gen #(
				.ADDR_WIDTH(ADDR_WIDTH),
				.STRIDE_WIDTH(stream_pkg_STREAM_ADDRGEN_STRIDE_WIDTH),
				.INDEX_WIDTH(stream_pkg_STREAM_ADDRGEN_INDEX_WIDTH),
				.FIFO_DEPTH(4),
				.BEATS_WIDTH(32)
			) u_wr_addr_gen(
				.clk(clk),
				.rst_n(rst_n),
				.start(w_addrgen_start),
				.flush(w_channel_reset_active),
				.cfg_per_beat(w_wr_per_beat),
				.cfg_base_addr(w_desc[63 + ADDR_WIDTH:64]),
				.cfg_stride_0($signed(w_desc_ext[127-:32])),
				.cfg_stride_1($signed(w_desc_ext[159-:32])),
				.cfg_wrap_mask_0(sv2v_cast_A5DC5(stream_pkg_wrap_log2_to_mask(w_desc_ext[181-:6]))),
				.cfg_wrap_mask_1(sv2v_cast_A5DC5(stream_pkg_wrap_log2_to_mask(w_desc_ext[187-:6]))),
				.cfg_inner_count(w_desc_ext[175-:16]),
				.cfg_total_beats(w_desc[159-:32]),
				.o_base_valid(w_wr_base_valid),
				.i_base_ready(w_wr_base_ready),
				.o_base_addr(w_wr_base_addr)
			);
		end
		else begin : g_no_addrgen
			assign w_rd_base_valid = 1'b0;
			assign w_rd_base_addr = 1'sb0;
			assign w_wr_base_valid = 1'b0;
			assign w_wr_base_addr = 1'sb0;
		end
	endgenerate
	initial _sv2v_0 = 0;
endmodule
module scheduler_group (
	clk,
	rst_n,
	apb_valid,
	apb_ready,
	apb_addr,
	cfg_channel_enable,
	cfg_channel_reset,
	cfg_sched_timeout_cycles,
	cfg_sched_timeout_limit,
	cfg_sched_timeout_enable,
	cfg_sched_err_enable,
	cfg_sched_compl_enable,
	cfg_sched_perf_enable,
	cfg_desceng_prefetch,
	cfg_rd_prefetch_enable,
	cfg_desceng_fifo_thresh,
	cfg_desceng_addr0_base,
	cfg_desceng_addr0_limit,
	cfg_desceng_addr1_base,
	cfg_desceng_addr1_limit,
	descriptor_engine_idle,
	scheduler_idle,
	scheduler_state,
	sched_error,
	dbg_descriptor_error,
	dbg_read_error_sticky,
	dbg_write_error_sticky,
	dbg_timeout_expired,
	desc_ar_valid,
	desc_ar_ready,
	desc_ar_addr,
	desc_ar_len,
	desc_ar_size,
	desc_ar_burst,
	desc_ar_id,
	desc_ar_lock,
	desc_ar_cache,
	desc_ar_prot,
	desc_ar_qos,
	desc_ar_region,
	desc_r_valid,
	desc_r_ready,
	desc_r_data,
	desc_r_resp,
	desc_r_last,
	desc_r_id,
	sched_rd_valid,
	sched_rd_addr,
	sched_rd_beats,
	sched_wr_valid,
	sched_wr_ready,
	sched_wr_addr,
	sched_wr_beats,
	sched_rd_done_strobe,
	sched_rd_beats_done,
	sched_wr_done_strobe,
	sched_wr_beats_done,
	sched_wr_commit_strobe,
	sched_wr_commit_beats,
	sched_rd_error,
	sched_wr_error,
	i_mon_time,
	mon_valid,
	mon_ready,
	mon_packet,
	mon_timestamp
);
	parameter signed [31:0] CHANNEL_ID = 0;
	parameter [0:0] GEN_MON = 1'b1;
	parameter signed [31:0] NUM_CHANNELS = 8;
	parameter signed [31:0] CHAN_WIDTH = (NUM_CHANNELS > 1 ? $clog2(NUM_CHANNELS) : 1);
	parameter signed [31:0] ADDR_WIDTH = 64;
	parameter signed [31:0] DATA_WIDTH = 512;
	parameter signed [31:0] AXI_ID_WIDTH = 8;
	parameter signed [31:0] USE_ROW_COL_MAJOR_ADDRESSING = 1;
	parameter signed [31:0] DESC_MON_AGENT_ID = 16;
	parameter signed [31:0] SCHED_MON_AGENT_ID = 48;
	parameter signed [31:0] MON_UNIT_ID = 1;
	parameter signed [31:0] MON_CHANNEL_ID = 0;
	input wire clk;
	input wire rst_n;
	input wire apb_valid;
	output wire apb_ready;
	input wire [ADDR_WIDTH - 1:0] apb_addr;
	input wire cfg_channel_enable;
	input wire cfg_channel_reset;
	input wire [31:0] cfg_sched_timeout_cycles;
	input wire [7:0] cfg_sched_timeout_limit;
	input wire cfg_sched_timeout_enable;
	input wire cfg_sched_err_enable;
	input wire cfg_sched_compl_enable;
	input wire cfg_sched_perf_enable;
	input wire cfg_desceng_prefetch;
	input wire cfg_rd_prefetch_enable;
	input wire [3:0] cfg_desceng_fifo_thresh;
	input wire [ADDR_WIDTH - 1:0] cfg_desceng_addr0_base;
	input wire [ADDR_WIDTH - 1:0] cfg_desceng_addr0_limit;
	input wire [ADDR_WIDTH - 1:0] cfg_desceng_addr1_base;
	input wire [ADDR_WIDTH - 1:0] cfg_desceng_addr1_limit;
	output wire descriptor_engine_idle;
	output wire scheduler_idle;
	output wire [6:0] scheduler_state;
	output wire sched_error;
	output wire dbg_descriptor_error;
	output wire dbg_read_error_sticky;
	output wire dbg_write_error_sticky;
	output wire dbg_timeout_expired;
	output wire desc_ar_valid;
	input wire desc_ar_ready;
	output wire [ADDR_WIDTH - 1:0] desc_ar_addr;
	output wire [7:0] desc_ar_len;
	output wire [2:0] desc_ar_size;
	output wire [1:0] desc_ar_burst;
	output wire [AXI_ID_WIDTH - 1:0] desc_ar_id;
	output wire desc_ar_lock;
	output wire [3:0] desc_ar_cache;
	output wire [2:0] desc_ar_prot;
	output wire [3:0] desc_ar_qos;
	output wire [3:0] desc_ar_region;
	input wire desc_r_valid;
	output wire desc_r_ready;
	input wire [255:0] desc_r_data;
	input wire [1:0] desc_r_resp;
	input wire desc_r_last;
	input wire [AXI_ID_WIDTH - 1:0] desc_r_id;
	output wire sched_rd_valid;
	output wire [ADDR_WIDTH - 1:0] sched_rd_addr;
	output wire [31:0] sched_rd_beats;
	output wire sched_wr_valid;
	input wire sched_wr_ready;
	output wire [ADDR_WIDTH - 1:0] sched_wr_addr;
	output wire [31:0] sched_wr_beats;
	input wire sched_rd_done_strobe;
	input wire [31:0] sched_rd_beats_done;
	input wire sched_wr_done_strobe;
	input wire [31:0] sched_wr_beats_done;
	input wire sched_wr_commit_strobe;
	input wire [31:0] sched_wr_commit_beats;
	input wire sched_rd_error;
	input wire sched_wr_error;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	output wire mon_valid;
	input wire mon_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] mon_packet;
	output wire [63:0] mon_timestamp;
	wire desceng_to_sched_valid;
	wire desceng_to_sched_ready;
	wire [255:0] desceng_to_sched_packet;
	wire [255:0] desceng_to_sched_ext_packet;
	wire desceng_to_sched_error;
	wire desceng_to_sched_eos;
	wire desceng_to_sched_eol;
	wire desceng_to_sched_eod;
	wire [1:0] desceng_to_sched_type;
	wire sched_channel_idle;
	wire desceng_mon_valid;
	wire desceng_mon_ready;
	wire [127:0] desceng_mon_packet;
	wire [63:0] desceng_mon_timestamp;
	wire sched_mon_valid;
	wire sched_mon_ready;
	wire [127:0] sched_mon_packet;
	wire [63:0] sched_mon_timestamp;
	function automatic signed [15:0] sv2v_cast_16_signed;
		input reg signed [15:0] inp;
		sv2v_cast_16_signed = inp;
	endfunction
	function automatic signed [7:0] sv2v_cast_8_signed;
		input reg signed [7:0] inp;
		sv2v_cast_8_signed = inp;
	endfunction
	function automatic signed [8:0] sv2v_cast_9_signed;
		input reg signed [8:0] inp;
		sv2v_cast_9_signed = inp;
	endfunction
	descriptor_engine #(
		.CHANNEL_ID(CHANNEL_ID),
		.GEN_MON(GEN_MON),
		.NUM_CHANNELS(NUM_CHANNELS),
		.CHAN_WIDTH(CHAN_WIDTH),
		.ADDR_WIDTH(ADDR_WIDTH),
		.AXI_ID_WIDTH(AXI_ID_WIDTH),
		.USE_ROW_COL_MAJOR_ADDRESSING(USE_ROW_COL_MAJOR_ADDRESSING),
		.MON_AGENT_ID(sv2v_cast_16_signed(DESC_MON_AGENT_ID)),
		.MON_UNIT_ID(sv2v_cast_8_signed(MON_UNIT_ID)),
		.MON_CHANNEL_ID(sv2v_cast_9_signed(MON_CHANNEL_ID))
	) u_descriptor_engine(
		.clk(clk),
		.rst_n(rst_n),
		.apb_valid(apb_valid),
		.apb_ready(apb_ready),
		.apb_addr(apb_addr),
		.channel_idle(sched_channel_idle),
		.descriptor_valid(desceng_to_sched_valid),
		.descriptor_ready(desceng_to_sched_ready),
		.descriptor_packet(desceng_to_sched_packet),
		.descriptor_ext_packet(desceng_to_sched_ext_packet),
		.descriptor_error(desceng_to_sched_error),
		.descriptor_eos(desceng_to_sched_eos),
		.descriptor_eol(desceng_to_sched_eol),
		.descriptor_eod(desceng_to_sched_eod),
		.descriptor_type(desceng_to_sched_type),
		.ar_valid(desc_ar_valid),
		.ar_ready(desc_ar_ready),
		.ar_addr(desc_ar_addr),
		.ar_len(desc_ar_len),
		.ar_size(desc_ar_size),
		.ar_burst(desc_ar_burst),
		.ar_id(desc_ar_id),
		.ar_lock(desc_ar_lock),
		.ar_cache(desc_ar_cache),
		.ar_prot(desc_ar_prot),
		.ar_qos(desc_ar_qos),
		.ar_region(desc_ar_region),
		.r_valid(desc_r_valid),
		.r_ready(desc_r_ready),
		.r_data(desc_r_data),
		.r_resp(desc_r_resp),
		.r_last(desc_r_last),
		.r_id(desc_r_id),
		.cfg_prefetch_enable(cfg_desceng_prefetch),
		.cfg_fifo_threshold(cfg_desceng_fifo_thresh),
		.cfg_addr0_base(cfg_desceng_addr0_base),
		.cfg_addr0_limit(cfg_desceng_addr0_limit),
		.cfg_addr1_base(cfg_desceng_addr1_base),
		.cfg_addr1_limit(cfg_desceng_addr1_limit),
		.cfg_channel_reset(cfg_channel_reset),
		.descriptor_engine_idle(descriptor_engine_idle),
		.i_mon_time(i_mon_time),
		.mon_valid(desceng_mon_valid),
		.mon_ready(desceng_mon_ready),
		.mon_packet(desceng_mon_packet),
		.mon_timestamp(desceng_mon_timestamp)
	);
	scheduler #(
		.CHANNEL_ID(CHANNEL_ID),
		.GEN_MON(GEN_MON),
		.NUM_CHANNELS(NUM_CHANNELS),
		.CHAN_WIDTH(CHAN_WIDTH),
		.ADDR_WIDTH(ADDR_WIDTH),
		.DATA_WIDTH(DATA_WIDTH),
		.USE_ROW_COL_MAJOR_ADDRESSING(USE_ROW_COL_MAJOR_ADDRESSING),
		.MON_AGENT_ID(sv2v_cast_16_signed(SCHED_MON_AGENT_ID)),
		.MON_UNIT_ID(sv2v_cast_8_signed(MON_UNIT_ID)),
		.MON_CHANNEL_ID(sv2v_cast_9_signed(MON_CHANNEL_ID))
	) u_scheduler(
		.clk(clk),
		.rst_n(rst_n),
		.cfg_channel_enable(cfg_channel_enable),
		.cfg_channel_reset(cfg_channel_reset),
		.cfg_sched_timeout_cycles(cfg_sched_timeout_cycles),
		.cfg_sched_timeout_limit(cfg_sched_timeout_limit),
		.cfg_sched_timeout_enable(cfg_sched_timeout_enable),
		.cfg_rd_prefetch_enable(cfg_rd_prefetch_enable),
		.scheduler_idle(scheduler_idle),
		.scheduler_state(scheduler_state),
		.sched_error(sched_error),
		.dbg_descriptor_error(dbg_descriptor_error),
		.dbg_read_error_sticky(dbg_read_error_sticky),
		.dbg_write_error_sticky(dbg_write_error_sticky),
		.dbg_timeout_expired(dbg_timeout_expired),
		.descriptor_valid(desceng_to_sched_valid),
		.descriptor_ready(desceng_to_sched_ready),
		.descriptor_packet(desceng_to_sched_packet),
		.descriptor_ext_packet(desceng_to_sched_ext_packet),
		.descriptor_error(desceng_to_sched_error),
		.sched_rd_valid(sched_rd_valid),
		.sched_rd_addr(sched_rd_addr),
		.sched_rd_beats(sched_rd_beats),
		.sched_wr_valid(sched_wr_valid),
		.sched_wr_ready(sched_wr_ready),
		.sched_wr_addr(sched_wr_addr),
		.sched_wr_beats(sched_wr_beats),
		.sched_rd_done_strobe(sched_rd_done_strobe),
		.sched_rd_beats_done(sched_rd_beats_done),
		.sched_wr_done_strobe(sched_wr_done_strobe),
		.sched_wr_beats_done(sched_wr_beats_done),
		.sched_wr_commit_strobe(sched_wr_commit_strobe),
		.sched_wr_commit_beats(sched_wr_commit_beats),
		.sched_rd_error(sched_rd_error),
		.sched_wr_error(sched_wr_error),
		.i_mon_time(i_mon_time),
		.mon_valid(sched_mon_valid),
		.mon_ready(sched_mon_ready),
		.mon_packet(sched_mon_packet),
		.mon_timestamp(sched_mon_timestamp)
	);
	assign sched_channel_idle = scheduler_idle;
	monbus_arbiter #(
		.CLIENTS(2),
		.INPUT_SKID_ENABLE(1),
		.OUTPUT_SKID_ENABLE(1),
		.INPUT_SKID_DEPTH(2),
		.OUTPUT_SKID_DEPTH(2)
	) u_monbus_aggregator(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.block_arb(1'b0),
		.monbus_valid_in({desceng_mon_valid, sched_mon_valid}),
		.monbus_ready_in({desceng_mon_ready, sched_mon_ready}),
		.monbus_packet_in({desceng_mon_packet, sched_mon_packet}),
		.monbus_timestamp_in({desceng_mon_timestamp, sched_mon_timestamp}),
		.monbus_valid(mon_valid),
		.monbus_ready(mon_ready),
		.monbus_packet(mon_packet),
		.monbus_timestamp(mon_timestamp),
		.grant_valid(),
		.grant(),
		.grant_id(),
		.last_grant()
	);
endmodule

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
			initial $display("Error [elaboration] .flat_build/prep/gaxi_skid_buffer.sv:129:13 - gaxi_skid_buffer.gen_depth_guard\n msg: ", "gaxi_skid_buffer: DEPTH=%0d unsupported -- must be 2..8 inclusive, or 0 (pass-through)", DEPTH);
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
module jet_prime_mon_merge (
	aclk,
	aresetn,
	in_valid,
	in_ready,
	in_packet,
	in_timestamp,
	mon_valid,
	mon_ready,
	mon_packet,
	mon_timestamp
);
	reg _sv2v_0;
	parameter signed [31:0] CLIENTS = 3;
	localparam signed [31:0] CW = $clog2(CLIENTS);
	input wire aclk;
	input wire aresetn;
	input wire [0:CLIENTS - 1] in_valid;
	output wire [0:CLIENTS - 1] in_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	input wire [(CLIENTS * ocelus_common_pkg_MONBUS_PKT_WIDTH) - 1:0] in_packet;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [(CLIENTS * ocelus_common_pkg_MONBUS_TS_WIDTH) - 1:0] in_timestamp;
	output wire mon_valid;
	input wire mon_ready;
	output wire [127:0] mon_packet;
	output wire [63:0] mon_timestamp;
	initial if ((CLIENTS < 2) || (CLIENTS > 8))
		$display("Error [%0t] .flat_build/prep/jet_prime_mon_merge.sv:104:13 - jet_prime_mon_merge.<unnamed_block>.<unnamed_block>\n msg: ", $time, "jet_prime_mon_merge: CLIENTS must be 2..8");
	localparam signed [31:0] SW = ocelus_common_pkg_MONBUS_PKT_WIDTH + ocelus_common_pkg_MONBUS_TS_WIDTH;
	wire w_h_valid [0:CLIENTS - 1];
	reg w_h_ready [0:CLIENTS - 1];
	wire [SW - 1:0] w_h_data [0:CLIENTS - 1];
	reg [CW - 1:0] r_last;
	reg r_out_valid;
	reg [SW - 1:0] r_out_data;
	wire w_load;
	reg w_any;
	reg [CW - 1:0] w_pick;
	reg [CW:0] w_idx;
	genvar _gv_i_1;
	generate
		for (_gv_i_1 = 0; _gv_i_1 < CLIENTS; _gv_i_1 = _gv_i_1 + 1) begin : gen_in
			localparam i = _gv_i_1;
			gaxi_skid_buffer #(
				.DATA_WIDTH(SW),
				.DEPTH(2)
			) u_in(
				.axi_aclk(aclk),
				.axi_aresetn(aresetn),
				.wr_valid(in_valid[i]),
				.wr_ready(in_ready[i]),
				.wr_data({in_timestamp[((CLIENTS - 1) - i) * ocelus_common_pkg_MONBUS_TS_WIDTH+:ocelus_common_pkg_MONBUS_TS_WIDTH], in_packet[((CLIENTS - 1) - i) * ocelus_common_pkg_MONBUS_PKT_WIDTH+:ocelus_common_pkg_MONBUS_PKT_WIDTH]}),
				.rd_valid(w_h_valid[i]),
				.rd_ready(w_h_ready[i]),
				.rd_data(w_h_data[i]),
				.count(),
				.rd_count()
			);
		end
	endgenerate
	assign w_load = ~r_out_valid | mon_ready;
	function automatic [((CW + 0) >= 0 ? CW + 1 : 1 - (CW + 0)) - 1:0] sv2v_cast_89787;
		input reg [((CW + 0) >= 0 ? CW + 1 : 1 - (CW + 0)) - 1:0] inp;
		sv2v_cast_89787 = inp;
	endfunction
	function automatic signed [((CW + 0) >= 0 ? CW + 1 : 1 - (CW + 0)) - 1:0] sv2v_cast_89787_signed;
		input reg signed [((CW + 0) >= 0 ? CW + 1 : 1 - (CW + 0)) - 1:0] inp;
		sv2v_cast_89787_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_any = 1'b0;
		w_pick = r_last;
		w_idx = 1'sb0;
		begin : sv2v_autoblock_1
			reg signed [31:0] off;
			for (off = CLIENTS; off >= 1; off = off - 1)
				begin
					w_idx = sv2v_cast_89787(r_last) + sv2v_cast_89787_signed(off);
					if (w_idx >= sv2v_cast_89787_signed(CLIENTS))
						w_idx = w_idx - sv2v_cast_89787_signed(CLIENTS);
					if (w_h_valid[w_idx[CW - 1:0]]) begin
						w_any = 1'b1;
						w_pick = w_idx[CW - 1:0];
					end
				end
		end
	end
	function automatic signed [CW - 1:0] sv2v_cast_3D2D3_signed;
		input reg signed [CW - 1:0] inp;
		sv2v_cast_3D2D3_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_2
			reg signed [31:0] i;
			for (i = 0; i < CLIENTS; i = i + 1)
				w_h_ready[i] = (w_load & w_any) & (w_pick == sv2v_cast_3D2D3_signed(i));
		end
	end
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_last <= sv2v_cast_3D2D3_signed(CLIENTS - 1);
			r_out_valid <= 1'b0;
		end
		else if (w_load) begin
			r_out_valid <= w_any;
			if (w_any)
				r_last <= w_pick;
		end
	always @(posedge aclk)
		if (w_load & w_any)
			r_out_data <= w_h_data[w_pick];
	assign mon_valid = r_out_valid;
	assign mon_packet = r_out_data[127:0];
	assign mon_timestamp = r_out_data[SW - 1:ocelus_common_pkg_MONBUS_PKT_WIDTH];
	reg f_past = 1'b0;
	reg [7:0] f_t = 8'd0;
	reg [7:0] f_in = 8'd0;
	reg [7:0] f_out = 8'd0;
	reg [7:0] f_in_c = 8'd0;
	reg [7:0] f_out_c = 8'd0;
	reg f_armed = 1'b0;
	reg [7:0] f_need = 8'd0;
	reg [127:0] f_pkt;
	reg [63:0] f_ts;
	reg [3:0] f_skip [0:CLIENTS - 1];
	reg f_idle_chk = 1'b0;
	reg [1:0] f_lone = 2'd0;
	(* anyconst *) wire [7:0] f_tc;
	(* anyconst *) wire [CW - 1:0] f_c;
	reg [3:0] f_in_n;
	reg [3:0] f_take_n;
	reg f_head_any;
	reg f_others;
	function automatic [3:0] sv2v_cast_4;
		input reg [3:0] inp;
		sv2v_cast_4 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		f_in_n = 4'd0;
		f_take_n = 4'd0;
		f_head_any = 1'b0;
		f_others = 1'b0;
		begin : sv2v_autoblock_3
			reg signed [31:0] i;
			for (i = 0; i < CLIENTS; i = i + 1)
				begin
					f_in_n = f_in_n + sv2v_cast_4(in_valid[i] && in_ready[i]);
					f_take_n = f_take_n + sv2v_cast_4(w_h_valid[i] && w_h_ready[i]);
					f_head_any = f_head_any | w_h_valid[i];
					if (sv2v_cast_3D2D3_signed(i) != f_c)
						f_others = (f_others | in_valid[i]) | w_h_valid[i];
				end
		end
	end
	wire f_obeat = mon_valid && mon_ready;
	reg f_pv [0:CLIENTS - 1];
	reg [127:0] f_pp [0:CLIENTS - 1];
	reg [63:0] f_pt [0:CLIENTS - 1];
	function automatic [7:0] sv2v_cast_8;
		input reg [7:0] inp;
		sv2v_cast_8 = inp;
	endfunction
	always @(posedge aclk) begin
		f_past <= 1'b1;
		f_t <= f_t + 8'd1;
		begin : sv2v_autoblock_4
			reg signed [31:0] i;
			for (i = 0; i < CLIENTS; i = i + 1)
				begin
					f_pv[i] <= (aresetn && in_valid[i]) && !in_ready[i];
					f_pp[i] <= in_packet[((CLIENTS - 1) - i) * ocelus_common_pkg_MONBUS_PKT_WIDTH+:ocelus_common_pkg_MONBUS_PKT_WIDTH];
					f_pt[i] <= in_timestamp[((CLIENTS - 1) - i) * ocelus_common_pkg_MONBUS_TS_WIDTH+:ocelus_common_pkg_MONBUS_TS_WIDTH];
					if (!aresetn || w_h_ready[i])
						f_skip[i] <= 4'd0;
					else if ((w_h_valid[i] && (f_take_n != 4'd0)) && (f_skip[i] != 4'hf))
						f_skip[i] <= f_skip[i] + 4'd1;
				end
		end
		if (aresetn) begin
			f_in <= f_in + sv2v_cast_8(f_in_n);
			f_out <= f_out + sv2v_cast_8(f_obeat);
			if (in_valid[f_c] && in_ready[f_c])
				f_in_c <= f_in_c + 8'd1;
			if (f_obeat && (r_last == f_c))
				f_out_c <= f_out_c + 8'd1;
		end
		if (((aresetn && (f_t == f_tc)) && in_valid[f_c]) && in_ready[f_c]) begin
			f_armed <= 1'b1;
			f_need <= f_in_c;
			f_pkt <= in_packet[((CLIENTS - 1) - f_c) * ocelus_common_pkg_MONBUS_PKT_WIDTH+:ocelus_common_pkg_MONBUS_PKT_WIDTH];
			f_ts <= in_timestamp[((CLIENTS - 1) - f_c) * ocelus_common_pkg_MONBUS_TS_WIDTH+:ocelus_common_pkg_MONBUS_TS_WIDTH];
		end
		f_idle_chk <= (aresetn && w_load) && f_head_any;
		if (((aresetn && in_valid[f_c]) && !f_others) && mon_ready)
			f_lone <= (f_lone == 2'd3 ? 2'd3 : f_lone + 2'd1);
		else
			f_lone <= 2'd0;
	end
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		assume (sv2v_cast_32(f_c) < CLIENTS) ;
		assume (aresetn == f_past) ;
		begin : sv2v_autoblock_5
			reg signed [31:0] i;
			for (i = 0; i < CLIENTS; i = i + 1)
				if ((f_past && f_pv[i]) && aresetn)
					assume ((in_valid[i] && (in_packet[((CLIENTS - 1) - i) * ocelus_common_pkg_MONBUS_PKT_WIDTH+:ocelus_common_pkg_MONBUS_PKT_WIDTH] == f_pp[i])) && (in_timestamp[((CLIENTS - 1) - i) * ocelus_common_pkg_MONBUS_TS_WIDTH+:ocelus_common_pkg_MONBUS_TS_WIDTH] == f_pt[i])) ;
		end
	end
	function automatic signed [7:0] sv2v_cast_8_signed;
		input reg signed [7:0] inp;
		sv2v_cast_8_signed = inp;
	endfunction
	function automatic signed [3:0] sv2v_cast_4_signed;
		input reg signed [3:0] inp;
		sv2v_cast_4_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		if (f_past && aresetn) begin
			begin : ap_one_grant
				assert (f_take_n <= 4'd1) ;
			end
			begin : ap_count
				assert ((f_in - f_out) <= sv2v_cast_8_signed((2 * CLIENTS) + 1)) ;
			end
			if (((f_armed && f_obeat) && (r_last == f_c)) && (f_out_c == f_need)) begin : ap_tagged
				assert ((mon_packet == f_pkt) && (mon_timestamp == f_ts)) ;
			end
			begin : sv2v_autoblock_6
				reg signed [31:0] i;
				for (i = 0; i < CLIENTS; i = i + 1)
					begin : ap_rr_bound
						assert (f_skip[i] <= sv2v_cast_4_signed(CLIENTS - 1)) ;
					end
			end
			if (f_idle_chk) begin : ap_no_idle
				assert (mon_valid) ;
			end
			if ((((f_lone == 2'd3) && in_valid[f_c]) && !f_others) && mon_ready) begin : ap_lone_rate
				assert (in_ready[f_c]) ;
			end
		end
	end
	always @(*) begin
		if (_sv2v_0)
			;
		if (f_past && aresetn) begin
			begin : cp_skip2
				cover (((f_skip[0] == 4'd2) || (f_skip[1] == 4'd2)) || (f_skip[2] == 4'd2));
			end
			begin : cp_tagged
				cover (((f_armed && f_obeat) && (r_last == f_c)) && (f_need >= 8'd2));
			end
			begin : cp_lone
				cover (((f_lone == 2'd3) && in_ready[f_c]) && in_valid[f_c]);
			end
			begin : cp_backlog
				cover ((f_in - f_out) >= 8'd5);
			end
		end
	end
	initial _sv2v_0 = 0;
endmodule

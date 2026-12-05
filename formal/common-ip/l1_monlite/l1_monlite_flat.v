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
module l1_mon_group_queue (
	clk,
	rst_n,
	ev_fire,
	ev_data,
	i_mon_time,
	rpt_push,
	rpt_count,
	lost_n,
	drained,
	monbus_valid,
	monbus_ready,
	monbus_packet,
	monbus_timestamp
);
	reg _sv2v_0;
	parameter signed [31:0] N_CAND = 10;
	parameter [(8 * N_CAND) - 1:0] EV_W = {N_CAND {8'd64}};
	localparam [3:0] ocelus_common_pkg_PktTypePerf = 4'h4;
	parameter [(4 * N_CAND) - 1:0] EV_PTYPE = {N_CAND {ocelus_common_pkg_PktTypePerf}};
	parameter [(8 * N_CAND) - 1:0] EV_CODE = {N_CAND {8'h00}};
	parameter signed [31:0] DEPTH = 32;
	parameter [15:0] AGENT_ID = 16'h00a0;
	parameter [7:0] UNIT_ID = 8'h01;
	parameter [7:0] DROP_CODE = 8'h00;
	parameter [3:0] PROTOCOL = 4'h4;
	localparam signed [31:0] IW = $clog2(N_CAND) + (N_CAND == 1 ? 1 : 0);
	input wire clk;
	input wire rst_n;
	input wire [N_CAND - 1:0] ev_fire;
	input wire [(N_CAND * 64) - 1:0] ev_data;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	input wire rpt_push;
	input wire [7:0] rpt_count;
	output wire [3:0] lost_n;
	output wire drained;
	output wire monbus_valid;
	input wire monbus_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] monbus_packet;
	output wire [63:0] monbus_timestamp;
	function automatic signed [31:0] sv2v_cast_32_signed;
		input reg signed [31:0] inp;
		sv2v_cast_32_signed = inp;
	endfunction
	function automatic signed [31:0] f_w;
		input reg signed [31:0] i;
		f_w = sv2v_cast_32_signed(EV_W[8 * i+:8]);
	endfunction
	function automatic signed [31:0] f_off;
		input reg signed [31:0] i;
		reg signed [31:0] o;
		begin
			o = 0;
			begin : sv2v_autoblock_1
				reg signed [31:0] k;
				for (k = 0; k < i; k = k + 1)
					o = o + f_w(k);
			end
			f_off = o;
		end
	endfunction
	localparam signed [31:0] PW = f_off(N_CAND);
	localparam signed [31:0] GW = (73 + N_CAND) + PW;
	localparam signed [31:0] AW = $clog2(DEPTH);
	initial begin
		if ((N_CAND < 1) || (N_CAND > 15))
			$display("Error [%0t] .flat_build/prep/l1_mon_group_queue.sv:174:13 - l1_mon_group_queue.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_mon_group_queue: N_CAND must be 1..15");
		if (((DEPTH & (DEPTH - 1)) != 0) || (DEPTH < 2))
			$display("Error [%0t] .flat_build/prep/l1_mon_group_queue.sv:176:13 - l1_mon_group_queue.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_mon_group_queue: DEPTH must be a power of two >= 2");
		begin : sv2v_autoblock_2
			reg signed [31:0] i;
			for (i = 0; i < N_CAND; i = i + 1)
				if ((f_w(i) < 1) || (f_w(i) > 64))
					$display("Error [%0t] .flat_build/prep/l1_mon_group_queue.sv:179:17 - l1_mon_group_queue.<unnamed_block>.<unnamed_block>.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_mon_group_queue: EV_W[%0d] must be 1..64", i);
		end
	end
	reg [PW - 1:0] w_pay;
	always @(*) begin
		if (_sv2v_0)
			;
		w_pay = 1'sb0;
		begin : sv2v_autoblock_3
			reg signed [31:0] i;
			for (i = 0; i < N_CAND; i = i + 1)
				begin : sv2v_autoblock_4
					reg signed [31:0] b;
					for (b = 0; b < 64; b = b + 1)
						if (b < f_w(i))
							w_pay[f_off(i) + b] = ev_data[(((N_CAND - 1) - i) * 64) + b];
				end
		end
	end
	reg [3:0] w_fire_n;
	function automatic [3:0] sv2v_cast_4;
		input reg [3:0] inp;
		sv2v_cast_4 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_fire_n = 4'd0;
		begin : sv2v_autoblock_5
			reg signed [31:0] i;
			for (i = 0; i < N_CAND; i = i + 1)
				w_fire_n = w_fire_n + sv2v_cast_4(ev_fire[i]);
		end
	end
	wire w_q_wr_valid;
	wire w_q_wr_ready;
	wire [GW - 1:0] w_q_wr_data;
	wire w_q_rd_valid;
	wire w_q_rd_ready;
	wire [GW - 1:0] w_q_rd_data;
	wire [AW:0] w_q_count;
	wire w_any = |ev_fire;
	assign w_q_wr_valid = (w_any & w_q_wr_ready) | rpt_push;
	assign w_q_wr_data = {i_mon_time, rpt_push, rpt_count, ev_fire, w_pay};
	assign lost_n = (w_any & ~w_q_wr_ready ? w_fire_n : 4'd0);
	gaxi_fifo_sync #(
		.MEM_STYLE(32'sd1),
		.DATA_WIDTH(GW),
		.DEPTH(DEPTH)
	) u_grp_q(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(w_q_wr_valid),
		.wr_ready(w_q_wr_ready),
		.wr_data(w_q_wr_data),
		.rd_ready(w_q_rd_ready),
		.count(w_q_count),
		.rd_valid(w_q_rd_valid),
		.rd_data(w_q_rd_data)
	);
	wire [63:0] w_h_ts;
	wire w_h_rpt;
	wire [7:0] w_h_cnt;
	wire [N_CAND - 1:0] w_h_mask;
	wire [PW - 1:0] w_h_pay;
	assign w_h_ts = w_q_rd_data[GW - 1-:ocelus_common_pkg_MONBUS_TS_WIDTH];
	assign w_h_rpt = w_q_rd_data[(PW + N_CAND) + 8];
	assign w_h_cnt = w_q_rd_data[PW + N_CAND+:8];
	assign w_h_mask = w_q_rd_data[PW+:N_CAND];
	assign w_h_pay = w_q_rd_data[PW - 1:0];
	reg [N_CAND - 1:0] r_done;
	reg r_out_valid;
	reg [127:0] r_out_pkt;
	reg [63:0] r_out_ts;
	wire [N_CAND - 1:0] w_rem = w_h_mask & ~r_done;
	reg [IW - 1:0] w_pick;
	function automatic signed [IW - 1:0] sv2v_cast_83959_signed;
		input reg signed [IW - 1:0] inp;
		sv2v_cast_83959_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_pick = 1'sb0;
		begin : sv2v_autoblock_6
			reg signed [31:0] i;
			for (i = N_CAND - 1; i >= 0; i = i - 1)
				if (w_rem[i])
					w_pick = sv2v_cast_83959_signed(i);
		end
	end
	function automatic signed [N_CAND - 1:0] sv2v_cast_1C18A_signed;
		input reg signed [N_CAND - 1:0] inp;
		sv2v_cast_1C18A_signed = inp;
	endfunction
	wire [N_CAND - 1:0] w_pick_oh = sv2v_cast_1C18A_signed(1) << w_pick;
	wire w_last = w_h_rpt | ((w_rem & ~w_pick_oh) == {N_CAND {1'sb0}});
	wire w_out_load = ~r_out_valid | monbus_ready;
	wire w_emit = w_q_rd_valid & w_out_load;
	assign w_q_rd_ready = w_emit & w_last;
	reg [63:0] w_pick_data;
	always @(*) begin
		if (_sv2v_0)
			;
		w_pick_data = 1'sb0;
		begin : sv2v_autoblock_7
			reg signed [31:0] i;
			for (i = 0; i < N_CAND; i = i + 1)
				if (w_pick == sv2v_cast_83959_signed(i)) begin : sv2v_autoblock_8
					reg signed [31:0] b;
					for (b = 0; b < 64; b = b + 1)
						if (b < f_w(i))
							w_pick_data[b] = w_h_pay[f_off(i) + b];
				end
		end
	end
	wire [127:0] w_pkt;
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
	assign w_pkt = (w_h_rpt ? ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeError, PROTOCOL, DROP_CODE, 9'd0, UNIT_ID, AGENT_ID, sv2v_cast_64(w_h_cnt)) : ocelus_common_pkg_create_monitor_packet(EV_PTYPE[4 * w_pick+:4], PROTOCOL, EV_CODE[8 * w_pick+:8], 9'd0, UNIT_ID, AGENT_ID, w_pick_data));
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_done <= 1'sb0;
			r_out_valid <= 1'b0;
		end
		else if (w_emit) begin
			r_done <= (w_last ? {N_CAND {1'sb0}} : r_done | w_pick_oh);
			r_out_valid <= 1'b1;
		end
		else if (monbus_ready)
			r_out_valid <= 1'b0;
	always @(posedge clk)
		if (w_emit) begin
			r_out_pkt <= w_pkt;
			r_out_ts <= w_h_ts;
		end
	assign drained = ~w_q_rd_valid & ~r_out_valid;
	assign monbus_valid = r_out_valid;
	assign monbus_packet = r_out_pkt;
	assign monbus_timestamp = r_out_ts;
	wire unused_q;
	assign unused_q = &{1'b0, w_q_count};
	initial _sv2v_0 = 0;
endmodule
module l1_monlite (
	clk,
	rst_n,
	tap_ctrl_state,
	tap_hit_set,
	tap_hit_way,
	tap_hit_state_before,
	tap_req_we,
	tap_hit_again,
	tap_miss_set,
	tap_miss_class,
	tap_snoop_fire,
	tap_snoop_type,
	tap_snoop_hit,
	tap_snoop_resp,
	tap_victim_load,
	tap_victim_addr,
	tap_victim_way,
	tap_victim_state,
	tap_tag_wr_en,
	tap_tag_wr_set,
	tap_tag_wr_way,
	tap_tag_wr_new_state,
	tap_state_old,
	tap_fill_addr,
	tap_drain_done,
	i_mon_time,
	monbus_valid,
	monbus_ready,
	monbus_packet,
	monbus_timestamp,
	dropped_count
);
	reg _sv2v_0;
	localparam signed [31:0] l1_pkg_AMBER_ADDR_WIDTH = 32;
	parameter signed [31:0] ADDR_WIDTH = l1_pkg_AMBER_ADDR_WIDTH;
	localparam signed [31:0] l1_pkg_AMBER_SETS = 128;
	parameter signed [31:0] SETS = l1_pkg_AMBER_SETS;
	localparam signed [31:0] l1_pkg_AMBER_WAYS = 4;
	parameter signed [31:0] WAYS = l1_pkg_AMBER_WAYS;
	localparam signed [31:0] l1_pkg_AMBER_LINE_BYTES = 64;
	parameter signed [31:0] LINE_BYTES = l1_pkg_AMBER_LINE_BYTES;
	localparam signed [31:0] l1_pkg_AMBER_BUS_WIDTH = 64;
	parameter signed [31:0] BUS_WIDTH = l1_pkg_AMBER_BUS_WIDTH;
	parameter [15:0] AGENT_ID = 16'h00a0;
	parameter [7:0] UNIT_ID = 8'h01;
	parameter [7:0] DROP_CODE = 8'h09;
	parameter [0:0] USE_MONITOR = 1'b1;
	parameter signed [31:0] OUT_DEPTH = 4;
	parameter [0:0] GROUP_QUEUE = 1'b0;
	parameter signed [31:0] GROUP_DEPTH = 32;
	localparam signed [31:0] SET_INDEX_WIDTH = $clog2(SETS);
	localparam signed [31:0] LINE_OFFSET_WIDTH = $clog2(LINE_BYTES);
	localparam signed [31:0] TAG_WIDTH = (ADDR_WIDTH - SET_INDEX_WIDTH) - LINE_OFFSET_WIDTH;
	localparam signed [31:0] LINE_ADDR_WIDTH = TAG_WIDTH + SET_INDEX_WIDTH;
	localparam signed [31:0] WAY_INDEX_WIDTH = (WAYS > 1 ? $clog2(WAYS) : 1);
	localparam signed [31:0] STRB_W = BUS_WIDTH / 8;
	localparam signed [31:0] FILL_BEATS = LINE_BYTES / STRB_W;
	input wire clk;
	input wire rst_n;
	input wire [3:0] tap_ctrl_state;
	input wire [SET_INDEX_WIDTH - 1:0] tap_hit_set;
	input wire [WAY_INDEX_WIDTH - 1:0] tap_hit_way;
	input wire [2:0] tap_hit_state_before;
	input wire tap_req_we;
	input wire tap_hit_again;
	input wire [SET_INDEX_WIDTH - 1:0] tap_miss_set;
	input wire [1:0] tap_miss_class;
	input wire tap_snoop_fire;
	input wire [2:0] tap_snoop_type;
	input wire tap_snoop_hit;
	localparam signed [31:0] l1_pkg_AMBER_CRRESP_WIDTH = 5;
	input wire [4:0] tap_snoop_resp;
	input wire tap_victim_load;
	input wire [ADDR_WIDTH - 1:0] tap_victim_addr;
	input wire [WAY_INDEX_WIDTH - 1:0] tap_victim_way;
	input wire [2:0] tap_victim_state;
	input wire tap_tag_wr_en;
	input wire [SET_INDEX_WIDTH - 1:0] tap_tag_wr_set;
	input wire [WAY_INDEX_WIDTH - 1:0] tap_tag_wr_way;
	input wire [2:0] tap_tag_wr_new_state;
	input wire [2:0] tap_state_old;
	input wire [ADDR_WIDTH - 1:0] tap_fill_addr;
	input wire tap_drain_done;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	output wire monbus_valid;
	input wire monbus_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] monbus_packet;
	output wire [63:0] monbus_timestamp;
	output wire [7:0] dropped_count;
	initial begin
		if ((SETS & (SETS - 1)) != 0)
			$display("Error [%0t] .flat_build/prep/l1_monlite.sv:242:13 - l1_monlite.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_monlite: SETS must be a power of two");
		if (((OUT_DEPTH & (OUT_DEPTH - 1)) != 0) || (OUT_DEPTH < 2))
			$display("Error [%0t] .flat_build/prep/l1_monlite.sv:244:13 - l1_monlite.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_monlite: OUT_DEPTH must be a power of two >= 2");
		if (GROUP_QUEUE && (((LINE_ADDR_WIDTH > 43) || (SET_INDEX_WIDTH > 16)) || (WAY_INDEX_WIDTH > 4)))
			$display("Error [%0t] .flat_build/prep/l1_monlite.sv:249:13 - l1_monlite.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_monlite: GROUP_QUEUE needs line address <= 43, set <= 16, way <= 4 bits");
	end
	reg [3:0] state_q;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			state_q <= 4'h1;
		else
			state_q <= tap_ctrl_state;
	wire in_hit_rd = tap_ctrl_state == 4'h3;
	wire in_hit_wr = tap_ctrl_state == 4'h4;
	wire in_miss_victim = tap_ctrl_state == 4'h5;
	wire in_miss_fill = tap_ctrl_state == 4'h7;
	wire in_miss_drain = tap_ctrl_state == 4'h6;
	wire in_fill_write = tap_ctrl_state == 4'h8;
	wire w_hit_rd_fire = in_hit_rd && ((state_q != 4'h3) || tap_hit_again);
	wire w_hit_wr_fire = in_hit_wr && (state_q != 4'h4);
	wire w_miss_victim_entry = in_miss_victim && (state_q != 4'h5);
	wire w_fill_start_fire = in_miss_fill && (state_q != 4'h7);
	wire w_drain_start_fire = in_miss_drain && (state_q != 4'h6);
	wire w_fill_end_fire = in_fill_write && (state_q != 4'h8);
	reg r_miss_pend_q;
	wire w_miss_fire = r_miss_pend_q;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_miss_pend_q <= 1'b0;
		else
			r_miss_pend_q <= w_miss_victim_entry;
	reg [LINE_ADDR_WIDTH - 1:0] r_drain_line_q;
	reg [LINE_ADDR_WIDTH - 1:0] r_fill_line_q;
	function automatic [LINE_ADDR_WIDTH - 1:0] sv2v_cast_0A651;
		input reg [LINE_ADDR_WIDTH - 1:0] inp;
		sv2v_cast_0A651 = inp;
	endfunction
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_drain_line_q <= 1'sb0;
			r_fill_line_q <= 1'sb0;
		end
		else begin
			if (w_drain_start_fire)
				r_drain_line_q <= sv2v_cast_0A651(tap_victim_addr >> LINE_OFFSET_WIDTH);
			if (w_fill_start_fire)
				r_fill_line_q <= sv2v_cast_0A651(tap_fill_addr >> LINE_OFFSET_WIDTH);
		end
	wire w_trans_fire = tap_tag_wr_en && (tap_ctrl_state != 4'h1);
	reg [3:0] w_trans_cause;
	always @(*) begin
		if (_sv2v_0)
			;
		(* full_case, parallel_case *)
		case (tap_ctrl_state)
			4'h4: w_trans_cause = 4'd1;
			4'h8: w_trans_cause = 4'd2;
			4'ha: w_trans_cause = 4'd4;
			default: w_trans_cause = 4'd7;
		endcase
	end
	reg [3:0] c_ptype [0:9];
	reg [7:0] c_code [0:9];
	reg [639:0] c_data;
	reg c_fire [0:9];
	localparam signed [31:0] N_CAND = 10;
	localparam [3:0] ocelus_common_pkg_PktTypePerf = 4'h4;
	localparam [39:0] CLASS_PTYPE = {N_CAND {ocelus_common_pkg_PktTypePerf}};
	localparam [79:0] CLASS_CODE = 80'h04080607050100000203;
	wire [2:0] w_hit_state_after = (tap_req_we ? 3'b011 : tap_hit_state_before);
	function automatic [63:0] sv2v_cast_64;
		input reg [63:0] inp;
		sv2v_cast_64 = inp;
	endfunction
	wire [63:0] w_hit_data = (((sv2v_cast_64(tap_hit_set) | (sv2v_cast_64(tap_hit_way) << 16)) | (sv2v_cast_64(tap_hit_state_before) << 20)) | (sv2v_cast_64(w_hit_state_after) << 23)) | (sv2v_cast_64(tap_req_we) << 26);
	function automatic [SET_INDEX_WIDTH - 1:0] sv2v_cast_CC260;
		input reg [SET_INDEX_WIDTH - 1:0] inp;
		sv2v_cast_CC260 = inp;
	endfunction
	wire [SET_INDEX_WIDTH - 1:0] w_victim_set = sv2v_cast_CC260(tap_victim_addr >> LINE_OFFSET_WIDTH);
	wire [63:0] w_miss_data = ((sv2v_cast_64(tap_miss_set) | (sv2v_cast_64(tap_victim_way) << 16)) | (sv2v_cast_64(tap_miss_class) << 20)) | (sv2v_cast_64(tap_req_we) << 22);
	wire [63:0] w_snoop_data = (sv2v_cast_64(tap_snoop_type) | (sv2v_cast_64(tap_snoop_hit) << 3)) | (sv2v_cast_64(tap_snoop_resp) << 4);
	wire [63:0] w_evict_data = ((sv2v_cast_64(w_victim_set) | (sv2v_cast_64(tap_victim_way) << 16)) | (sv2v_cast_64(tap_victim_state == 3'b011) << 20)) | (sv2v_cast_64(tap_victim_addr >> LINE_OFFSET_WIDTH) << 21);
	wire [63:0] w_trans_data = (((sv2v_cast_64(tap_tag_wr_set) | (sv2v_cast_64(tap_tag_wr_way) << 16)) | (sv2v_cast_64(tap_state_old) << 20)) | (sv2v_cast_64(tap_tag_wr_new_state) << 23)) | (sv2v_cast_64(w_trans_cause) << 26);
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_1
			reg signed [31:0] i;
			for (i = 0; i < N_CAND; i = i + 1)
				begin
					c_ptype[i] = CLASS_PTYPE[4 * i+:4];
					c_code[i] = CLASS_CODE[8 * i+:8];
					c_data[(9 - i) * 64+:64] = 1'sb0;
					c_fire[i] = 1'b0;
				end
		end
		c_data[576+:64] = w_evict_data;
		c_fire[0] = tap_victim_load;
		c_data[512+:64] = w_snoop_data;
		c_fire[1] = tap_snoop_fire;
		c_data[448+:64] = w_hit_data;
		c_fire[2] = w_hit_rd_fire;
		c_data[384+:64] = w_hit_data;
		c_fire[3] = w_hit_wr_fire;
		c_data[320+:64] = w_miss_data;
		c_fire[4] = w_miss_fire;
		c_data[256+:64] = sv2v_cast_64(sv2v_cast_0A651(tap_fill_addr >> LINE_OFFSET_WIDTH));
		c_fire[5] = w_fill_start_fire;
		c_data[192+:64] = sv2v_cast_64(sv2v_cast_0A651(tap_victim_addr >> LINE_OFFSET_WIDTH));
		c_fire[6] = w_drain_start_fire;
		c_data[128+:64] = sv2v_cast_64(r_fill_line_q);
		c_fire[7] = w_fill_end_fire;
		c_data[64+:64] = sv2v_cast_64(r_drain_line_q);
		c_fire[8] = tap_drain_done;
		c_data[0+:64] = w_trans_data;
		c_fire[9] = w_trans_fire;
	end
	function automatic [3:0] sv2v_cast_4;
		input reg [3:0] inp;
		sv2v_cast_4 = inp;
	endfunction
	wire [3:0] w_fire_n = ((((((((sv2v_cast_4(c_fire[0]) + sv2v_cast_4(c_fire[1])) + sv2v_cast_4(c_fire[2])) + sv2v_cast_4(c_fire[3])) + sv2v_cast_4(c_fire[4])) + sv2v_cast_4(c_fire[5])) + sv2v_cast_4(c_fire[6])) + sv2v_cast_4(c_fire[7])) + sv2v_cast_4(c_fire[8])) + sv2v_cast_4(c_fire[9]);
	function automatic signed [7:0] sv2v_cast_8_signed;
		input reg signed [7:0] inp;
		sv2v_cast_8_signed = inp;
	endfunction
	localparam [79:0] GQ_EV_W = {8'd30, sv2v_cast_8_signed(LINE_ADDR_WIDTH), sv2v_cast_8_signed(LINE_ADDR_WIDTH), sv2v_cast_8_signed(LINE_ADDR_WIDTH), sv2v_cast_8_signed(LINE_ADDR_WIDTH), 24'h171b1b, sv2v_cast_8_signed(9), sv2v_cast_8_signed(21 + LINE_ADDR_WIDTH)};
	wire [3:0] w_gq_lost;
	wire w_gq_drained;
	wire w_gq_valid;
	wire [127:0] w_gq_packet;
	wire [63:0] w_gq_timestamp;
	wire w_gq_ready;
	wire w_gq_rpt;
	wire [7:0] w_gq_rpt_count;
	localparam signed [31:0] QW = ocelus_common_pkg_MONBUS_PKT_WIDTH + ocelus_common_pkg_MONBUS_TS_WIDTH;
	localparam signed [31:0] OQW = (OUT_DEPTH > 1 ? $clog2(OUT_DEPTH) : 1);
	reg r_pend_q;
	reg [127:0] r_pend_pkt;
	reg [63:0] r_pend_ts;
	wire [QW - 1:0] fifo_wdata;
	wire fifo_wr_valid;
	wire fifo_wr_ready;
	wire [QW - 1:0] fifo_rdata;
	wire fifo_rd_valid;
	wire fifo_rd_ready;
	wire [$clog2(OUT_DEPTH):0] fifo_count;
	gaxi_fifo_sync #(
		.DATA_WIDTH(QW),
		.DEPTH(OUT_DEPTH)
	) u_out_q(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(fifo_wr_valid),
		.wr_ready(fifo_wr_ready),
		.wr_data(fifo_wdata),
		.rd_ready(fifo_rd_ready),
		.count(fifo_count),
		.rd_valid(fifo_rd_valid),
		.rd_data(fifo_rdata)
	);
	reg [3:0] w_p1_idx;
	reg [3:0] w_p2_idx;
	reg w_fire1;
	reg w_fire2;
	function automatic signed [3:0] sv2v_cast_4_signed;
		input reg signed [3:0] inp;
		sv2v_cast_4_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_p1_idx = 4'd0;
		w_fire1 = 1'b0;
		w_p2_idx = 4'd0;
		w_fire2 = 1'b0;
		begin : sv2v_autoblock_2
			reg signed [31:0] i;
			for (i = 9; i >= 0; i = i - 1)
				if (c_fire[i]) begin
					w_p2_idx = w_p1_idx;
					w_fire2 = w_fire1;
					w_p1_idx = sv2v_cast_4_signed(i);
					w_fire1 = 1'b1;
				end
		end
	end
	reg [OQW:0] r_eff_q;
	wire [OQW:0] w_eff_cnt = r_eff_q;
	wire w_q_empty = w_eff_cnt == {(OQW >= 0 ? OQW + 1 : 1 - OQW) {1'sb0}};
	function automatic [((OQW + 0) >= 0 ? OQW + 1 : 1 - (OQW + 0)) - 1:0] sv2v_cast_B7197;
		input reg [((OQW + 0) >= 0 ? OQW + 1 : 1 - (OQW + 0)) - 1:0] inp;
		sv2v_cast_B7197 = inp;
	endfunction
	function automatic signed [((OQW + 0) >= 0 ? OQW + 1 : 1 - (OQW + 0)) - 1:0] sv2v_cast_B7197_signed;
		input reg signed [((OQW + 0) >= 0 ? OQW + 1 : 1 - (OQW + 0)) - 1:0] inp;
		sv2v_cast_B7197_signed = inp;
	endfunction
	wire w_room1 = (w_eff_cnt + sv2v_cast_B7197(r_pend_q)) <= sv2v_cast_B7197_signed(OUT_DEPTH - 1);
	wire w_room2 = w_eff_cnt <= sv2v_cast_B7197_signed(OUT_DEPTH - 2);
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_eff_q <= 1'sb0;
		else
			r_eff_q <= (r_eff_q + sv2v_cast_B7197(fifo_wr_valid)) - sv2v_cast_B7197(fifo_rd_valid && fifo_rd_ready);
	wire w_take1 = w_fire1 && w_room1;
	wire w_take2 = (w_fire2 && w_room2) && !r_pend_q;
	wire [3:0] w_lost = (GROUP_QUEUE ? w_gq_lost : (w_fire_n - sv2v_cast_4(w_take1)) - sv2v_cast_4(w_take2));
	reg [7:0] r_dropped;
	function automatic [8:0] sv2v_cast_9;
		input reg [8:0] inp;
		sv2v_cast_9 = inp;
	endfunction
	wire [8:0] w_drop_sum = sv2v_cast_9(r_dropped) + sv2v_cast_9(w_lost);
	wire w_drop_rpt = ((((r_dropped != 8'd0) && (w_lost == 4'd0)) && !w_fire1) && (GROUP_QUEUE ? w_gq_drained : w_q_empty)) && !(!rst_n);
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_dropped <= 8'd0;
		else if (w_drop_rpt)
			r_dropped <= 8'd0;
		else
			r_dropped <= (w_drop_sum[8] ? 8'hff : w_drop_sum[7:0]);
	wire [127:0] w_slot1_pkt;
	wire [127:0] w_slot2_pkt;
	wire [63:0] w_slot1_ts;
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
	assign w_slot1_pkt = (w_fire1 ? ocelus_common_pkg_create_monitor_packet(c_ptype[w_p1_idx], 4'h4, c_code[w_p1_idx], 9'd0, UNIT_ID, AGENT_ID, c_data[(9 - w_p1_idx) * 64+:64]) : ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeError, 4'h4, DROP_CODE, 9'd0, UNIT_ID, AGENT_ID, sv2v_cast_64(r_dropped)));
	assign w_slot1_ts = i_mon_time;
	assign w_slot2_pkt = ocelus_common_pkg_create_monitor_packet(c_ptype[w_p2_idx], 4'h4, c_code[w_p2_idx], 9'd0, UNIT_ID, AGENT_ID, c_data[(9 - w_p2_idx) * 64+:64]);
	assign fifo_wr_valid = (r_pend_q || w_take1) || w_drop_rpt;
	assign fifo_wdata = (r_pend_q ? {r_pend_ts, r_pend_pkt} : (w_take1 ? {w_slot1_ts, w_slot1_pkt} : {i_mon_time, w_slot1_pkt}));
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_pend_q <= 1'b0;
			r_pend_pkt <= 1'sb0;
			r_pend_ts <= 1'sb0;
		end
		else if (w_take2) begin
			r_pend_q <= 1'b1;
			r_pend_pkt <= w_slot2_pkt;
			r_pend_ts <= i_mon_time;
		end
		else if (r_pend_q && w_take1) begin
			r_pend_q <= 1'b1;
			r_pend_pkt <= w_slot1_pkt;
			r_pend_ts <= w_slot1_ts;
		end
		else
			r_pend_q <= 1'b0;
	wire unused_taps;
	assign unused_taps = &{1'b0, tap_ctrl_state, tap_hit_set, tap_hit_way, tap_hit_state_before, tap_req_we, tap_miss_set, tap_miss_class, tap_snoop_fire, tap_snoop_type, tap_snoop_hit, tap_snoop_resp, tap_victim_load, tap_victim_addr, tap_victim_way, tap_victim_state, tap_tag_wr_en, tap_tag_wr_set, tap_tag_wr_way, tap_tag_wr_new_state, tap_state_old, tap_fill_addr, tap_drain_done, i_mon_time, clk};
	wire unused_fifo;
	assign unused_fifo = &{1'b0, fifo_wr_ready, fifo_count};
	assign w_gq_rpt = w_drop_rpt;
	assign w_gq_rpt_count = r_dropped;
	generate
		if (GROUP_QUEUE) begin : gen_group_queue
			reg [9:0] w_gq_fire;
			always @(*) begin
				if (_sv2v_0)
					;
				begin : sv2v_autoblock_3
					reg signed [31:0] i;
					for (i = 0; i < N_CAND; i = i + 1)
						w_gq_fire[i] = c_fire[i];
				end
			end
			l1_mon_group_queue #(
				.N_CAND(N_CAND),
				.EV_W(GQ_EV_W),
				.EV_PTYPE(CLASS_PTYPE),
				.EV_CODE(CLASS_CODE),
				.DEPTH(GROUP_DEPTH),
				.AGENT_ID(AGENT_ID),
				.UNIT_ID(UNIT_ID),
				.DROP_CODE(DROP_CODE),
				.PROTOCOL(4'h4)
			) u_grp(
				.clk(clk),
				.rst_n(rst_n),
				.ev_fire(w_gq_fire),
				.ev_data(c_data),
				.i_mon_time(i_mon_time),
				.rpt_push(w_gq_rpt),
				.rpt_count(w_gq_rpt_count),
				.lost_n(w_gq_lost),
				.drained(w_gq_drained),
				.monbus_valid(w_gq_valid),
				.monbus_ready(w_gq_ready),
				.monbus_packet(w_gq_packet),
				.monbus_timestamp(w_gq_timestamp)
			);
		end
		else begin : gen_two_intake
			assign w_gq_lost = 4'd0;
			assign w_gq_drained = 1'b0;
			assign w_gq_valid = 1'b0;
			assign w_gq_packet = 1'sb0;
			assign w_gq_timestamp = 1'sb0;
		end
	endgenerate
	wire unused_gq;
	assign unused_gq = &{1'b0, w_gq_rpt, w_gq_rpt_count, w_gq_ready};
	generate
		if (USE_MONITOR) begin : gen_monitor
			assign monbus_valid = (GROUP_QUEUE ? w_gq_valid : fifo_rd_valid);
			assign monbus_packet = (GROUP_QUEUE ? w_gq_packet : fifo_rdata[127:0]);
			assign monbus_timestamp = (GROUP_QUEUE ? w_gq_timestamp : fifo_rdata[QW - 1:ocelus_common_pkg_MONBUS_PKT_WIDTH]);
			assign fifo_rd_ready = (GROUP_QUEUE ? 1'b0 : monbus_ready);
			assign w_gq_ready = monbus_ready;
			assign dropped_count = r_dropped;
		end
		else begin : gen_no_monitor
			assign monbus_valid = 1'b0;
			assign monbus_packet = 1'sb0;
			assign monbus_timestamp = 1'sb0;
			assign fifo_rd_ready = 1'b0;
			assign w_gq_ready = 1'b0;
			assign dropped_count = 8'd0;
		end
	endgenerate
	reg f_past = 1'b0;
	reg f_live = 1'b0;
	reg f_rpt = 1'b0;
	reg [8:0] f_sum = 9'd0;
	reg [7:0] f_prev = 8'd0;
	always @(posedge clk) begin
		f_past <= 1'b1;
		f_live <= rst_n;
		f_rpt <= w_drop_rpt;
		f_sum <= sv2v_cast_9(r_dropped) + sv2v_cast_9(w_lost);
		f_prev <= r_dropped;
	end
	wire f_chk = ((f_past && f_live) && rst_n) && !f_rpt;
	always @(*) begin
		if (_sv2v_0)
			;
		if (f_chk) begin : ap_drop_sat
			assert (r_dropped == (f_sum[8] ? 8'hff : f_sum[7:0])) ;
		end
		begin : cp_drop_carry
			cover ((f_chk && f_sum[8]) && (f_prev <= 8'hfd));
		end
	end
	initial _sv2v_0 = 0;
endmodule

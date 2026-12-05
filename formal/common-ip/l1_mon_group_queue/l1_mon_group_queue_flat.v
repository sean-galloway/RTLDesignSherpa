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
	reg f_past = 1'b0;
	reg [7:0] f_t = 8'd0;
	reg [7:0] f_in = 8'd0;
	reg [7:0] f_out = 8'd0;
	reg [7:0] f_occ = 8'd0;
	reg f_armed = 1'b0;
	reg [7:0] f_need = 8'd0;
	reg [63:0] f_data = 64'd0;
	(* anyconst *) wire [7:0] f_tc;
	(* anyconst *) wire [IW - 1:0] f_cls;
	wire f_acc = (rst_n && w_any) && w_q_wr_ready;
	wire f_obeat = ((rst_n && monbus_valid) && monbus_ready) && (monbus_packet[127:124] != ocelus_common_pkg_PktTypeError);
	reg [3:0] f_below;
	always @(*) begin
		if (_sv2v_0)
			;
		f_below = 4'd0;
		begin : sv2v_autoblock_9
			reg signed [31:0] i;
			for (i = 0; i < N_CAND; i = i + 1)
				if (sv2v_cast_83959_signed(i) < f_cls)
					f_below = f_below + sv2v_cast_4(ev_fire[i]);
		end
	end
	function automatic [7:0] sv2v_cast_8;
		input reg [7:0] inp;
		sv2v_cast_8 = inp;
	endfunction
	always @(posedge clk) begin
		f_past <= 1'b1;
		f_t <= f_t + 8'd1;
		if (f_acc)
			f_in <= f_in + sv2v_cast_8(w_fire_n);
		if (f_obeat)
			f_out <= f_out + 8'd1;
		if (rst_n)
			f_occ <= (f_occ + sv2v_cast_8(w_q_wr_valid && w_q_wr_ready)) - sv2v_cast_8(w_q_rd_valid && w_q_rd_ready);
		if ((f_acc && (f_t == f_tc)) && ev_fire[f_cls]) begin
			f_armed <= 1'b1;
			f_need <= f_in + sv2v_cast_8(f_below);
			f_data <= ev_data[((N_CAND - 1) - f_cls) * 64+:64];
		end
	end
	always @(*) begin
		if (_sv2v_0)
			;
		assume (f_cls < sv2v_cast_83959_signed(N_CAND)) ;
		assume (rst_n == f_past) ;
		assume (i_mon_time == sv2v_cast_64(f_t)) ;
		begin : sv2v_autoblock_10
			reg signed [31:0] i;
			for (i = 0; i < N_CAND; i = i + 1)
				begin : sv2v_autoblock_11
					reg signed [31:0] b;
					for (b = 0; b < 64; b = b + 1)
						if (b >= f_w(i))
							assume (!ev_data[(((N_CAND - 1) - i) * 64) + b]) ;
				end
		end
		if (rpt_push)
			assume (!w_any && drained) ;
	end
	function automatic signed [7:0] sv2v_cast_8_signed;
		input reg signed [7:0] inp;
		sv2v_cast_8_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		if (f_past && rst_n) begin
			if ((f_armed && f_obeat) && (f_out == f_need)) begin : ap_tagged
				assert ((monbus_packet == ocelus_common_pkg_create_monitor_packet(EV_PTYPE[4 * f_cls+:4], PROTOCOL, EV_CODE[8 * f_cls+:8], 9'd0, UNIT_ID, AGENT_ID, f_data)) && (monbus_timestamp == sv2v_cast_64(f_tc))) ;
			end
			begin : ap_no_invent
				assert (f_out <= f_in) ;
			end
			if (drained) begin : ap_drained
				assert (f_out == f_in) ;
			end
			begin : ap_loss_full
				assert ((lost_n == (w_any && !w_q_wr_ready ? w_fire_n : 4'd0)) && (w_q_wr_ready == (f_occ < sv2v_cast_8_signed(DEPTH)))) ;
			end
		end
	end
	reg f_hold = 1'b0;
	reg [127:0] f_hold_pkt;
	always @(posedge clk) begin
		f_hold <= (rst_n && monbus_valid) && !monbus_ready;
		f_hold_pkt <= monbus_packet;
	end
	always @(*) begin
		if (_sv2v_0)
			;
		if ((f_past && rst_n) && f_hold) begin : ap_out_hold
			assert (monbus_valid && (monbus_packet == f_hold_pkt)) ;
		end
	end
	always @(*) begin
		if (_sv2v_0)
			;
		if (f_past && rst_n) begin
			begin : cp_tagged_last
				cover ((((f_armed && f_obeat) && (f_out == f_need)) && (f_cls == sv2v_cast_83959_signed(N_CAND - 1))) && (f_need >= 8'd2));
			end
			begin : cp_loss
				cover (lost_n != 4'd0);
			end
			begin : cp_report
				cover ((monbus_valid && monbus_ready) && (monbus_packet[127:124] == ocelus_common_pkg_PktTypeError));
			end
		end
	end
	initial _sv2v_0 = 0;
endmodule

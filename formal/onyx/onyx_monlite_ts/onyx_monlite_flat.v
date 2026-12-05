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
module onyx_monlite (
	clk,
	rst_n,
	evt_grant_i,
	evt_grant_port_i,
	evt_grant_slot_i,
	evt_grant_addr_i,
	evt_grant_cls_i,
	evt_ac_i,
	evt_gather_i,
	evt_gather_slot_i,
	evt_gather_dt_i,
	evt_gather_pd_i,
	evt_mem_ar_i,
	evt_mem_ar_slot_i,
	evt_read_wasted_i,
	evt_absorb_i,
	evt_absorb_slot_i,
	evt_wb_i,
	evt_wb_port_i,
	evt_wb_addr_i,
	evt_lock_wait_i,
	evt_lock_wait_addr_i,
	cfg_mon_enable,
	cfg_perf_enable,
	cfg_error_enable,
	cfg_pkt_mask,
	cfg_perf_mask,
	cfg_error_mask,
	cfg_port_mask,
	cfg_addr_win_enable,
	cfg_addr_win_low,
	cfg_addr_win_high,
	i_mon_time,
	monbus_valid,
	monbus_ready,
	monbus_packet,
	monbus_timestamp,
	dropped_count
);
	reg _sv2v_0;
	parameter signed [31:0] N_PORTS = 2;
	parameter signed [31:0] SLOTS = 18;
	parameter signed [31:0] ADDR_WIDTH = 32;
	localparam [15:0] onyx_pkg_ONYX_AGENT_ID = 16'h00a3;
	parameter [15:0] AGENT_ID = onyx_pkg_ONYX_AGENT_ID;
	localparam [7:0] onyx_pkg_ONYX_UNIT_ID = 8'h01;
	parameter [7:0] UNIT_ID = onyx_pkg_ONYX_UNIT_ID;
	parameter [7:0] DROP_CODE = 8'h09;
	parameter [0:0] USE_MONITOR = 1'b1;
	parameter signed [31:0] OUT_DEPTH = 16;
	parameter signed [31:0] HOLD_DEPTH = 32;
	localparam signed [31:0] SLOT_W = (SLOTS > 1 ? $clog2(SLOTS) : 1);
	localparam signed [31:0] PORT_W = (N_PORTS > 1 ? $clog2(N_PORTS) : 1);
	localparam signed [31:0] N_REQ = N_PORTS + 1;
	localparam signed [31:0] RQ_W = $clog2(N_REQ);
	input wire clk;
	input wire rst_n;
	input wire evt_grant_i;
	input wire [RQ_W - 1:0] evt_grant_port_i;
	input wire [SLOT_W - 1:0] evt_grant_slot_i;
	input wire [ADDR_WIDTH - 1:0] evt_grant_addr_i;
	input wire [2:0] evt_grant_cls_i;
	input wire [N_PORTS - 1:0] evt_ac_i;
	input wire [N_PORTS - 1:0] evt_gather_i;
	input wire [(N_PORTS * SLOT_W) - 1:0] evt_gather_slot_i;
	input wire [N_PORTS - 1:0] evt_gather_dt_i;
	input wire [N_PORTS - 1:0] evt_gather_pd_i;
	input wire evt_mem_ar_i;
	input wire [SLOT_W - 1:0] evt_mem_ar_slot_i;
	input wire [N_PORTS - 1:0] evt_read_wasted_i;
	input wire evt_absorb_i;
	input wire [SLOT_W - 1:0] evt_absorb_slot_i;
	input wire evt_wb_i;
	input wire [RQ_W - 1:0] evt_wb_port_i;
	input wire [ADDR_WIDTH - 1:0] evt_wb_addr_i;
	input wire [N_REQ - 1:0] evt_lock_wait_i;
	input wire [(N_REQ * ADDR_WIDTH) - 1:0] evt_lock_wait_addr_i;
	input wire cfg_mon_enable;
	input wire cfg_perf_enable;
	input wire cfg_error_enable;
	input wire [15:0] cfg_pkt_mask;
	input wire [15:0] cfg_perf_mask;
	input wire [15:0] cfg_error_mask;
	input wire [N_REQ - 1:0] cfg_port_mask;
	input wire cfg_addr_win_enable;
	input wire [ADDR_WIDTH - 1:0] cfg_addr_win_low;
	input wire [ADDR_WIDTH - 1:0] cfg_addr_win_high;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	output wire monbus_valid;
	input wire monbus_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] monbus_packet;
	output wire [63:0] monbus_timestamp;
	output wire [7:0] dropped_count;
	localparam signed [31:0] N_CL = (3 * N_PORTS) + 5;
	localparam signed [31:0] CL_MEM = 2 * N_PORTS;
	localparam signed [31:0] CL_TXN = CL_MEM + 1;
	localparam signed [31:0] CL_ABS = CL_MEM + 2;
	localparam signed [31:0] CL_WB = CL_MEM + 3;
	localparam signed [31:0] CL_LW = CL_MEM + 4;
	localparam signed [31:0] CL_W = $clog2(N_CL);
	localparam signed [31:0] LOST_W = $clog2((2 * N_CL) + 1);
	localparam signed [31:0] TS_AGE_BOUND = (HOLD_DEPTH * N_CL) + 1;
	localparam signed [31:0] TS_LO_W = $clog2(TS_AGE_BOUND + 2);
	localparam signed [31:0] TS_HI_W = ocelus_common_pkg_MONBUS_TS_WIDTH - TS_LO_W;
	reg r_ev_grant;
	reg [RQ_W - 1:0] r_ev_grant_port;
	reg [SLOT_W - 1:0] r_ev_grant_slot;
	reg [ADDR_WIDTH - 1:0] r_ev_grant_addr;
	reg [2:0] r_ev_grant_cls;
	reg [N_PORTS - 1:0] r_ev_ac;
	reg [N_PORTS - 1:0] r_ev_gather;
	reg [(N_PORTS * SLOT_W) - 1:0] r_ev_gather_slot;
	reg [N_PORTS - 1:0] r_ev_gather_dt;
	reg [N_PORTS - 1:0] r_ev_gather_pd;
	reg r_ev_mem_ar;
	reg [SLOT_W - 1:0] r_ev_mem_ar_slot;
	reg [N_PORTS - 1:0] r_ev_read_wasted;
	reg r_ev_absorb;
	reg [SLOT_W - 1:0] r_ev_absorb_slot;
	reg r_ev_wb;
	reg [RQ_W - 1:0] r_ev_wb_port;
	reg [ADDR_WIDTH - 1:0] r_ev_wb_addr;
	reg [N_REQ - 1:0] r_ev_lock_wait;
	reg [(N_REQ * ADDR_WIDTH) - 1:0] r_ev_lock_wait_addr;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_ev_grant <= 1'sb0;
			r_ev_ac <= 1'sb0;
			r_ev_gather <= 1'sb0;
			r_ev_mem_ar <= 1'sb0;
			r_ev_read_wasted <= 1'sb0;
			r_ev_absorb <= 1'sb0;
			r_ev_wb <= 1'sb0;
			r_ev_lock_wait <= 1'sb0;
		end
		else begin
			r_ev_grant <= evt_grant_i;
			r_ev_ac <= evt_ac_i;
			r_ev_gather <= evt_gather_i;
			r_ev_mem_ar <= evt_mem_ar_i;
			r_ev_read_wasted <= evt_read_wasted_i;
			r_ev_absorb <= evt_absorb_i;
			r_ev_wb <= evt_wb_i;
			r_ev_lock_wait <= evt_lock_wait_i;
		end
	reg [TS_LO_W - 1:0] r_ev_time_lo;
	always @(posedge clk) begin
		r_ev_time_lo <= i_mon_time[TS_LO_W - 1:0];
		r_ev_grant_port <= evt_grant_port_i;
		r_ev_grant_slot <= evt_grant_slot_i;
		r_ev_grant_addr <= evt_grant_addr_i;
		r_ev_grant_cls <= evt_grant_cls_i;
		r_ev_gather_slot <= evt_gather_slot_i;
		r_ev_gather_dt <= evt_gather_dt_i;
		r_ev_gather_pd <= evt_gather_pd_i;
		r_ev_mem_ar_slot <= evt_mem_ar_slot_i;
		r_ev_absorb_slot <= evt_absorb_slot_i;
		r_ev_wb_port <= evt_wb_port_i;
		r_ev_wb_addr <= evt_wb_addr_i;
		r_ev_lock_wait_addr <= evt_lock_wait_addr_i;
	end
	initial begin
		if (((OUT_DEPTH & (OUT_DEPTH - 1)) != 0) || (OUT_DEPTH < 2))
			$display("Error [%0t] .flat_build/prep/onyx_monlite.sv:317:13 - onyx_monlite.<unnamed_block>.<unnamed_block>\n msg: ", $time, "onyx_monlite: OUT_DEPTH must be a power of two >= 2");
		if (((HOLD_DEPTH & (HOLD_DEPTH - 1)) != 0) || (HOLD_DEPTH < 2))
			$display("Error [%0t] .flat_build/prep/onyx_monlite.sv:319:13 - onyx_monlite.<unnamed_block>.<unnamed_block>\n msg: ", $time, "onyx_monlite: HOLD_DEPTH must be a power of two >= 2");
		if (RQ_W > 5)
			$display("Error [%0t] .flat_build/prep/onyx_monlite.sv:324:13 - onyx_monlite.<unnamed_block>.<unnamed_block>\n msg: ", $time, "onyx_monlite: N_PORTS + 1 requesters must fit 5 bits (RQ_W <= 5)");
		if (SLOT_W > 8)
			$display("Error [%0t] .flat_build/prep/onyx_monlite.sv:326:13 - onyx_monlite.<unnamed_block>.<unnamed_block>\n msg: ", $time, "onyx_monlite: SLOTS must fit 8 bits (SLOT_W <= 8)");
		if (LOST_W > 8)
			$display("Error [%0t] .flat_build/prep/onyx_monlite.sv:328:13 - onyx_monlite.<unnamed_block>.<unnamed_block>\n msg: ", $time, "onyx_monlite: 2 * N_CL losses a cycle must fit the 9-bit drop sum");
	end
	reg [63:0] r_grant_cyc [0:SLOTS - 1];
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin : sv2v_autoblock_1
			reg signed [31:0] s;
			for (s = 0; s < SLOTS; s = s + 1)
				r_grant_cyc[s] <= 1'sb0;
		end
		else if (r_ev_grant)
			r_grant_cyc[r_ev_grant_slot] <= i_mon_time;
	function automatic in_win;
		input reg [ADDR_WIDTH - 1:0] a;
		in_win = !cfg_addr_win_enable || ((a >= cfg_addr_win_low) && (a <= cfg_addr_win_high));
	endfunction
	wire w_grant_in_win = in_win(r_ev_grant_addr);
	reg [SLOTS - 1:0] r_slot_watch;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_slot_watch <= 1'sb0;
		else if (r_ev_grant)
			r_slot_watch[r_ev_grant_slot] <= w_grant_in_win;
	function automatic slot_watch;
		input reg [SLOT_W - 1:0] s;
		slot_watch = (r_ev_grant && (r_ev_grant_slot == s) ? w_grant_in_win : r_slot_watch[s]);
	endfunction
	reg [N_REQ - 1:0] r_lw_active;
	reg [15:0] r_lw_dur [0:N_REQ - 1];
	reg [N_REQ - 1:0] r_lw_win;
	wire [N_REQ - 1:0] w_lw_release;
	assign w_lw_release = r_lw_active & ~r_ev_lock_wait;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_lw_active <= 1'sb0;
			r_lw_win <= 1'sb0;
			begin : sv2v_autoblock_2
				reg signed [31:0] d;
				for (d = 0; d < N_REQ; d = d + 1)
					r_lw_dur[d] <= 1'sb0;
			end
		end
		else begin : sv2v_autoblock_3
			reg signed [31:0] d;
			for (d = 0; d < N_REQ; d = d + 1)
				if (r_ev_lock_wait[d]) begin
					r_lw_active[d] <= 1'b1;
					if (!r_lw_active[d]) begin
						r_lw_dur[d] <= 16'd1;
						r_lw_win[d] <= in_win(r_ev_lock_wait_addr[((N_REQ - 1) - d) * ADDR_WIDTH+:ADDR_WIDTH]);
					end
					else if (r_lw_dur[d] != 16'hffff)
						r_lw_dur[d] <= r_lw_dur[d] + 16'd1;
				end
				else
					r_lw_active[d] <= 1'b0;
		end
	function automatic signed [31:0] cls_pay_w;
		input reg signed [31:0] c;
		if (c < N_PORTS)
			cls_pay_w = SLOT_W + 18;
		else if (c < (2 * N_PORTS))
			cls_pay_w = 1;
		else if (c == CL_TXN)
			cls_pay_w = (SLOT_W + 3) + RQ_W;
		else if (c == CL_WB)
			cls_pay_w = RQ_W;
		else if (c >= CL_LW)
			cls_pay_w = 16;
		else
			cls_pay_w = SLOT_W;
	endfunction
	localparam signed [31:0] PAY_W = SLOT_W + 18;
	reg [7:0] c_code [0:N_CL - 1];
	reg [PAY_W - 1:0] c_pay [0:N_CL - 1];
	reg c_raw [0:N_CL - 1];
	reg c_port_masked [0:N_CL - 1];
	reg c_in_win [0:N_CL - 1];
	reg c_fire [0:N_CL - 1];
	localparam [3:0] ocelus_common_pkg_PktTypePerf = 4'h4;
	wire w_perf_on = (cfg_mon_enable && cfg_perf_enable) && !cfg_pkt_mask[ocelus_common_pkg_PktTypePerf];
	localparam [3:0] ocelus_common_pkg_PktTypeError = 4'h0;
	wire w_err_on = ((cfg_mon_enable && cfg_error_enable) && !cfg_pkt_mask[ocelus_common_pkg_PktTypeError]) && !cfg_error_mask[DROP_CODE[3:0]];
	function automatic [PAY_W - 1:0] sv2v_cast_800E0;
		input reg [PAY_W - 1:0] inp;
		sv2v_cast_800E0 = inp;
	endfunction
	wire [PAY_W - 1:0] w_grant_pay = (sv2v_cast_800E0(r_ev_grant_port) | (sv2v_cast_800E0(r_ev_grant_cls) << RQ_W)) | (sv2v_cast_800E0(r_ev_grant_slot) << (RQ_W + 3));
	function automatic [15:0] sv2v_cast_16;
		input reg [15:0] inp;
		sv2v_cast_16 = inp;
	endfunction
	function automatic signed [RQ_W - 1:0] sv2v_cast_6B2BA_signed;
		input reg signed [RQ_W - 1:0] inp;
		sv2v_cast_6B2BA_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_4
			reg signed [31:0] p;
			for (p = 0; p < N_PORTS; p = p + 1)
				begin
					c_code[p] = 8'h22;
					c_pay[p] = ((sv2v_cast_800E0(r_ev_gather_slot[((N_PORTS - 1) - p) * SLOT_W+:SLOT_W]) | (sv2v_cast_800E0(r_ev_gather_dt[p]) << SLOT_W)) | (sv2v_cast_800E0(r_ev_gather_pd[p]) << (SLOT_W + 1))) | (sv2v_cast_800E0(sv2v_cast_16(i_mon_time - r_grant_cyc[r_ev_gather_slot[((N_PORTS - 1) - p) * SLOT_W+:SLOT_W]])) << (SLOT_W + 2));
					c_raw[p] = r_ev_gather[p];
					c_port_masked[p] = cfg_port_mask[p];
					c_in_win[p] = slot_watch(r_ev_gather_slot[((N_PORTS - 1) - p) * SLOT_W+:SLOT_W]);
					c_code[N_PORTS + p] = 8'h24;
					c_pay[N_PORTS + p] = 1'sb0;
					c_raw[N_PORTS + p] = r_ev_read_wasted[p];
					c_port_masked[N_PORTS + p] = cfg_port_mask[p];
					c_in_win[N_PORTS + p] = slot_watch(r_ev_gather_slot[((N_PORTS - 1) - p) * SLOT_W+:SLOT_W]);
				end
		end
		c_code[CL_MEM] = 8'h23;
		c_code[CL_TXN] = 8'h20;
		c_code[CL_ABS] = 8'h25;
		c_code[CL_WB] = 8'h26;
		c_pay[CL_MEM] = sv2v_cast_800E0(r_ev_mem_ar_slot);
		c_pay[CL_TXN] = w_grant_pay;
		c_pay[CL_ABS] = sv2v_cast_800E0(r_ev_absorb_slot);
		c_pay[CL_WB] = sv2v_cast_800E0(r_ev_wb_port);
		c_raw[CL_MEM] = r_ev_mem_ar;
		c_raw[CL_TXN] = r_ev_grant;
		c_raw[CL_ABS] = r_ev_absorb;
		c_raw[CL_WB] = r_ev_wb;
		c_port_masked[CL_MEM] = 1'b0;
		c_port_masked[CL_TXN] = cfg_port_mask[r_ev_grant_port];
		c_port_masked[CL_ABS] = 1'b0;
		c_port_masked[CL_WB] = (r_ev_wb_port == sv2v_cast_6B2BA_signed(N_PORTS) ? cfg_port_mask[N_PORTS] : 1'b0);
		c_in_win[CL_MEM] = slot_watch(r_ev_mem_ar_slot);
		c_in_win[CL_TXN] = w_grant_in_win;
		c_in_win[CL_ABS] = slot_watch(r_ev_absorb_slot);
		c_in_win[CL_WB] = in_win(r_ev_wb_addr);
		begin : sv2v_autoblock_5
			reg signed [31:0] d;
			for (d = 0; d < N_REQ; d = d + 1)
				begin
					c_code[CL_LW + d] = 8'h27;
					c_pay[CL_LW + d] = sv2v_cast_800E0(r_lw_dur[d]);
					c_raw[CL_LW + d] = w_lw_release[d];
					c_port_masked[CL_LW + d] = cfg_port_mask[d];
					c_in_win[CL_LW + d] = r_lw_win[d];
				end
		end
		begin : sv2v_autoblock_6
			reg signed [31:0] c;
			for (c = 0; c < N_CL; c = c + 1)
				c_fire[c] = (((c_raw[c] && w_perf_on) && !cfg_perf_mask[c_code[c][3:0]]) && !c_port_masked[c]) && c_in_win[c];
		end
	end
	wire [N_CL - 1:0] w_hd_vld;
	wire [N_CL - 1:0] w_hd_wr_rdy;
	wire [PAY_W - 1:0] w_hd_pay [0:N_CL - 1];
	wire [TS_LO_W - 1:0] w_hd_tlo [0:N_CL - 1];
	reg [63:0] w_head_data [0:N_CL - 1];
	reg [CL_W - 1:0] r_pick_rr;
	reg w_pick_vld;
	reg [CL_W - 1:0] w_pick;
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	function automatic [CL_W - 1:0] sv2v_cast_16046;
		input reg [CL_W - 1:0] inp;
		sv2v_cast_16046 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_pick_vld = 1'b0;
		w_pick = 1'sb0;
		begin : sv2v_autoblock_7
			reg signed [31:0] k;
			for (k = N_CL - 1; k >= 0; k = k - 1)
				begin : sv2v_autoblock_8
					reg [CL_W - 1:0] rc;
					rc = sv2v_cast_16046((sv2v_cast_32(r_pick_rr) + k) % N_CL);
					if (w_hd_vld[rc]) begin
						w_pick_vld = 1'b1;
						w_pick = rc;
					end
				end
		end
	end
	wire w_take;
	wire [TS_LO_W - 1:0] w_now_lo = i_mon_time[TS_LO_W - 1:0];
	function automatic signed [TS_LO_W - 1:0] sv2v_cast_E4B61_signed;
		input reg signed [TS_LO_W - 1:0] inp;
		sv2v_cast_E4B61_signed = inp;
	endfunction
	wire [TS_LO_W - 1:0] w_now_lo_p1 = w_now_lo + sv2v_cast_E4B61_signed(1);
	reg [N_CL - 1:0] w_age_out;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_9
			reg signed [31:0] c;
			for (c = 0; c < N_CL; c = c + 1)
				w_age_out[c] = w_hd_vld[c] && (w_hd_tlo[c] == w_now_lo_p1);
		end
	end
	genvar _gv_gc_1;
	function automatic signed [CL_W - 1:0] sv2v_cast_16046_signed;
		input reg signed [CL_W - 1:0] inp;
		sv2v_cast_16046_signed = inp;
	endfunction
	generate
		for (_gv_gc_1 = 0; _gv_gc_1 < N_CL; _gv_gc_1 = _gv_gc_1 + 1) begin : g_cls
			localparam gc = _gv_gc_1;
			localparam signed [31:0] W = cls_pay_w(gc);
			wire [(TS_LO_W + W) - 1:0] w_rd;
			gaxi_fifo_sync #(
				.DATA_WIDTH(TS_LO_W + W),
				.DEPTH(HOLD_DEPTH)
			) u_hold(
				.axi_aclk(clk),
				.axi_aresetn(rst_n),
				.wr_valid(c_fire[gc]),
				.wr_ready(w_hd_wr_rdy[gc]),
				.wr_data({r_ev_time_lo, c_pay[gc][W - 1:0]}),
				.rd_ready((w_take && (w_pick == sv2v_cast_16046_signed(gc))) || w_age_out[gc]),
				.count(),
				.rd_valid(w_hd_vld[gc]),
				.rd_data(w_rd)
			);
			assign w_hd_pay[gc] = sv2v_cast_800E0(w_rd[W - 1:0]);
			assign w_hd_tlo[gc] = w_rd[(TS_LO_W + W) - 1:W];
		end
	endgenerate
	function automatic [63:0] sv2v_cast_64;
		input reg [63:0] inp;
		sv2v_cast_64 = inp;
	endfunction
	function automatic signed [63:0] sv2v_cast_64_signed;
		input reg signed [63:0] inp;
		sv2v_cast_64_signed = inp;
	endfunction
	function automatic [63:0] unpack_pay;
		input reg signed [31:0] c;
		input reg [PAY_W - 1:0] pay;
		if (c < N_PORTS)
			unpack_pay = (((sv2v_cast_64(pay[SLOT_W - 1:0]) | (sv2v_cast_64(pay[SLOT_W]) << 8)) | (sv2v_cast_64(pay[SLOT_W + 1]) << 9)) | (sv2v_cast_64_signed(c) << 12)) | (sv2v_cast_64(pay[SLOT_W + 2+:16]) << 16);
		else if (c < (2 * N_PORTS))
			unpack_pay = sv2v_cast_64_signed(c - N_PORTS) << 12;
		else if (c == CL_TXN)
			unpack_pay = (sv2v_cast_64(pay[RQ_W - 1:0]) | (sv2v_cast_64(pay[RQ_W+:3]) << 5)) | (sv2v_cast_64(pay[RQ_W + 3+:SLOT_W]) << 8);
		else if (c == CL_WB)
			unpack_pay = sv2v_cast_64(pay[RQ_W - 1:0]);
		else if (c >= CL_LW)
			unpack_pay = sv2v_cast_64_signed(c - CL_LW) | (sv2v_cast_64(pay[15:0]) << 8);
		else
			unpack_pay = sv2v_cast_64(pay[SLOT_W - 1:0]);
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_10
			reg signed [31:0] c;
			for (c = 0; c < N_CL; c = c + 1)
				w_head_data[c] = unpack_pay(c, w_hd_pay[c]);
		end
	end
	reg [LOST_W - 1:0] w_lost_in;
	reg [LOST_W - 1:0] w_lost;
	function automatic signed [LOST_W - 1:0] sv2v_cast_7AE5F_signed;
		input reg signed [LOST_W - 1:0] inp;
		sv2v_cast_7AE5F_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_lost_in = 1'sb0;
		begin : sv2v_autoblock_11
			reg signed [31:0] c;
			for (c = 0; c < N_CL; c = c + 1)
				if (c_fire[c] && !w_hd_wr_rdy[c])
					w_lost_in = w_lost_in + sv2v_cast_7AE5F_signed(1);
		end
		w_lost = w_lost_in;
		begin : sv2v_autoblock_12
			reg signed [31:0] c;
			for (c = 0; c < N_CL; c = c + 1)
				if (w_age_out[c] && !(w_take && (w_pick == sv2v_cast_16046_signed(c))))
					w_lost = w_lost + sv2v_cast_7AE5F_signed(1);
		end
	end
	reg [TS_HI_W - 1:0] r_ts_hi_prev;
	wire [TS_HI_W - 1:0] w_now_hi = i_mon_time[63:TS_LO_W];
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_ts_hi_prev <= 1'sb0;
		else if (&w_now_lo)
			r_ts_hi_prev <= w_now_hi;
	reg [N_CL - 1:0] w_hd_wrapped;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_13
			reg signed [31:0] c;
			for (c = 0; c < N_CL; c = c + 1)
				w_hd_wrapped[c] = w_hd_tlo[c] > w_now_lo;
		end
	end
	wire w_ts_prev_epoch = w_pick_vld && w_hd_wrapped[w_pick];
	wire [63:0] w_out_ts;
	assign w_out_ts = {(w_ts_prev_epoch ? r_ts_hi_prev : w_now_hi), (w_pick_vld ? w_hd_tlo[w_pick] : w_now_lo)};
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_pick_rr <= 1'sb0;
		else if (w_take)
			r_pick_rr <= sv2v_cast_16046((sv2v_cast_32(w_pick) + 1) % N_CL);
	localparam signed [31:0] QW = ocelus_common_pkg_MONBUS_PKT_WIDTH + ocelus_common_pkg_MONBUS_TS_WIDTH;
	localparam signed [31:0] OQW = (OUT_DEPTH > 1 ? $clog2(OUT_DEPTH) : 1);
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
	reg [OQW:0] r_eff_q;
	wire w_q_empty = r_eff_q == {(OQW >= 0 ? OQW + 1 : 1 - OQW) {1'sb0}};
	function automatic [((OQW + 0) >= 0 ? OQW + 1 : 1 - (OQW + 0)) - 1:0] sv2v_cast_B7197;
		input reg [((OQW + 0) >= 0 ? OQW + 1 : 1 - (OQW + 0)) - 1:0] inp;
		sv2v_cast_B7197 = inp;
	endfunction
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_eff_q <= 1'sb0;
		else
			r_eff_q <= (r_eff_q + sv2v_cast_B7197(fifo_wr_valid)) - sv2v_cast_B7197(fifo_rd_valid && fifo_rd_ready);
	assign w_take = w_pick_vld && fifo_wr_ready;
	reg [7:0] r_dropped;
	function automatic [8:0] sv2v_cast_9;
		input reg [8:0] inp;
		sv2v_cast_9 = inp;
	endfunction
	wire [8:0] w_drop_sum = sv2v_cast_9(r_dropped) + sv2v_cast_9(w_lost);
	wire w_drop_rpt = (((((w_err_on && (r_dropped != 8'd0)) && (w_lost_in == {LOST_W {1'sb0}})) && !w_pick_vld) && w_q_empty) && fifo_wr_ready) && !(!rst_n);
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_dropped <= 8'd0;
		else if (w_drop_rpt)
			r_dropped <= 8'd0;
		else
			r_dropped <= (w_drop_sum[8] ? 8'hff : w_drop_sum[7:0]);
	wire [127:0] w_out_pkt;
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
	assign w_out_pkt = (w_pick_vld ? ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypePerf, 4'h4, c_code[w_pick], 9'd0, UNIT_ID, AGENT_ID, w_head_data[w_pick]) : ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeError, 4'h4, DROP_CODE, 9'd0, UNIT_ID, AGENT_ID, sv2v_cast_64(r_dropped)));
	assign fifo_wr_valid = w_take || w_drop_rpt;
	assign fifo_wdata = {w_out_ts, w_out_pkt};
	wire unused_fifo;
	assign unused_fifo = &{1'b0, fifo_count, r_ev_ac};
	generate
		if (USE_MONITOR) begin : gen_monitor
			assign monbus_valid = fifo_rd_valid;
			assign monbus_packet = fifo_rdata[127:0];
			assign monbus_timestamp = fifo_rdata[QW - 1:ocelus_common_pkg_MONBUS_PKT_WIDTH];
			assign fifo_rd_ready = monbus_ready;
			assign dropped_count = r_dropped;
		end
		else begin : gen_no_monitor
			assign monbus_valid = 1'b0;
			assign monbus_packet = 1'sb0;
			assign monbus_timestamp = 1'sb0;
			assign fifo_rd_ready = 1'b0;
			assign dropped_count = 8'd0;
		end
	endgenerate
	reg f_init = 1'b1;
	always @(posedge clk) f_init <= 1'b0;
	reg [63:0] f_time_q;
	always @(posedge clk) f_time_q <= i_mon_time;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : am_reset
			assume ((f_init ? !rst_n : rst_n)) ;
		end
		begin : am_time
			assume (f_init || (i_mon_time == (f_time_q + 64'd1))) ;
		end
		begin : sv2v_autoblock_14
			reg signed [31:0] p;
			for (p = 0; p < N_PORTS; p = p + 1)
				begin : am_gather_slot
					assume (sv2v_cast_32(r_ev_gather_slot[((N_PORTS - 1) - p) * SLOT_W+:SLOT_W]) < SLOTS) ;
				end
		end
		begin : am_classes
			assume ((((evt_gather_i == {N_PORTS {1'sb0}}) && (evt_read_wasted_i == {N_PORTS {1'sb0}})) && !evt_absorb_i) && !evt_wb_i) ;
		end
		begin : am_layers
			assume (((((((cfg_mon_enable && cfg_perf_enable) && cfg_error_enable) && (cfg_pkt_mask == {16 {1'sb0}})) && (cfg_perf_mask == {16 {1'sb0}})) && (cfg_error_mask == {16 {1'sb0}})) && (cfg_port_mask == {N_REQ {1'sb0}})) && !cfg_addr_win_enable) ;
		end
	end
	reg [63:0] f_ev_time [0:N_CL - 1];
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_15
			reg signed [31:0] c;
			for (c = 0; c < N_CL; c = c + 1)
				f_ev_time[c] = f_time_q;
		end
	end
	localparam signed [31:0] FAW = $clog2(HOLD_DEPTH);
	reg [63:0] f_q [0:N_CL - 1][0:HOLD_DEPTH - 1];
	reg [FAW:0] f_cnt [0:N_CL - 1];
	reg [FAW - 1:0] f_rp [0:N_CL - 1];
	reg [FAW - 1:0] f_wp [0:N_CL - 1];
	reg [N_CL - 1:0] f_push;
	reg [N_CL - 1:0] f_pop;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_16
			reg signed [31:0] c;
			for (c = 0; c < N_CL; c = c + 1)
				begin
					f_push[c] = c_fire[c] && w_hd_wr_rdy[c];
					f_pop[c] = w_hd_vld[c] && ((w_take && (w_pick == sv2v_cast_16046_signed(c))) || w_age_out[c]);
				end
		end
	end
	function automatic signed [FAW - 1:0] sv2v_cast_0CEE6_signed;
		input reg signed [FAW - 1:0] inp;
		sv2v_cast_0CEE6_signed = inp;
	endfunction
	function automatic [((FAW + 0) >= 0 ? FAW + 1 : 1 - (FAW + 0)) - 1:0] sv2v_cast_9501E;
		input reg [((FAW + 0) >= 0 ? FAW + 1 : 1 - (FAW + 0)) - 1:0] inp;
		sv2v_cast_9501E = inp;
	endfunction
	always @(posedge clk)
		if (!rst_n) begin : sv2v_autoblock_17
			reg signed [31:0] c;
			for (c = 0; c < N_CL; c = c + 1)
				begin
					f_cnt[c] <= 1'sb0;
					f_rp[c] <= 1'sb0;
					f_wp[c] <= 1'sb0;
				end
		end
		else begin : sv2v_autoblock_18
			reg signed [31:0] c;
			for (c = 0; c < N_CL; c = c + 1)
				begin
					if (f_push[c]) begin
						f_q[c][f_wp[c]] <= f_ev_time[c];
						f_wp[c] <= f_wp[c] + sv2v_cast_0CEE6_signed(1);
					end
					if (f_pop[c])
						f_rp[c] <= f_rp[c] + sv2v_cast_0CEE6_signed(1);
					f_cnt[c] <= (f_cnt[c] + sv2v_cast_9501E(f_push[c])) - sv2v_cast_9501E(f_pop[c]);
				end
		end
	reg f_rdy_always = 1'b1;
	always @(posedge clk)
		if (!rst_n)
			f_rdy_always <= 1'b1;
		else if (!monbus_ready)
			f_rdy_always <= 1'b0;
	localparam [0:0] F_AUTO_TS = TS_LO_W == $clog2(TS_AGE_BOUND + 2);
	reg f_live = 1'b0;
	always @(posedge clk) f_live <= !f_init;
	wire f_chk = f_live && rst_n;
	always @(*) begin
		if (_sv2v_0)
			;
		if (f_chk) begin
			begin : sv2v_autoblock_19
				reg signed [31:0] c;
				for (c = 0; c < N_CL; c = c + 1)
					begin : ap_vld_shadow
						assert (w_hd_vld[c] == (f_cnt[c] != {(FAW >= 0 ? FAW + 1 : 1 - FAW) {1'sb0}})) ;
					end
			end
			if (w_take) begin : ap_ts_exact
				assert (fifo_wdata[QW - 1:ocelus_common_pkg_MONBUS_PKT_WIDTH] == f_q[w_pick][f_rp[w_pick]]) ;
			end
			if ((F_AUTO_TS && f_rdy_always) && monbus_ready) begin : ap_no_age_ready
				assert (w_age_out == {N_CL {1'sb0}}) ;
			end
			begin : cp_age_out
				cover (|w_age_out);
			end
			begin : cp_wrap_take
				cover (w_take && w_hd_wrapped[w_pick]);
			end
			begin : cp_lw_pair
				cover (f_push[CL_LW] && f_push[CL_LW + 1]);
			end
		end
	end
	initial _sv2v_0 = 0;
endmodule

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
		$display("Fatal [%0t] .flat_build/prep/scheduler_core.sv:226:13 - scheduler_core.<unnamed_block>.<unnamed_block>\n msg: ", $time, "scheduler (STREAM): DESC_WIDTH must be 256, got %0d. For RAPIDS, use rapids_scheduler.", DESC_WIDTH);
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
			$display("Error [%0t] .flat_build/prep/gaxi_drop_fifo_sync.sv:270:13 - gaxi_drop_fifo_sync.<unnamed_block>.<unnamed_block>\n msg: ", $time, "gaxi_drop_fifo_sync: drop_count=%0d exceeds occupancy count=%0d -- read pointer will overrun and count will wrap", drop_count, count);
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
module arbiter_single_client (
	clk,
	rst_n,
	block_arb,
	request,
	grant_ack,
	grant_valid,
	grant,
	grant_id
);
	parameter signed [31:0] WAIT_GNT_ACK = 1;
	input wire clk;
	input wire rst_n;
	input wire block_arb;
	input wire request;
	input wire grant_ack;
	output reg grant_valid;
	output wire grant;
	output wire grant_id;
	reg r_pending_ack;
	wire w_req;
	wire w_ack_received;
	wire w_can_grant;
	wire w_should_grant;
	assign w_req = request && !block_arb;
	assign w_ack_received = (WAIT_GNT_ACK == 1 ? r_pending_ack && grant_ack : 1'b0);
	assign w_can_grant = (WAIT_GNT_ACK == 1 ? !r_pending_ack || w_ack_received : 1'b1);
	assign w_should_grant = w_req && w_can_grant;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			grant_valid <= 1'b0;
			r_pending_ack <= 1'b0;
		end
		else if (WAIT_GNT_ACK == 0) begin
			grant_valid <= w_should_grant;
			r_pending_ack <= 1'b0;
		end
		else if (grant_valid == 1'b0) begin
			grant_valid <= w_should_grant;
			r_pending_ack <= w_should_grant;
		end
		else if (!w_ack_received) begin
			grant_valid <= 1'b1;
			r_pending_ack <= 1'b1;
		end
		else begin
			grant_valid <= 1'b0;
			r_pending_ack <= 1'b0;
		end
	assign grant = grant_valid;
	assign grant_id = 1'b0;
endmodule
module axi_write_engine (
	clk,
	rst_n,
	cfg_axi_wr_xfer_beats,
	sched_wr_valid,
	sched_wr_ready,
	sched_wr_addr,
	sched_wr_beats,
	sched_wr_burst_len,
	sched_wr_done_strobe,
	sched_wr_beats_done,
	sched_wr_commit_strobe,
	sched_wr_commit_beats,
	axi_wr_drain_req,
	axi_wr_drain_size,
	axi_wr_drain_data_avail,
	axi_wr_sram_valid,
	axi_wr_sram_valid_comb,
	axi_wr_sram_drain,
	axi_wr_sram_id,
	axi_wr_sram_data,
	m_axi_awid,
	m_axi_awaddr,
	m_axi_awlen,
	m_axi_awsize,
	m_axi_awburst,
	m_axi_awvalid,
	m_axi_awready,
	m_axi_wdata,
	m_axi_wstrb,
	m_axi_wlast,
	m_axi_wuser,
	m_axi_wvalid,
	m_axi_wready,
	m_axi_bid,
	m_axi_bresp,
	m_axi_bvalid,
	m_axi_bready,
	sched_wr_error,
	dbg_wr_all_complete,
	dbg_aw_transactions,
	dbg_w_beats,
	o_active_channel_id,
	o_active_channel_valid
);
	reg _sv2v_0;
	parameter signed [31:0] NUM_CHANNELS = 8;
	parameter signed [31:0] ADDR_WIDTH = 64;
	parameter signed [31:0] DATA_WIDTH = 512;
	parameter signed [31:0] ID_WIDTH = 8;
	parameter signed [31:0] USER_WIDTH = 8;
	parameter signed [31:0] SEG_COUNT_WIDTH = 8;
	parameter signed [31:0] PIPELINE = 1;
	parameter signed [31:0] AW_MAX_OUTSTANDING = 8;
	parameter signed [31:0] W_PHASE_FIFO_DEPTH = 64;
	parameter signed [31:0] B_PHASE_FIFO_DEPTH = 16;
	parameter signed [31:0] NC = NUM_CHANNELS;
	parameter signed [31:0] AW = ADDR_WIDTH;
	parameter signed [31:0] DW = DATA_WIDTH;
	parameter signed [31:0] IW = ID_WIDTH;
	parameter signed [31:0] UW = USER_WIDTH;
	parameter signed [31:0] SCW = SEG_COUNT_WIDTH;
	parameter signed [31:0] CIW = (NC > 1 ? $clog2(NC) : 1);
	input wire clk;
	input wire rst_n;
	input wire [7:0] cfg_axi_wr_xfer_beats;
	input wire [NC - 1:0] sched_wr_valid;
	output wire [NC - 1:0] sched_wr_ready;
	input wire [(NC * AW) - 1:0] sched_wr_addr;
	input wire [(NC * 32) - 1:0] sched_wr_beats;
	input wire [(NC * 8) - 1:0] sched_wr_burst_len;
	output wire [NC - 1:0] sched_wr_done_strobe;
	output wire [(NC * 32) - 1:0] sched_wr_beats_done;
	output wire [NC - 1:0] sched_wr_commit_strobe;
	output wire [(NC * 32) - 1:0] sched_wr_commit_beats;
	output wire [NC - 1:0] axi_wr_drain_req;
	output wire [(NC * 8) - 1:0] axi_wr_drain_size;
	input wire [(NC * SCW) - 1:0] axi_wr_drain_data_avail;
	input wire [NC - 1:0] axi_wr_sram_valid;
	input wire [NC - 1:0] axi_wr_sram_valid_comb;
	output wire axi_wr_sram_drain;
	output wire [CIW - 1:0] axi_wr_sram_id;
	input wire [DW - 1:0] axi_wr_sram_data;
	output wire [IW - 1:0] m_axi_awid;
	output wire [AW - 1:0] m_axi_awaddr;
	output wire [7:0] m_axi_awlen;
	output wire [2:0] m_axi_awsize;
	output wire [1:0] m_axi_awburst;
	output wire m_axi_awvalid;
	input wire m_axi_awready;
	output wire [DW - 1:0] m_axi_wdata;
	output wire [(DW / 8) - 1:0] m_axi_wstrb;
	output wire m_axi_wlast;
	output wire [UW - 1:0] m_axi_wuser;
	output wire m_axi_wvalid;
	input wire m_axi_wready;
	input wire [IW - 1:0] m_axi_bid;
	input wire [1:0] m_axi_bresp;
	input wire m_axi_bvalid;
	output wire m_axi_bready;
	output wire [NC - 1:0] sched_wr_error;
	output wire [NC - 1:0] dbg_wr_all_complete;
	output wire [31:0] dbg_aw_transactions;
	output wire [31:0] dbg_w_beats;
	output wire [CIW - 1:0] o_active_channel_id;
	output wire o_active_channel_valid;
	localparam signed [31:0] BYTES_PER_BEAT = DW / 8;
	localparam signed [31:0] AXSIZE = $clog2(BYTES_PER_BEAT);
	localparam signed [31:0] MOW = $clog2(AW_MAX_OUTSTANDING + 1);
	localparam signed [31:0] SD_BEATS = 1 << (SCW - 1);
	localparam signed [31:0] XFER_MAX = (SD_BEATS < 256 ? SD_BEATS - 1 : 254);
	wire [7:0] w_xfer_cfg;
	function automatic signed [7:0] sv2v_cast_8_signed;
		input reg signed [7:0] inp;
		sv2v_cast_8_signed = inp;
	endfunction
	assign w_xfer_cfg = (cfg_axi_wr_xfer_beats > sv2v_cast_8_signed(XFER_MAX) ? sv2v_cast_8_signed(XFER_MAX) : cfg_axi_wr_xfer_beats);
	reg [7:0] r_aw_len;
	reg [CIW - 1:0] r_aw_channel_id;
	reg r_aw_valid;
	reg [(NC * 32) - 1:0] r_beats_written;
	reg w_phase_txn_fifo_wr;
	wire w_phase_txn_fifo_rd;
	reg [(8 + CIW) - 1:0] w_phase_txn_fifo_din;
	wire [(8 + CIW) - 1:0] w_phase_txn_fifo_dout;
	wire w_phase_txn_fifo_empty;
	wire w_phase_txn_fifo_full;
	wire w_phase_txn_fifo_wr_ready;
	wire w_phase_txn_fifo_rd_valid;
	reg [NC - 1:0] b_phase_txn_fifo_wr;
	reg [NC - 1:0] b_phase_txn_fifo_rd;
	reg [(NC * 9) - 1:0] b_phase_txn_fifo_din;
	wire [(NC * 9) - 1:0] b_phase_txn_fifo_dout;
	wire [NC - 1:0] b_phase_txn_fifo_empty;
	wire [NC - 1:0] b_phase_txn_fifo_full;
	reg [NC - 1:0] r_outstanding_limit;
	reg [(NC * MOW) - 1:0] r_outstanding_count;
	function automatic signed [MOW - 1:0] sv2v_cast_04DDF_signed;
		input reg signed [MOW - 1:0] inp;
		sv2v_cast_04DDF_signed = inp;
	endfunction
	generate
		if (PIPELINE == 0) begin : gen_no_pipeline_tracking
			always @(posedge clk or negedge rst_n)
				if (!rst_n)
					r_outstanding_limit <= 1'sb0;
				else begin : sv2v_autoblock_1
					reg signed [31:0] i;
					for (i = 0; i < NC; i = i + 1)
						begin
							if ((m_axi_awvalid && m_axi_awready) && (r_aw_channel_id == i[CIW - 1:0]))
								r_outstanding_limit[i] <= 1'b1;
							if ((m_axi_bvalid && m_axi_bready) && (m_axi_bid[CIW - 1:0] == i[CIW - 1:0]))
								r_outstanding_limit[i] <= 1'b0;
						end
				end
			wire [NC * MOW:1] sv2v_tmp_16AB7;
			assign sv2v_tmp_16AB7 = 1'sb0;
			always @(*) r_outstanding_count = sv2v_tmp_16AB7;
		end
		else begin : gen_pipeline_tracking
			reg [NC - 1:0] w_incr;
			reg [NC - 1:0] w_decr;
			always @(*) begin
				if (_sv2v_0)
					;
				begin : sv2v_autoblock_2
					reg signed [31:0] i;
					for (i = 0; i < NC; i = i + 1)
						begin
							w_incr[i] = (m_axi_awvalid && m_axi_awready) && (r_aw_channel_id == i[CIW - 1:0]);
							w_decr[i] = (m_axi_bvalid && m_axi_bready) && (m_axi_bid[CIW - 1:0] == i[CIW - 1:0]);
						end
				end
			end
			always @(posedge clk or negedge rst_n)
				if (!rst_n)
					r_outstanding_count <= 1'sb0;
				else begin : sv2v_autoblock_3
					reg signed [31:0] i;
					for (i = 0; i < NC; i = i + 1)
						case ({w_incr[i], w_decr[i]})
							2'b10: r_outstanding_count[i * MOW+:MOW] <= r_outstanding_count[i * MOW+:MOW] + 1'b1;
							2'b01: r_outstanding_count[i * MOW+:MOW] <= r_outstanding_count[i * MOW+:MOW] - 1'b1;
							default: r_outstanding_count[i * MOW+:MOW] <= r_outstanding_count[i * MOW+:MOW];
						endcase
				end
			always @(*) begin
				if (_sv2v_0)
					;
				begin : sv2v_autoblock_4
					reg signed [31:0] i;
					for (i = 0; i < NC; i = i + 1)
						r_outstanding_limit[i] = r_outstanding_count[i * MOW+:MOW] >= sv2v_cast_04DDF_signed(AW_MAX_OUTSTANDING);
				end
			end
		end
	endgenerate
	reg [NC - 1:0] r_all_complete;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_all_complete <= 1'sb1;
		else begin : sv2v_autoblock_5
			reg signed [31:0] i;
			for (i = 0; i < NC; i = i + 1)
				begin
					if (r_outstanding_count[i * MOW+:MOW] == {MOW * 1 {1'sb0}})
						r_all_complete[i] <= 1'b1;
					if (sched_wr_valid[i] && (r_beats_written[i * 32+:32] == {32 {1'sb0}}))
						r_all_complete[i] <= 1'b0;
				end
		end
	assign dbg_wr_all_complete = r_all_complete;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_beats_written <= {NC {32'd0}};
		else begin : sv2v_autoblock_6
			reg signed [31:0] i;
			for (i = 0; i < NC; i = i + 1)
				if (!sched_wr_valid[i])
					r_beats_written[i * 32+:32] <= 32'h00000000;
				else if ((m_axi_bvalid && m_axi_bready) && (m_axi_bid[CIW - 1:0] == i[CIW - 1:0]))
					r_beats_written[i * 32+:32] <= r_beats_written[i * 32+:32] + {24'h000000, b_phase_txn_fifo_dout[(i * 9) + 8-:8]};
		end
	reg [NC - 1:0] w_has_data;
	reg [NC - 1:0] w_data_ok;
	reg [NC - 1:0] w_no_outstanding;
	reg [NC - 1:0] w_arb_request;
	reg [(NC * 8) - 1:0] w_transfer_size;
	reg [NC - 1:0] w_final_burst;
	reg [(NC * SCW) - 1:0] w_drain_t;
	reg [(NC * SCW) - 1:0] r_drain_tminus1;
	reg [(NC * SCW) - 1:0] w_pending_drain;
	reg [(NC * SCW) - 1:0] w_effective_avail;
	function automatic [SCW - 1:0] sv2v_cast_14961;
		input reg [SCW - 1:0] inp;
		sv2v_cast_14961 = inp;
	endfunction
	function automatic signed [SCW - 1:0] sv2v_cast_14961_signed;
		input reg signed [SCW - 1:0] inp;
		sv2v_cast_14961_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_drain_t = {NC {sv2v_cast_14961(0)}};
		if (m_axi_awvalid && m_axi_awready)
			w_drain_t[r_aw_channel_id * SCW+:SCW] = sv2v_cast_14961(m_axi_awlen) + sv2v_cast_14961_signed(1);
	end
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_drain_tminus1 <= {NC {sv2v_cast_14961(0)}};
		else
			r_drain_tminus1 <= w_drain_t;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_7
			reg signed [31:0] i;
			for (i = 0; i < NC; i = i + 1)
				begin
					w_pending_drain[i * SCW+:SCW] = r_drain_tminus1[i * SCW+:SCW] + w_drain_t[i * SCW+:SCW];
					w_effective_avail[i * SCW+:SCW] = (axi_wr_drain_data_avail[i * SCW+:SCW] >= w_pending_drain[i * SCW+:SCW] ? axi_wr_drain_data_avail[i * SCW+:SCW] - w_pending_drain[i * SCW+:SCW] : {SCW * 1 {1'sb0}});
				end
		end
	end
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	function automatic [7:0] sv2v_cast_8;
		input reg [7:0] inp;
		sv2v_cast_8 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_8
			reg signed [31:0] i;
			for (i = 0; i < NC; i = i + 1)
				begin
					if (sched_wr_valid[i]) begin
						w_transfer_size[i * 8+:8] = sv2v_cast_8((sched_wr_beats[i * 32+:32] <= (sv2v_cast_32(w_xfer_cfg) + 32'd1) ? sched_wr_beats[i * 32+:32] - 32'd1 : sv2v_cast_32(w_xfer_cfg)));
						w_has_data[i] = sv2v_cast_14961(w_effective_avail[i * SCW+:SCW]) >= sv2v_cast_14961(w_transfer_size[i * 8+:8] + 8'd1);
						w_final_burst[i] = ((sched_wr_beats[i * 32+:32] > 0) && (sched_wr_beats[i * 32+:32] <= (sv2v_cast_32(w_xfer_cfg) + 32'd1))) && (sv2v_cast_14961(w_effective_avail[i * SCW+:SCW]) >= sv2v_cast_14961(sched_wr_beats[i * 32+:32]));
						w_data_ok[i] = w_has_data[i] || w_final_burst[i];
					end
					else begin
						w_has_data[i] = 1'b0;
						w_transfer_size[i * 8+:8] = 'b0;
						w_final_burst[i] = 1'b0;
						w_data_ok[i] = 1'b0;
					end
					w_no_outstanding[i] = !r_outstanding_limit[i];
					w_arb_request[i] = (sched_wr_valid[i] && w_data_ok[i]) && w_no_outstanding[i];
				end
		end
	end
	reg [NC - 1:0] r_arb_request;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_arb_request <= 1'sb0;
		else
			r_arb_request <= w_arb_request;
	wire w_arb_grant_valid;
	wire [NC - 1:0] w_arb_grant;
	wire [CIW - 1:0] w_arb_grant_id;
	wire [NC - 1:0] w_arb_grant_ack;
	generate
		if (NC == 1) begin : gen_single_channel
			arbiter_single_client #(.WAIT_GNT_ACK(1)) u_arbiter_single(
				.clk(clk),
				.rst_n(rst_n),
				.block_arb(1'b0),
				.request(r_arb_request[0]),
				.grant_ack(w_arb_grant_ack[0]),
				.grant_valid(w_arb_grant_valid),
				.grant(w_arb_grant[0]),
				.grant_id(w_arb_grant_id[0])
			);
		end
		else begin : gen_multi_channel
			arbiter_round_robin #(
				.CLIENTS(NC),
				.WAIT_GNT_ACK(1)
			) u_arbiter(
				.clk(clk),
				.rst_n(rst_n),
				.block_arb(1'b0),
				.request(r_arb_request),
				.grant_ack(w_arb_grant_ack),
				.grant_valid(w_arb_grant_valid),
				.grant(w_arb_grant),
				.grant_id(w_arb_grant_id),
				.last_grant()
			);
		end
	endgenerate
	wire [NC - 1:0] w_stale_grant;
	assign w_stale_grant = w_arb_grant & ~w_arb_request;
	assign w_arb_grant_ack = (w_arb_grant & {NC {m_axi_awvalid && m_axi_awready}}) | w_stale_grant;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_aw_valid <= 1'b0;
			r_aw_len <= 1'sb0;
			r_aw_channel_id <= 1'sb0;
		end
		else begin
			if (((w_arb_grant_valid && !r_aw_valid) && w_arb_request[w_arb_grant_id]) && w_phase_txn_fifo_wr_ready) begin
				r_aw_valid <= 1'b1;
				r_aw_channel_id <= w_arb_grant_id;
				r_aw_len <= w_transfer_size[w_arb_grant_id * 8+:8];
			end
			if (m_axi_awvalid && m_axi_awready)
				r_aw_valid <= 1'b0;
		end
	assign m_axi_awvalid = r_aw_valid;
	assign m_axi_awid = {{IW - CIW {1'b0}}, r_aw_channel_id};
	assign m_axi_awaddr = sched_wr_addr[r_aw_channel_id * AW+:AW];
	assign m_axi_awlen = r_aw_len;
	function automatic signed [2:0] sv2v_cast_3_signed;
		input reg signed [2:0] inp;
		sv2v_cast_3_signed = inp;
	endfunction
	assign m_axi_awsize = sv2v_cast_3_signed(AXSIZE);
	assign m_axi_awburst = 2'b01;
	reg [NC - 1:0] w_drain_req;
	reg [(NC * 8) - 1:0] w_drain_size;
	always @(*) begin
		if (_sv2v_0)
			;
		w_drain_req = 1'sb0;
		w_drain_size = {NC {8'h00}};
		if (m_axi_awvalid && m_axi_awready) begin
			w_drain_req[r_aw_channel_id] = 1'b1;
			w_drain_size[r_aw_channel_id * 8+:8] = m_axi_awlen + 8'd1;
		end
	end
	assign axi_wr_drain_req = w_drain_req;
	assign axi_wr_drain_size = w_drain_size;
	reg [NC - 1:0] r_sched_ready;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_sched_ready <= 1'sb0;
		else begin
			r_sched_ready <= 1'sb0;
			if (m_axi_bvalid && m_axi_bready) begin : sv2v_autoblock_9
				reg [CIW - 1:0] ch_id;
				ch_id = m_axi_bid[CIW - 1:0];
				if (b_phase_txn_fifo_dout[ch_id * 9])
					r_sched_ready[ch_id] <= 1'b1;
			end
		end
	assign sched_wr_ready = r_sched_ready;
	reg [7:0] r_w_beats_remaining;
	reg [CIW - 1:0] r_w_channel_id;
	reg r_w_active;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_w_beats_remaining <= 1'sb0;
			r_w_channel_id <= 1'sb0;
			r_w_active <= 1'b0;
		end
		else if (!r_w_active) begin
			if (!w_phase_txn_fifo_empty) begin
				r_w_active <= 1'b1;
				r_w_channel_id <= w_phase_txn_fifo_dout[CIW - 1-:CIW];
				r_w_beats_remaining <= w_phase_txn_fifo_dout[CIW + 7-:((CIW + 7) >= (CIW + 0) ? ((CIW + 7) - (CIW + 0)) + 1 : ((CIW + 0) - (CIW + 7)) + 1)];
			end
		end
		else if (m_axi_wvalid && m_axi_wready) begin
			r_w_beats_remaining <= r_w_beats_remaining - 8'd1;
			if (m_axi_wlast) begin
				if (!w_phase_txn_fifo_empty) begin
					r_w_channel_id <= w_phase_txn_fifo_dout[CIW - 1-:CIW];
					r_w_beats_remaining <= w_phase_txn_fifo_dout[CIW + 7-:((CIW + 7) >= (CIW + 0) ? ((CIW + 7) - (CIW + 0)) + 1 : ((CIW + 0) - (CIW + 7)) + 1)];
				end
				else
					r_w_active <= 1'b0;
			end
		end
	assign axi_wr_sram_drain = m_axi_wvalid && m_axi_wready;
	assign axi_wr_sram_id = r_w_channel_id;
	assign m_axi_wvalid = (r_w_active && axi_wr_sram_valid[r_w_channel_id]) && axi_wr_sram_valid_comb[r_w_channel_id];
	assign m_axi_wdata = axi_wr_sram_data;
	assign m_axi_wstrb = {DW / 8 {1'b1}};
	assign m_axi_wlast = r_w_beats_remaining == 8'd1;
	function automatic [UW - 1:0] sv2v_cast_FDCE5;
		input reg [UW - 1:0] inp;
		sv2v_cast_FDCE5 = inp;
	endfunction
	assign m_axi_wuser = sv2v_cast_FDCE5(r_w_channel_id);
	gaxi_fifo_sync #(
		.DATA_WIDTH(8 + CIW),
		.DEPTH(W_PHASE_FIFO_DEPTH)
	) u_w_phase_txn_fifo(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_data(w_phase_txn_fifo_din),
		.wr_valid(w_phase_txn_fifo_wr),
		.wr_ready(w_phase_txn_fifo_wr_ready),
		.rd_data(w_phase_txn_fifo_dout),
		.rd_valid(w_phase_txn_fifo_rd_valid),
		.rd_ready(w_phase_txn_fifo_rd),
		.count()
	);
	assign w_phase_txn_fifo_full = !w_phase_txn_fifo_wr_ready;
	assign w_phase_txn_fifo_empty = !w_phase_txn_fifo_rd_valid;
	always @(*) begin
		if (_sv2v_0)
			;
		w_phase_txn_fifo_wr = 1'b0;
		w_phase_txn_fifo_din = 1'sb0;
		if (m_axi_awvalid && m_axi_awready) begin
			w_phase_txn_fifo_wr = 1'b1;
			w_phase_txn_fifo_din[CIW + 7-:((CIW + 7) >= (CIW + 0) ? ((CIW + 7) - (CIW + 0)) + 1 : ((CIW + 0) - (CIW + 7)) + 1)] = m_axi_awlen + 8'd1;
			w_phase_txn_fifo_din[CIW - 1-:CIW] = r_aw_channel_id;
		end
	end
	reg w_phase_fifo_pop;
	always @(*) begin
		if (_sv2v_0)
			;
		w_phase_fifo_pop = 1'b0;
		if (!r_w_active && !w_phase_txn_fifo_empty)
			w_phase_fifo_pop = 1'b1;
		else if (((m_axi_wvalid && m_axi_wready) && m_axi_wlast) && !w_phase_txn_fifo_empty)
			w_phase_fifo_pop = 1'b1;
	end
	assign w_phase_txn_fifo_rd = w_phase_fifo_pop;
	genvar _gv_g_1;
	generate
		for (_gv_g_1 = 0; _gv_g_1 < NC; _gv_g_1 = _gv_g_1 + 1) begin : gen_b_phase_txn_fifos
			localparam g = _gv_g_1;
			wire b_phase_txn_fifo_wr_ready;
			wire b_phase_txn_fifo_rd_valid;
			gaxi_fifo_sync #(
				.DATA_WIDTH(9),
				.DEPTH(B_PHASE_FIFO_DEPTH)
			) u_b_phase_txn_fifo(
				.axi_aclk(clk),
				.axi_aresetn(rst_n),
				.wr_data(b_phase_txn_fifo_din[g * 9+:9]),
				.wr_valid(b_phase_txn_fifo_wr[g]),
				.wr_ready(b_phase_txn_fifo_wr_ready),
				.rd_data(b_phase_txn_fifo_dout[g * 9+:9]),
				.rd_valid(b_phase_txn_fifo_rd_valid),
				.rd_ready(b_phase_txn_fifo_rd[g]),
				.count()
			);
			assign b_phase_txn_fifo_full[g] = !b_phase_txn_fifo_wr_ready;
			assign b_phase_txn_fifo_empty[g] = !b_phase_txn_fifo_rd_valid;
		end
	endgenerate
	always @(*) begin
		if (_sv2v_0)
			;
		b_phase_txn_fifo_wr = 1'sb0;
		b_phase_txn_fifo_din = {NC {9'b000000000}};
		if (m_axi_awvalid && m_axi_awready) begin
			b_phase_txn_fifo_wr[r_aw_channel_id] = 1'b1;
			b_phase_txn_fifo_din[(r_aw_channel_id * 9) + 8-:8] = m_axi_awlen + 8'd1;
			b_phase_txn_fifo_din[r_aw_channel_id * 9] = sched_wr_beats[r_aw_channel_id * 32+:32] <= ({24'd0, m_axi_awlen} + 32'd1);
		end
	end
	always @(*) begin
		if (_sv2v_0)
			;
		b_phase_txn_fifo_rd = 1'sb0;
		if (m_axi_bvalid && m_axi_bready)
			b_phase_txn_fifo_rd[m_axi_bid[CIW - 1:0]] = !b_phase_txn_fifo_empty[m_axi_bid[CIW - 1:0]];
	end
	reg [NC - 1:0] r_done_strobe;
	reg [(NC * 32) - 1:0] r_beats_done;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_done_strobe <= {NC {1'd0}};
			r_beats_done <= {NC {32'd0}};
		end
		else begin
			r_done_strobe <= {NC {1'd0}};
			if (m_axi_awvalid && m_axi_awready) begin
				r_done_strobe[r_aw_channel_id] <= 1'b1;
				r_beats_done[r_aw_channel_id * 32+:32] <= {24'd0, m_axi_awlen} + 32'd1;
			end
		end
	assign sched_wr_done_strobe = r_done_strobe;
	assign sched_wr_beats_done = r_beats_done;
	reg [NC - 1:0] r_commit_strobe;
	reg [(NC * 32) - 1:0] r_commit_beats;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_commit_strobe <= {NC {1'd0}};
			r_commit_beats <= {NC {32'd0}};
		end
		else begin
			r_commit_strobe <= {NC {1'd0}};
			begin : sv2v_autoblock_10
				reg signed [31:0] i;
				for (i = 0; i < NC; i = i + 1)
					if ((m_axi_bvalid && m_axi_bready) && (m_axi_bid[CIW - 1:0] == i[CIW - 1:0])) begin
						r_commit_strobe[i] <= 1'b1;
						r_commit_beats[i * 32+:32] <= {24'h000000, b_phase_txn_fifo_dout[(i * 9) + 8-:8]};
					end
			end
		end
	assign sched_wr_commit_strobe = r_commit_strobe;
	assign sched_wr_commit_beats = r_commit_beats;
	assign m_axi_bready = 1'b1;
	reg [NC - 1:0] r_wr_error;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_wr_error <= 1'sb0;
		else if ((m_axi_bvalid && m_axi_bready) && (m_axi_bresp != 2'b00)) begin : sv2v_autoblock_11
			reg [CIW - 1:0] ch_id;
			ch_id = m_axi_bid[CIW - 1:0];
			r_wr_error[ch_id] <= 1'b1;
		end
	assign sched_wr_error = r_wr_error;
	reg [31:0] r_aw_transactions;
	reg [31:0] r_w_beats;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_aw_transactions <= 1'sb0;
			r_w_beats <= 1'sb0;
		end
		else begin
			if (m_axi_awvalid && m_axi_awready)
				r_aw_transactions <= r_aw_transactions + 1'b1;
			if (m_axi_wvalid && m_axi_wready)
				r_w_beats <= r_w_beats + 1'b1;
		end
	assign dbg_aw_transactions = r_aw_transactions;
	assign dbg_w_beats = r_w_beats;
	assign o_active_channel_id = r_w_channel_id;
	assign o_active_channel_valid = r_w_active;
	initial _sv2v_0 = 0;
endmodule
module stream_alloc_ctrl (
	axi_aclk,
	axi_aresetn,
	wr_valid,
	wr_size,
	wr_ready,
	rd_valid,
	rd_ready,
	space_free,
	wr_full,
	wr_almost_full,
	rd_empty,
	rd_almost_empty
);
	parameter signed [31:0] DEPTH = 512;
	parameter signed [31:0] ALMOST_WR_MARGIN = 1;
	parameter signed [31:0] ALMOST_RD_MARGIN = 1;
	parameter signed [31:0] REGISTERED = 1;
	parameter signed [31:0] D = DEPTH;
	parameter signed [31:0] AW = $clog2(D);
	input wire axi_aclk;
	input wire axi_aresetn;
	input wire wr_valid;
	input wire [7:0] wr_size;
	output wire wr_ready;
	input wire rd_valid;
	output wire rd_ready;
	output wire [AW:0] space_free;
	output wire wr_full;
	output wire wr_almost_full;
	output wire rd_empty;
	output wire rd_almost_empty;
	reg [AW:0] r_wr_ptr_bin;
	wire [AW:0] r_rd_ptr_bin;
	wire [AW:0] w_wr_ptr_bin_next;
	wire [AW:0] w_rd_ptr_bin_next;
	wire r_wr_full;
	wire r_wr_almost_full;
	wire r_rd_empty;
	wire r_rd_almost_empty;
	wire [AW:0] w_count;
	wire w_write;
	wire w_read;
	assign w_write = wr_valid && wr_ready;
	assign w_read = rd_valid && rd_ready;
	function automatic [((AW + 0) >= 0 ? AW + 1 : 1 - (AW + 0)) - 1:0] sv2v_cast_2BB65;
		input reg [((AW + 0) >= 0 ? AW + 1 : 1 - (AW + 0)) - 1:0] inp;
		sv2v_cast_2BB65 = inp;
	endfunction
	always @(posedge axi_aclk or negedge axi_aresetn)
		if (!axi_aresetn)
			r_wr_ptr_bin <= 1'sb0;
		else if (w_write && !r_wr_full)
			r_wr_ptr_bin <= r_wr_ptr_bin + sv2v_cast_2BB65(wr_size);
	assign w_wr_ptr_bin_next = r_wr_ptr_bin + (w_write && !r_wr_full ? sv2v_cast_2BB65(wr_size) : {(AW >= 0 ? AW + 1 : 1 - AW) {1'sb0}});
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
		.count(w_count),
		.wr_full(r_wr_full),
		.wr_almost_full(r_wr_almost_full),
		.rd_empty(r_rd_empty),
		.rd_almost_empty(r_rd_almost_empty)
	);
	assign wr_ready = !r_wr_full;
	assign rd_ready = !r_rd_empty;
	function automatic signed [((AW + 0) >= 0 ? AW + 1 : 1 - (AW + 0)) - 1:0] sv2v_cast_2BB65_signed;
		input reg signed [((AW + 0) >= 0 ? AW + 1 : 1 - (AW + 0)) - 1:0] inp;
		sv2v_cast_2BB65_signed = inp;
	endfunction
	assign space_free = sv2v_cast_2BB65_signed(D) - w_count;
	assign wr_full = r_wr_full;
	assign wr_almost_full = r_wr_almost_full;
	assign rd_empty = r_rd_empty;
	assign rd_almost_empty = r_rd_almost_empty;
endmodule
module stream_drain_ctrl (
	axi_aclk,
	axi_aresetn,
	wr_valid,
	wr_ready,
	rd_valid,
	rd_size,
	rd_ready,
	data_available,
	wr_full,
	wr_almost_full,
	rd_empty,
	rd_almost_empty
);
	parameter signed [31:0] DEPTH = 512;
	parameter signed [31:0] ALMOST_WR_MARGIN = 1;
	parameter signed [31:0] ALMOST_RD_MARGIN = 1;
	parameter signed [31:0] REGISTERED = 1;
	parameter signed [31:0] D = DEPTH;
	parameter signed [31:0] AW = $clog2(D);
	input wire axi_aclk;
	input wire axi_aresetn;
	input wire wr_valid;
	output wire wr_ready;
	input wire rd_valid;
	input wire [7:0] rd_size;
	output wire rd_ready;
	output wire [AW:0] data_available;
	output wire wr_full;
	output wire wr_almost_full;
	output wire rd_empty;
	output wire rd_almost_empty;
	wire [AW:0] r_wr_ptr_bin;
	reg [AW:0] r_rd_ptr_bin;
	wire [AW:0] w_wr_ptr_bin_next;
	wire [AW:0] w_rd_ptr_bin_next;
	wire r_wr_full;
	wire r_wr_almost_full;
	wire r_rd_empty;
	wire r_rd_almost_empty;
	wire [AW:0] w_count;
	wire [AW:0] w_available_data;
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
	function automatic [((AW + 0) >= 0 ? AW + 1 : 1 - (AW + 0)) - 1:0] sv2v_cast_2BB65;
		input reg [((AW + 0) >= 0 ? AW + 1 : 1 - (AW + 0)) - 1:0] inp;
		sv2v_cast_2BB65 = inp;
	endfunction
	always @(posedge axi_aclk or negedge axi_aresetn)
		if (!axi_aresetn)
			r_rd_ptr_bin <= 1'sb0;
		else if (w_read && !r_rd_empty)
			r_rd_ptr_bin <= r_rd_ptr_bin + sv2v_cast_2BB65(rd_size);
	assign w_rd_ptr_bin_next = r_rd_ptr_bin + (w_read && !r_rd_empty ? sv2v_cast_2BB65(rd_size) : {(AW >= 0 ? AW + 1 : 1 - AW) {1'sb0}});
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
		.count(w_count),
		.wr_full(r_wr_full),
		.wr_almost_full(r_wr_almost_full),
		.rd_empty(r_rd_empty),
		.rd_almost_empty(r_rd_almost_empty)
	);
	assign wr_ready = !r_wr_full;
	assign rd_ready = !r_rd_empty;
	assign data_available = w_count;
	assign wr_full = r_wr_full;
	assign wr_almost_full = r_wr_almost_full;
	assign rd_empty = r_rd_empty;
	assign rd_almost_empty = r_rd_almost_empty;
	always @(posedge axi_aclk)
		if (((axi_aresetn && rd_valid) && !r_rd_empty) && (sv2v_cast_2BB65(rd_size) > data_available))
			$display("Error [%0t] .flat_build/prep/stream_drain_ctrl.sv:177:13 - stream_drain_ctrl.<unnamed_block>.<unnamed_block>\n msg: ", $time, "stream_drain_ctrl: over-drain -- rd_size=%0d exceeds data_available=%0d; rd_ptr will overshoot wr_ptr and permanently corrupt the occupancy count", rd_size, data_available);
endmodule
module stream_latency_bridge (
	clk,
	rst_n,
	s_valid,
	s_ready,
	s_data,
	m_valid,
	m_ready,
	m_data,
	occupancy,
	dbg_r_pending,
	dbg_r_out_valid
);
	parameter signed [31:0] DATA_WIDTH = 64;
	parameter signed [31:0] SKID_DEPTH = 4;
	parameter signed [31:0] DW = DATA_WIDTH;
	input wire clk;
	input wire rst_n;
	input wire s_valid;
	output wire s_ready;
	input wire [DW - 1:0] s_data;
	output wire m_valid;
	input wire m_ready;
	output wire [DW - 1:0] m_data;
	output wire [2:0] occupancy;
	output wire dbg_r_pending;
	output wire dbg_r_out_valid;
	reg r_drain_ip;
	wire skid_wr_valid;
	wire skid_wr_ready;
	wire [DW - 1:0] skid_wr_data;
	wire [$clog2(SKID_DEPTH):0] skid_count;
	wire w_draining_now = m_valid && m_ready;
	wire w_write_stalled = skid_wr_valid && !skid_wr_ready;
	wire [2:0] pending_count = skid_count + {2'b00, w_write_stalled};
	function automatic signed [2:0] sv2v_cast_3_signed;
		input reg signed [2:0] inp;
		sv2v_cast_3_signed = inp;
	endfunction
	wire w_room_available = pending_count < sv2v_cast_3_signed(SKID_DEPTH);
	assign s_ready = w_room_available || w_draining_now;
	wire w_drain_fifo = s_valid && s_ready;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_drain_ip <= 1'b0;
		else
			r_drain_ip <= w_drain_fifo;
	assign skid_wr_valid = r_drain_ip;
	assign skid_wr_data = s_data;
	gaxi_fifo_sync #(
		.MEM_STYLE(32'sd0),
		.REGISTERED(0),
		.DATA_WIDTH(DW),
		.DEPTH(SKID_DEPTH)
	) u_skid_buffer(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(skid_wr_valid),
		.wr_ready(skid_wr_ready),
		.wr_data(skid_wr_data),
		.rd_valid(m_valid),
		.rd_ready(m_ready),
		.rd_data(m_data),
		.count(skid_count)
	);
	assign occupancy = skid_count;
	assign dbg_r_pending = r_drain_ip;
	assign dbg_r_out_valid = m_valid;
endmodule
module sram_controller_unit (
	clk,
	rst_n,
	axi_rd_alloc_req,
	axi_rd_alloc_size,
	axi_rd_alloc_space_free,
	axi_rd_sram_valid,
	axi_rd_sram_ready,
	axi_rd_sram_data,
	axi_wr_drain_data_avail,
	axi_wr_drain_req,
	axi_wr_drain_size,
	axi_wr_sram_valid,
	axi_wr_sram_ready,
	axi_wr_sram_data,
	dbg_bridge_pending,
	dbg_bridge_out_valid
);
	parameter signed [31:0] DATA_WIDTH = 512;
	parameter signed [31:0] SRAM_DEPTH = 512;
	parameter signed [31:0] SEG_COUNT_WIDTH = $clog2(SRAM_DEPTH) + 1;
	parameter signed [31:0] DW = DATA_WIDTH;
	parameter signed [31:0] SD = SRAM_DEPTH;
	parameter signed [31:0] SCW = SEG_COUNT_WIDTH;
	input wire clk;
	input wire rst_n;
	input wire axi_rd_alloc_req;
	input wire [7:0] axi_rd_alloc_size;
	output reg [SCW - 1:0] axi_rd_alloc_space_free;
	input wire axi_rd_sram_valid;
	output wire axi_rd_sram_ready;
	input wire [DW - 1:0] axi_rd_sram_data;
	output wire [SCW - 1:0] axi_wr_drain_data_avail;
	input wire axi_wr_drain_req;
	input wire [7:0] axi_wr_drain_size;
	output wire axi_wr_sram_valid;
	input wire axi_wr_sram_ready;
	output wire [DW - 1:0] axi_wr_sram_data;
	output wire dbg_bridge_pending;
	output wire dbg_bridge_out_valid;
	localparam signed [31:0] ADDR_WIDTH = $clog2(SD);
	wire [ADDR_WIDTH:0] alloc_space_free;
	wire [ADDR_WIDTH:0] drain_data_available;
	wire fifo_rd_valid_internal;
	wire fifo_rd_ready_internal;
	wire [DW - 1:0] fifo_rd_data_internal;
	wire [ADDR_WIDTH:0] fifo_count;
	wire fifo_empty;
	wire fifo_full;
	wire [2:0] bridge_occupancy;
	stream_alloc_ctrl #(
		.DEPTH(SD),
		.REGISTERED(1)
	) u_alloc_ctrl(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(axi_rd_alloc_req),
		.wr_size(axi_rd_alloc_size),
		.wr_ready(),
		.rd_valid(axi_wr_sram_valid && axi_wr_sram_ready),
		.rd_ready(),
		.space_free(alloc_space_free),
		.wr_full(),
		.wr_almost_full(),
		.rd_empty(),
		.rd_almost_empty()
	);
	wire [ADDR_WIDTH + 1:0] w_drain_data_available_acct;
	assign drain_data_available = w_drain_data_available_acct[ADDR_WIDTH:0];
	stream_drain_ctrl #(
		.DEPTH(2 * SD),
		.REGISTERED(1)
	) u_drain_ctrl(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(axi_rd_sram_valid && axi_rd_sram_ready),
		.wr_ready(),
		.rd_valid(axi_wr_drain_req),
		.rd_size(axi_wr_drain_size),
		.rd_ready(),
		.data_available(w_drain_data_available_acct),
		.wr_full(),
		.wr_almost_full(),
		.rd_empty(),
		.rd_almost_empty()
	);
	gaxi_fifo_sync #(
		.MEM_STYLE(32'sd2),
		.REGISTERED(1),
		.DATA_WIDTH(DW),
		.DEPTH(SD)
	) u_channel_fifo(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(axi_rd_sram_valid),
		.wr_ready(axi_rd_sram_ready),
		.wr_data(axi_rd_sram_data),
		.rd_valid(fifo_rd_valid_internal),
		.rd_ready(fifo_rd_ready_internal),
		.rd_data(fifo_rd_data_internal),
		.count(fifo_count)
	);
	stream_latency_bridge #(.DATA_WIDTH(DW)) u_latency_bridge(
		.clk(clk),
		.rst_n(rst_n),
		.s_data(fifo_rd_data_internal),
		.s_valid(fifo_rd_valid_internal),
		.s_ready(fifo_rd_ready_internal),
		.m_data(axi_wr_sram_data),
		.m_valid(axi_wr_sram_valid),
		.m_ready(axi_wr_sram_ready),
		.occupancy(bridge_occupancy),
		.dbg_r_pending(dbg_bridge_pending),
		.dbg_r_out_valid(dbg_bridge_out_valid)
	);
	assign axi_wr_drain_data_avail = drain_data_available;
	function automatic signed [SCW - 1:0] sv2v_cast_14961_signed;
		input reg signed [SCW - 1:0] inp;
		sv2v_cast_14961_signed = inp;
	endfunction
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			axi_rd_alloc_space_free <= sv2v_cast_14961_signed(SD);
		else
			axi_rd_alloc_space_free <= alloc_space_free;
endmodule
module sram_controller (
	clk,
	rst_n,
	axi_rd_alloc_req,
	axi_rd_alloc_size,
	axi_rd_alloc_id,
	axi_rd_alloc_space_free,
	axi_rd_sram_valid,
	axi_rd_sram_ready,
	axi_rd_sram_id,
	axi_rd_sram_data,
	axi_wr_drain_data_avail,
	axi_wr_drain_req,
	axi_wr_drain_size,
	axi_wr_sram_valid,
	axi_wr_sram_valid_comb,
	axi_wr_sram_drain,
	axi_wr_sram_id,
	axi_wr_sram_data,
	dbg_bridge_pending,
	dbg_bridge_out_valid
);
	reg _sv2v_0;
	parameter signed [31:0] NUM_CHANNELS = 8;
	parameter signed [31:0] DATA_WIDTH = 512;
	parameter signed [31:0] SRAM_DEPTH = 512;
	parameter signed [31:0] SEG_COUNT_WIDTH = $clog2(SRAM_DEPTH) + 1;
	parameter signed [31:0] NC = NUM_CHANNELS;
	parameter signed [31:0] DW = DATA_WIDTH;
	parameter signed [31:0] SD = SRAM_DEPTH;
	parameter signed [31:0] SCW = SEG_COUNT_WIDTH;
	parameter signed [31:0] CIW = (NC > 1 ? $clog2(NC) : 1);
	input wire clk;
	input wire rst_n;
	input wire axi_rd_alloc_req;
	input wire [7:0] axi_rd_alloc_size;
	input wire [CIW - 1:0] axi_rd_alloc_id;
	output reg [(NC * SCW) - 1:0] axi_rd_alloc_space_free;
	input wire axi_rd_sram_valid;
	output reg axi_rd_sram_ready;
	input wire [CIW - 1:0] axi_rd_sram_id;
	input wire [DW - 1:0] axi_rd_sram_data;
	output reg [(NC * SCW) - 1:0] axi_wr_drain_data_avail;
	input wire [NC - 1:0] axi_wr_drain_req;
	input wire [(NC * 8) - 1:0] axi_wr_drain_size;
	output reg [NC - 1:0] axi_wr_sram_valid;
	output wire [NC - 1:0] axi_wr_sram_valid_comb;
	input wire axi_wr_sram_drain;
	input wire [CIW - 1:0] axi_wr_sram_id;
	output reg [DW - 1:0] axi_wr_sram_data;
	output wire [NC - 1:0] dbg_bridge_pending;
	output wire [NC - 1:0] dbg_bridge_out_valid;
	reg [NC - 1:0] axi_rd_sram_valid_decoded;
	wire [NC - 1:0] axi_rd_sram_ready_per_channel;
	reg [NC - 1:0] axi_wr_sram_drain_decoded;
	wire [(NC * DW) - 1:0] axi_wr_sram_data_per_channel;
	reg [NC - 1:0] axi_rd_alloc_req_decoded;
	wire [(NC * SCW) - 1:0] axi_rd_alloc_space_free_comb;
	wire [(NC * SCW) - 1:0] axi_wr_drain_data_avail_comb;
	always @(*) begin
		if (_sv2v_0)
			;
		axi_rd_sram_valid_decoded = 1'sb0;
		if (axi_rd_sram_valid && (axi_rd_sram_id < NC))
			axi_rd_sram_valid_decoded[axi_rd_sram_id] = 1'b1;
	end
	always @(*) begin
		if (_sv2v_0)
			;
		if (axi_rd_sram_id < NC)
			axi_rd_sram_ready = axi_rd_sram_ready_per_channel[axi_rd_sram_id];
		else
			axi_rd_sram_ready = 1'b0;
	end
	always @(*) begin
		if (_sv2v_0)
			;
		axi_wr_sram_drain_decoded = 1'sb0;
		if (axi_wr_sram_drain && (axi_wr_sram_id < NC))
			axi_wr_sram_drain_decoded[axi_wr_sram_id] = 1'b1;
	end
	always @(*) begin
		if (_sv2v_0)
			;
		if (axi_wr_sram_id < NC)
			axi_wr_sram_data = axi_wr_sram_data_per_channel[axi_wr_sram_id * DW+:DW];
		else
			axi_wr_sram_data = 1'sb0;
	end
	always @(*) begin
		if (_sv2v_0)
			;
		axi_rd_alloc_req_decoded = 1'sb0;
		if (axi_rd_alloc_req && (axi_rd_alloc_id < NC))
			axi_rd_alloc_req_decoded[axi_rd_alloc_id] = 1'b1;
	end
	genvar _gv_i_2;
	generate
		for (_gv_i_2 = 0; _gv_i_2 < NC; _gv_i_2 = _gv_i_2 + 1) begin : gen_channel_units
			localparam i = _gv_i_2;
			sram_controller_unit #(
				.DATA_WIDTH(DW),
				.SRAM_DEPTH(SRAM_DEPTH),
				.SEG_COUNT_WIDTH(SEG_COUNT_WIDTH)
			) u_channel_unit(
				.clk(clk),
				.rst_n(rst_n),
				.axi_rd_sram_valid(axi_rd_sram_valid_decoded[i]),
				.axi_rd_sram_ready(axi_rd_sram_ready_per_channel[i]),
				.axi_rd_sram_data(axi_rd_sram_data),
				.axi_wr_sram_valid(axi_wr_sram_valid_comb[i]),
				.axi_wr_sram_ready(axi_wr_sram_drain_decoded[i]),
				.axi_wr_sram_data(axi_wr_sram_data_per_channel[i * DW+:DW]),
				.axi_rd_alloc_req(axi_rd_alloc_req_decoded[i]),
				.axi_rd_alloc_size(axi_rd_alloc_size),
				.axi_rd_alloc_space_free(axi_rd_alloc_space_free_comb[i * SCW+:SCW]),
				.axi_wr_drain_req(axi_wr_drain_req[i]),
				.axi_wr_drain_size(axi_wr_drain_size[i * 8+:8]),
				.axi_wr_drain_data_avail(axi_wr_drain_data_avail_comb[i * SCW+:SCW]),
				.dbg_bridge_pending(dbg_bridge_pending[i]),
				.dbg_bridge_out_valid(dbg_bridge_out_valid[i])
			);
		end
	endgenerate
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			axi_rd_alloc_space_free <= 1'sb0;
			axi_wr_drain_data_avail <= 1'sb0;
			axi_wr_sram_valid <= 1'sb0;
		end
		else begin
			axi_rd_alloc_space_free <= axi_rd_alloc_space_free_comb;
			axi_wr_drain_data_avail <= axi_wr_drain_data_avail_comb;
			axi_wr_sram_valid <= axi_wr_sram_valid_comb;
		end
	initial _sv2v_0 = 0;
endmodule
module datapath_wr_test (
	clk,
	rst_n,
	cfg_axi_wr_xfer_beats,
	descriptor_0_valid,
	descriptor_0_ready,
	descriptor_0_packet,
	descriptor_0_error,
	descriptor_1_valid,
	descriptor_1_ready,
	descriptor_1_packet,
	descriptor_1_error,
	descriptor_2_valid,
	descriptor_2_ready,
	descriptor_2_packet,
	descriptor_2_error,
	descriptor_3_valid,
	descriptor_3_ready,
	descriptor_3_packet,
	descriptor_3_error,
	descriptor_4_valid,
	descriptor_4_ready,
	descriptor_4_packet,
	descriptor_4_error,
	descriptor_5_valid,
	descriptor_5_ready,
	descriptor_5_packet,
	descriptor_5_error,
	descriptor_6_valid,
	descriptor_6_ready,
	descriptor_6_packet,
	descriptor_6_error,
	descriptor_7_valid,
	descriptor_7_ready,
	descriptor_7_packet,
	descriptor_7_error,
	m_axi_awid,
	m_axi_awaddr,
	m_axi_awlen,
	m_axi_awsize,
	m_axi_awburst,
	m_axi_awvalid,
	m_axi_awready,
	m_axi_wdata,
	m_axi_wstrb,
	m_axi_wuser,
	m_axi_wlast,
	m_axi_wvalid,
	m_axi_wready,
	m_axi_bid,
	m_axi_bresp,
	m_axi_bvalid,
	m_axi_bready,
	axi_rd_sram_valid,
	axi_rd_sram_ready,
	axi_rd_sram_id,
	axi_rd_sram_data,
	axi_rd_space_free,
	dbg_bridge_pending,
	dbg_bridge_out_valid,
	dbg_aw_transactions,
	dbg_w_beats,
	sched_idle,
	sched_state,
	sched_error
);
	parameter signed [31:0] NUM_CHANNELS = 8;
	parameter signed [31:0] ADDR_WIDTH = 64;
	parameter signed [31:0] DATA_WIDTH = 512;
	parameter signed [31:0] ID_WIDTH = 8;
	parameter signed [31:0] SRAM_DEPTH = 4096;
	parameter signed [31:0] PIPELINE = 1;
	parameter signed [31:0] AW_MAX_OUTSTANDING = 8;
	parameter signed [31:0] NC = NUM_CHANNELS;
	parameter signed [31:0] AW = ADDR_WIDTH;
	parameter signed [31:0] DW = DATA_WIDTH;
	parameter signed [31:0] IW = ID_WIDTH;
	parameter signed [31:0] CW = (NC > 1 ? $clog2(NC) : 1);
	parameter signed [31:0] SEG_SIZE = SRAM_DEPTH / NUM_CHANNELS;
	parameter signed [31:0] FD = SEG_SIZE;
	parameter signed [31:0] SEG_COUNT_WIDTH = $clog2(SEG_SIZE) + 1;
	parameter signed [31:0] DESC_WIDTH = 256;
	parameter signed [31:0] UW = (NUM_CHANNELS > 1 ? $clog2(NUM_CHANNELS) : 1);
	input wire clk;
	input wire rst_n;
	input wire [7:0] cfg_axi_wr_xfer_beats;
	input wire descriptor_0_valid;
	output wire descriptor_0_ready;
	input wire [DESC_WIDTH - 1:0] descriptor_0_packet;
	input wire descriptor_0_error;
	input wire descriptor_1_valid;
	output wire descriptor_1_ready;
	input wire [DESC_WIDTH - 1:0] descriptor_1_packet;
	input wire descriptor_1_error;
	input wire descriptor_2_valid;
	output wire descriptor_2_ready;
	input wire [DESC_WIDTH - 1:0] descriptor_2_packet;
	input wire descriptor_2_error;
	input wire descriptor_3_valid;
	output wire descriptor_3_ready;
	input wire [DESC_WIDTH - 1:0] descriptor_3_packet;
	input wire descriptor_3_error;
	input wire descriptor_4_valid;
	output wire descriptor_4_ready;
	input wire [DESC_WIDTH - 1:0] descriptor_4_packet;
	input wire descriptor_4_error;
	input wire descriptor_5_valid;
	output wire descriptor_5_ready;
	input wire [DESC_WIDTH - 1:0] descriptor_5_packet;
	input wire descriptor_5_error;
	input wire descriptor_6_valid;
	output wire descriptor_6_ready;
	input wire [DESC_WIDTH - 1:0] descriptor_6_packet;
	input wire descriptor_6_error;
	input wire descriptor_7_valid;
	output wire descriptor_7_ready;
	input wire [DESC_WIDTH - 1:0] descriptor_7_packet;
	input wire descriptor_7_error;
	output wire [IW - 1:0] m_axi_awid;
	output wire [AW - 1:0] m_axi_awaddr;
	output wire [7:0] m_axi_awlen;
	output wire [2:0] m_axi_awsize;
	output wire [1:0] m_axi_awburst;
	output wire m_axi_awvalid;
	input wire m_axi_awready;
	output wire [DW - 1:0] m_axi_wdata;
	output wire [(DW / 8) - 1:0] m_axi_wstrb;
	output wire [UW - 1:0] m_axi_wuser;
	output wire m_axi_wlast;
	output wire m_axi_wvalid;
	input wire m_axi_wready;
	input wire [IW - 1:0] m_axi_bid;
	input wire [1:0] m_axi_bresp;
	input wire m_axi_bvalid;
	output wire m_axi_bready;
	input wire axi_rd_sram_valid;
	output wire axi_rd_sram_ready;
	input wire [IW - 1:0] axi_rd_sram_id;
	input wire [DW - 1:0] axi_rd_sram_data;
	output wire [(NC * SEG_COUNT_WIDTH) - 1:0] axi_rd_space_free;
	output wire [NC - 1:0] dbg_bridge_pending;
	output wire [NC - 1:0] dbg_bridge_out_valid;
	output wire [31:0] dbg_aw_transactions;
	output wire [31:0] dbg_w_beats;
	output wire [NC - 1:0] sched_idle;
	output wire [(NC * 7) - 1:0] sched_state;
	output wire [NC - 1:0] sched_error;
	wire [7:0] desc_valid;
	wire [7:0] desc_ready;
	wire [(8 * DESC_WIDTH) - 1:0] desc_packet;
	wire [7:0] desc_error;
	wire [NC - 1:0] sched_rd_valid;
	wire [(NC * 32) - 1:0] sched_rd_beats;
	reg [NC - 1:0] r_rd_done_strobe;
	reg [(NC * 32) - 1:0] r_rd_beats_done;
	wire [NC - 1:0] sched_wr_valid;
	wire [NC - 1:0] sched_wr_ready;
	wire [(NC * AW) - 1:0] sched_wr_addr;
	wire [(NC * 32) - 1:0] sched_wr_beats;
	wire [NC - 1:0] sched_wr_done_strobe;
	wire [(NC * 32) - 1:0] sched_wr_beats_done;
	wire [NC - 1:0] sched_wr_commit_strobe;
	wire [(NC * 32) - 1:0] sched_wr_commit_beats;
	wire [NC - 1:0] sched_wr_error;
	wire [NC - 1:0] dbg_wr_all_complete;
	wire [NC - 1:0] axi_wr_sram_valid;
	wire [NC - 1:0] axi_wr_sram_valid_comb;
	wire axi_wr_sram_drain;
	wire [CW - 1:0] axi_wr_sram_id;
	wire [DW - 1:0] axi_wr_sram_data;
	wire [NC - 1:0] wr_drain_req;
	wire [(NC * 8) - 1:0] wr_drain_size;
	wire [(NC * SEG_COUNT_WIDTH) - 1:0] wr_drain_data_avail;
	assign desc_valid[0] = descriptor_0_valid;
	assign descriptor_0_ready = desc_ready[0];
	assign desc_packet[0+:DESC_WIDTH] = descriptor_0_packet;
	assign desc_error[0] = descriptor_0_error;
	assign desc_valid[1] = descriptor_1_valid;
	assign descriptor_1_ready = desc_ready[1];
	assign desc_packet[DESC_WIDTH+:DESC_WIDTH] = descriptor_1_packet;
	assign desc_error[1] = descriptor_1_error;
	assign desc_valid[2] = descriptor_2_valid;
	assign descriptor_2_ready = desc_ready[2];
	assign desc_packet[2 * DESC_WIDTH+:DESC_WIDTH] = descriptor_2_packet;
	assign desc_error[2] = descriptor_2_error;
	assign desc_valid[3] = descriptor_3_valid;
	assign descriptor_3_ready = desc_ready[3];
	assign desc_packet[3 * DESC_WIDTH+:DESC_WIDTH] = descriptor_3_packet;
	assign desc_error[3] = descriptor_3_error;
	assign desc_valid[4] = descriptor_4_valid;
	assign descriptor_4_ready = desc_ready[4];
	assign desc_packet[4 * DESC_WIDTH+:DESC_WIDTH] = descriptor_4_packet;
	assign desc_error[4] = descriptor_4_error;
	assign desc_valid[5] = descriptor_5_valid;
	assign descriptor_5_ready = desc_ready[5];
	assign desc_packet[5 * DESC_WIDTH+:DESC_WIDTH] = descriptor_5_packet;
	assign desc_error[5] = descriptor_5_error;
	assign desc_valid[6] = descriptor_6_valid;
	assign descriptor_6_ready = desc_ready[6];
	assign desc_packet[6 * DESC_WIDTH+:DESC_WIDTH] = descriptor_6_packet;
	assign desc_error[6] = descriptor_6_error;
	assign desc_valid[7] = descriptor_7_valid;
	assign descriptor_7_ready = desc_ready[7];
	assign desc_packet[7 * DESC_WIDTH+:DESC_WIDTH] = descriptor_7_packet;
	assign desc_error[7] = descriptor_7_error;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_rd_done_strobe <= {NC {1'd0}};
			r_rd_beats_done <= {NC {32'd0}};
		end
		else begin : sv2v_autoblock_1
			reg signed [31:0] i;
			for (i = 0; i < NC; i = i + 1)
				begin
					r_rd_done_strobe[i] <= 1'b0;
					if (sched_rd_valid[i]) begin
						r_rd_done_strobe[i] <= 1'b1;
						r_rd_beats_done[i * 32+:32] <= sched_rd_beats[i * 32+:32];
					end
				end
		end
	genvar _gv_i_3;
	function automatic signed [8:0] sv2v_cast_9_signed;
		input reg signed [8:0] inp;
		sv2v_cast_9_signed = inp;
	endfunction
	generate
		for (_gv_i_3 = 0; _gv_i_3 < NC; _gv_i_3 = _gv_i_3 + 1) begin : gen_schedulers
			localparam i = _gv_i_3;
			localparam signed [31:0] sv2v_uu_u_scheduler_ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
			localparam [63:0] sv2v_uu_u_scheduler_ext_i_mon_time_0 = 1'sb0;
			localparam [255:0] sv2v_uu_u_scheduler_ext_descriptor_ext_packet_0 = 1'sb0;
			scheduler #(
				.CHANNEL_ID(i),
				.NUM_CHANNELS(NC),
				.ADDR_WIDTH(AW),
				.DATA_WIDTH(DW),
				.MON_AGENT_ID(16'h0040),
				.MON_UNIT_ID(8'h01),
				.MON_CHANNEL_ID(sv2v_cast_9_signed(i))
			) u_scheduler(
				.clk(clk),
				.rst_n(rst_n),
				.i_mon_time(sv2v_uu_u_scheduler_ext_i_mon_time_0),
				.cfg_channel_enable(1'b1),
				.cfg_channel_reset(1'b0),
				.cfg_sched_timeout_cycles(32'd1000),
				.cfg_sched_timeout_limit(8'd0),
				.cfg_sched_timeout_enable(1'b1),
				.cfg_rd_prefetch_enable(1'b1),
				.scheduler_idle(sched_idle[i]),
				.scheduler_state(sched_state[i * 7+:7]),
				.sched_error(sched_error[i]),
				.descriptor_valid(desc_valid[i]),
				.descriptor_ready(desc_ready[i]),
				.descriptor_packet(desc_packet[i * DESC_WIDTH+:DESC_WIDTH]),
				.descriptor_ext_packet(sv2v_uu_u_scheduler_ext_descriptor_ext_packet_0),
				.descriptor_error(desc_error[i]),
				.sched_rd_valid(sched_rd_valid[i]),
				.sched_rd_addr(),
				.sched_rd_beats(sched_rd_beats[i * 32+:32]),
				.sched_wr_valid(sched_wr_valid[i]),
				.sched_wr_ready(sched_wr_ready[i]),
				.sched_wr_addr(sched_wr_addr[i * AW+:AW]),
				.sched_wr_beats(sched_wr_beats[i * 32+:32]),
				.sched_rd_done_strobe(r_rd_done_strobe[i]),
				.sched_rd_beats_done(r_rd_beats_done[i * 32+:32]),
				.sched_wr_done_strobe(sched_wr_done_strobe[i]),
				.sched_wr_beats_done(sched_wr_beats_done[i * 32+:32]),
				.sched_wr_commit_strobe(sched_wr_commit_strobe[i]),
				.sched_wr_commit_beats(sched_wr_commit_beats[i * 32+:32]),
				.sched_rd_error(1'b0),
				.sched_wr_error(sched_wr_error[i]),
				.dbg_descriptor_error(),
				.dbg_read_error_sticky(),
				.dbg_write_error_sticky(),
				.dbg_timeout_expired(),
				.mon_valid(),
				.mon_ready(1'b1),
				.mon_packet(),
				.mon_timestamp()
			);
		end
	endgenerate
	axi_write_engine #(
		.NUM_CHANNELS(NC),
		.ADDR_WIDTH(AW),
		.DATA_WIDTH(DW),
		.ID_WIDTH(IW),
		.USER_WIDTH(UW),
		.SEG_COUNT_WIDTH(SEG_COUNT_WIDTH),
		.PIPELINE(PIPELINE),
		.AW_MAX_OUTSTANDING(AW_MAX_OUTSTANDING)
	) u_axi_write_engine(
		.clk(clk),
		.rst_n(rst_n),
		.cfg_axi_wr_xfer_beats(cfg_axi_wr_xfer_beats),
		.sched_wr_valid(sched_wr_valid),
		.sched_wr_ready(sched_wr_ready),
		.sched_wr_addr(sched_wr_addr),
		.sched_wr_beats(sched_wr_beats),
		.sched_wr_burst_len({NC {8'h00}}),
		.sched_wr_done_strobe(sched_wr_done_strobe),
		.sched_wr_beats_done(sched_wr_beats_done),
		.sched_wr_commit_strobe(sched_wr_commit_strobe),
		.sched_wr_commit_beats(sched_wr_commit_beats),
		.dbg_wr_all_complete(dbg_wr_all_complete),
		.sched_wr_error(sched_wr_error),
		.axi_wr_drain_req(wr_drain_req),
		.axi_wr_drain_size(wr_drain_size),
		.axi_wr_drain_data_avail(wr_drain_data_avail),
		.axi_wr_sram_valid(axi_wr_sram_valid),
		.axi_wr_sram_valid_comb(axi_wr_sram_valid_comb),
		.axi_wr_sram_drain(axi_wr_sram_drain),
		.axi_wr_sram_id(axi_wr_sram_id),
		.axi_wr_sram_data(axi_wr_sram_data),
		.m_axi_awid(m_axi_awid),
		.m_axi_awaddr(m_axi_awaddr),
		.m_axi_awlen(m_axi_awlen),
		.m_axi_awsize(m_axi_awsize),
		.m_axi_awburst(m_axi_awburst),
		.m_axi_awvalid(m_axi_awvalid),
		.m_axi_awready(m_axi_awready),
		.m_axi_wdata(m_axi_wdata),
		.m_axi_wstrb(m_axi_wstrb),
		.m_axi_wuser(m_axi_wuser),
		.m_axi_wlast(m_axi_wlast),
		.m_axi_wvalid(m_axi_wvalid),
		.m_axi_wready(m_axi_wready),
		.m_axi_bid(m_axi_bid),
		.m_axi_bresp(m_axi_bresp),
		.m_axi_bvalid(m_axi_bvalid),
		.m_axi_bready(m_axi_bready),
		.dbg_aw_transactions(dbg_aw_transactions),
		.dbg_w_beats(dbg_w_beats),
		.o_active_channel_id(),
		.o_active_channel_valid()
	);
	function automatic signed [CW - 1:0] sv2v_cast_3D2D3_signed;
		input reg signed [CW - 1:0] inp;
		sv2v_cast_3D2D3_signed = inp;
	endfunction
	sram_controller #(
		.NUM_CHANNELS(NC),
		.DATA_WIDTH(DW),
		.SRAM_DEPTH(SRAM_DEPTH / NC)
	) u_sram_controller(
		.clk(clk),
		.rst_n(rst_n),
		.axi_rd_alloc_req(1'b0),
		.axi_rd_alloc_size(8'h00),
		.axi_rd_alloc_id(sv2v_cast_3D2D3_signed(0)),
		.axi_rd_alloc_space_free(axi_rd_space_free),
		.axi_rd_sram_valid(axi_rd_sram_valid),
		.axi_rd_sram_ready(axi_rd_sram_ready),
		.axi_rd_sram_id(axi_rd_sram_id[CW - 1:0]),
		.axi_rd_sram_data(axi_rd_sram_data),
		.axi_wr_drain_req(wr_drain_req),
		.axi_wr_drain_size(wr_drain_size),
		.axi_wr_drain_data_avail(wr_drain_data_avail),
		.axi_wr_sram_valid(axi_wr_sram_valid),
		.axi_wr_sram_valid_comb(axi_wr_sram_valid_comb),
		.axi_wr_sram_drain(axi_wr_sram_drain),
		.axi_wr_sram_id(axi_wr_sram_id),
		.axi_wr_sram_data(axi_wr_sram_data),
		.dbg_bridge_pending(dbg_bridge_pending),
		.dbg_bridge_out_valid(dbg_bridge_out_valid)
	);
endmodule

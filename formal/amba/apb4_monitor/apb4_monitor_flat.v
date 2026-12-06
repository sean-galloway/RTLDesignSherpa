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
module counter_load_clear (
	clk,
	rst_n,
	clear,
	increment,
	load,
	loadval,
	count,
	done
);
	parameter signed [31:0] MAX = 32'd32;
	input wire clk;
	input wire rst_n;
	input wire clear;
	input wire increment;
	input wire load;
	input wire [$clog2(MAX) - 1:0] loadval;
	output reg [$clog2(MAX) - 1:0] count;
	output wire done;
	reg [$clog2(MAX) - 1:0] r_match_val;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			count <= 'b0;
			r_match_val <= 'b0;
		end
		else begin
			if (load)
				r_match_val <= loadval;
			if (clear)
				count <= 'b0;
			else if (increment)
				count <= (count == r_match_val ? 'b0 : count + 'b1);
		end
	assign done = count == r_match_val;
endmodule
module counter_freq_invariant (
	clk,
	rst_n,
	sync_reset_n,
	freq_sel,
	o_counter,
	tick
);
	parameter signed [31:0] COUNTER_WIDTH = 16;
	parameter signed [31:0] MIN_FREQ_MHZ = 5;
	parameter signed [31:0] MAX_FREQ_MHZ = 220;
	parameter signed [31:0] NUM_FREQ_ENTRIES = 16;
	parameter signed [31:0] FREQ_STRATEGY = 0;
	parameter [0:0] DEBUG_LUT = 1'b0;
	parameter signed [31:0] SEL_WIDTH = (NUM_FREQ_ENTRIES > 1 ? $clog2(NUM_FREQ_ENTRIES) : 1);
	parameter signed [31:0] DIV_WIDTH = $clog2(MAX_FREQ_MHZ + 1);
	parameter signed [31:0] PRESCALER_MAX = 2 ** DIV_WIDTH;
	input wire clk;
	input wire rst_n;
	input wire sync_reset_n;
	input wire [SEL_WIDTH - 1:0] freq_sel;
	output reg [COUNTER_WIDTH - 1:0] o_counter;
	output reg tick;
	initial begin : param_check
		if (MIN_FREQ_MHZ < 1)
			$display("Error [%0t] .flat_build/prep/counter_freq_invariant.sv:128:13 - counter_freq_invariant.param_check.<unnamed_block>\n msg: ", $time, "counter_freq_invariant: MIN_FREQ_MHZ must be >= 1 (got %0d)", MIN_FREQ_MHZ);
		if (MAX_FREQ_MHZ < MIN_FREQ_MHZ)
			$display("Error [%0t] .flat_build/prep/counter_freq_invariant.sv:130:13 - counter_freq_invariant.param_check.<unnamed_block>\n msg: ", $time, "counter_freq_invariant: MAX_FREQ_MHZ (%0d) < MIN_FREQ_MHZ (%0d)", MAX_FREQ_MHZ, MIN_FREQ_MHZ);
		if (NUM_FREQ_ENTRIES < 1)
			$display("Error [%0t] .flat_build/prep/counter_freq_invariant.sv:133:13 - counter_freq_invariant.param_check.<unnamed_block>\n msg: ", $time, "counter_freq_invariant: NUM_FREQ_ENTRIES must be >= 1 (got %0d)", NUM_FREQ_ENTRIES);
	end
	function automatic signed [31:0] linear_freq;
		input reg signed [31:0] idx;
		input reg signed [31:0] n;
		input reg signed [31:0] lo;
		input reg signed [31:0] hi;
		reg [0:1] _sv2v_jump;
		begin
			_sv2v_jump = 2'b00;
			if (n <= 1) begin
				linear_freq = lo;
				_sv2v_jump = 2'b11;
			end
			if (_sv2v_jump == 2'b00) begin
				linear_freq = lo + (((hi - lo) * idx) / (n - 1));
				_sv2v_jump = 2'b11;
			end
		end
	endfunction
	function automatic signed [31:0] pow2_freq;
		input reg signed [31:0] idx;
		input reg signed [31:0] n;
		input reg signed [31:0] lo;
		input reg signed [31:0] hi;
		reg signed [31:0] v;
		reg [0:1] _sv2v_jump;
		begin
			_sv2v_jump = 2'b00;
			v = lo;
			begin : sv2v_autoblock_1
				reg signed [31:0] k;
				begin : sv2v_autoblock_2
					reg signed [31:0] _sv2v_value_on_break;
					for (k = 0; k < idx; k = k + 1)
						if (_sv2v_jump < 2'b10) begin
							_sv2v_jump = 2'b00;
							if (v >= hi) begin
								pow2_freq = hi;
								_sv2v_jump = 2'b11;
							end
							if (_sv2v_jump == 2'b00)
								v = v * 2;
							_sv2v_value_on_break = k;
						end
					if (!(_sv2v_jump < 2'b10))
						k = _sv2v_value_on_break;
					if (_sv2v_jump != 2'b11)
						_sv2v_jump = 2'b00;
				end
			end
			if (_sv2v_jump == 2'b00) begin
				if (v > hi)
					v = hi;
				pow2_freq = v;
				_sv2v_jump = 2'b11;
			end
		end
	endfunction
	function automatic signed [31:0] freq_mhz_at_idx;
		input reg signed [31:0] idx;
		case (FREQ_STRATEGY)
			1: freq_mhz_at_idx = pow2_freq(idx, NUM_FREQ_ENTRIES, MIN_FREQ_MHZ, MAX_FREQ_MHZ);
			default: freq_mhz_at_idx = linear_freq(idx, NUM_FREQ_ENTRIES, MIN_FREQ_MHZ, MAX_FREQ_MHZ);
		endcase
	endfunction
	wire [DIV_WIDTH - 1:0] w_div_table [0:NUM_FREQ_ENTRIES - 1];
	genvar _gv_gi_1;
	function automatic signed [DIV_WIDTH - 1:0] sv2v_cast_DC41E_signed;
		input reg signed [DIV_WIDTH - 1:0] inp;
		sv2v_cast_DC41E_signed = inp;
	endfunction
	generate
		for (_gv_gi_1 = 0; _gv_gi_1 < NUM_FREQ_ENTRIES; _gv_gi_1 = _gv_gi_1 + 1) begin : gen_div_entry
			localparam gi = _gv_gi_1;
			assign w_div_table[gi] = sv2v_cast_DC41E_signed(freq_mhz_at_idx(gi));
		end
	endgenerate
	wire [DIV_WIDTH - 1:0] w_division_factor;
	assign w_division_factor = w_div_table[freq_sel];
	reg [SEL_WIDTH - 1:0] r_prev_freq_sel;
	reg r_clear_pulse;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_prev_freq_sel <= 1'sb0;
			r_clear_pulse <= 1'b1;
		end
		else begin
			r_prev_freq_sel <= freq_sel;
			r_clear_pulse <= (freq_sel != r_prev_freq_sel) || !sync_reset_n;
		end
	wire w_prescaler_done;
	counter_load_clear #(.MAX(PRESCALER_MAX)) prescaler_counter(
		.clk(clk),
		.rst_n(rst_n),
		.clear(r_clear_pulse),
		.increment(1'b1),
		.load(1'b1),
		.loadval(w_division_factor - sv2v_cast_DC41E_signed(1)),
		.done(w_prescaler_done),
		.count()
	);
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			o_counter <= 1'sb0;
			tick <= 1'b0;
		end
		else if (r_clear_pulse) begin
			o_counter <= 1'sb0;
			tick <= 1'b0;
		end
		else if (w_prescaler_done && sync_reset_n) begin
			o_counter <= o_counter + 1'b1;
			tick <= 1'b1;
		end
		else
			tick <= 1'b0;
	initial begin : debug_print
		if (DEBUG_LUT) begin
			$display("counter_freq_invariant LUT (strategy=%0d, %0d entries, %0d-%0d MHz, DIV_WIDTH=%0d):", FREQ_STRATEGY, NUM_FREQ_ENTRIES, MIN_FREQ_MHZ, MAX_FREQ_MHZ, DIV_WIDTH);
			begin : sv2v_autoblock_3
				reg signed [31:0] i;
				for (i = 0; i < NUM_FREQ_ENTRIES; i = i + 1)
					$display("  freq_sel[%2d] = %4d MHz  (%0d cycles/us)", i, freq_mhz_at_idx(i), freq_mhz_at_idx(i));
			end
		end
	end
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
			genvar _gv_gi_2;
			for (_gv_gi_2 = 0; _gv_gi_2 < DEPTH; _gv_gi_2 = _gv_gi_2 + 1) begin : g_slot
				localparam gi = _gv_gi_2;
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
module apb_monitor_addr_check (
	clk,
	aresetn,
	i_mon_time,
	cmd_paddr,
	cmd_pwrite,
	cmd_valid,
	cmd_ready,
	cfg_addr_check_enable,
	cfg_addr_range_enable,
	cfg_addr_range_low,
	cfg_addr_range_high,
	addr_pkt_valid,
	addr_pkt_ready,
	addr_pkt_data,
	addr_pkt_timestamp
);
	reg _sv2v_0;
	parameter signed [31:0] N_ADDR_RANGES = 4;
	parameter signed [31:0] ADDR_WIDTH = 32;
	parameter [7:0] UNIT_ID = 8'h00;
	parameter [15:0] AGENT_ID = 16'h0000;
	parameter [3:0] PROTOCOL = 4'h2;
	parameter signed [31:0] M = ADDR_WIDTH;
	input wire clk;
	input wire aresetn;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	input wire [M - 1:0] cmd_paddr;
	input wire cmd_pwrite;
	input wire cmd_valid;
	input wire cmd_ready;
	input wire cfg_addr_check_enable;
	input wire [N_ADDR_RANGES - 1:0] cfg_addr_range_enable;
	input wire [(N_ADDR_RANGES * M) - 1:0] cfg_addr_range_low;
	input wire [(N_ADDR_RANGES * M) - 1:0] cfg_addr_range_high;
	output wire addr_pkt_valid;
	input wire addr_pkt_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] addr_pkt_data;
	output wire [63:0] addr_pkt_timestamp;
	wire cmd_fire;
	reg [N_ADDR_RANGES - 1:0] hit_oh;
	assign cmd_fire = (cmd_valid && cmd_ready) && cfg_addr_check_enable;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_1
			reg signed [31:0] i;
			for (i = 0; i < N_ADDR_RANGES; i = i + 1)
				hit_oh[i] = ((cfg_addr_range_enable[i] && cmd_fire) && (cmd_paddr >= cfg_addr_range_low[i * M+:M])) && (cmd_paddr <= cfg_addr_range_high[i * M+:M]);
		end
	end
	reg [N_ADDR_RANGES - 1:0] r_pending;
	reg [(N_ADDR_RANGES * M) - 1:0] r_lat_addr;
	reg [N_ADDR_RANGES - 1:0] r_lat_is_read;
	wire [N_ADDR_RANGES - 1:0] emit_oh;
	wire emit_any;
	reg [3:0] emit_idx;
	assign emit_any = |r_pending;
	reg [N_ADDR_RANGES - 1:0] w_emit_pick;
	always @(*) begin
		if (_sv2v_0)
			;
		w_emit_pick = 1'sb0;
		begin : sv2v_autoblock_2
			reg signed [31:0] i;
			for (i = 0; i < N_ADDR_RANGES; i = i + 1)
				if (r_pending[i] && (w_emit_pick == {N_ADDR_RANGES {1'sb0}}))
					w_emit_pick[i] = 1'b1;
		end
	end
	reg [N_ADDR_RANGES - 1:0] r_emit_hold;
	reg r_emit_held;
	assign emit_oh = (r_emit_held ? r_emit_hold : w_emit_pick);
	function automatic signed [3:0] sv2v_cast_4_signed;
		input reg signed [3:0] inp;
		sv2v_cast_4_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		emit_idx = 4'h0;
		begin : sv2v_autoblock_3
			reg signed [31:0] i;
			for (i = 0; i < N_ADDR_RANGES; i = i + 1)
				if (emit_oh[i])
					emit_idx = sv2v_cast_4_signed(i);
		end
	end
	reg [N_ADDR_RANGES - 1:0] r_shadow_valid;
	reg [(N_ADDR_RANGES * M) - 1:0] r_shadow_addr;
	reg [N_ADDR_RANGES - 1:0] r_shadow_is_read;
	assign addr_pkt_valid = emit_any && cfg_addr_check_enable;
	wire accept;
	assign accept = addr_pkt_valid && addr_pkt_ready;
	reg [N_ADDR_RANGES - 1:0] w_presented;
	reg [N_ADDR_RANGES - 1:0] w_range_accept;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_4
			reg signed [31:0] i;
			for (i = 0; i < N_ADDR_RANGES; i = i + 1)
				begin
					w_presented[i] = addr_pkt_valid && emit_oh[i];
					w_range_accept[i] = accept && emit_oh[i];
				end
		end
	end
	always @(posedge clk or negedge aresetn)
		if (!aresetn) begin
			r_pending <= 1'sb0;
			r_lat_addr <= 1'sb0;
			r_lat_is_read <= 1'sb0;
			r_shadow_valid <= 1'sb0;
			r_shadow_addr <= 1'sb0;
			r_shadow_is_read <= 1'sb0;
			r_emit_hold <= 1'sb0;
			r_emit_held <= 1'b0;
		end
		else begin
			if (accept)
				r_emit_held <= 1'b0;
			else if (addr_pkt_valid && !addr_pkt_ready) begin
				r_emit_held <= 1'b1;
				r_emit_hold <= emit_oh;
			end
			begin : sv2v_autoblock_5
				reg signed [31:0] i;
				for (i = 0; i < N_ADDR_RANGES; i = i + 1)
					if (w_range_accept[i]) begin
						if (hit_oh[i]) begin
							r_lat_addr[i * M+:M] <= cmd_paddr;
							r_lat_is_read[i] <= !cmd_pwrite;
						end
						else if (r_shadow_valid[i]) begin
							r_lat_addr[i * M+:M] <= r_shadow_addr[i * M+:M];
							r_lat_is_read[i] <= r_shadow_is_read[i];
						end
					end
					else if (hit_oh[i] && !w_presented[i]) begin
						r_lat_addr[i * M+:M] <= cmd_paddr;
						r_lat_is_read[i] <= !cmd_pwrite;
					end
			end
			begin : sv2v_autoblock_6
				reg signed [31:0] i;
				for (i = 0; i < N_ADDR_RANGES; i = i + 1)
					if (w_range_accept[i])
						r_shadow_valid[i] <= 1'b0;
					else if (hit_oh[i] && w_presented[i]) begin
						r_shadow_valid[i] <= 1'b1;
						r_shadow_addr[i * M+:M] <= cmd_paddr;
						r_shadow_is_read[i] <= !cmd_pwrite;
					end
			end
			begin : sv2v_autoblock_7
				reg signed [31:0] i;
				for (i = 0; i < N_ADDR_RANGES; i = i + 1)
					if (hit_oh[i])
						r_pending[i] <= 1'b1;
					else if (w_range_accept[i] && !r_shadow_valid[i])
						r_pending[i] <= 1'b0;
			end
		end
	localparam [3:0] ocelus_common_pkg_PktTypeError = 4'h0;
	localparam [3:0] PKT_TYPE_FIELD = ocelus_common_pkg_PktTypeError;
	localparam [3:0] PROTOCOL_FIELD = PROTOCOL;
	localparam [7:0] EVENT_CODE = 8'h08;
	reg [M - 1:0] emit_addr;
	reg emit_is_read;
	wire [63:0] event_data_field;
	wire [58:0] addr_payload;
	always @(*) begin
		if (_sv2v_0)
			;
		emit_addr = 1'sb0;
		emit_is_read = 1'b0;
		begin : sv2v_autoblock_8
			reg signed [31:0] i;
			for (i = 0; i < N_ADDR_RANGES; i = i + 1)
				if (emit_oh[i]) begin
					emit_addr = r_lat_addr[i * M+:M];
					emit_is_read = r_lat_is_read[i];
				end
		end
	end
	generate
		if (M >= 59) begin : g_addr_wide
			assign addr_payload = emit_addr[58:0];
		end
		else begin : g_addr_narrow
			assign addr_payload = {{59 - M {1'b0}}, emit_addr};
		end
	endgenerate
	assign event_data_field = {emit_idx[3:0], emit_is_read, addr_payload};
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
	assign addr_pkt_data = ocelus_common_pkg_create_monitor_packet(PKT_TYPE_FIELD, PROTOCOL_FIELD, EVENT_CODE, 9'h000, UNIT_ID, AGENT_ID, event_data_field);
	assign addr_pkt_timestamp = i_mon_time;
	initial _sv2v_0 = 0;
endmodule
module apb4_monitor (
	aclk,
	aresetn,
	cmd_valid,
	cmd_ready,
	cmd_pwrite,
	cmd_paddr,
	cmd_pwdata,
	cmd_pstrb,
	cmd_pprot,
	rsp_valid,
	rsp_ready,
	rsp_prdata,
	rsp_pslverr,
	cfg_error_enable,
	cfg_timeout_enable,
	cfg_protocol_enable,
	cfg_slverr_enable,
	cfg_perf_enable,
	cfg_latency_enable,
	cfg_throughput_enable,
	cfg_debug_enable,
	cfg_trans_debug_enable,
	cfg_debug_level,
	cfg_cmd_timeout_cnt,
	cfg_rsp_timeout_cnt,
	cfg_latency_threshold,
	cfg_throughput_threshold,
	cfg_addr_check_enable,
	cfg_addr_range_enable,
	cfg_addr_range_low,
	cfg_addr_range_high,
	i_mon_time,
	monbus_valid,
	monbus_ready,
	monbus_packet,
	monbus_timestamp,
	active_count,
	error_count,
	transaction_count
);
	reg _sv2v_0;
	parameter [0:0] USE_MONITOR = 1'b1;
	parameter signed [31:0] N_ADDR_RANGES = 0;
	parameter signed [31:0] ADDR_WIDTH = 32;
	parameter signed [31:0] DATA_WIDTH = 32;
	parameter [7:0] UNIT_ID = 8'h01;
	parameter [15:0] AGENT_ID = 16'h000a;
	parameter signed [31:0] MAX_TRANSACTIONS = 4;
	parameter signed [31:0] MONITOR_FIFO_DEPTH = 8;
	parameter signed [31:0] AW = ADDR_WIDTH;
	parameter signed [31:0] DW = DATA_WIDTH;
	parameter signed [31:0] SW = DW / 8;
	input wire aclk;
	input wire aresetn;
	input wire cmd_valid;
	input wire cmd_ready;
	input wire cmd_pwrite;
	input wire [AW - 1:0] cmd_paddr;
	input wire [DW - 1:0] cmd_pwdata;
	input wire [SW - 1:0] cmd_pstrb;
	input wire [2:0] cmd_pprot;
	input wire rsp_valid;
	input wire rsp_ready;
	input wire [DW - 1:0] rsp_prdata;
	input wire rsp_pslverr;
	input wire cfg_error_enable;
	input wire cfg_timeout_enable;
	input wire cfg_protocol_enable;
	input wire cfg_slverr_enable;
	input wire cfg_perf_enable;
	input wire cfg_latency_enable;
	input wire cfg_throughput_enable;
	input wire cfg_debug_enable;
	input wire cfg_trans_debug_enable;
	input wire [3:0] cfg_debug_level;
	input wire [15:0] cfg_cmd_timeout_cnt;
	input wire [15:0] cfg_rsp_timeout_cnt;
	input wire [31:0] cfg_latency_threshold;
	input wire [15:0] cfg_throughput_threshold;
	input wire cfg_addr_check_enable;
	input wire [(N_ADDR_RANGES > 0 ? N_ADDR_RANGES : 1) - 1:0] cfg_addr_range_enable;
	input wire [((N_ADDR_RANGES > 0 ? N_ADDR_RANGES : 1) * AW) - 1:0] cfg_addr_range_low;
	input wire [((N_ADDR_RANGES > 0 ? N_ADDR_RANGES : 1) * AW) - 1:0] cfg_addr_range_high;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	output wire monbus_valid;
	input wire monbus_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] monbus_packet;
	output wire [63:0] monbus_timestamp;
	output wire [7:0] active_count;
	output wire [15:0] error_count;
	output wire [31:0] transaction_count;
	localparam [3:0] ocelus_common_pkg_PktTypeCompletion = 4'h1;
	localparam [3:0] ocelus_common_pkg_PktTypeDebug = 4'hf;
	localparam [3:0] ocelus_common_pkg_PktTypeError = 4'h0;
	localparam [3:0] ocelus_common_pkg_PktTypePerf = 4'h4;
	localparam [3:0] ocelus_common_pkg_PktTypeTimeout = 4'h3;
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
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	generate
		if (USE_MONITOR) begin : gen_monitor
			reg [284:0] r_trans_table [0:MAX_TRANSACTIONS - 1];
			reg [7:0] r_active_count;
			reg [15:0] r_error_count;
			reg [31:0] r_transaction_count;
			reg [1:0] r_trans_state;
			reg [1:0] w_next_trans_state;
			wire w_state_change;
			reg [31:0] r_timestamp;
			reg [31:0] r_cmd_start_time;
			reg [15:0] r_cmd_timeout_timer;
			reg [15:0] r_rsp_timeout_timer;
			reg [MAX_TRANSACTIONS - 1:0] w_free_slot;
			reg [$clog2(MAX_TRANSACTIONS) - 1:0] w_free_idx;
			reg w_has_free_slot;
			reg [MAX_TRANSACTIONS - 1:0] w_active_trans;
			reg [$clog2(MAX_TRANSACTIONS) - 1:0] w_active_idx;
			reg w_has_active_trans;
			reg [MAX_TRANSACTIONS - 1:0] w_completed_trans;
			wire w_cmd_handshake;
			wire w_rsp_handshake;
			wire w_cmd_timeout;
			wire w_rsp_timeout;
			reg w_protocol_violation;
			reg w_latency_threshold_exceeded;
			reg [31:0] w_current_latency;
			reg [15:0] r_throughput_counter;
			reg [31:0] r_throughput_timer;
			reg w_generate_error_event;
			reg w_generate_timeout_event;
			reg w_generate_perf_event;
			reg w_generate_debug_event;
			reg w_generate_completion_event;
			reg [7:0] w_error_event_code;
			reg [7:0] w_timeout_event_code;
			reg w_fifo_wr_valid;
			wire w_fifo_wr_ready;
			reg [47:0] w_fifo_wr_data;
			wire w_fifo_rd_valid;
			wire w_fifo_rd_ready;
			wire [47:0] w_fifo_rd_data;
			wire [7:0] w_fifo_count;
			assign active_count = r_active_count;
			assign error_count = r_error_count;
			assign transaction_count = r_transaction_count;
			assign w_cmd_handshake = cmd_valid && cmd_ready;
			assign w_rsp_handshake = rsp_valid && rsp_ready;
			always @(posedge aclk or negedge aresetn)
				if (!aresetn)
					r_timestamp <= 1'sb0;
				else
					r_timestamp <= r_timestamp + 1'b1;
			always @(*) begin
				if (_sv2v_0)
					;
				w_next_trans_state = r_trans_state;
				case (r_trans_state)
					2'b00:
						if (w_cmd_handshake)
							w_next_trans_state = 2'b01;
					2'b01:
						if (w_rsp_handshake)
							w_next_trans_state = 2'b10;
					2'b10: w_next_trans_state = 2'b00;
					default: w_next_trans_state = 2'b00;
				endcase
			end
			assign w_state_change = w_next_trans_state != r_trans_state;
			always @(posedge aclk or negedge aresetn)
				if (!aresetn)
					r_trans_state <= 2'b00;
				else
					r_trans_state <= w_next_trans_state;
			always @(*) begin
				if (_sv2v_0)
					;
				w_free_slot = 1'sb0;
				w_free_idx = 1'sb0;
				w_has_free_slot = 1'b0;
				begin : sv2v_autoblock_1
					reg signed [31:0] i;
					for (i = 0; i < MAX_TRANSACTIONS; i = i + 1)
						if (!r_trans_table[i][284] && !w_has_free_slot) begin
							w_free_slot[i] = 1'b1;
							w_free_idx = i[$clog2(MAX_TRANSACTIONS) - 1:0];
							w_has_free_slot = 1'b1;
						end
				end
			end
			always @(*) begin
				if (_sv2v_0)
					;
				w_active_trans = 1'sb0;
				w_active_idx = 1'sb0;
				w_has_active_trans = 1'b0;
				begin : sv2v_autoblock_2
					reg signed [31:0] i;
					for (i = 0; i < MAX_TRANSACTIONS; i = i + 1)
						if ((r_trans_table[i][284] && ((r_trans_table[i][277-:3] == 3'h1) || (r_trans_table[i][277-:3] == 3'h2))) && !w_has_active_trans) begin
							w_active_trans[i] = 1'b1;
							w_active_idx = i[$clog2(MAX_TRANSACTIONS) - 1:0];
							w_has_active_trans = 1'b1;
						end
				end
			end
			always @(*) begin
				if (_sv2v_0)
					;
				w_completed_trans = 1'sb0;
				begin : sv2v_autoblock_3
					reg signed [31:0] i;
					for (i = 0; i < MAX_TRANSACTIONS; i = i + 1)
						if ((r_trans_table[i][284] && ((r_trans_table[i][277-:3] == 3'h3) || (r_trans_table[i][277-:3] == 3'h4))) && r_trans_table[i][279])
							w_completed_trans[i] = 1'b1;
				end
			end
			always @(posedge aclk or negedge aresetn)
				if (!aresetn) begin
					begin : sv2v_autoblock_4
						reg signed [31:0] i;
						for (i = 0; i < MAX_TRANSACTIONS; i = i + 1)
							r_trans_table[i] <= 1'sb0;
					end
					r_active_count <= 1'sb0;
					r_transaction_count <= 1'sb0;
					r_error_count <= 1'sb0;
					r_cmd_start_time <= 1'sb0;
				end
				else begin
					if (w_cmd_handshake && w_has_free_slot) begin
						r_trans_table[w_free_idx][284] <= 1'b1;
						r_trans_table[w_free_idx][277-:3] <= 3'h1;
						r_trans_table[w_free_idx][274-:32] <= {{64 - AW {1'b0}}, cmd_paddr};
						r_trans_table[w_free_idx][223-:2] <= {1'b0, cmd_pwrite};
						r_trans_table[w_free_idx][221-:6] <= {cmd_pprot, cmd_pstrb[2:0]};
						r_trans_table[w_free_idx][283] <= 1'b1;
						r_trans_table[w_free_idx][282] <= cmd_pwrite;
						r_trans_table[w_free_idx][119-:32] <= r_timestamp;
						r_trans_table[w_free_idx][7-:8] <= 1'sb0;
						r_trans_table[w_free_idx][279] <= 1'b0;
						r_trans_table[w_free_idx][215-:32] <= 1'sb0;
						r_trans_table[w_free_idx][151-:32] <= 1'sb0;
						r_cmd_start_time <= r_timestamp;
						r_trans_table[w_free_idx][277-:3] <= 3'h2;
						r_trans_table[w_free_idx][87-:32] <= r_timestamp;
					end
					if (w_rsp_handshake && w_has_active_trans) begin
						r_trans_table[w_active_idx][281] <= 1'b1;
						r_trans_table[w_active_idx][280] <= 1'b1;
						r_trans_table[w_active_idx][55-:32] <= r_timestamp;
						if (rsp_pslverr)
							r_trans_table[w_active_idx][221] <= 1'b1;
						if (rsp_pslverr && cfg_slverr_enable) begin
							r_trans_table[w_active_idx][277-:3] <= 3'h4;
							r_trans_table[w_active_idx][7-:8] <= 8'h00;
							r_error_count <= r_error_count + 1'b1;
						end
						else begin
							r_trans_table[w_active_idx][277-:3] <= 3'h3;
							r_trans_table[w_active_idx][7-:8] <= 8'h00;
						end
						r_transaction_count <= r_transaction_count + 1'b1;
					end
					begin : sv2v_autoblock_5
						reg signed [31:0] i;
						for (i = 0; i < MAX_TRANSACTIONS; i = i + 1)
							if ((r_trans_table[i][284] && ((r_trans_table[i][277-:3] == 3'h3) || (r_trans_table[i][277-:3] == 3'h4))) && !r_trans_table[i][279])
								r_trans_table[i][279] <= 1'b1;
					end
					begin : sv2v_autoblock_6
						reg signed [31:0] i;
						for (i = 0; i < MAX_TRANSACTIONS; i = i + 1)
							if (w_completed_trans[i])
								r_trans_table[i][284] <= 1'b0;
					end
					r_active_count <= 8'((sv2v_cast_32(r_active_count) + (w_cmd_handshake && w_has_free_slot ? 32'd1 : 32'd0)) - $countones(w_completed_trans));
				end
			always @(posedge aclk or negedge aresetn)
				if (!aresetn) begin
					r_cmd_timeout_timer <= 1'sb0;
					r_rsp_timeout_timer <= 1'sb0;
				end
				else begin
					if (((r_trans_state == 2'b00) && cmd_valid) && !cmd_ready)
						r_cmd_timeout_timer <= r_cmd_timeout_timer + 1'b1;
					else
						r_cmd_timeout_timer <= 1'sb0;
					if ((r_trans_state == 2'b01) && (!rsp_valid || !rsp_ready))
						r_rsp_timeout_timer <= r_rsp_timeout_timer + 1'b1;
					else
						r_rsp_timeout_timer <= 1'sb0;
				end
			assign w_cmd_timeout = (cfg_timeout_enable && (r_cmd_timeout_timer >= cfg_cmd_timeout_cnt)) && (r_cmd_timeout_timer != {16 {1'sb0}});
			assign w_rsp_timeout = (cfg_timeout_enable && (r_rsp_timeout_timer >= cfg_rsp_timeout_cnt)) && (r_rsp_timeout_timer != {16 {1'sb0}});
			always @(*) begin
				if (_sv2v_0)
					;
				w_protocol_violation = 1'b0;
				if (cfg_protocol_enable) begin
					if (rsp_valid && !w_has_active_trans)
						w_protocol_violation = 1'b1;
				end
			end
			always @(*) begin
				if (_sv2v_0)
					;
				w_current_latency = 1'sb0;
				w_latency_threshold_exceeded = 1'b0;
				if (w_has_active_trans && r_trans_table[w_active_idx][284]) begin
					w_current_latency = r_timestamp - r_trans_table[w_active_idx][119-:32];
					w_latency_threshold_exceeded = (cfg_perf_enable && cfg_latency_enable) && (w_current_latency > cfg_latency_threshold);
				end
			end
			always @(posedge aclk or negedge aresetn)
				if (!aresetn) begin
					r_throughput_counter <= 1'sb0;
					r_throughput_timer <= 1'sb0;
				end
				else begin
					r_throughput_timer <= r_throughput_timer + 1'b1;
					if (w_rsp_handshake)
						r_throughput_counter <= r_throughput_counter + 1'b1;
					if (r_throughput_timer[15:0] == 16'hffff)
						r_throughput_counter <= 1'sb0;
				end
			always @(*) begin
				if (_sv2v_0)
					;
				w_generate_error_event = 1'b0;
				w_generate_timeout_event = 1'b0;
				w_generate_perf_event = 1'b0;
				w_generate_debug_event = 1'b0;
				w_generate_completion_event = 1'b0;
				w_error_event_code = 8'h00;
				w_timeout_event_code = 8'h00;
				if (cfg_error_enable) begin
					if (w_protocol_violation) begin
						w_generate_error_event = 1'b1;
						w_error_event_code = 8'h01;
					end
					else if ((rsp_pslverr && w_rsp_handshake) && cfg_slverr_enable) begin
						w_generate_error_event = 1'b1;
						w_error_event_code = 8'h00;
					end
				end
				if (cfg_timeout_enable) begin
					if (w_cmd_timeout) begin
						w_generate_timeout_event = 1'b1;
						w_timeout_event_code = 8'h00;
					end
					else if (w_rsp_timeout) begin
						w_generate_timeout_event = 1'b1;
						w_timeout_event_code = 8'h01;
					end
				end
				if (cfg_perf_enable && w_latency_threshold_exceeded)
					w_generate_perf_event = 1'b1;
				if (cfg_debug_enable) begin
					if (cfg_trans_debug_enable && w_state_change)
						w_generate_debug_event = 1'b1;
				end
				if (w_rsp_handshake && !rsp_pslverr)
					w_generate_completion_event = 1'b1;
			end
			gaxi_fifo_sync #(
				.REGISTERED(0),
				.DATA_WIDTH(48),
				.DEPTH(MONITOR_FIFO_DEPTH),
				.ALMOST_WR_MARGIN(1),
				.ALMOST_RD_MARGIN(1)
			) monitor_fifo(
				.axi_aclk(aclk),
				.axi_aresetn(aresetn),
				.wr_valid(w_fifo_wr_valid),
				.wr_ready(w_fifo_wr_ready),
				.wr_data(w_fifo_wr_data),
				.rd_ready(w_fifo_rd_ready),
				.count(),
				.rd_valid(w_fifo_rd_valid),
				.rd_data(w_fifo_rd_data)
			);
			always @(*) begin
				if (_sv2v_0)
					;
				w_fifo_wr_valid = 1'b0;
				w_fifo_wr_data = 1'sb0;
				if (w_generate_error_event) begin
					w_fifo_wr_valid = 1'b1;
					w_fifo_wr_data[47-:4] = ocelus_common_pkg_PktTypeError;
					w_fifo_wr_data[43-:4] = w_error_event_code;
					w_fifo_wr_data[39-:32] = cmd_paddr;
					w_fifo_wr_data[7-:8] = {4'h0, cmd_pprot, cmd_pwrite};
				end
				else if (w_generate_timeout_event) begin
					w_fifo_wr_valid = 1'b1;
					w_fifo_wr_data[47-:4] = ocelus_common_pkg_PktTypeTimeout;
					w_fifo_wr_data[43-:4] = w_timeout_event_code;
					w_fifo_wr_data[39-:32] = (w_has_active_trans ? r_trans_table[w_active_idx][274:243] : cmd_paddr);
					w_fifo_wr_data[7-:8] = {r_cmd_timeout_timer[7:0]};
				end
				else if (w_generate_perf_event) begin
					w_fifo_wr_valid = 1'b1;
					w_fifo_wr_data[47-:4] = ocelus_common_pkg_PktTypePerf;
					w_fifo_wr_data[43-:4] = (cmd_pwrite ? 8'h01 : 8'h00);
					w_fifo_wr_data[39-:32] = w_current_latency;
					w_fifo_wr_data[7-:8] = {4'h0, cmd_pprot, cmd_pwrite};
				end
				else if (w_generate_debug_event) begin
					w_fifo_wr_valid = 1'b1;
					w_fifo_wr_data[47-:4] = ocelus_common_pkg_PktTypeDebug;
					w_fifo_wr_data[43-:4] = 8'h01;
					w_fifo_wr_data[39-:32] = {28'h0000000, r_trans_state, w_next_trans_state};
					w_fifo_wr_data[7-:8] = {4'h0, cmd_pprot, cmd_pwrite};
				end
				else if (w_generate_completion_event) begin
					w_fifo_wr_valid = 1'b1;
					w_fifo_wr_data[47-:4] = ocelus_common_pkg_PktTypeCompletion;
					w_fifo_wr_data[43-:4] = 8'h00;
					w_fifo_wr_data[39-:32] = (w_has_active_trans ? r_trans_table[w_active_idx][274:243] : cmd_paddr);
					w_fifo_wr_data[7-:8] = (w_has_active_trans ? {4'h0, r_trans_table[w_active_idx][221:219], r_trans_table[w_active_idx][222]} : {4'h0, cmd_pprot, cmd_pwrite});
				end
			end
			reg w_monbus_pkt_valid;
			wire w_monbus_pkt_ready;
			reg [127:0] w_monbus_pkt_data;
			reg [63:0] w_monbus_pkt_ts;
			wire [127:0] w_fifo_pkt_data;
			assign w_fifo_pkt_data = ocelus_common_pkg_create_monitor_packet(w_fifo_rd_data[47-:4], 4'h2, {4'h0, w_fifo_rd_data[43-:4]}, 9'h000, UNIT_ID, AGENT_ID, {24'h000000, w_fifo_rd_data[7-:8], w_fifo_rd_data[39-:32]});
			wire w_addr_pkt_valid;
			wire [127:0] w_addr_pkt_data;
			wire [63:0] w_addr_pkt_timestamp;
			wire w_addr_pkt_ready;
			if (N_ADDR_RANGES > 0) begin : gen_addr_check
				apb_monitor_addr_check #(
					.N_ADDR_RANGES(N_ADDR_RANGES),
					.ADDR_WIDTH(ADDR_WIDTH),
					.UNIT_ID(UNIT_ID),
					.AGENT_ID(AGENT_ID)
				) addr_check(
					.clk(aclk),
					.aresetn(aresetn),
					.i_mon_time(i_mon_time),
					.cmd_paddr(cmd_paddr),
					.cmd_pwrite(cmd_pwrite),
					.cmd_valid(cmd_valid),
					.cmd_ready(cmd_ready),
					.cfg_addr_check_enable(cfg_addr_check_enable),
					.cfg_addr_range_enable(cfg_addr_range_enable),
					.cfg_addr_range_low(cfg_addr_range_low),
					.cfg_addr_range_high(cfg_addr_range_high),
					.addr_pkt_valid(w_addr_pkt_valid),
					.addr_pkt_ready(w_addr_pkt_ready),
					.addr_pkt_data(w_addr_pkt_data),
					.addr_pkt_timestamp(w_addr_pkt_timestamp)
				);
			end
			else begin : gen_no_addr_check
				assign w_addr_pkt_valid = 1'b0;
				assign w_addr_pkt_data = 1'sb0;
				assign w_addr_pkt_timestamp = 1'sb0;
			end
			always @(*) begin
				if (_sv2v_0)
					;
				if (w_fifo_rd_valid) begin
					w_monbus_pkt_valid = 1'b1;
					w_monbus_pkt_data = w_fifo_pkt_data;
					w_monbus_pkt_ts = i_mon_time;
				end
				else if (w_addr_pkt_valid) begin
					w_monbus_pkt_valid = 1'b1;
					w_monbus_pkt_data = w_addr_pkt_data;
					w_monbus_pkt_ts = w_addr_pkt_timestamp;
				end
				else begin
					w_monbus_pkt_valid = 1'b0;
					w_monbus_pkt_data = 1'sb0;
					w_monbus_pkt_ts = 1'sb0;
				end
			end
			assign w_fifo_rd_ready = w_monbus_pkt_ready && w_fifo_rd_valid;
			assign w_addr_pkt_ready = w_monbus_pkt_ready && !w_fifo_rd_valid;
			localparam signed [31:0] MONBUS_TOTAL_W = ocelus_common_pkg_MONBUS_PKT_WIDTH + ocelus_common_pkg_MONBUS_TS_WIDTH;
			wire [MONBUS_TOTAL_W - 1:0] w_skid_wr_data;
			wire [MONBUS_TOTAL_W - 1:0] w_skid_rd_data;
			assign w_skid_wr_data = {w_monbus_pkt_data, w_monbus_pkt_ts};
			gaxi_skid_buffer #(
				.DATA_WIDTH(MONBUS_TOTAL_W),
				.DEPTH(2)
			) monbus_skid_buffer(
				.axi_aclk(aclk),
				.axi_aresetn(aresetn),
				.wr_valid(w_monbus_pkt_valid),
				.wr_ready(w_monbus_pkt_ready),
				.wr_data(w_skid_wr_data),
				.rd_valid(monbus_valid),
				.rd_ready(monbus_ready),
				.rd_data(w_skid_rd_data),
				.count(),
				.rd_count()
			);
			assign monbus_packet = w_skid_rd_data[MONBUS_TOTAL_W - 1-:ocelus_common_pkg_MONBUS_PKT_WIDTH];
			assign monbus_timestamp = w_skid_rd_data[63:0];
		end
		else begin : gen_no_monitor
			assign monbus_valid = 1'b0;
			assign monbus_packet = 1'sb0;
			assign monbus_timestamp = 1'sb0;
			assign active_count = 8'h00;
			assign error_count = 16'h0000;
			assign transaction_count = 32'h00000000;
		end
	endgenerate
	initial _sv2v_0 = 0;
endmodule

module reset_sync (
	clk,
	rst_n,
	sync_rst_n
);
	reg _sv2v_0;
	parameter signed [31:0] N = 3;
	parameter [0:0] KEEP_ATTRS = 1'b1;
	parameter [0:0] IN_ACTIVE_LOW = 1'b1;
	parameter [0:0] OUT_ACTIVE_LOW = 1'b1;
	parameter [0:0] ASYNC_ASSERT = 1'b1;
	parameter [0:0] REPLICATED_OUT = 1'b0;
	input wire clk;
	input wire rst_n;
	output reg sync_rst_n;
	generate
		if (N < 2) begin : g_illegal
			initial $display("Error [%0t] /tmp/rds-canonical-repo-root/rtl/cdc/reset_sync.sv:261:17 - reset_sync.g_illegal.<unnamed_block>\n msg: ", $time, "reset_sync: N must be >= 2 (got %0d)", N);
		end
	endgenerate
	wire rst_in_h = (IN_ACTIVE_LOW ? ~rst_n : rst_n);
	wire w_sync_rst_h;
	generate
		if (ASYNC_ASSERT) begin : g_async_assert
			if (KEEP_ATTRS) begin : g_attrd
				(* ASYNC_REG = "TRUE", SHREG_EXTRACT = "NO" *) (* altera_attribute = "-name SYNCHRONIZER_IDENTIFICATION FORCED" *) reg [N - 1:0] r_sync_reg = 1'sb0;
				always @(posedge clk or posedge rst_in_h)
					if (rst_in_h)
						r_sync_reg <= 1'sb1;
					else
						r_sync_reg <= {r_sync_reg[N - 2:0], 1'b0};
				assign w_sync_rst_h = r_sync_reg[N - 1];
			end
			else begin : g_plain
				reg [N - 1:0] r_sync_reg = 1'sb0;
				always @(posedge clk or posedge rst_in_h)
					if (rst_in_h)
						r_sync_reg <= 1'sb1;
					else
						r_sync_reg <= {r_sync_reg[N - 2:0], 1'b0};
				assign w_sync_rst_h = r_sync_reg[N - 1];
			end
		end
		else begin : g_sync_only
			if (KEEP_ATTRS) begin : g_attrd
				(* ASYNC_REG = "TRUE", SHREG_EXTRACT = "NO" *) (* altera_attribute = "-name SYNCHRONIZER_IDENTIFICATION FORCED" *) reg [N - 1:0] r_sync_reg = 1'sb0;
				always @(posedge clk)
					if (rst_in_h)
						r_sync_reg <= 1'sb1;
					else
						r_sync_reg <= {r_sync_reg[N - 2:0], 1'b0};
				assign w_sync_rst_h = r_sync_reg[N - 1];
			end
			else begin : g_plain
				reg [N - 1:0] r_sync_reg = 1'sb0;
				always @(posedge clk)
					if (rst_in_h)
						r_sync_reg <= 1'sb1;
					else
						r_sync_reg <= {r_sync_reg[N - 2:0], 1'b0};
				assign w_sync_rst_h = r_sync_reg[N - 1];
			end
		end
		if (REPLICATED_OUT) begin : g_rep_out
			localparam [0:0] OUT_ASSERTED = (OUT_ACTIVE_LOW ? 1'b0 : 1'b1);
			wire w_out_next = (OUT_ACTIVE_LOW ? ~w_sync_rst_h : w_sync_rst_h);
			(* max_fanout = 512 *) reg r_out = OUT_ASSERTED;
			if (ASYNC_ASSERT) begin : g_async
				always @(posedge clk or posedge rst_in_h)
					if (rst_in_h)
						r_out <= OUT_ASSERTED;
					else
						r_out <= w_out_next;
			end
			else begin : g_sync
				always @(posedge clk)
					if (rst_in_h)
						r_out <= OUT_ASSERTED;
					else
						r_out <= w_out_next;
			end
			wire [1:1] sv2v_tmp_AFEC5;
			assign sv2v_tmp_AFEC5 = r_out;
			always @(*) sync_rst_n = sv2v_tmp_AFEC5;
		end
		else begin : g_comb_out
			always @(*) begin
				if (_sv2v_0)
					;
				sync_rst_n = (OUT_ACTIVE_LOW ? ~w_sync_rst_h : w_sync_rst_h);
			end
		end
	endgenerate
	initial _sv2v_0 = 0;
endmodule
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
module axi_split_combi (
	aclk,
	aresetn,
	current_addr,
	current_len,
	ax_size,
	alignment_mask,
	is_idle_state,
	transaction_valid,
	split_required,
	split_len,
	next_boundary_addr,
	remaining_len_after_split,
	new_split_needed
);
	parameter signed [31:0] AW = 32;
	parameter signed [31:0] DW = 32;
	input wire aclk;
	input wire aresetn;
	input wire [AW - 1:0] current_addr;
	input wire [7:0] current_len;
	input wire [2:0] ax_size;
	input wire [11:0] alignment_mask;
	input wire is_idle_state;
	input wire transaction_valid;
	output wire split_required;
	output wire [7:0] split_len;
	output wire [AW - 1:0] next_boundary_addr;
	output wire [7:0] remaining_len_after_split;
	output wire new_split_needed;
	localparam signed [31:0] BYTES_PER_BEAT = DW / 8;
	localparam signed [31:0] LOG2_BYTES_PER_BEAT = $clog2(BYTES_PER_BEAT);
	localparam signed [31:0] EXPECTED_AX_SIZE = LOG2_BYTES_PER_BEAT;
	function automatic signed [AW - 1:0] sv2v_cast_DE851_signed;
		input reg signed [AW - 1:0] inp;
		sv2v_cast_DE851_signed = inp;
	endfunction
	localparam [AW - 1:0] ADDR_ALIGN_MASK = sv2v_cast_DE851_signed(BYTES_PER_BEAT - 1);
	wire [AW - 1:0] total_bytes;
	wire [AW - 1:0] transaction_end_addr;
	wire [AW - 1:0] bytes_to_boundary;
	wire [AW - 1:0] beats_to_boundary;
	function automatic [AW - 1:0] sv2v_cast_DE851;
		input reg [AW - 1:0] inp;
		sv2v_cast_DE851 = inp;
	endfunction
	assign total_bytes = (sv2v_cast_DE851(current_len) + sv2v_cast_DE851_signed(1)) << ax_size;
	assign transaction_end_addr = (current_addr + total_bytes) - sv2v_cast_DE851_signed(1);
	wire [AW:0] w_next_boundary_ext;
	assign w_next_boundary_ext = {1'b0, current_addr | sv2v_cast_DE851(alignment_mask)} + 1'b1;
	assign next_boundary_addr = w_next_boundary_ext[AW - 1:0];
	assign bytes_to_boundary = next_boundary_addr - current_addr;
	assign beats_to_boundary = bytes_to_boundary >> ax_size;
	wire crosses_boundary;
	wire has_beats_before_boundary;
	wire beats_fit_before_boundary;
	assign crosses_boundary = {1'b0, transaction_end_addr} >= w_next_boundary_ext;
	assign has_beats_before_boundary = beats_to_boundary > 0;
	assign beats_fit_before_boundary = beats_to_boundary <= (sv2v_cast_DE851(current_len) + sv2v_cast_DE851_signed(1));
	assign split_required = (crosses_boundary && has_beats_before_boundary) && beats_fit_before_boundary;
	function automatic [7:0] sv2v_cast_8;
		input reg [7:0] inp;
		sv2v_cast_8 = inp;
	endfunction
	assign split_len = (split_required ? sv2v_cast_8(beats_to_boundary - sv2v_cast_DE851_signed(1)) : current_len);
	wire [AW - 1:0] split_beats_actual;
	wire [AW - 1:0] original_beats_total;
	wire [AW - 1:0] remaining_beats_actual;
	assign original_beats_total = sv2v_cast_DE851(current_len) + sv2v_cast_DE851_signed(1);
	assign split_beats_actual = (split_required ? beats_to_boundary : original_beats_total);
	assign remaining_beats_actual = (split_required ? original_beats_total - split_beats_actual : sv2v_cast_DE851_signed(0));
	assign remaining_len_after_split = (split_required ? (remaining_beats_actual > 0 ? sv2v_cast_8(remaining_beats_actual - sv2v_cast_DE851_signed(1)) : 8'sd0) : 8'sd0);
	assign new_split_needed = (split_required && is_idle_state) && transaction_valid;
	always @(posedge aclk)
		if ((aresetn && transaction_valid) && is_idle_state)
			;
	always @(posedge aclk)
		if (aresetn && transaction_valid) begin
			if (split_required)
				;
		end
endmodule
module axi_master_wr_splitter (
	aclk,
	aresetn,
	alignment_mask,
	m_axi_awid,
	m_axi_awaddr,
	m_axi_awlen,
	m_axi_awsize,
	m_axi_awburst,
	m_axi_awlock,
	m_axi_awcache,
	m_axi_awprot,
	m_axi_awqos,
	m_axi_awregion,
	m_axi_awuser,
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
	m_axi_buser,
	m_axi_bvalid,
	m_axi_bready,
	block_ready,
	fub_awid,
	fub_awaddr,
	fub_awlen,
	fub_awsize,
	fub_awburst,
	fub_awlock,
	fub_awcache,
	fub_awprot,
	fub_awqos,
	fub_awregion,
	fub_awuser,
	fub_awvalid,
	fub_awready,
	fub_wdata,
	fub_wstrb,
	fub_wlast,
	fub_wuser,
	fub_wvalid,
	fub_wready,
	fub_bid,
	fub_bresp,
	fub_buser,
	fub_bvalid,
	fub_bready,
	fub_split_addr,
	fub_split_id,
	fub_split_cnt,
	fub_split_valid,
	o_split_fifo_overflow,
	fub_split_ready
);
	reg _sv2v_0;
	parameter signed [31:0] AXI_ID_WIDTH = 8;
	parameter signed [31:0] AXI_ADDR_WIDTH = 32;
	parameter signed [31:0] AXI_DATA_WIDTH = 32;
	parameter signed [31:0] AXI_USER_WIDTH = 1;
	parameter signed [31:0] SPLIT_FIFO_DEPTH = 4;
	parameter signed [31:0] IW = AXI_ID_WIDTH;
	parameter signed [31:0] AW = AXI_ADDR_WIDTH;
	parameter signed [31:0] DW = AXI_DATA_WIDTH;
	parameter signed [31:0] UW = AXI_USER_WIDTH;
	input wire aclk;
	input wire aresetn;
	input wire [11:0] alignment_mask;
	output reg [IW - 1:0] m_axi_awid;
	output reg [AW - 1:0] m_axi_awaddr;
	output reg [7:0] m_axi_awlen;
	output reg [2:0] m_axi_awsize;
	output reg [1:0] m_axi_awburst;
	output reg m_axi_awlock;
	output reg [3:0] m_axi_awcache;
	output reg [2:0] m_axi_awprot;
	output reg [3:0] m_axi_awqos;
	output reg [3:0] m_axi_awregion;
	output reg [UW - 1:0] m_axi_awuser;
	output reg m_axi_awvalid;
	input wire m_axi_awready;
	output wire [DW - 1:0] m_axi_wdata;
	output wire [(DW / 8) - 1:0] m_axi_wstrb;
	output wire m_axi_wlast;
	output wire [UW - 1:0] m_axi_wuser;
	output wire m_axi_wvalid;
	input wire m_axi_wready;
	input wire [IW - 1:0] m_axi_bid;
	input wire [1:0] m_axi_bresp;
	input wire [UW - 1:0] m_axi_buser;
	input wire m_axi_bvalid;
	output reg m_axi_bready;
	input wire block_ready;
	input wire [IW - 1:0] fub_awid;
	input wire [AW - 1:0] fub_awaddr;
	input wire [7:0] fub_awlen;
	input wire [2:0] fub_awsize;
	input wire [1:0] fub_awburst;
	input wire fub_awlock;
	input wire [3:0] fub_awcache;
	input wire [2:0] fub_awprot;
	input wire [3:0] fub_awqos;
	input wire [3:0] fub_awregion;
	input wire [UW - 1:0] fub_awuser;
	input wire fub_awvalid;
	output reg fub_awready;
	input wire [DW - 1:0] fub_wdata;
	input wire [(DW / 8) - 1:0] fub_wstrb;
	input wire fub_wlast;
	input wire [UW - 1:0] fub_wuser;
	input wire fub_wvalid;
	output wire fub_wready;
	output reg [IW - 1:0] fub_bid;
	output reg [1:0] fub_bresp;
	output reg [UW - 1:0] fub_buser;
	output reg fub_bvalid;
	input wire fub_bready;
	output wire [AW - 1:0] fub_split_addr;
	output wire [IW - 1:0] fub_split_id;
	output wire [7:0] fub_split_cnt;
	output wire fub_split_valid;
	output wire o_split_fifo_overflow;
	input wire fub_split_ready;
	wire w_aresetn;
	reset_sync #(
		.N(3),
		.KEEP_ATTRS(1'b1),
		.IN_ACTIVE_LOW(1'b1),
		.OUT_ACTIVE_LOW(1'b1),
		.ASYNC_ASSERT(1'b1)
	) u_reset_sync(
		.clk(aclk),
		.rst_n(aresetn),
		.sync_rst_n(w_aresetn)
	);
	reg r_split_fifo_overflow;
	assign o_split_fifo_overflow = r_split_fifo_overflow;
	reg [1:0] r_split_state;
	reg [IW - 1:0] r_orig_awid;
	reg [AW - 1:0] r_orig_awaddr;
	reg [7:0] r_orig_awlen;
	reg [2:0] r_orig_awsize;
	reg [1:0] r_orig_awburst;
	reg r_orig_awlock;
	reg [3:0] r_orig_awcache;
	reg [2:0] r_orig_awprot;
	reg [3:0] r_orig_awqos;
	reg [3:0] r_orig_awregion;
	reg [UW - 1:0] r_orig_awuser;
	reg [AW - 1:0] r_current_addr;
	reg [7:0] r_current_len;
	reg [7:0] r_split_count;
	reg [7:0] r_expected_beats;
	reg [7:0] r_beat_counter;
	reg r_data_splitting;
	reg r_aw_issued;
	reg [7:0] r_expected_response_count;
	reg [7:0] r_received_response_count;
	reg r_waiting_for_responses;
	reg [IW - 1:0] r_original_txn_id;
	reg [1:0] r_consolidated_resp_status;
	reg [UW - 1:0] r_consolidated_buser;
	reg [AW - 1:0] w_current_addr;
	reg [7:0] w_current_len;
	reg [2:0] w_current_size;
	always @(*) begin
		if (_sv2v_0)
			;
		if (r_split_state == 2'b01) begin
			w_current_addr = fub_awaddr;
			w_current_len = fub_awlen;
			w_current_size = fub_awsize;
		end
		else begin
			w_current_addr = r_current_addr;
			w_current_len = r_current_len;
			w_current_size = r_orig_awsize;
		end
	end
	wire w_split_required;
	wire [7:0] w_split_len;
	wire [AW - 1:0] w_next_boundary_addr;
	wire [7:0] w_remaining_len_after_split;
	wire w_new_split_needed;
	axi_split_combi #(
		.AW(AW),
		.DW(DW)
	) inst_axi_split_combi(
		.aclk(aclk),
		.aresetn(w_aresetn),
		.current_addr(w_current_addr),
		.current_len(w_current_len),
		.ax_size(w_current_size),
		.alignment_mask(alignment_mask),
		.is_idle_state(r_split_state == 2'b01),
		.transaction_valid(fub_awvalid),
		.split_required(w_split_required),
		.split_len(w_split_len),
		.next_boundary_addr(w_next_boundary_addr),
		.remaining_len_after_split(w_remaining_len_after_split),
		.new_split_needed(w_new_split_needed)
	);
	wire w_is_final_split;
	assign w_is_final_split = (r_split_state == 2'b10) && !w_split_required;
	wire w_split_boundary_reached;
	reg w_generate_wlast;
	assign w_split_boundary_reached = (r_beat_counter + 1) >= r_expected_beats;
	always @(posedge aclk or negedge w_aresetn)
		if (!w_aresetn) begin
			r_split_state <= 2'b01;
			r_current_addr <= 1'sb0;
			r_current_len <= 1'sb0;
			r_split_count <= 8'd0;
			r_orig_awid <= 1'sb0;
			r_orig_awaddr <= 1'sb0;
			r_orig_awlen <= 1'sb0;
			r_orig_awsize <= 1'sb0;
			r_orig_awburst <= 1'sb0;
			r_orig_awlock <= 1'sb0;
			r_orig_awcache <= 1'sb0;
			r_orig_awprot <= 1'sb0;
			r_orig_awqos <= 1'sb0;
			r_orig_awregion <= 1'sb0;
			r_orig_awuser <= 1'sb0;
			r_expected_beats <= 1'sb0;
			r_beat_counter <= 1'sb0;
			r_data_splitting <= 1'b0;
			r_aw_issued <= 1'b0;
			r_expected_response_count <= 1'sb0;
			r_received_response_count <= 1'sb0;
			r_waiting_for_responses <= 1'b0;
			r_original_txn_id <= 1'sb0;
			r_consolidated_resp_status <= 2'b00;
			r_consolidated_buser <= 1'sb0;
		end
		else begin
			case (r_split_state)
				2'b01:
					if (((fub_awvalid && m_axi_awready) && !block_ready) && !r_waiting_for_responses) begin
						r_orig_awid <= fub_awid;
						r_orig_awaddr <= fub_awaddr;
						r_orig_awlen <= fub_awlen;
						r_orig_awsize <= fub_awsize;
						r_orig_awburst <= fub_awburst;
						r_orig_awlock <= fub_awlock;
						r_orig_awcache <= fub_awcache;
						r_orig_awprot <= fub_awprot;
						r_orig_awqos <= fub_awqos;
						r_orig_awregion <= fub_awregion;
						r_orig_awuser <= fub_awuser;
						r_original_txn_id <= fub_awid;
						r_consolidated_resp_status <= 2'b00;
						r_consolidated_buser <= fub_awuser;
						if (w_new_split_needed) begin
							r_split_state <= 2'b10;
							r_current_addr <= w_next_boundary_addr;
							r_current_len <= w_remaining_len_after_split;
							r_split_count <= 8'd2;
							r_expected_beats <= w_split_len + 1;
							r_beat_counter <= 1'sb0;
							r_data_splitting <= 1'b1;
							r_expected_response_count <= 8'd2;
							r_received_response_count <= 1'sb0;
							r_waiting_for_responses <= 1'b1;
						end
						else begin
							r_expected_beats <= fub_awlen + 1;
							r_beat_counter <= 1'sb0;
							r_data_splitting <= 1'b0;
							r_expected_response_count <= 8'd1;
							r_received_response_count <= 1'sb0;
							r_waiting_for_responses <= 1'b0;
						end
					end
				2'b10:
					if (m_axi_awvalid && m_axi_awready) begin
						if (w_split_required) begin
							r_current_addr <= w_next_boundary_addr;
							r_current_len <= w_remaining_len_after_split;
							r_split_count <= r_split_count + 8'd1;
							r_expected_response_count <= r_expected_response_count + 8'd1;
						end
						else begin
							r_split_state <= 2'b01;
							r_split_count <= 8'd0;
						end
					end
				default: r_split_state <= 2'b01;
			endcase
			if (m_axi_wvalid && m_axi_wready) begin
				r_beat_counter <= r_beat_counter + 1;
				if (w_split_boundary_reached) begin
					r_beat_counter <= 1'sb0;
					if (r_split_state == 2'b10) begin
						if (w_split_required)
							r_expected_beats <= w_split_len + 1;
						else
							r_expected_beats <= w_current_len + 1;
					end
					else
						r_data_splitting <= 1'b0;
				end
			end
			if (m_axi_awvalid && m_axi_awready)
				r_aw_issued <= 1'b1;
			if ((fub_wvalid && fub_wready) && fub_wlast)
				r_aw_issued <= 1'b0;
			if (m_axi_bvalid && m_axi_bready) begin
				r_received_response_count <= r_received_response_count + 8'd1;
				if (m_axi_bresp > r_consolidated_resp_status)
					r_consolidated_resp_status <= m_axi_bresp;
				if ((r_received_response_count + 8'd1) >= r_expected_response_count) begin
					r_waiting_for_responses <= 1'b0;
					r_received_response_count <= 1'sb0;
					r_expected_response_count <= 1'sb0;
				end
			end
		end
	always @(*) begin
		if (_sv2v_0)
			;
		m_axi_awaddr = w_current_addr;
		m_axi_awlen = (w_split_required ? w_split_len : w_current_len);
		if (r_split_state == 2'b01) begin
			m_axi_awid = fub_awid;
			m_axi_awsize = fub_awsize;
			m_axi_awburst = fub_awburst;
			m_axi_awlock = fub_awlock;
			m_axi_awcache = fub_awcache;
			m_axi_awprot = fub_awprot;
			m_axi_awqos = fub_awqos;
			m_axi_awregion = fub_awregion;
			m_axi_awuser = fub_awuser;
		end
		else begin
			m_axi_awid = r_orig_awid;
			m_axi_awsize = r_orig_awsize;
			m_axi_awburst = r_orig_awburst;
			m_axi_awlock = r_orig_awlock;
			m_axi_awcache = r_orig_awcache;
			m_axi_awprot = r_orig_awprot;
			m_axi_awqos = r_orig_awqos;
			m_axi_awregion = r_orig_awregion;
			m_axi_awuser = r_orig_awuser;
		end
		case (r_split_state)
			2'b01: m_axi_awvalid = (fub_awvalid && !block_ready) && !r_waiting_for_responses;
			2'b10: m_axi_awvalid = 1'b1;
			default: m_axi_awvalid = 1'b0;
		endcase
	end
	always @(*) begin
		if (_sv2v_0)
			;
		case (r_split_state)
			2'b01:
				if (w_new_split_needed)
					fub_awready = 1'b0;
				else
					fub_awready = (m_axi_awready && !block_ready) && !r_waiting_for_responses;
			2'b10: fub_awready = (w_is_final_split && m_axi_awready) && !block_ready;
			default: fub_awready = 1'b0;
		endcase
	end
	always @(*) begin
		if (_sv2v_0)
			;
		if (r_data_splitting)
			w_generate_wlast = fub_wvalid && w_split_boundary_reached;
		else
			w_generate_wlast = fub_wlast;
	end
	assign m_axi_wdata = fub_wdata;
	assign m_axi_wstrb = fub_wstrb;
	assign m_axi_wuser = fub_wuser;
	assign m_axi_wlast = w_generate_wlast;
	assign m_axi_wvalid = fub_wvalid && r_aw_issued;
	assign fub_wready = m_axi_wready && r_aw_issued;
	wire w_is_final_response;
	assign w_is_final_response = (r_received_response_count + 8'd1) >= r_expected_response_count;
	wire [1:0] w_resp_with_current;
	assign w_resp_with_current = (m_axi_bresp > r_consolidated_resp_status ? m_axi_bresp : r_consolidated_resp_status);
	always @(*) begin
		if (_sv2v_0)
			;
		if (r_waiting_for_responses) begin
			fub_bid = r_original_txn_id;
			fub_bresp = (w_is_final_response ? w_resp_with_current : 2'b00);
			fub_buser = r_consolidated_buser;
			fub_bvalid = m_axi_bvalid && w_is_final_response;
			m_axi_bready = fub_bready || !w_is_final_response;
		end
		else begin
			fub_bid = m_axi_bid;
			fub_bresp = m_axi_bresp;
			fub_buser = m_axi_buser;
			fub_bvalid = m_axi_bvalid;
			m_axi_bready = fub_bready;
		end
	end
	reg [(AW + IW) + 7:0] split_fifo_din;
	wire w_split_fifo_valid;
	wire w_split_fifo_ready;
	always @(posedge aclk or negedge w_aresetn)
		if (!w_aresetn)
			r_split_fifo_overflow <= 1'b0;
		else if (w_split_fifo_valid && !w_split_fifo_ready)
			r_split_fifo_overflow <= 1'b1;
	assign w_split_fifo_valid = fub_awvalid && fub_awready;
	always @(*) begin
		if (_sv2v_0)
			;
		if (r_split_state == 2'b01)
			split_fifo_din = {fub_awaddr, fub_awid, (w_new_split_needed ? 8'd2 : 8'd1)};
		else
			split_fifo_din = {r_orig_awaddr, r_orig_awid, r_split_count};
	end
	gaxi_fifo_sync #(
		.REGISTERED(0),
		.DATA_WIDTH((AW + IW) + 8),
		.DEPTH(SPLIT_FIFO_DEPTH)
	) inst_split_info_fifo(
		.axi_aclk(aclk),
		.axi_aresetn(w_aresetn),
		.wr_valid(w_split_fifo_valid),
		.wr_data(split_fifo_din),
		.rd_ready(fub_split_ready),
		.rd_valid(fub_split_valid),
		.rd_data({fub_split_addr, fub_split_id, fub_split_cnt}),
		.wr_ready(w_split_fifo_ready),
		.count()
	);
	always @(posedge aclk)
		if (w_aresetn) begin
			if (((r_split_state == 2'b01) && fub_awvalid) && w_new_split_needed)
				;
			if ((r_split_state == 2'b10) && !w_is_final_split)
				;
			if (r_split_state == 2'b10)
				;
			if (r_waiting_for_responses) begin
				if (m_axi_bvalid && !w_is_final_response)
					;
				if (m_axi_bvalid && !w_is_final_response)
					;
			end
			if (w_split_fifo_valid)
				;
			if (r_data_splitting && m_axi_wvalid)
				;
			if (((r_data_splitting && m_axi_wvalid) && m_axi_wready) && m_axi_wlast)
				;
		end
	initial _sv2v_0 = 0;
endmodule

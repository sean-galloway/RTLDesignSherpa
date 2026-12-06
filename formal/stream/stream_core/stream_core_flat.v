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
module axi4_master_rd (
	aclk,
	aresetn,
	fub_axi_arid,
	fub_axi_araddr,
	fub_axi_arlen,
	fub_axi_arsize,
	fub_axi_arburst,
	fub_axi_arlock,
	fub_axi_arcache,
	fub_axi_arprot,
	fub_axi_arqos,
	fub_axi_arregion,
	fub_axi_aruser,
	fub_axi_arvalid,
	fub_axi_arready,
	fub_axi_rid,
	fub_axi_rdata,
	fub_axi_rresp,
	fub_axi_rlast,
	fub_axi_ruser,
	fub_axi_rvalid,
	fub_axi_rready,
	m_axi_arid,
	m_axi_araddr,
	m_axi_arlen,
	m_axi_arsize,
	m_axi_arburst,
	m_axi_arlock,
	m_axi_arcache,
	m_axi_arprot,
	m_axi_arqos,
	m_axi_arregion,
	m_axi_aruser,
	m_axi_arvalid,
	m_axi_arready,
	m_axi_rid,
	m_axi_rdata,
	m_axi_rresp,
	m_axi_rlast,
	m_axi_ruser,
	m_axi_rvalid,
	m_axi_rready,
	busy
);
	parameter signed [31:0] SKID_DEPTH_AR = 2;
	parameter signed [31:0] SKID_DEPTH_R = 4;
	parameter signed [31:0] AXI_ID_WIDTH = 8;
	parameter signed [31:0] AXI_ADDR_WIDTH = 32;
	parameter signed [31:0] AXI_DATA_WIDTH = 32;
	parameter signed [31:0] AXI_USER_WIDTH = 1;
	parameter signed [31:0] AXI_WSTRB_WIDTH = AXI_DATA_WIDTH / 8;
	parameter signed [31:0] AW = AXI_ADDR_WIDTH;
	parameter signed [31:0] DW = AXI_DATA_WIDTH;
	parameter signed [31:0] IW = AXI_ID_WIDTH;
	parameter signed [31:0] SW = AXI_WSTRB_WIDTH;
	parameter signed [31:0] UW = AXI_USER_WIDTH;
	parameter signed [31:0] ARSize = ((IW + AW) + 29) + UW;
	parameter signed [31:0] RSize = ((IW + DW) + 3) + UW;
	input wire aclk;
	input wire aresetn;
	input wire [IW - 1:0] fub_axi_arid;
	input wire [AW - 1:0] fub_axi_araddr;
	input wire [7:0] fub_axi_arlen;
	input wire [2:0] fub_axi_arsize;
	input wire [1:0] fub_axi_arburst;
	input wire fub_axi_arlock;
	input wire [3:0] fub_axi_arcache;
	input wire [2:0] fub_axi_arprot;
	input wire [3:0] fub_axi_arqos;
	input wire [3:0] fub_axi_arregion;
	input wire [UW - 1:0] fub_axi_aruser;
	input wire fub_axi_arvalid;
	output wire fub_axi_arready;
	output wire [IW - 1:0] fub_axi_rid;
	output wire [DW - 1:0] fub_axi_rdata;
	output wire [1:0] fub_axi_rresp;
	output wire fub_axi_rlast;
	output wire [UW - 1:0] fub_axi_ruser;
	output wire fub_axi_rvalid;
	input wire fub_axi_rready;
	output wire [IW - 1:0] m_axi_arid;
	output wire [AW - 1:0] m_axi_araddr;
	output wire [7:0] m_axi_arlen;
	output wire [2:0] m_axi_arsize;
	output wire [1:0] m_axi_arburst;
	output wire m_axi_arlock;
	output wire [3:0] m_axi_arcache;
	output wire [2:0] m_axi_arprot;
	output wire [3:0] m_axi_arqos;
	output wire [3:0] m_axi_arregion;
	output wire [UW - 1:0] m_axi_aruser;
	output wire m_axi_arvalid;
	input wire m_axi_arready;
	input wire [IW - 1:0] m_axi_rid;
	input wire [DW - 1:0] m_axi_rdata;
	input wire [1:0] m_axi_rresp;
	input wire m_axi_rlast;
	input wire [UW - 1:0] m_axi_ruser;
	input wire m_axi_rvalid;
	output wire m_axi_rready;
	output wire busy;
	wire [3:0] int_ar_count;
	wire [ARSize - 1:0] int_ar_pkt;
	wire int_skid_arvalid;
	wire int_skid_arready;
	wire [3:0] int_r_count;
	wire [RSize - 1:0] int_r_pkt;
	wire int_skid_rvalid;
	wire int_skid_rready;
	assign busy = (((int_ar_count > 0) || (int_r_count > 0)) || fub_axi_arvalid) || m_axi_rvalid;
	gaxi_skid_buffer #(
		.DEPTH(SKID_DEPTH_AR),
		.DATA_WIDTH(ARSize)
	) ar_channel(
		.axi_aclk(aclk),
		.axi_aresetn(aresetn),
		.wr_valid(fub_axi_arvalid),
		.wr_ready(fub_axi_arready),
		.wr_data({fub_axi_arid, fub_axi_araddr, fub_axi_arlen, fub_axi_arsize, fub_axi_arburst, fub_axi_arlock, fub_axi_arcache, fub_axi_arprot, fub_axi_arqos, fub_axi_arregion, fub_axi_aruser}),
		.rd_valid(int_skid_arvalid),
		.rd_ready(int_skid_arready),
		.rd_count(int_ar_count),
		.rd_data(int_ar_pkt),
		.count()
	);
	assign {m_axi_arid, m_axi_araddr, m_axi_arlen, m_axi_arsize, m_axi_arburst, m_axi_arlock, m_axi_arcache, m_axi_arprot, m_axi_arqos, m_axi_arregion, m_axi_aruser} = int_ar_pkt;
	assign m_axi_arvalid = int_skid_arvalid;
	assign int_skid_arready = m_axi_arready;
	gaxi_skid_buffer #(
		.DEPTH(SKID_DEPTH_R),
		.DATA_WIDTH(RSize)
	) r_channel(
		.axi_aclk(aclk),
		.axi_aresetn(aresetn),
		.wr_valid(m_axi_rvalid),
		.wr_ready(m_axi_rready),
		.wr_data({m_axi_rid, m_axi_rdata, m_axi_rresp, m_axi_rlast, m_axi_ruser}),
		.rd_valid(int_skid_rvalid),
		.rd_ready(int_skid_rready),
		.rd_count(int_r_count),
		.rd_data({fub_axi_rid, fub_axi_rdata, fub_axi_rresp, fub_axi_rlast, fub_axi_ruser}),
		.count()
	);
	assign fub_axi_rvalid = int_skid_rvalid;
	assign int_skid_rready = fub_axi_rready;
endmodule
module axi4_master_wr (
	aclk,
	aresetn,
	fub_axi_awid,
	fub_axi_awaddr,
	fub_axi_awlen,
	fub_axi_awsize,
	fub_axi_awburst,
	fub_axi_awlock,
	fub_axi_awcache,
	fub_axi_awprot,
	fub_axi_awqos,
	fub_axi_awregion,
	fub_axi_awuser,
	fub_axi_awvalid,
	fub_axi_awready,
	fub_axi_wdata,
	fub_axi_wstrb,
	fub_axi_wlast,
	fub_axi_wuser,
	fub_axi_wvalid,
	fub_axi_wready,
	fub_axi_bid,
	fub_axi_bresp,
	fub_axi_buser,
	fub_axi_bvalid,
	fub_axi_bready,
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
	busy
);
	parameter signed [31:0] SKID_DEPTH_AW = 2;
	parameter signed [31:0] SKID_DEPTH_W = 4;
	parameter signed [31:0] SKID_DEPTH_B = 2;
	parameter signed [31:0] AXI_ID_WIDTH = 8;
	parameter signed [31:0] AXI_ADDR_WIDTH = 32;
	parameter signed [31:0] AXI_DATA_WIDTH = 32;
	parameter signed [31:0] AXI_USER_WIDTH = 1;
	parameter signed [31:0] AXI_WSTRB_WIDTH = AXI_DATA_WIDTH / 8;
	parameter signed [31:0] AW = AXI_ADDR_WIDTH;
	parameter signed [31:0] DW = AXI_DATA_WIDTH;
	parameter signed [31:0] IW = AXI_ID_WIDTH;
	parameter signed [31:0] SW = AXI_WSTRB_WIDTH;
	parameter signed [31:0] UW = AXI_USER_WIDTH;
	parameter signed [31:0] AWSize = ((IW + AW) + 29) + UW;
	parameter signed [31:0] WSize = ((DW + SW) + 1) + UW;
	parameter signed [31:0] BSize = (IW + 2) + UW;
	input wire aclk;
	input wire aresetn;
	input wire [IW - 1:0] fub_axi_awid;
	input wire [AW - 1:0] fub_axi_awaddr;
	input wire [7:0] fub_axi_awlen;
	input wire [2:0] fub_axi_awsize;
	input wire [1:0] fub_axi_awburst;
	input wire fub_axi_awlock;
	input wire [3:0] fub_axi_awcache;
	input wire [2:0] fub_axi_awprot;
	input wire [3:0] fub_axi_awqos;
	input wire [3:0] fub_axi_awregion;
	input wire [UW - 1:0] fub_axi_awuser;
	input wire fub_axi_awvalid;
	output wire fub_axi_awready;
	input wire [DW - 1:0] fub_axi_wdata;
	input wire [SW - 1:0] fub_axi_wstrb;
	input wire fub_axi_wlast;
	input wire [UW - 1:0] fub_axi_wuser;
	input wire fub_axi_wvalid;
	output wire fub_axi_wready;
	output wire [IW - 1:0] fub_axi_bid;
	output wire [1:0] fub_axi_bresp;
	output wire [UW - 1:0] fub_axi_buser;
	output wire fub_axi_bvalid;
	input wire fub_axi_bready;
	output wire [IW - 1:0] m_axi_awid;
	output wire [AW - 1:0] m_axi_awaddr;
	output wire [7:0] m_axi_awlen;
	output wire [2:0] m_axi_awsize;
	output wire [1:0] m_axi_awburst;
	output wire m_axi_awlock;
	output wire [3:0] m_axi_awcache;
	output wire [2:0] m_axi_awprot;
	output wire [3:0] m_axi_awqos;
	output wire [3:0] m_axi_awregion;
	output wire [UW - 1:0] m_axi_awuser;
	output wire m_axi_awvalid;
	input wire m_axi_awready;
	output wire [DW - 1:0] m_axi_wdata;
	output wire [SW - 1:0] m_axi_wstrb;
	output wire m_axi_wlast;
	output wire [UW - 1:0] m_axi_wuser;
	output wire m_axi_wvalid;
	input wire m_axi_wready;
	input wire [IW - 1:0] m_axi_bid;
	input wire [1:0] m_axi_bresp;
	input wire [UW - 1:0] m_axi_buser;
	input wire m_axi_bvalid;
	output wire m_axi_bready;
	output wire busy;
	wire [3:0] int_aw_count;
	wire [AWSize - 1:0] int_aw_pkt;
	wire int_skid_awvalid;
	wire int_skid_awready;
	wire [3:0] int_w_count;
	wire [WSize - 1:0] int_w_pkt;
	wire int_skid_wvalid;
	wire int_skid_wready;
	wire [3:0] int_b_count;
	wire [BSize - 1:0] int_b_pkt;
	wire int_skid_bvalid;
	wire int_skid_bready;
	assign busy = (((((int_aw_count > 0) || (int_w_count > 0)) || (int_b_count > 0)) || fub_axi_awvalid) || fub_axi_wvalid) || m_axi_bvalid;
	gaxi_skid_buffer #(
		.DEPTH(SKID_DEPTH_AW),
		.DATA_WIDTH(AWSize)
	) aw_channel(
		.axi_aclk(aclk),
		.axi_aresetn(aresetn),
		.wr_valid(fub_axi_awvalid),
		.wr_ready(fub_axi_awready),
		.wr_data({fub_axi_awid, fub_axi_awaddr, fub_axi_awlen, fub_axi_awsize, fub_axi_awburst, fub_axi_awlock, fub_axi_awcache, fub_axi_awprot, fub_axi_awqos, fub_axi_awregion, fub_axi_awuser}),
		.rd_valid(int_skid_awvalid),
		.rd_ready(int_skid_awready),
		.rd_count(int_aw_count),
		.rd_data(int_aw_pkt),
		.count()
	);
	assign {m_axi_awid, m_axi_awaddr, m_axi_awlen, m_axi_awsize, m_axi_awburst, m_axi_awlock, m_axi_awcache, m_axi_awprot, m_axi_awqos, m_axi_awregion, m_axi_awuser} = int_aw_pkt;
	assign m_axi_awvalid = int_skid_awvalid;
	assign int_skid_awready = m_axi_awready;
	gaxi_skid_buffer #(
		.DEPTH(SKID_DEPTH_W),
		.DATA_WIDTH(WSize)
	) w_channel(
		.axi_aclk(aclk),
		.axi_aresetn(aresetn),
		.wr_valid(fub_axi_wvalid),
		.wr_ready(fub_axi_wready),
		.wr_data({fub_axi_wdata, fub_axi_wstrb, fub_axi_wlast, fub_axi_wuser}),
		.rd_valid(int_skid_wvalid),
		.rd_ready(int_skid_wready),
		.rd_count(int_w_count),
		.rd_data(int_w_pkt),
		.count()
	);
	assign {m_axi_wdata, m_axi_wstrb, m_axi_wlast, m_axi_wuser} = int_w_pkt;
	assign m_axi_wvalid = int_skid_wvalid;
	assign int_skid_wready = m_axi_wready;
	gaxi_skid_buffer #(
		.DEPTH(SKID_DEPTH_B),
		.DATA_WIDTH(BSize)
	) b_channel(
		.axi_aclk(aclk),
		.axi_aresetn(aresetn),
		.wr_valid(m_axi_bvalid),
		.wr_ready(m_axi_bready),
		.wr_data({m_axi_bid, m_axi_bresp, m_axi_buser}),
		.rd_valid(int_skid_bvalid),
		.rd_ready(int_skid_bready),
		.rd_count(int_b_count),
		.rd_data({fub_axi_bid, fub_axi_bresp, fub_axi_buser}),
		.count()
	);
	assign fub_axi_bvalid = int_skid_bvalid;
	assign int_skid_bready = fub_axi_bready;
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
	genvar _gv_gi_2;
	function automatic signed [DIV_WIDTH - 1:0] sv2v_cast_DC41E_signed;
		input reg signed [DIV_WIDTH - 1:0] inp;
		sv2v_cast_DC41E_signed = inp;
	endfunction
	generate
		for (_gv_gi_2 = 0; _gv_gi_2 < NUM_FREQ_ENTRIES; _gv_gi_2 = _gv_gi_2 + 1) begin : gen_div_entry
			localparam gi = _gv_gi_2;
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
module axi_monitor_addr_check (
	clk,
	aresetn,
	i_mon_time,
	cmd_addr,
	cmd_id,
	cmd_valid,
	cmd_ready,
	cfg_addr_check_enable,
	cfg_debug_enable,
	cfg_error_enable,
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
	parameter signed [31:0] ID_WIDTH = 6;
	parameter [7:0] UNIT_ID = 8'h00;
	parameter [15:0] AGENT_ID = 16'h0000;
	parameter [0:0] IS_READ = 1'b1;
	parameter [N_ADDR_RANGES - 1:0] ADDR_RANGE_IS_ERROR = 1'sb0;
	parameter signed [31:0] M = ADDR_WIDTH;
	parameter signed [31:0] IW = ID_WIDTH;
	input wire clk;
	input wire aresetn;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	input wire [M - 1:0] cmd_addr;
	input wire [IW - 1:0] cmd_id;
	input wire cmd_valid;
	input wire cmd_ready;
	input wire cfg_addr_check_enable;
	input wire cfg_debug_enable;
	input wire cfg_error_enable;
	input wire [N_ADDR_RANGES - 1:0] cfg_addr_range_enable;
	input wire [(N_ADDR_RANGES * M) - 1:0] cfg_addr_range_low;
	input wire [(N_ADDR_RANGES * M) - 1:0] cfg_addr_range_high;
	output wire addr_pkt_valid;
	input wire addr_pkt_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] addr_pkt_data;
	output wire [63:0] addr_pkt_timestamp;
	wire cmd_fire;
	reg [N_ADDR_RANGES - 1:0] raw_hit;
	assign cmd_fire = (cmd_valid && cmd_ready) && cfg_addr_check_enable;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_1
			reg signed [31:0] i;
			for (i = 0; i < N_ADDR_RANGES; i = i + 1)
				raw_hit[i] = (cfg_addr_range_enable[i] && (cmd_addr >= cfg_addr_range_low[i * M+:M])) && (cmd_addr <= cfg_addr_range_high[i * M+:M]);
		end
	end
	reg [N_ADDR_RANGES - 1:0] debug_hit;
	reg [N_ADDR_RANGES - 1:0] err_range_en;
	wire err_hit;
	wire err_ranges_exist;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_2
			reg signed [31:0] i;
			for (i = 0; i < N_ADDR_RANGES; i = i + 1)
				begin
					debug_hit[i] = raw_hit[i] && !ADDR_RANGE_IS_ERROR[i];
					err_range_en[i] = cfg_addr_range_enable[i] && ADDR_RANGE_IS_ERROR[i];
				end
		end
	end
	assign err_hit = |(raw_hit & ADDR_RANGE_IS_ERROR);
	assign err_ranges_exist = |err_range_en;
	reg [N_ADDR_RANGES - 1:0] match_set;
	wire miss_set;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_3
			reg signed [31:0] i;
			for (i = 0; i < N_ADDR_RANGES; i = i + 1)
				match_set[i] = (cmd_fire && cfg_debug_enable) && debug_hit[i];
		end
	end
	assign miss_set = ((cmd_fire && cfg_error_enable) && err_ranges_exist) && !err_hit;
	reg [N_ADDR_RANGES - 1:0] r_match_pending;
	reg [(N_ADDR_RANGES * M) - 1:0] r_match_addr;
	reg [(N_ADDR_RANGES * IW) - 1:0] r_match_id;
	reg r_miss_pending;
	reg [M - 1:0] r_miss_addr;
	reg [IW - 1:0] r_miss_id;
	wire [N_ADDR_RANGES - 1:0] match_emit_oh;
	wire match_emit_any;
	reg [3:0] match_emit_idx;
	assign match_emit_any = |r_match_pending;
	reg [N_ADDR_RANGES - 1:0] w_match_pick;
	always @(*) begin
		if (_sv2v_0)
			;
		w_match_pick = 1'sb0;
		begin : sv2v_autoblock_4
			reg signed [31:0] i;
			for (i = 0; i < N_ADDR_RANGES; i = i + 1)
				if (r_match_pending[i] && (w_match_pick == {N_ADDR_RANGES {1'sb0}}))
					w_match_pick[i] = 1'b1;
		end
	end
	reg [N_ADDR_RANGES - 1:0] r_emit_hold;
	reg r_emit_hold_miss;
	reg r_emit_held;
	assign match_emit_oh = (r_emit_held ? r_emit_hold : w_match_pick);
	function automatic signed [3:0] sv2v_cast_4_signed;
		input reg signed [3:0] inp;
		sv2v_cast_4_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		match_emit_idx = 4'h0;
		begin : sv2v_autoblock_5
			reg signed [31:0] i;
			for (i = 0; i < N_ADDR_RANGES; i = i + 1)
				if (match_emit_oh[i])
					match_emit_idx = sv2v_cast_4_signed(i);
		end
	end
	reg [N_ADDR_RANGES - 1:0] r_shadow_valid;
	reg [(N_ADDR_RANGES * M) - 1:0] r_shadow_addr;
	reg [(N_ADDR_RANGES * IW) - 1:0] r_shadow_id;
	reg r_miss_shadow_valid;
	reg [M - 1:0] r_miss_shadow_addr;
	reg [IW - 1:0] r_miss_shadow_id;
	wire emit_is_miss;
	assign emit_is_miss = (r_emit_held ? r_emit_hold_miss : r_miss_pending);
	assign addr_pkt_valid = (r_miss_pending || match_emit_any) && cfg_addr_check_enable;
	wire accept;
	assign accept = addr_pkt_valid && addr_pkt_ready;
	wire w_miss_presented;
	wire w_miss_accept;
	assign w_miss_presented = addr_pkt_valid && emit_is_miss;
	assign w_miss_accept = accept && emit_is_miss;
	reg [N_ADDR_RANGES - 1:0] w_presented;
	reg [N_ADDR_RANGES - 1:0] w_range_accept;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_6
			reg signed [31:0] i;
			for (i = 0; i < N_ADDR_RANGES; i = i + 1)
				begin
					w_presented[i] = (addr_pkt_valid && !emit_is_miss) && match_emit_oh[i];
					w_range_accept[i] = (accept && !emit_is_miss) && match_emit_oh[i];
				end
		end
	end
	always @(posedge clk or negedge aresetn)
		if (!aresetn) begin
			r_match_pending <= 1'sb0;
			r_emit_hold <= 1'sb0;
			r_emit_hold_miss <= 1'b0;
			r_emit_held <= 1'b0;
			r_shadow_valid <= 1'sb0;
			r_shadow_addr <= 1'sb0;
			r_shadow_id <= 1'sb0;
			r_match_addr <= 1'sb0;
			r_match_id <= 1'sb0;
			r_miss_pending <= 1'b0;
			r_miss_addr <= 1'sb0;
			r_miss_id <= 1'sb0;
			r_miss_shadow_valid <= 1'b0;
			r_miss_shadow_addr <= 1'sb0;
			r_miss_shadow_id <= 1'sb0;
		end
		else begin
			if (accept)
				r_emit_held <= 1'b0;
			else if (addr_pkt_valid && !addr_pkt_ready) begin
				r_emit_held <= 1'b1;
				r_emit_hold <= match_emit_oh;
				r_emit_hold_miss <= emit_is_miss;
			end
			begin : sv2v_autoblock_7
				reg signed [31:0] i;
				for (i = 0; i < N_ADDR_RANGES; i = i + 1)
					if (w_range_accept[i]) begin
						if (match_set[i]) begin
							r_match_addr[i * M+:M] <= cmd_addr;
							r_match_id[i * IW+:IW] <= cmd_id;
						end
						else if (r_shadow_valid[i]) begin
							r_match_addr[i * M+:M] <= r_shadow_addr[i * M+:M];
							r_match_id[i * IW+:IW] <= r_shadow_id[i * IW+:IW];
						end
					end
					else if (match_set[i] && !w_presented[i]) begin
						r_match_addr[i * M+:M] <= cmd_addr;
						r_match_id[i * IW+:IW] <= cmd_id;
					end
			end
			begin : sv2v_autoblock_8
				reg signed [31:0] i;
				for (i = 0; i < N_ADDR_RANGES; i = i + 1)
					if (w_range_accept[i])
						r_shadow_valid[i] <= 1'b0;
					else if (match_set[i] && w_presented[i]) begin
						r_shadow_valid[i] <= 1'b1;
						r_shadow_addr[i * M+:M] <= cmd_addr;
						r_shadow_id[i * IW+:IW] <= cmd_id;
					end
			end
			begin : sv2v_autoblock_9
				reg signed [31:0] i;
				for (i = 0; i < N_ADDR_RANGES; i = i + 1)
					if (match_set[i])
						r_match_pending[i] <= 1'b1;
					else if (w_range_accept[i])
						r_match_pending[i] <= r_shadow_valid[i];
			end
			if (w_miss_accept) begin
				if (miss_set) begin
					r_miss_addr <= cmd_addr;
					r_miss_id <= cmd_id;
				end
				else if (r_miss_shadow_valid) begin
					r_miss_addr <= r_miss_shadow_addr;
					r_miss_id <= r_miss_shadow_id;
				end
			end
			else if (miss_set && !w_miss_presented) begin
				r_miss_addr <= cmd_addr;
				r_miss_id <= cmd_id;
			end
			if (w_miss_accept)
				r_miss_shadow_valid <= 1'b0;
			else if (miss_set && w_miss_presented) begin
				r_miss_shadow_valid <= 1'b1;
				r_miss_shadow_addr <= cmd_addr;
				r_miss_shadow_id <= cmd_id;
			end
			if (miss_set)
				r_miss_pending <= 1'b1;
			else if (w_miss_accept && !r_miss_shadow_valid)
				r_miss_pending <= 1'b0;
		end
	localparam [3:0] MISS_RANGE_SENTINEL = 4'hf;
	reg [3:0] pkt_type_field;
	reg [7:0] event_code_field;
	reg [3:0] emit_idx;
	reg [M - 1:0] emit_addr;
	reg [IW - 1:0] emit_id;
	wire [8:0] channel_id_field;
	wire [63:0] event_data_field;
	wire [59:0] addr_payload;
	localparam [3:0] ocelus_common_pkg_PktTypeAddrMatch = 4'h8;
	localparam [3:0] ocelus_common_pkg_PktTypeError = 4'h0;
	always @(*) begin
		if (_sv2v_0)
			;
		if (emit_is_miss) begin
			pkt_type_field = ocelus_common_pkg_PktTypeError;
			event_code_field = 8'h0d;
			emit_idx = MISS_RANGE_SENTINEL;
			emit_addr = r_miss_addr;
			emit_id = r_miss_id;
		end
		else begin
			pkt_type_field = ocelus_common_pkg_PktTypeAddrMatch;
			event_code_field = 8'h01;
			emit_idx = match_emit_idx;
			emit_addr = 1'sb0;
			emit_id = 1'sb0;
			begin : sv2v_autoblock_10
				reg signed [31:0] i;
				for (i = 0; i < N_ADDR_RANGES; i = i + 1)
					if (match_emit_oh[i]) begin
						emit_addr = r_match_addr[i * M+:M];
						emit_id = r_match_id[i * IW+:IW];
					end
			end
		end
	end
	generate
		if (IW >= 9) begin : g_chan_id_wide
			assign channel_id_field = emit_id[8:0];
		end
		else begin : g_chan_id_narrow
			assign channel_id_field = {{9 - IW {1'b0}}, emit_id};
		end
		if (M >= 60) begin : g_addr_wide
			assign addr_payload = emit_addr[59:0];
		end
		else begin : g_addr_narrow
			assign addr_payload = {{60 - M {1'b0}}, emit_addr};
		end
	endgenerate
	assign event_data_field = {emit_idx[3:0], addr_payload};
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
	assign addr_pkt_data = ocelus_common_pkg_create_monitor_packet(pkt_type_field, 4'h0, event_code_field, channel_id_field, UNIT_ID, AGENT_ID, event_data_field);
	assign addr_pkt_timestamp = i_mon_time;
	initial _sv2v_0 = 0;
endmodule
module axi_monitor_lite (
	aclk,
	aresetn,
	clear,
	i_mon_time,
	cmd_addr,
	cmd_id,
	cmd_len,
	cmd_valid,
	cmd_ready,
	data_id,
	data_last,
	data_resp,
	data_valid,
	data_ready,
	resp_id,
	resp_code,
	resp_valid,
	resp_ready,
	cfg_freq_sel,
	cfg_timeout_cnt,
	cfg_error_enable,
	cfg_compl_enable,
	cfg_timeout_enable,
	cfg_threshold_enable,
	cfg_active_trans_threshold,
	cfg_latency_threshold,
	cfg_axi_pkt_mask,
	cfg_addr_check_enable,
	cfg_addr_match_enable,
	cfg_addr_range_enable,
	cfg_addr_range_low,
	cfg_addr_range_high,
	monbus_valid,
	monbus_ready,
	monbus_packet,
	monbus_timestamp,
	active_count,
	busy,
	perf_completed_count,
	perf_error_count,
	dropped_count,
	refused_count
);
	reg _sv2v_0;
	parameter [7:0] UNIT_ID = 8'h09;
	parameter [15:0] AGENT_ID = 16'h0063;
	parameter signed [31:0] MAX_TRANSACTIONS = 8;
	parameter signed [31:0] ADDR_WIDTH = 32;
	parameter signed [31:0] ID_WIDTH = 8;
	parameter [0:0] IS_READ = 1'b1;
	parameter [0:0] IS_AXI = 1'b1;
	parameter signed [31:0] TS_WIDTH = 16;
	parameter signed [31:0] AGE_WIDTH = 16;
	parameter signed [31:0] OUT_DEPTH = 4;
	parameter signed [31:0] WSEQ_WIDTH = 8;
	parameter signed [31:0] EARLY_BURSTS = 1;
	parameter signed [31:0] N_ADDR_RANGES = 0;
	parameter [(N_ADDR_RANGES > 0 ? N_ADDR_RANGES : 1) - 1:0] ADDR_RANGE_IS_ERROR = 1'sb0;
	parameter signed [31:0] CFI_MIN_FREQ_MHZ = 5;
	parameter signed [31:0] CFI_MAX_FREQ_MHZ = 220;
	parameter signed [31:0] CFI_NUM_FREQ_ENTRIES = 16;
	parameter signed [31:0] CFI_FREQ_STRATEGY = 0;
	parameter signed [31:0] N = MAX_TRANSACTIONS;
	parameter signed [31:0] AW = ADDR_WIDTH;
	parameter signed [31:0] IW = (ID_WIDTH > 0 ? ID_WIDTH : 1);
	parameter signed [31:0] SW = (N > 1 ? $clog2(N) : 1);
	parameter signed [31:0] CW = $clog2(N + 1);
	parameter signed [31:0] SELW = (CFI_NUM_FREQ_ENTRIES > 1 ? $clog2(CFI_NUM_FREQ_ENTRIES) : 1);
	parameter signed [31:0] NAR = (N_ADDR_RANGES > 0 ? N_ADDR_RANGES : 1);
	input wire aclk;
	input wire aresetn;
	input wire clear;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	input wire [AW - 1:0] cmd_addr;
	input wire [IW - 1:0] cmd_id;
	input wire [7:0] cmd_len;
	input wire cmd_valid;
	input wire cmd_ready;
	input wire [IW - 1:0] data_id;
	input wire data_last;
	input wire [1:0] data_resp;
	input wire data_valid;
	input wire data_ready;
	input wire [IW - 1:0] resp_id;
	input wire [1:0] resp_code;
	input wire resp_valid;
	input wire resp_ready;
	input wire [SELW - 1:0] cfg_freq_sel;
	input wire [15:0] cfg_timeout_cnt;
	input wire cfg_error_enable;
	input wire cfg_compl_enable;
	input wire cfg_timeout_enable;
	input wire cfg_threshold_enable;
	input wire [15:0] cfg_active_trans_threshold;
	input wire [31:0] cfg_latency_threshold;
	input wire [15:0] cfg_axi_pkt_mask;
	input wire cfg_addr_check_enable;
	input wire cfg_addr_match_enable;
	input wire [NAR - 1:0] cfg_addr_range_enable;
	input wire [(NAR * AW) - 1:0] cfg_addr_range_low;
	input wire [(NAR * AW) - 1:0] cfg_addr_range_high;
	output wire monbus_valid;
	input wire monbus_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] monbus_packet;
	output wire [63:0] monbus_timestamp;
	output wire [7:0] active_count;
	output wire busy;
	output wire [15:0] perf_completed_count;
	output wire [15:0] perf_error_count;
	output wire [15:0] dropped_count;
	output wire [15:0] refused_count;
	wire cmd_hs = cmd_valid && cmd_ready;
	wire data_hs = data_valid && data_ready;
	wire resp_hs = (resp_valid && resp_ready) && !IS_READ;
	reg [TS_WIDTH - 1:0] r_now;
	reg [AGE_WIDTH - 1:0] r_us;
	wire w_tick;
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_now <= 1'sb0;
			r_us <= 1'sb0;
		end
		else begin
			r_now <= r_now + 1'b1;
			if (w_tick)
				r_us <= r_us + 1'b1;
		end
	counter_freq_invariant #(
		.COUNTER_WIDTH(1),
		.MIN_FREQ_MHZ(CFI_MIN_FREQ_MHZ),
		.MAX_FREQ_MHZ(CFI_MAX_FREQ_MHZ),
		.NUM_FREQ_ENTRIES(CFI_NUM_FREQ_ENTRIES),
		.FREQ_STRATEGY(CFI_FREQ_STRATEGY)
	) u_tick(
		.clk(aclk),
		.rst_n(aresetn),
		.sync_reset_n(1'b1),
		.freq_sel(cfg_freq_sel),
		.tick(w_tick),
		.o_counter()
	);
	reg [N - 1:0] r_valid;
	reg [IW - 1:0] r_id [0:N - 1];
	(* ram_style = "distributed" *) reg [AW - 1:0] r_addr [0:N - 1];
	reg [(N * 8) - 1:0] r_beats;
	reg [N - 1:0] r_phase;
	reg [N - 1:0] r_err;
	reg [N - 1:0] r_tmo;
	(* ram_style = "distributed" *) reg [TS_WIDTH - 1:0] r_ts0 [0:N - 1];
	reg [(N * AGE_WIDTH) - 1:0] r_us0;
	reg [N - 1:0] r_head;
	reg [N - 1:0] r_tail;
	reg [N - 1:0] r_has_next;
	(* ram_style = "distributed" *) reg [SW - 1:0] r_next [0:N - 1];
	reg w_have_free;
	reg [SW - 1:0] w_free_idx;
	function automatic signed [SW - 1:0] sv2v_cast_6C2E3_signed;
		input reg signed [SW - 1:0] inp;
		sv2v_cast_6C2E3_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_have_free = 1'b0;
		w_free_idx = 1'sb0;
		begin : sv2v_autoblock_1
			reg signed [31:0] i;
			for (i = N - 1; i >= 0; i = i - 1)
				if (!r_valid[i]) begin
					w_have_free = 1'b1;
					w_free_idx = sv2v_cast_6C2E3_signed(i);
				end
		end
	end
	reg [N - 1:0] w_dmatch;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_2
			reg signed [31:0] i;
			for (i = 0; i < N; i = i + 1)
				w_dmatch[i] = ((r_valid[i] && r_head[i]) && !r_phase[i]) && (!IS_AXI || (r_id[i] == data_id));
		end
	end
	function automatic [SW - 1:0] onehot_idx;
		input reg [N - 1:0] oh;
		reg [SW - 1:0] r;
		begin
			r = 1'sb0;
			begin : sv2v_autoblock_3
				reg signed [31:0] i;
				for (i = 0; i < N; i = i + 1)
					r = r | (oh[i] ? sv2v_cast_6C2E3_signed(i) : {SW {1'sb0}});
			end
			onehot_idx = r;
		end
	endfunction
	wire w_dhit;
	wire [SW - 1:0] w_dslot;
	(* ram_style = "distributed" *) reg [SW - 1:0] r_wq [0:N - 1];
	reg [SW - 1:0] r_wq_wp;
	reg [SW - 1:0] r_wq_rp;
	reg [CW - 1:0] r_wq_cnt;
	wire w_wq_empty = r_wq_cnt == {CW {1'sb0}};
	wire [SW - 1:0] w_wq_head = r_wq[r_wq_rp];
	wire [SW - 1:0] w_wq_wp_next = (r_wq_wp == sv2v_cast_6C2E3_signed(N - 1) ? {SW {1'sb0}} : r_wq_wp + 1'b1);
	wire [SW - 1:0] w_wq_rp_next = (r_wq_rp == sv2v_cast_6C2E3_signed(N - 1) ? {SW {1'sb0}} : r_wq_rp + 1'b1);
	localparam signed [31:0] QW = (WSEQ_WIDTH > 1 ? WSEQ_WIDTH : 2);
	(* ram_style = "distributed" *) reg [QW - 1:0] r_wq_seq [0:N - 1];
	reg [QW - 1:0] r_aw_seq;
	reg [QW - 1:0] r_w_seq;
	wire [QW - 1:0] w_seq_gap = r_aw_seq - r_w_seq;
	wire w_aw_ahead = (w_seq_gap != {QW {1'sb0}}) && !w_seq_gap[QW - 1];
	wire w_w_next = w_seq_gap == {QW {1'sb0}};
	wire w_w_after = w_seq_gap == {QW {1'sb1}};
	wire w_w_past = w_seq_gap[QW - 1];
	localparam signed [31:0] EB = (EARLY_BURSTS > 0 ? EARLY_BURSTS : 1);
	localparam signed [31:0] EBW = (EB > 1 ? $clog2(EB) : 1);
	reg [(EB * 8) - 1:0] r_early_beats;
	reg [EB - 1:0] r_early_last;
	reg [EB - 1:0] r_early_any;
	function automatic [EBW - 1:0] sv2v_cast_FCA16;
		input reg [EBW - 1:0] inp;
		sv2v_cast_FCA16 = inp;
	endfunction
	wire [EBW - 1:0] w_eslot_aw = (EB > 1 ? sv2v_cast_FCA16(r_aw_seq) : {EBW {1'sb0}});
	wire [EBW - 1:0] w_eslot_w = (EB > 1 ? sv2v_cast_FCA16(r_w_seq) : {EBW {1'sb0}});
	wire [QW - 1:0] w_w_lead = r_w_seq - r_aw_seq;
	wire w_eslot_reuse = cmd_hs && (w_eslot_w == w_eslot_aw);
	generate
		if (!IS_READ && ((EB & (EB - 1)) != 0)) begin : g_bad_early_pow2
			initial $display("Error [elaboration] .flat_build/prep/axi_monitor_lite.sv:361:13 - axi_monitor_lite.g_bad_early_pow2\n msg: ", "axi_monitor_lite: EARLY_BURSTS must be a power of two, got %0d", EARLY_BURSTS);
		end
		if (!IS_READ && (EB >= (1 << (QW - 1)))) begin : g_bad_early_window
			initial $display("Error [elaboration] .flat_build/prep/axi_monitor_lite.sv:364:13 - axi_monitor_lite.g_bad_early_window\n msg: ", "axi_monitor_lite: EARLY_BURSTS (%0d) must be below 2**(WSEQ_WIDTH-1)", EARLY_BURSTS);
		end
		if (IS_READ) begin : g_rd_attr
			assign w_dhit = |w_dmatch;
			assign w_dslot = onehot_idx(w_dmatch);
		end
		else begin : g_wr_attr
			assign w_dhit = (!w_wq_empty && r_valid[w_wq_head]) && (r_wq_seq[r_wq_rp] == r_w_seq);
			assign w_dslot = w_wq_head;
		end
	endgenerate
	reg [N - 1:0] w_bmatch;
	wire w_bhit;
	wire [SW - 1:0] w_bslot;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_4
			reg signed [31:0] i;
			for (i = 0; i < N; i = i + 1)
				w_bmatch[i] = ((r_valid[i] && r_head[i]) && r_phase[i]) && (!IS_AXI || (r_id[i] == resp_id));
		end
	end
	assign w_bhit = |w_bmatch;
	assign w_bslot = onehot_idx(w_bmatch);
	reg [N - 1:0] w_beats_zero;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_5
			reg signed [31:0] i;
			for (i = 0; i < N; i = i + 1)
				w_beats_zero[i] = r_beats[i * 8+:8] == 8'd0;
		end
	end
	wire w_dbeats_zero = w_beats_zero[w_dslot];
	wire w_data_err = (((data_hs && w_dhit) && IS_READ) && data_resp[1]) && !r_err[w_dslot];
	wire w_data_orph = (data_hs && !w_dhit) && IS_READ;
	wire w_w_at_cmd = (((cmd_hs && data_hs) && !w_dhit) && !IS_READ) && w_w_next;
	wire w_same_w = w_w_at_cmd && w_have_free;
	wire w_same_skip = w_w_at_cmd && !w_have_free;
	wire [7:0] w_early_seen = (r_early_any[w_eslot_aw] ? r_early_beats[w_eslot_aw * 8+:8] : 8'd0);
	wire w_last_early = data_hs && (((w_dhit && data_last) && !w_dbeats_zero) || ((w_same_w && data_last) && (cmd_len != w_early_seen)));
	wire w_last_late = ((data_hs && w_dhit) && !data_last) && w_dbeats_zero;
	wire w_data_done = (data_hs && w_dhit) && data_last;
	function automatic signed [QW - 1:0] sv2v_cast_0D861_signed;
		input reg signed [QW - 1:0] inp;
		sv2v_cast_0D861_signed = inp;
	endfunction
	wire w_early_w = ((data_hs && !w_dhit) && !IS_READ) && ((!cmd_hs && (w_w_lead < sv2v_cast_0D861_signed(EB))) || ((cmd_hs && (w_w_lead != {QW {1'sb0}})) && (w_w_lead <= sv2v_cast_0D861_signed(EB))));
	wire w_early_ovf = (((((data_hs && !w_dhit) && !IS_READ) && !w_aw_ahead) && !w_same_w) && !w_same_skip) && !w_early_w;
	wire w_resp_err = ((resp_hs && w_bhit) && resp_code[1]) && !r_err[w_bslot];
	wire w_resp_orph = resp_hs && !w_bhit;
	wire w_resp_done = resp_hs && w_bhit;
	wire w_refused = cmd_hs && !w_have_free;
	wire w_compl = (IS_READ ? w_data_done : w_resp_done);
	wire [SW - 1:0] w_compl_slot = (IS_READ ? w_dslot : w_bslot);
	wire w_compl_clean = (w_compl && !r_err[w_compl_slot]) && !(IS_READ ? data_resp[1] || w_last_early : resp_code[1]);
	wire [TS_WIDTH - 1:0] w_latency = r_now - r_ts0[w_compl_slot];
	wire w_free_has_next = r_has_next[w_compl_slot];
	wire [SW - 1:0] w_free_next = r_next[w_compl_slot];
	reg [SW - 1:0] r_scan;
	wire [AGE_WIDTH - 1:0] w_scan_age = r_us - r_us0[r_scan * AGE_WIDTH+:AGE_WIDTH];
	wire w_never = cfg_timeout_cnt == 16'hffff;
	wire w_scan_hit = (((cfg_timeout_enable && !w_never) && r_valid[r_scan]) && !r_tmo[r_scan]) && (w_scan_age >= cfg_timeout_cnt[AGE_WIDTH - 1:0]);
	reg [AGE_WIDTH - 1:0] r_cmd_stall_us0;
	reg r_cmd_stalling;
	reg r_cmd_stall_rpt;
	wire [AGE_WIDTH - 1:0] w_cmd_stall_age = r_us - r_cmd_stall_us0;
	wire w_cmd_tmo = (((((cfg_timeout_enable && !w_never) && cmd_valid) && !cmd_ready) && r_cmd_stalling) && !r_cmd_stall_rpt) && (w_cmd_stall_age >= cfg_timeout_cnt[AGE_WIDTH - 1:0]);
	reg [CW - 1:0] w_occupancy;
	function automatic [CW - 1:0] sv2v_cast_3D2D3;
		input reg [CW - 1:0] inp;
		sv2v_cast_3D2D3 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_occupancy = 1'sb0;
		begin : sv2v_autoblock_6
			reg signed [31:0] i;
			for (i = 0; i < N; i = i + 1)
				w_occupancy = w_occupancy + sv2v_cast_3D2D3(r_valid[i]);
		end
	end
	reg r_over_thresh;
	function automatic [15:0] sv2v_cast_16;
		input reg [15:0] inp;
		sv2v_cast_16 = inp;
	endfunction
	wire w_over_thresh = (sv2v_cast_16(w_occupancy) >= cfg_active_trans_threshold) && (cfg_active_trans_threshold != 16'd0);
	wire w_thresh_evt = (cfg_threshold_enable && w_over_thresh) && !r_over_thresh;
	wire w_alloc = cmd_hs && w_have_free;
	wire [7:0] w_alloc_beats = (w_same_w && (cmd_len != w_early_seen) ? (cmd_len - w_early_seen) - 8'd1 : (!IS_READ && r_early_any[w_eslot_aw] ? cmd_len - r_early_beats[w_eslot_aw * 8+:8] : cmd_len));
	wire w_alloc_done = (!IS_READ && w_w_past) || (w_same_w && data_last);
	wire w_dprogress = data_hs && w_dhit;
	reg [N - 1:0] w_same_tail;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_7
			reg signed [31:0] i;
			for (i = 0; i < N; i = i + 1)
				w_same_tail[i] = (r_valid[i] && r_tail[i]) && (!IS_AXI || (r_id[i] == cmd_id));
		end
	end
	wire w_tail_freeing = w_compl && w_same_tail[w_compl_slot];
	wire w_link = |w_same_tail && !w_tail_freeing;
	wire [SW - 1:0] w_tail_slot = onehot_idx(w_same_tail);
	always @(posedge aclk)
		if (w_alloc) begin
			r_id[w_free_idx] <= cmd_id;
			r_addr[w_free_idx] <= cmd_addr;
			r_ts0[w_free_idx] <= r_now;
		end
	always @(posedge aclk)
		if (w_alloc && w_link)
			r_next[w_tail_slot] <= w_free_idx;
	always @(posedge aclk)
		if ((w_alloc && !IS_READ) && !w_alloc_done) begin
			r_wq[r_wq_wp] <= w_free_idx;
			r_wq_seq[r_wq_wp] <= r_aw_seq;
		end
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_valid <= 1'sb0;
			r_phase <= 1'sb0;
			r_err <= 1'sb0;
			r_tmo <= 1'sb0;
			r_beats <= 1'sb0;
			r_us0 <= 1'sb0;
			r_head <= 1'sb0;
			r_tail <= 1'sb0;
			r_has_next <= 1'sb0;
			r_wq_wp <= 1'sb0;
			r_wq_rp <= 1'sb0;
			r_wq_cnt <= 1'sb0;
			r_aw_seq <= 1'sb0;
			r_w_seq <= 1'sb0;
			r_early_beats <= 1'sb0;
			r_early_last <= 1'sb0;
			r_early_any <= 1'sb0;
			r_scan <= 1'sb0;
			r_cmd_stall_us0 <= 1'sb0;
			r_cmd_stalling <= 1'b0;
			r_cmd_stall_rpt <= 1'b0;
			r_over_thresh <= 1'b0;
		end
		else if (clear) begin
			r_valid <= 1'sb0;
			r_err <= 1'sb0;
			r_tmo <= 1'sb0;
			r_wq_wp <= 1'sb0;
			r_wq_rp <= 1'sb0;
			r_wq_cnt <= 1'sb0;
			r_aw_seq <= 1'sb0;
			r_w_seq <= 1'sb0;
			r_early_beats <= 1'sb0;
			r_early_last <= 1'sb0;
			r_early_any <= 1'sb0;
			r_scan <= 1'sb0;
			r_cmd_stalling <= 1'b0;
			r_cmd_stall_rpt <= 1'b0;
			r_over_thresh <= 1'b0;
		end
		else begin
			if (w_alloc) begin
				r_valid[w_free_idx] <= 1'b1;
				r_beats[w_free_idx * 8+:8] <= w_alloc_beats;
				r_phase[w_free_idx] <= w_alloc_done;
				r_err[w_free_idx] <= w_same_w && w_last_early;
				r_tmo[w_free_idx] <= 1'b0;
				r_us0[w_free_idx * AGE_WIDTH+:AGE_WIDTH] <= r_us;
				r_head[w_free_idx] <= !w_link;
				r_tail[w_free_idx] <= 1'b1;
				r_has_next[w_free_idx] <= 1'b0;
				if (w_link) begin
					r_tail[w_tail_slot] <= 1'b0;
					r_has_next[w_tail_slot] <= 1'b1;
				end
				if (!IS_READ) begin
					if (!w_alloc_done)
						r_wq_wp <= w_wq_wp_next;
					r_early_beats[w_eslot_aw * 8+:8] <= 1'sb0;
					r_early_last[w_eslot_aw] <= 1'b0;
					r_early_any[w_eslot_aw] <= 1'b0;
				end
			end
			if (w_refused && !IS_READ) begin
				r_early_beats[w_eslot_aw * 8+:8] <= 1'sb0;
				r_early_last[w_eslot_aw] <= 1'b0;
				r_early_any[w_eslot_aw] <= 1'b0;
			end
			if (!IS_READ) begin
				if (cmd_hs)
					r_aw_seq <= r_aw_seq + 1'b1;
				if (data_hs && data_last)
					r_w_seq <= r_w_seq + 1'b1;
			end
			if (w_dprogress) begin
				r_us0[w_dslot * AGE_WIDTH+:AGE_WIDTH] <= r_us;
				if (!w_dbeats_zero)
					r_beats[w_dslot * 8+:8] <= r_beats[w_dslot * 8+:8] - 8'd1;
				if ((w_data_err || w_last_early) || w_last_late)
					r_err[w_dslot] <= 1'b1;
				if (data_last) begin
					if (IS_READ)
						r_valid[w_dslot] <= 1'b0;
					else begin
						r_phase[w_dslot] <= 1'b1;
						r_wq_rp <= w_wq_rp_next;
					end
				end
			end
			if (w_early_w && !w_early_ovf) begin
				r_early_any[w_eslot_w] <= 1'b1;
				r_early_beats[w_eslot_w * 8+:8] <= (w_eslot_reuse ? 8'd0 : r_early_beats[w_eslot_w * 8+:8]) + 8'd1;
				r_early_last[w_eslot_w] <= data_last || (r_early_last[w_eslot_w] && !w_eslot_reuse);
			end
			if (resp_hs && w_bhit)
				r_valid[w_bslot] <= 1'b0;
			if (w_compl && w_free_has_next)
				r_head[w_free_next] <= 1'b1;
			case ({(w_alloc && !IS_READ) && !w_alloc_done, (w_dprogress && data_last) && !IS_READ})
				2'b10: r_wq_cnt <= r_wq_cnt + 1'b1;
				2'b01: r_wq_cnt <= r_wq_cnt - 1'b1;
				default:
					;
			endcase
			r_scan <= (r_scan == sv2v_cast_6C2E3_signed(N - 1) ? {SW {1'sb0}} : r_scan + 1'b1);
			if (w_scan_hit)
				r_tmo[r_scan] <= 1'b1;
			if (cmd_valid && !cmd_ready) begin
				if (!r_cmd_stalling) begin
					r_cmd_stalling <= 1'b1;
					r_cmd_stall_us0 <= r_us;
				end
				if (w_cmd_tmo)
					r_cmd_stall_rpt <= 1'b1;
			end
			else begin
				r_cmd_stalling <= 1'b0;
				r_cmd_stall_rpt <= 1'b0;
			end
			r_over_thresh <= w_over_thresh;
		end
	reg r_e_resp_err;
	reg r_e_data_err;
	reg r_e_last_early;
	reg r_e_last_late;
	reg r_e_resp_orph;
	reg r_e_data_orph;
	reg r_e_early_ovf;
	reg r_e_scan_hit;
	reg r_e_cmd_tmo;
	reg r_e_compl;
	reg r_e_thresh;
	reg r_lat_pend;
	reg [IW - 1:0] r_lat_id;
	reg [AW - 1:0] r_lat_addr;
	reg [15:0] r_lat_latency;
	wire w_lat_take;
	wire w_lat_hit;
	reg r_tmo_pend;
	reg [7:0] r_tmo_code;
	reg [IW - 1:0] r_tmo_id;
	reg [AW - 1:0] r_tmo_addr;
	wire w_tmo_held_take;
	wire w_tmo_saved;
	wire w_tmo_save_scan;
	reg r_cmp_pend;
	reg [IW - 1:0] r_cmp_id;
	reg [AW - 1:0] r_cmp_addr;
	reg [15:0] r_cmp_latency;
	wire w_cmp_held_take;
	wire w_cmp_saved;
	reg r_e_scan_phase;
	reg r_e_data_decerr;
	reg r_e_resp_decerr;
	reg [SW - 1:0] r_e_dslot;
	reg [SW - 1:0] r_e_bslot;
	reg [SW - 1:0] r_e_tslot;
	reg [SW - 1:0] r_e_cslot;
	reg [IW - 1:0] r_e_data_id;
	reg [IW - 1:0] r_e_resp_id;
	reg [IW - 1:0] r_e_cmd_id;
	reg [AW - 1:0] r_e_cmd_addr;
	reg [15:0] r_e_latency;
	reg [CW - 1:0] r_e_occupancy;
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_e_resp_err <= 1'b0;
			r_e_data_err <= 1'b0;
			r_e_last_early <= 1'b0;
			r_e_last_late <= 1'b0;
			r_e_resp_orph <= 1'b0;
			r_e_data_orph <= 1'b0;
			r_e_early_ovf <= 1'b0;
			r_e_scan_hit <= 1'b0;
			r_e_cmd_tmo <= 1'b0;
			r_e_compl <= 1'b0;
			r_e_thresh <= 1'b0;
			r_lat_pend <= 1'b0;
			r_lat_id <= 1'sb0;
			r_lat_addr <= 1'sb0;
			r_lat_latency <= 1'sb0;
			r_tmo_pend <= 1'b0;
			r_tmo_code <= 1'sb0;
			r_tmo_id <= 1'sb0;
			r_tmo_addr <= 1'sb0;
			r_cmp_pend <= 1'b0;
			r_cmp_id <= 1'sb0;
			r_cmp_addr <= 1'sb0;
			r_cmp_latency <= 1'sb0;
			r_e_scan_phase <= 1'b0;
			r_e_data_decerr <= 1'b0;
			r_e_resp_decerr <= 1'b0;
			r_e_dslot <= 1'sb0;
			r_e_bslot <= 1'sb0;
			r_e_tslot <= 1'sb0;
			r_e_cslot <= 1'sb0;
			r_e_data_id <= 1'sb0;
			r_e_resp_id <= 1'sb0;
			r_e_cmd_id <= 1'sb0;
			r_e_cmd_addr <= 1'sb0;
			r_e_latency <= 1'sb0;
			r_e_occupancy <= 1'sb0;
		end
		else begin
			r_e_resp_err <= w_resp_err && !clear;
			r_e_data_err <= w_data_err && !clear;
			r_e_last_early <= w_last_early && !clear;
			r_e_last_late <= w_last_late && !clear;
			r_e_resp_orph <= w_resp_orph && !clear;
			r_e_data_orph <= w_data_orph && !clear;
			r_e_early_ovf <= w_early_ovf && !clear;
			r_e_scan_hit <= w_scan_hit && !clear;
			r_e_cmd_tmo <= w_cmd_tmo && !clear;
			r_e_compl <= w_compl_clean && !clear;
			r_e_thresh <= w_thresh_evt && !clear;
			if (clear)
				r_lat_pend <= 1'b0;
			else if (w_lat_hit && (!r_lat_pend || w_lat_take)) begin
				r_lat_pend <= 1'b1;
				r_lat_id <= r_id[r_e_cslot];
				r_lat_addr <= r_addr[r_e_cslot];
				r_lat_latency <= r_e_latency;
			end
			else if (w_lat_take)
				r_lat_pend <= 1'b0;
			if (clear)
				r_tmo_pend <= 1'b0;
			else if (w_tmo_saved) begin
				r_tmo_pend <= 1'b1;
				if (w_tmo_save_scan) begin
					r_tmo_code <= (r_e_scan_phase ? 8'h02 : 8'h01);
					r_tmo_id <= r_id[r_e_tslot];
					r_tmo_addr <= r_addr[r_e_tslot];
				end
				else begin
					r_tmo_code <= 8'h00;
					r_tmo_id <= r_e_cmd_id;
					r_tmo_addr <= r_e_cmd_addr;
				end
			end
			else if (w_tmo_held_take)
				r_tmo_pend <= 1'b0;
			if (clear)
				r_cmp_pend <= 1'b0;
			else if (w_cmp_saved) begin
				r_cmp_pend <= 1'b1;
				r_cmp_id <= r_id[r_e_cslot];
				r_cmp_addr <= r_addr[r_e_cslot];
				r_cmp_latency <= r_e_latency;
			end
			else if (w_cmp_held_take)
				r_cmp_pend <= 1'b0;
			r_e_scan_phase <= r_phase[r_scan];
			r_e_data_decerr <= data_resp[0];
			r_e_resp_decerr <= resp_code[0];
			r_e_dslot <= (w_dhit ? w_dslot : w_free_idx);
			r_e_bslot <= w_bslot;
			r_e_tslot <= r_scan;
			r_e_cslot <= w_compl_slot;
			r_e_data_id <= data_id;
			r_e_resp_id <= resp_id;
			r_e_cmd_id <= cmd_id;
			r_e_cmd_addr <= cmd_addr;
			r_e_latency <= sv2v_cast_16(w_latency);
			r_e_occupancy <= w_occupancy;
		end
	assign w_lat_hit = (r_e_compl && cfg_threshold_enable) && ({{16 {1'b0}}, r_e_latency} > cfg_latency_threshold);
	function automatic type_allowed;
		input reg [3:0] t;
		type_allowed = !cfg_axi_pkt_mask[t];
	endfunction
	localparam [3:0] ocelus_common_pkg_PktTypeError = 4'h0;
	wire w_err_en = cfg_error_enable && type_allowed(ocelus_common_pkg_PktTypeError);
	localparam [3:0] ocelus_common_pkg_PktTypeTimeout = 4'h3;
	wire w_tmo_en = type_allowed(ocelus_common_pkg_PktTypeTimeout);
	localparam [3:0] ocelus_common_pkg_PktTypeCompletion = 4'h1;
	wire w_cmp_en = cfg_compl_enable && type_allowed(ocelus_common_pkg_PktTypeCompletion);
	localparam [3:0] ocelus_common_pkg_PktTypeThreshold = 4'h2;
	wire w_thr_en = type_allowed(ocelus_common_pkg_PktTypeThreshold);
	reg w_err_v;
	reg [7:0] w_err_code;
	reg [SW - 1:0] w_err_slot;
	reg w_err_has_slot;
	reg [IW - 1:0] w_err_id;
	always @(*) begin
		if (_sv2v_0)
			;
		w_err_v = 1'b0;
		w_err_code = 1'sb0;
		w_err_slot = 1'sb0;
		w_err_has_slot = 1'b0;
		w_err_id = 1'sb0;
		if (r_e_resp_err) begin
			w_err_v = 1'b1;
			w_err_code = (r_e_resp_decerr ? 8'h01 : 8'h00);
			w_err_slot = r_e_bslot;
			w_err_has_slot = 1'b1;
		end
		else if (r_e_data_err) begin
			w_err_v = 1'b1;
			w_err_code = (r_e_data_decerr ? 8'h01 : 8'h00);
			w_err_slot = r_e_dslot;
			w_err_has_slot = 1'b1;
		end
		else if (r_e_last_early) begin
			w_err_v = 1'b1;
			w_err_code = 8'h05;
			w_err_slot = r_e_dslot;
			w_err_has_slot = 1'b1;
		end
		else if (r_e_last_late) begin
			w_err_v = 1'b1;
			w_err_code = 8'h0b;
			w_err_slot = r_e_dslot;
			w_err_has_slot = 1'b1;
		end
		else if (r_e_resp_orph) begin
			w_err_v = 1'b1;
			w_err_code = 8'h03;
			w_err_id = r_e_resp_id;
		end
		else if (r_e_data_orph) begin
			w_err_v = 1'b1;
			w_err_code = 8'h02;
			w_err_id = r_e_data_id;
		end
		else if (r_e_early_ovf) begin
			w_err_v = 1'b1;
			w_err_code = 8'h09;
		end
		w_err_v = w_err_v && w_err_en;
	end
	reg [3:0] w_err_fired;
	function automatic [3:0] sv2v_cast_4;
		input reg [3:0] inp;
		sv2v_cast_4 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_err_fired = (((((sv2v_cast_4(r_e_resp_err) + sv2v_cast_4(r_e_data_err)) + sv2v_cast_4(r_e_last_early)) + sv2v_cast_4(r_e_last_late)) + sv2v_cast_4(r_e_resp_orph)) + sv2v_cast_4(r_e_data_orph)) + sv2v_cast_4(r_e_early_ovf);
		if (!w_err_en)
			w_err_fired = 1'sb0;
	end
	wire w_tmo_fresh = (r_e_scan_hit || r_e_cmd_tmo) && w_tmo_en;
	wire w_tmo_v = w_tmo_fresh || (r_tmo_pend && w_tmo_en);
	wire [7:0] w_tmo_code = (r_tmo_pend ? r_tmo_code : (r_e_scan_hit ? (r_e_scan_phase ? 8'h02 : 8'h01) : 8'h00));
	function automatic [1:0] sv2v_cast_2;
		input reg [1:0] inp;
		sv2v_cast_2 = inp;
	endfunction
	wire [1:0] w_tmo_fired = (w_tmo_en ? sv2v_cast_2(r_e_scan_hit) + sv2v_cast_2(r_e_cmd_tmo) : 2'd0);
	wire w_cmp_fresh = r_e_compl && w_cmp_en;
	wire w_cmp_v = (w_cmp_fresh || r_cmp_pend) && w_cmp_en;
	wire w_thr_v = (r_e_thresh || r_lat_pend) && w_thr_en;
	wire [1:0] w_thr_fired = (w_thr_en ? sv2v_cast_2(r_e_thresh) : 2'd0);
	reg w_evt_v;
	reg [3:0] w_evt_type;
	reg [7:0] w_evt_code;
	reg w_evt_from_slot;
	reg [SW - 1:0] w_evt_slot;
	reg [IW - 1:0] w_evt_id_alt;
	reg [AW - 1:0] w_evt_addr_alt;
	reg [15:0] w_evt_hi;
	function automatic [AW - 1:0] sv2v_cast_DE851;
		input reg [AW - 1:0] inp;
		sv2v_cast_DE851 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_evt_v = 1'b0;
		w_evt_type = 1'sb0;
		w_evt_code = 1'sb0;
		w_evt_from_slot = 1'b0;
		w_evt_slot = 1'sb0;
		w_evt_id_alt = 1'sb0;
		w_evt_addr_alt = 1'sb0;
		w_evt_hi = 1'sb0;
		if (w_err_v) begin
			w_evt_v = 1'b1;
			w_evt_type = ocelus_common_pkg_PktTypeError;
			w_evt_code = w_err_code;
			w_evt_from_slot = w_err_has_slot;
			w_evt_slot = w_err_slot;
			w_evt_id_alt = w_err_id;
		end
		else if (w_tmo_v) begin
			w_evt_v = 1'b1;
			w_evt_type = ocelus_common_pkg_PktTypeTimeout;
			w_evt_code = w_tmo_code;
			if (r_tmo_pend) begin
				w_evt_id_alt = r_tmo_id;
				w_evt_addr_alt = r_tmo_addr;
			end
			else begin
				w_evt_from_slot = r_e_scan_hit;
				w_evt_slot = r_e_tslot;
				w_evt_id_alt = r_e_cmd_id;
				w_evt_addr_alt = r_e_cmd_addr;
			end
		end
		else if (w_cmp_v) begin
			w_evt_v = 1'b1;
			w_evt_type = ocelus_common_pkg_PktTypeCompletion;
			w_evt_code = 8'h00;
			w_evt_from_slot = !r_cmp_pend;
			w_evt_slot = r_e_cslot;
			w_evt_id_alt = r_cmp_id;
			w_evt_addr_alt = r_cmp_addr;
			w_evt_hi = (r_cmp_pend ? r_cmp_latency : r_e_latency);
		end
		else if (w_thr_v) begin
			w_evt_v = 1'b1;
			w_evt_type = ocelus_common_pkg_PktTypeThreshold;
			if (r_e_thresh) begin
				w_evt_code = 8'h00;
				w_evt_addr_alt = sv2v_cast_DE851(r_e_occupancy);
			end
			else begin
				w_evt_code = 8'h01;
				w_evt_id_alt = r_lat_id;
				w_evt_addr_alt = r_lat_addr;
				w_evt_hi = r_lat_latency;
			end
		end
	end
	wire [IW - 1:0] w_evt_id = (w_evt_from_slot ? r_id[w_evt_slot] : w_evt_id_alt);
	wire [AW - 1:0] w_evt_addr = (w_evt_from_slot ? r_addr[w_evt_slot] : w_evt_addr_alt);
	wire w_wr_ready;
	wire w_q_valid;
	wire w_q_empty = !w_q_valid;
	wire [3:0] w_offered = ((w_err_fired + sv2v_cast_4(w_tmo_fired)) + sv2v_cast_4(w_cmp_fresh)) + sv2v_cast_4(w_thr_fired);
	wire w_take = w_evt_v && w_wr_ready;
	assign w_lat_take = ((((w_take && w_thr_v) && !w_err_v) && !w_tmo_v) && !w_cmp_v) && !r_e_thresh;
	wire w_tmo_take = (w_take && w_tmo_v) && !w_err_v;
	assign w_tmo_held_take = w_tmo_take && r_tmo_pend;
	wire w_tmo_fresh_taken = w_tmo_take && !r_tmo_pend;
	wire [1:0] w_tmo_left = w_tmo_fired - sv2v_cast_2(w_tmo_fresh_taken);
	assign w_tmo_saved = (w_tmo_left != 2'd0) && (!r_tmo_pend || w_tmo_held_take);
	assign w_tmo_save_scan = r_e_scan_hit && !(w_tmo_fresh_taken && r_e_scan_hit);
	wire w_cmp_take = ((w_take && w_cmp_v) && !w_err_v) && !w_tmo_v;
	assign w_cmp_held_take = w_cmp_take && r_cmp_pend;
	wire w_cmp_fresh_taken = w_cmp_take && !r_cmp_pend;
	assign w_cmp_saved = (w_cmp_fresh && !w_cmp_fresh_taken) && (!r_cmp_pend || w_cmp_held_take);
	wire w_cmp_lost = (w_cmp_fresh && !w_cmp_fresh_taken) && !w_cmp_saved;
	wire w_take_fresh = ((w_take && !w_lat_take) && !w_tmo_held_take) && !w_cmp_held_take;
	wire w_lat_lost = (w_lat_hit && r_lat_pend) && !w_lat_take;
	wire [3:0] w_lost = (((w_offered - sv2v_cast_4(w_take_fresh)) - sv2v_cast_4(w_tmo_saved)) - sv2v_cast_4(w_cmp_saved)) + sv2v_cast_4(w_lat_lost);
	reg [15:0] r_dropped;
	reg [15:0] r_refused;
	reg [15:0] r_completed;
	reg [15:0] r_errors;
	wire w_drop_rpt = ((((r_dropped != 16'd0) && !w_evt_v) && w_q_empty) && w_err_en) && !clear;
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_dropped <= 1'sb0;
			r_refused <= 1'sb0;
			r_completed <= 1'sb0;
			r_errors <= 1'sb0;
		end
		else if (clear) begin
			r_dropped <= 1'sb0;
			r_refused <= 1'sb0;
			r_completed <= 1'sb0;
			r_errors <= 1'sb0;
		end
		else begin
			if (w_drop_rpt)
				r_dropped <= 1'sb0;
			else if (&r_dropped[15:4])
				r_dropped <= 16'hffff;
			else
				r_dropped <= r_dropped + sv2v_cast_16(w_lost);
			if (w_refused && (r_refused != 16'hffff))
				r_refused <= r_refused + 1'b1;
			if (r_e_compl && (r_completed != 16'hffff))
				r_completed <= r_completed + 1'b1;
			if ((w_err_fired != {4 {1'sb0}}) && (r_errors != 16'hffff))
				r_errors <= r_errors + 1'b1;
		end
	reg [(34 + AW) - 1:0] w_entry_in;
	wire [(34 + AW) - 1:0] w_entry_out;
	function automatic [5:0] sv2v_cast_6;
		input reg [5:0] inp;
		sv2v_cast_6 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		if (w_evt_v)
			w_entry_in = {w_evt_type, w_evt_code, sv2v_cast_6(w_evt_id), w_evt_hi, sv2v_cast_DE851(w_evt_addr)};
		else
			w_entry_in = {ocelus_common_pkg_PktTypeError, 30'h03800000, sv2v_cast_DE851(r_dropped)};
	end
	reg [63:0] w_out_data;
	always @(*) begin
		if (_sv2v_0)
			;
		w_out_data = 1'sb0;
		w_out_data[AW - 1:0] = w_entry_out[AW - 1-:AW];
		w_out_data[63:48] = w_entry_out[AW + 15-:((AW + 15) >= (AW + 0) ? ((AW + 15) - (AW + 0)) + 1 : ((AW + 0) - (AW + 15)) + 1)];
	end
	wire w_q_fifo_ready;
	wire [(34 + AW) - 1:0] w_q_rd_data;
	wire w_q_full = !w_q_fifo_ready;
	wire w_q_push = w_take || w_drop_rpt;
	wire w_q_ready;
	wire w_q_pop = w_q_valid && w_q_ready;
	assign w_wr_ready = !w_q_full;
	function automatic [(34 + AW) - 1:0] sv2v_cast_21FF8;
		input reg [(34 + AW) - 1:0] inp;
		sv2v_cast_21FF8 = inp;
	endfunction
	assign w_entry_out = sv2v_cast_21FF8(w_q_rd_data);
	gaxi_fifo_sync #(
		.REGISTERED(0),
		.DATA_WIDTH(34 + AW),
		.DEPTH(OUT_DEPTH)
	) u_out_q(
		.axi_aclk(aclk),
		.axi_aresetn(aresetn),
		.wr_valid(w_q_push),
		.wr_ready(w_q_fifo_ready),
		.wr_data(w_entry_in),
		.rd_ready(w_q_pop),
		.count(),
		.rd_valid(w_q_valid),
		.rd_data(w_q_rd_data)
	);
	wire [127:0] w_q_packet;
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
	assign w_q_packet = ocelus_common_pkg_create_monitor_packet(w_entry_out[12 + (AW + 21)-:((12 + (AW + 21)) >= (30 + (AW + 0)) ? ((12 + (AW + 21)) - (30 + (AW + 0))) + 1 : ((30 + (AW + 0)) - (12 + (AW + 21))) + 1)], 4'h0, w_entry_out[14 + (AW + 15)-:((14 + (AW + 15)) >= (22 + (AW + 0)) ? ((14 + (AW + 15)) - (22 + (AW + 0))) + 1 : ((22 + (AW + 0)) - (14 + (AW + 15))) + 1)], {3'b000, w_entry_out[AW + 21-:((AW + 21) >= (16 + (AW + 0)) ? ((AW + 21) - (16 + (AW + 0))) + 1 : ((16 + (AW + 0)) - (AW + 21)) + 1)]}, UNIT_ID, AGENT_ID, w_out_data);
	wire w_addr_valid;
	wire w_addr_ready;
	wire [127:0] w_addr_packet;
	wire [63:0] w_addr_ts;
	generate
		if (N_ADDR_RANGES > 0) begin : gen_addr_check
			axi_monitor_addr_check #(
				.N_ADDR_RANGES(N_ADDR_RANGES),
				.ADDR_WIDTH(AW),
				.ID_WIDTH(IW),
				.UNIT_ID(UNIT_ID),
				.AGENT_ID(AGENT_ID),
				.IS_READ(IS_READ),
				.ADDR_RANGE_IS_ERROR(ADDR_RANGE_IS_ERROR)
			) u_addr_check(
				.clk(aclk),
				.aresetn(aresetn),
				.i_mon_time(i_mon_time),
				.cmd_addr(cmd_addr),
				.cmd_id(cmd_id),
				.cmd_valid(cmd_valid),
				.cmd_ready(cmd_ready),
				.cfg_addr_check_enable(cfg_addr_check_enable),
				.cfg_debug_enable(cfg_addr_match_enable),
				.cfg_error_enable(cfg_error_enable),
				.cfg_addr_range_enable(cfg_addr_range_enable),
				.cfg_addr_range_low(cfg_addr_range_low),
				.cfg_addr_range_high(cfg_addr_range_high),
				.addr_pkt_valid(w_addr_valid),
				.addr_pkt_ready(w_addr_ready),
				.addr_pkt_data(w_addr_packet),
				.addr_pkt_timestamp(w_addr_ts)
			);
		end
		else begin : gen_no_addr_check
			assign w_addr_valid = 1'b0;
			assign w_addr_packet = 1'sb0;
			assign w_addr_ts = 1'sb0;
		end
	endgenerate
	reg r_presented;
	reg r_src_addr;
	wire w_sel_addr = (r_presented ? r_src_addr : w_addr_valid);
	assign monbus_valid = (w_sel_addr ? w_addr_valid : w_q_valid);
	assign monbus_packet = (w_sel_addr ? w_addr_packet : w_q_packet);
	assign monbus_timestamp = (w_sel_addr ? w_addr_ts : i_mon_time);
	assign w_addr_ready = w_sel_addr && monbus_ready;
	assign w_q_ready = !w_sel_addr && monbus_ready;
	always @(posedge aclk or negedge aresetn)
		if (!aresetn) begin
			r_presented <= 1'b0;
			r_src_addr <= 1'b0;
		end
		else if (monbus_valid && monbus_ready)
			r_presented <= 1'b0;
		else if (monbus_valid && !r_presented) begin
			r_presented <= 1'b1;
			r_src_addr <= w_sel_addr;
		end
	function automatic [7:0] sv2v_cast_8;
		input reg [7:0] inp;
		sv2v_cast_8 = inp;
	endfunction
	assign active_count = sv2v_cast_8(w_occupancy);
	assign busy = ((((|r_valid || monbus_valid) || w_addr_valid) || r_lat_pend) || r_tmo_pend) || r_cmp_pend;
	assign perf_completed_count = r_completed;
	assign perf_error_count = r_errors;
	assign dropped_count = r_dropped;
	assign refused_count = r_refused;
	initial _sv2v_0 = 0;
endmodule
module axi4_master_wr_monlite (
	aclk,
	aresetn,
	fub_axi_awid,
	fub_axi_awaddr,
	fub_axi_awlen,
	fub_axi_awsize,
	fub_axi_awburst,
	fub_axi_awlock,
	fub_axi_awcache,
	fub_axi_awprot,
	fub_axi_awqos,
	fub_axi_awregion,
	fub_axi_awuser,
	fub_axi_awvalid,
	fub_axi_awready,
	fub_axi_wdata,
	fub_axi_wstrb,
	fub_axi_wlast,
	fub_axi_wuser,
	fub_axi_wvalid,
	fub_axi_wready,
	fub_axi_bid,
	fub_axi_bresp,
	fub_axi_buser,
	fub_axi_bvalid,
	fub_axi_bready,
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
	busy,
	cam_clear,
	cfg_monitor_enable,
	cfg_error_enable,
	cfg_timeout_enable,
	cfg_compl_enable,
	cfg_threshold_enable,
	cfg_timeout_cycles,
	cfg_freq_sel,
	cfg_axi_pkt_mask,
	cfg_latency_threshold,
	cfg_addr_check_enable,
	cfg_addr_match_enable,
	cfg_addr_range_enable,
	cfg_addr_range_low,
	cfg_addr_range_high,
	i_mon_time,
	monbus_valid,
	monbus_ready,
	monbus_packet,
	monbus_timestamp,
	active_transactions,
	error_count,
	transaction_count,
	dropped_count,
	refused_count
);
	parameter [0:0] USE_MONITOR = 1'b1;
	parameter [7:0] UNIT_ID = 8'h01;
	parameter [15:0] AGENT_ID = 16'h000b;
	parameter signed [31:0] MAX_TRANSACTIONS = 8;
	parameter signed [31:0] ACTIVE_TRANS_THRESHOLD = MAX_TRANSACTIONS / 2;
	parameter signed [31:0] OUT_DEPTH = 16;
	parameter signed [31:0] N_ADDR_RANGES = 0;
	parameter [(N_ADDR_RANGES > 0 ? N_ADDR_RANGES : 1) - 1:0] ADDR_RANGE_IS_ERROR = 1'sb0;
	parameter signed [31:0] ACLK_MHZ = 100;
	parameter signed [31:0] CFI_MIN_FREQ_MHZ = ACLK_MHZ;
	parameter signed [31:0] CFI_MAX_FREQ_MHZ = ACLK_MHZ;
	parameter signed [31:0] SKID_DEPTH_AW = 2;
	parameter signed [31:0] SKID_DEPTH_W = 4;
	parameter signed [31:0] SKID_DEPTH_B = 2;
	parameter signed [31:0] AXI_ID_WIDTH = 8;
	parameter signed [31:0] AXI_ADDR_WIDTH = 32;
	parameter signed [31:0] AXI_DATA_WIDTH = 32;
	parameter signed [31:0] AXI_USER_WIDTH = 1;
	parameter signed [31:0] AXI_WSTRB_WIDTH = AXI_DATA_WIDTH / 8;
	parameter signed [31:0] AW = AXI_ADDR_WIDTH;
	parameter signed [31:0] DW = AXI_DATA_WIDTH;
	parameter signed [31:0] IW = AXI_ID_WIDTH;
	parameter signed [31:0] SW = AXI_WSTRB_WIDTH;
	parameter signed [31:0] UW = AXI_USER_WIDTH;
	parameter signed [31:0] AWSize = ((IW + AW) + 29) + UW;
	parameter signed [31:0] WSize = ((DW + SW) + 1) + UW;
	parameter signed [31:0] BSize = (IW + 2) + UW;
	input wire aclk;
	input wire aresetn;
	input wire [IW - 1:0] fub_axi_awid;
	input wire [AW - 1:0] fub_axi_awaddr;
	input wire [7:0] fub_axi_awlen;
	input wire [2:0] fub_axi_awsize;
	input wire [1:0] fub_axi_awburst;
	input wire fub_axi_awlock;
	input wire [3:0] fub_axi_awcache;
	input wire [2:0] fub_axi_awprot;
	input wire [3:0] fub_axi_awqos;
	input wire [3:0] fub_axi_awregion;
	input wire [UW - 1:0] fub_axi_awuser;
	input wire fub_axi_awvalid;
	output wire fub_axi_awready;
	input wire [DW - 1:0] fub_axi_wdata;
	input wire [SW - 1:0] fub_axi_wstrb;
	input wire fub_axi_wlast;
	input wire [UW - 1:0] fub_axi_wuser;
	input wire fub_axi_wvalid;
	output wire fub_axi_wready;
	output wire [IW - 1:0] fub_axi_bid;
	output wire [1:0] fub_axi_bresp;
	output wire [UW - 1:0] fub_axi_buser;
	output wire fub_axi_bvalid;
	input wire fub_axi_bready;
	output wire [IW - 1:0] m_axi_awid;
	output wire [AW - 1:0] m_axi_awaddr;
	output wire [7:0] m_axi_awlen;
	output wire [2:0] m_axi_awsize;
	output wire [1:0] m_axi_awburst;
	output wire m_axi_awlock;
	output wire [3:0] m_axi_awcache;
	output wire [2:0] m_axi_awprot;
	output wire [3:0] m_axi_awqos;
	output wire [3:0] m_axi_awregion;
	output wire [UW - 1:0] m_axi_awuser;
	output wire m_axi_awvalid;
	input wire m_axi_awready;
	output wire [DW - 1:0] m_axi_wdata;
	output wire [SW - 1:0] m_axi_wstrb;
	output wire m_axi_wlast;
	output wire [UW - 1:0] m_axi_wuser;
	output wire m_axi_wvalid;
	input wire m_axi_wready;
	input wire [IW - 1:0] m_axi_bid;
	input wire [1:0] m_axi_bresp;
	input wire [UW - 1:0] m_axi_buser;
	input wire m_axi_bvalid;
	output wire m_axi_bready;
	output wire busy;
	input wire cam_clear;
	input wire cfg_monitor_enable;
	input wire cfg_error_enable;
	input wire cfg_timeout_enable;
	input wire cfg_compl_enable;
	input wire cfg_threshold_enable;
	input wire [15:0] cfg_timeout_cycles;
	input wire [3:0] cfg_freq_sel;
	input wire [15:0] cfg_axi_pkt_mask;
	input wire [31:0] cfg_latency_threshold;
	input wire cfg_addr_check_enable;
	input wire cfg_addr_match_enable;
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
	output wire [7:0] active_transactions;
	output wire [15:0] error_count;
	output wire [31:0] transaction_count;
	output wire [15:0] dropped_count;
	output wire [15:0] refused_count;
	axi4_master_wr #(
		.SKID_DEPTH_AW(SKID_DEPTH_AW),
		.SKID_DEPTH_W(SKID_DEPTH_W),
		.SKID_DEPTH_B(SKID_DEPTH_B),
		.AXI_ID_WIDTH(AXI_ID_WIDTH),
		.AXI_ADDR_WIDTH(AXI_ADDR_WIDTH),
		.AXI_DATA_WIDTH(AXI_DATA_WIDTH),
		.AXI_USER_WIDTH(AXI_USER_WIDTH),
		.AXI_WSTRB_WIDTH(AXI_WSTRB_WIDTH),
		.AW(AW),
		.DW(DW),
		.IW(IW),
		.SW(SW),
		.UW(UW),
		.AWSize(AWSize),
		.WSize(WSize),
		.BSize(BSize)
	) u_core(
		.aclk(aclk),
		.aresetn(aresetn),
		.fub_axi_awid(fub_axi_awid),
		.fub_axi_awaddr(fub_axi_awaddr),
		.fub_axi_awlen(fub_axi_awlen),
		.fub_axi_awsize(fub_axi_awsize),
		.fub_axi_awburst(fub_axi_awburst),
		.fub_axi_awlock(fub_axi_awlock),
		.fub_axi_awcache(fub_axi_awcache),
		.fub_axi_awprot(fub_axi_awprot),
		.fub_axi_awqos(fub_axi_awqos),
		.fub_axi_awregion(fub_axi_awregion),
		.fub_axi_awuser(fub_axi_awuser),
		.fub_axi_awvalid(fub_axi_awvalid),
		.fub_axi_awready(fub_axi_awready),
		.fub_axi_wdata(fub_axi_wdata),
		.fub_axi_wstrb(fub_axi_wstrb),
		.fub_axi_wlast(fub_axi_wlast),
		.fub_axi_wuser(fub_axi_wuser),
		.fub_axi_wvalid(fub_axi_wvalid),
		.fub_axi_wready(fub_axi_wready),
		.fub_axi_bid(fub_axi_bid),
		.fub_axi_bresp(fub_axi_bresp),
		.fub_axi_buser(fub_axi_buser),
		.fub_axi_bvalid(fub_axi_bvalid),
		.fub_axi_bready(fub_axi_bready),
		.m_axi_awid(m_axi_awid),
		.m_axi_awaddr(m_axi_awaddr),
		.m_axi_awlen(m_axi_awlen),
		.m_axi_awsize(m_axi_awsize),
		.m_axi_awburst(m_axi_awburst),
		.m_axi_awlock(m_axi_awlock),
		.m_axi_awcache(m_axi_awcache),
		.m_axi_awprot(m_axi_awprot),
		.m_axi_awqos(m_axi_awqos),
		.m_axi_awregion(m_axi_awregion),
		.m_axi_awuser(m_axi_awuser),
		.m_axi_awvalid(m_axi_awvalid),
		.m_axi_awready(m_axi_awready),
		.m_axi_wdata(m_axi_wdata),
		.m_axi_wstrb(m_axi_wstrb),
		.m_axi_wlast(m_axi_wlast),
		.m_axi_wuser(m_axi_wuser),
		.m_axi_wvalid(m_axi_wvalid),
		.m_axi_wready(m_axi_wready),
		.m_axi_bid(m_axi_bid),
		.m_axi_bresp(m_axi_bresp),
		.m_axi_buser(m_axi_buser),
		.m_axi_bvalid(m_axi_bvalid),
		.m_axi_bready(m_axi_bready),
		.busy(busy)
	);
	wire w_mon_cmd_valid;
	wire w_mon_data_valid;
	wire w_mon_resp_valid;
	wire [15:0] w_timeout_cnt;
	wire [15:0] w_perf_completed_count;
	wire [15:0] w_perf_error_count;
	assign w_mon_cmd_valid = fub_axi_awvalid & cfg_monitor_enable;
	assign w_mon_data_valid = fub_axi_wvalid & cfg_monitor_enable;
	assign w_mon_resp_valid = fub_axi_bvalid & cfg_monitor_enable;
	assign w_timeout_cnt = (cfg_timeout_cycles == 16'h0000 ? 16'hffff : cfg_timeout_cycles);
	function automatic signed [15:0] sv2v_cast_16_signed;
		input reg signed [15:0] inp;
		sv2v_cast_16_signed = inp;
	endfunction
	generate
		if (USE_MONITOR) begin : gen_monitor_lite
			axi_monitor_lite #(
				.UNIT_ID(UNIT_ID),
				.AGENT_ID(AGENT_ID),
				.MAX_TRANSACTIONS(MAX_TRANSACTIONS),
				.OUT_DEPTH(OUT_DEPTH),
				.N_ADDR_RANGES(N_ADDR_RANGES),
				.ADDR_RANGE_IS_ERROR(ADDR_RANGE_IS_ERROR),
				.ADDR_WIDTH(AW),
				.ID_WIDTH(IW),
				.IS_READ(1'b0),
				.IS_AXI(1'b1),
				.CFI_MIN_FREQ_MHZ(CFI_MIN_FREQ_MHZ),
				.CFI_MAX_FREQ_MHZ(CFI_MAX_FREQ_MHZ)
			) axi_monitor_lite_inst(
				.aclk(aclk),
				.aresetn(aresetn),
				.clear(cam_clear | ~cfg_monitor_enable),
				.i_mon_time(i_mon_time),
				.cmd_addr(fub_axi_awaddr),
				.cmd_id(fub_axi_awid),
				.cmd_len(fub_axi_awlen),
				.cmd_valid(w_mon_cmd_valid),
				.cmd_ready(fub_axi_awready),
				.data_id(fub_axi_awid),
				.data_last(fub_axi_wlast),
				.data_resp(2'b00),
				.data_valid(w_mon_data_valid),
				.data_ready(fub_axi_wready),
				.resp_id(fub_axi_bid),
				.resp_code(fub_axi_bresp),
				.resp_valid(w_mon_resp_valid),
				.resp_ready(fub_axi_bready),
				.cfg_freq_sel(cfg_freq_sel),
				.cfg_timeout_cnt(w_timeout_cnt),
				.cfg_error_enable(cfg_error_enable),
				.cfg_compl_enable(cfg_compl_enable),
				.cfg_timeout_enable(cfg_timeout_enable),
				.cfg_threshold_enable(cfg_threshold_enable),
				.cfg_active_trans_threshold(sv2v_cast_16_signed(ACTIVE_TRANS_THRESHOLD)),
				.cfg_axi_pkt_mask(cfg_axi_pkt_mask),
				.cfg_latency_threshold(cfg_latency_threshold),
				.cfg_addr_check_enable(cfg_addr_check_enable),
				.cfg_addr_match_enable(cfg_addr_match_enable),
				.cfg_addr_range_enable(cfg_addr_range_enable),
				.cfg_addr_range_low(cfg_addr_range_low),
				.cfg_addr_range_high(cfg_addr_range_high),
				.monbus_valid(monbus_valid),
				.monbus_ready(monbus_ready),
				.monbus_packet(monbus_packet),
				.monbus_timestamp(monbus_timestamp),
				.active_count(active_transactions),
				.busy(),
				.dropped_count(dropped_count),
				.refused_count(refused_count),
				.perf_completed_count(w_perf_completed_count),
				.perf_error_count(w_perf_error_count)
			);
		end
		else begin : gen_no_monitor
			assign monbus_valid = 1'b0;
			assign monbus_packet = 1'sb0;
			assign monbus_timestamp = 1'sb0;
			assign active_transactions = 8'h00;
			assign dropped_count = 16'h0000;
			assign refused_count = 16'h0000;
			assign w_perf_completed_count = 16'h0000;
			assign w_perf_error_count = 16'h0000;
		end
	endgenerate
	assign error_count = w_perf_error_count;
	assign transaction_count = {16'h0000, w_perf_completed_count};
endmodule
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
			initial $display("Error [%0t] .flat_build/prep/reset_sync.sv:261:17 - reset_sync.g_illegal.<unnamed_block>\n msg: ", $time, "reset_sync: N must be >= 2 (got %0d)", N);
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
module axi_bus_meter (
	aclk,
	aresetn,
	i_clear,
	i_freeze,
	i_valid,
	i_ready,
	i_channel_id,
	i_channel_valid,
	o_agg_productive,
	o_agg_backpressure,
	o_agg_starvation,
	o_agg_idle,
	o_ch_productive,
	o_ch_backpressure,
	o_ch_starvation,
	o_ch_idle,
	o_ch_overflow
);
	reg _sv2v_0;
	parameter signed [31:0] NUM_CHANNELS = 8;
	parameter signed [31:0] CW = (NUM_CHANNELS > 1 ? $clog2(NUM_CHANNELS) : 1);
	input wire aclk;
	input wire aresetn;
	input wire i_clear;
	input wire i_freeze;
	input wire i_valid;
	input wire i_ready;
	input wire [CW - 1:0] i_channel_id;
	input wire i_channel_valid;
	output wire [31:0] o_agg_productive;
	output wire [31:0] o_agg_backpressure;
	output wire [31:0] o_agg_starvation;
	output wire [31:0] o_agg_idle;
	output reg [(NUM_CHANNELS * 16) - 1:0] o_ch_productive;
	output reg [(NUM_CHANNELS * 16) - 1:0] o_ch_backpressure;
	output reg [(NUM_CHANNELS * 16) - 1:0] o_ch_starvation;
	output reg [(NUM_CHANNELS * 16) - 1:0] o_ch_idle;
	output reg [(NUM_CHANNELS * 4) - 1:0] o_ch_overflow;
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
	wire w_prod;
	wire w_bp;
	wire w_starv;
	wire w_idle;
	assign w_prod = i_valid && i_ready;
	assign w_bp = i_valid && !i_ready;
	assign w_starv = !i_valid && i_ready;
	assign w_idle = !i_valid && !i_ready;
	reg [31:0] r_agg_prod;
	reg [31:0] r_agg_bp;
	reg [31:0] r_agg_starv;
	reg [31:0] r_agg_idle;
	always @(posedge aclk or negedge w_aresetn)
		if (!w_aresetn) begin
			r_agg_prod <= 1'sb0;
			r_agg_bp <= 1'sb0;
			r_agg_starv <= 1'sb0;
			r_agg_idle <= 1'sb0;
		end
		else if (i_clear) begin
			r_agg_prod <= 1'sb0;
			r_agg_bp <= 1'sb0;
			r_agg_starv <= 1'sb0;
			r_agg_idle <= 1'sb0;
		end
		else if (!i_freeze) begin
			if (w_prod)
				r_agg_prod <= r_agg_prod + 32'd1;
			if (w_bp)
				r_agg_bp <= r_agg_bp + 32'd1;
			if (w_starv)
				r_agg_starv <= r_agg_starv + 32'd1;
			if (w_idle)
				r_agg_idle <= r_agg_idle + 32'd1;
		end
	assign o_agg_productive = r_agg_prod;
	assign o_agg_backpressure = r_agg_bp;
	assign o_agg_starvation = r_agg_starv;
	assign o_agg_idle = r_agg_idle;
	reg [15:0] r_ch_prod [0:NUM_CHANNELS - 1];
	reg [15:0] r_ch_bp [0:NUM_CHANNELS - 1];
	reg [15:0] r_ch_starv [0:NUM_CHANNELS - 1];
	reg [15:0] r_ch_idle [0:NUM_CHANNELS - 1];
	reg [3:0] r_ch_overflow [0:NUM_CHANNELS - 1];
	always @(posedge aclk or negedge w_aresetn)
		if (!w_aresetn) begin : sv2v_autoblock_1
			reg signed [31:0] c;
			for (c = 0; c < NUM_CHANNELS; c = c + 1)
				begin
					r_ch_prod[c] <= 1'sb0;
					r_ch_bp[c] <= 1'sb0;
					r_ch_starv[c] <= 1'sb0;
					r_ch_idle[c] <= 1'sb0;
					r_ch_overflow[c] <= 1'sb0;
				end
		end
		else if (i_clear) begin : sv2v_autoblock_2
			reg signed [31:0] c;
			for (c = 0; c < NUM_CHANNELS; c = c + 1)
				begin
					r_ch_prod[c] <= 1'sb0;
					r_ch_bp[c] <= 1'sb0;
					r_ch_starv[c] <= 1'sb0;
					r_ch_idle[c] <= 1'sb0;
					r_ch_overflow[c] <= 1'sb0;
				end
		end
		else if (!i_freeze && i_channel_valid) begin
			if (w_prod) begin
				if (r_ch_prod[i_channel_id] == 16'hffff)
					r_ch_overflow[i_channel_id][3] <= 1'b1;
				r_ch_prod[i_channel_id] <= r_ch_prod[i_channel_id] + 16'd1;
			end
			if (w_bp) begin
				if (r_ch_bp[i_channel_id] == 16'hffff)
					r_ch_overflow[i_channel_id][2] <= 1'b1;
				r_ch_bp[i_channel_id] <= r_ch_bp[i_channel_id] + 16'd1;
			end
			if (w_starv) begin
				if (r_ch_starv[i_channel_id] == 16'hffff)
					r_ch_overflow[i_channel_id][1] <= 1'b1;
				r_ch_starv[i_channel_id] <= r_ch_starv[i_channel_id] + 16'd1;
			end
			if (w_idle) begin
				if (r_ch_idle[i_channel_id] == 16'hffff)
					r_ch_overflow[i_channel_id][0] <= 1'b1;
				r_ch_idle[i_channel_id] <= r_ch_idle[i_channel_id] + 16'd1;
			end
		end
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_3
			reg signed [31:0] c;
			for (c = 0; c < NUM_CHANNELS; c = c + 1)
				begin
					o_ch_productive[((NUM_CHANNELS - 1) - c) * 16+:16] = r_ch_prod[c];
					o_ch_backpressure[((NUM_CHANNELS - 1) - c) * 16+:16] = r_ch_bp[c];
					o_ch_starvation[((NUM_CHANNELS - 1) - c) * 16+:16] = r_ch_starv[c];
					o_ch_idle[((NUM_CHANNELS - 1) - c) * 16+:16] = r_ch_idle[c];
				end
		end
	end
	always @(*) begin
		if (_sv2v_0)
			;
		o_ch_overflow = 1'sb0;
		begin : sv2v_autoblock_4
			reg signed [31:0] c;
			for (c = 0; c < NUM_CHANNELS; c = c + 1)
				o_ch_overflow[c * 4+:4] = r_ch_overflow[c];
		end
	end
	initial _sv2v_0 = 0;
endmodule
module axi_perf_latency_hist (
	aclk,
	aresetn,
	i_clear,
	i_freeze,
	cmd_valid,
	cmd_ready,
	cmd_id,
	data_valid,
	data_ready,
	data_last,
	data_id,
	resp_valid,
	resp_ready,
	resp_id,
	i_hist_metric,
	i_hist_bin,
	o_hist_count,
	o_hist_total,
	o_lat_sum,
	o_lat_min,
	o_lat_max,
	o_cmd_block,
	o_sample_lost
);
	parameter signed [31:0] ID_WIDTH = 8;
	parameter signed [31:0] NUM_CHANNELS = 8;
	parameter signed [31:0] MAX_OUTSTANDING = 8;
	parameter signed [31:0] NUM_BINS = 16;
	parameter [0:0] IS_READ = 1'b1;
	parameter signed [31:0] CNT_W = 32;
	parameter [0:0] EXACT_STATS = 1'b0;
	parameter signed [31:0] CW = (NUM_CHANNELS > 1 ? $clog2(NUM_CHANNELS) : 1);
	parameter signed [31:0] PW = (MAX_OUTSTANDING > 1 ? $clog2(MAX_OUTSTANDING) : 1);
	parameter signed [31:0] PW1 = PW + 1;
	parameter signed [31:0] BINW = (NUM_BINS > 1 ? $clog2(NUM_BINS) : 1);
	input wire aclk;
	input wire aresetn;
	input wire i_clear;
	input wire i_freeze;
	input wire cmd_valid;
	input wire cmd_ready;
	input wire [ID_WIDTH - 1:0] cmd_id;
	input wire data_valid;
	input wire data_ready;
	input wire data_last;
	input wire [ID_WIDTH - 1:0] data_id;
	input wire resp_valid;
	input wire resp_ready;
	input wire [ID_WIDTH - 1:0] resp_id;
	input wire i_hist_metric;
	input wire [BINW - 1:0] i_hist_bin;
	output wire [CNT_W - 1:0] o_hist_count;
	output wire [CNT_W - 1:0] o_hist_total;
	output wire [63:0] o_lat_sum;
	output wire [31:0] o_lat_min;
	output wire [31:0] o_lat_max;
	output wire o_cmd_block;
	output wire o_sample_lost;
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
	localparam signed [31:0] NUM_METRICS = (IS_READ ? 2 : 1);
	reg [31:0] r_time;
	always @(posedge aclk or negedge w_aresetn)
		if (!w_aresetn)
			r_time <= 32'h00000000;
		else
			r_time <= r_time + 32'h00000001;
	function automatic [BINW - 1:0] latency_bin;
		input reg [31:0] lat;
		begin
			latency_bin = 1'sb0;
			begin : sv2v_autoblock_1
				reg signed [31:0] b;
				for (b = 0; b < NUM_BINS; b = b + 1)
					if (lat >= (32'h00000001 << b))
						latency_bin = b[BINW - 1:0];
			end
		end
	endfunction
	localparam signed [31:0] TSN = NUM_CHANNELS * MAX_OUTSTANDING;
	localparam signed [31:0] TSW = (TSN > 1 ? $clog2(TSN) : 1);
	(* ram_style = "distributed" *) reg [31:0] r_ts [0:TSN - 1];
	wire [TSW - 1:0] w_ts_rd_idx;
	wire [TSW - 1:0] w_ts_wr_idx;
	reg [PW - 1:0] r_head [0:NUM_CHANNELS - 1];
	reg [PW - 1:0] r_tail [0:NUM_CHANNELS - 1];
	reg [PW:0] r_cnt [0:NUM_CHANNELS - 1];
	reg r_burst_active [0:NUM_CHANNELS - 1];
	reg [CNT_W - 1:0] r_hist [0:1][0:NUM_BINS - 1];
	reg [CNT_W - 1:0] r_total [0:1];
	wire [CW - 1:0] w_ch_cmd;
	wire [CW - 1:0] w_ch_dat;
	wire [CW - 1:0] w_ch_resp;
	wire w_cmd_hs;
	wire w_dat_hs;
	wire w_resp_hs;
	assign w_ch_cmd = (NUM_CHANNELS > 1 ? cmd_id[CW - 1:0] : {CW {1'sb0}});
	assign w_ch_dat = (NUM_CHANNELS > 1 ? data_id[CW - 1:0] : {CW {1'sb0}});
	assign w_ch_resp = (NUM_CHANNELS > 1 ? resp_id[CW - 1:0] : {CW {1'sb0}});
	assign w_cmd_hs = cmd_valid && cmd_ready;
	assign w_dat_hs = (IS_READ && data_valid) && data_ready;
	assign w_resp_hs = (!IS_READ && resp_valid) && resp_ready;
	wire [CW - 1:0] w_ch_done;
	wire w_done_hs;
	wire w_done_last;
	assign w_ch_done = (IS_READ ? w_ch_dat : w_ch_resp);
	assign w_done_hs = (IS_READ ? w_dat_hs : w_resp_hs);
	assign w_done_last = (IS_READ ? data_last : 1'b1);
	wire [31:0] w_start_ts;
	function automatic [TSW - 1:0] sv2v_cast_E1DA6;
		input reg [TSW - 1:0] inp;
		sv2v_cast_E1DA6 = inp;
	endfunction
	assign w_ts_rd_idx = sv2v_cast_E1DA6((w_ch_done * MAX_OUTSTANDING) + r_head[w_ch_done]);
	assign w_ts_wr_idx = sv2v_cast_E1DA6((w_ch_cmd * MAX_OUTSTANDING) + r_tail[w_ch_cmd]);
	assign w_start_ts = r_ts[w_ts_rd_idx];
	wire w_first_beat;
	assign w_first_beat = (IS_READ ? w_dat_hs && !r_burst_active[w_ch_dat] : w_resp_hs);
	wire w_pop;
	wire w_full_ch;
	wire w_push;
	assign w_pop = (w_done_hs && w_done_last) && (r_cnt[w_ch_done] != {(PW >= 0 ? PW + 1 : 1 - PW) {1'sb0}});
	function automatic signed [PW1 - 1:0] sv2v_cast_1BC20_signed;
		input reg signed [PW1 - 1:0] inp;
		sv2v_cast_1BC20_signed = inp;
	endfunction
	assign w_full_ch = (r_cnt[w_ch_cmd] >= sv2v_cast_1BC20_signed(MAX_OUTSTANDING)) && !(w_pop && (w_ch_done == w_ch_cmd));
	assign w_push = w_cmd_hs && !w_full_ch;
	assign o_cmd_block = w_full_ch;
	assign o_sample_lost = (w_cmd_hs && w_full_ch) && !i_freeze;
	wire w_ev_m0;
	wire w_ev_m1;
	wire w_ev;
	assign w_ev_m0 = w_first_beat && (r_cnt[w_ch_done] != {(PW >= 0 ? PW + 1 : 1 - PW) {1'sb0}});
	assign w_ev_m1 = ((IS_READ && w_done_hs) && w_done_last) && (r_cnt[w_ch_done] != {(PW >= 0 ? PW + 1 : 1 - PW) {1'sb0}});
	assign w_ev = w_ev_m0 || w_ev_m1;
	reg s0_valid;
	reg s0_m0;
	reg s0_m1;
	reg [31:0] s0_start_ts;
	reg [31:0] s0_time;
	reg s1_valid;
	reg s1_m0;
	reg s1_m1;
	reg [31:0] s1_lat;
	reg s2_valid;
	reg s2_m0;
	reg s2_m1;
	reg [BINW - 1:0] s2_bin;
	reg [31:0] s2_lat;
	integer ci;
	integer bi;
	function automatic signed [PW - 1:0] sv2v_cast_D1740_signed;
		input reg signed [PW - 1:0] inp;
		sv2v_cast_D1740_signed = inp;
	endfunction
	function automatic signed [CNT_W - 1:0] sv2v_cast_7B3D1_signed;
		input reg signed [CNT_W - 1:0] inp;
		sv2v_cast_7B3D1_signed = inp;
	endfunction
	always @(posedge aclk or negedge w_aresetn)
		if (!w_aresetn || i_clear) begin
			for (ci = 0; ci < NUM_CHANNELS; ci = ci + 1)
				begin
					r_head[ci] <= 1'sb0;
					r_tail[ci] <= 1'sb0;
					r_cnt[ci] <= 1'sb0;
					r_burst_active[ci] <= 1'b0;
				end
			for (ci = 0; ci < 2; ci = ci + 1)
				begin
					r_total[ci] <= 1'sb0;
					for (bi = 0; bi < NUM_BINS; bi = bi + 1)
						r_hist[ci][bi] <= 1'sb0;
				end
			s0_valid <= 1'b0;
			s0_m0 <= 1'b0;
			s0_m1 <= 1'b0;
			s1_valid <= 1'b0;
			s1_m0 <= 1'b0;
			s1_m1 <= 1'b0;
			s2_valid <= 1'b0;
			s2_m0 <= 1'b0;
			s2_m1 <= 1'b0;
			s0_start_ts <= 1'sb0;
			s0_time <= 1'sb0;
			s1_lat <= 1'sb0;
			s2_bin <= 1'sb0;
			s2_lat <= 1'sb0;
		end
		else begin
			if (!i_freeze) begin
				if (w_push)
					r_tail[w_ch_cmd] <= (r_tail[w_ch_cmd] == sv2v_cast_D1740_signed(MAX_OUTSTANDING - 1) ? {PW {1'sb0}} : r_tail[w_ch_cmd] + sv2v_cast_D1740_signed(1));
				if (w_ev_m0 && IS_READ)
					r_burst_active[w_ch_dat] <= 1'b1;
				if (w_pop) begin
					r_head[w_ch_done] <= (r_head[w_ch_done] == sv2v_cast_D1740_signed(MAX_OUTSTANDING - 1) ? {PW {1'sb0}} : r_head[w_ch_done] + sv2v_cast_D1740_signed(1));
					if (IS_READ)
						r_burst_active[w_ch_done] <= 1'b0;
				end
				if ((w_push && w_pop) && (w_ch_cmd == w_ch_done))
					r_cnt[w_ch_cmd] <= r_cnt[w_ch_cmd];
				else begin
					if (w_push)
						r_cnt[w_ch_cmd] <= r_cnt[w_ch_cmd] + sv2v_cast_1BC20_signed(1);
					if (w_pop)
						r_cnt[w_ch_done] <= r_cnt[w_ch_done] - sv2v_cast_1BC20_signed(1);
				end
			end
			s0_valid <= w_ev && !i_freeze;
			s0_m0 <= w_ev_m0 && !i_freeze;
			s0_m1 <= w_ev_m1 && !i_freeze;
			s0_start_ts <= w_start_ts;
			s0_time <= r_time;
			s1_valid <= s0_valid;
			s1_m0 <= s0_m0;
			s1_m1 <= s0_m1;
			s1_lat <= s0_time - s0_start_ts;
			s2_valid <= s1_valid;
			s2_m0 <= s1_m0;
			s2_m1 <= s1_m1;
			s2_bin <= latency_bin(s1_lat);
			s2_lat <= s1_lat;
			if (s2_valid && s2_m0) begin
				r_hist[0][s2_bin] <= r_hist[0][s2_bin] + sv2v_cast_7B3D1_signed(1);
				r_total[0] <= r_total[0] + sv2v_cast_7B3D1_signed(1);
			end
			if (s2_valid && s2_m1) begin
				r_hist[1][s2_bin] <= r_hist[1][s2_bin] + sv2v_cast_7B3D1_signed(1);
				r_total[1] <= r_total[1] + sv2v_cast_7B3D1_signed(1);
			end
		end
	always @(posedge aclk)
		if ((!i_clear && !i_freeze) && w_push)
			r_ts[w_ts_wr_idx] <= r_time;
	assign o_hist_count = r_hist[(i_hist_metric ? 1 : 0)][i_hist_bin];
	assign o_hist_total = r_total[(i_hist_metric ? 1 : 0)];
	function automatic [63:0] sv2v_cast_64;
		input reg [63:0] inp;
		sv2v_cast_64 = inp;
	endfunction
	generate
		if (EXACT_STATS) begin : g_exact
			reg [63:0] r_sum [0:1];
			reg [31:0] r_min [0:1];
			reg [31:0] r_max [0:1];
			wire [1:0] w_hit;
			assign w_hit = {s2_valid && s2_m1, s2_valid && s2_m0};
			always @(posedge aclk or negedge w_aresetn)
				if (!w_aresetn || i_clear) begin : sv2v_autoblock_2
					reg signed [31:0] m;
					for (m = 0; m < 2; m = m + 1)
						begin
							r_sum[m] <= 1'sb0;
							r_min[m] <= 1'sb1;
							r_max[m] <= 1'sb0;
						end
				end
				else begin : sv2v_autoblock_3
					reg signed [31:0] m;
					for (m = 0; m < 2; m = m + 1)
						if (w_hit[m]) begin
							r_sum[m] <= r_sum[m] + sv2v_cast_64(s2_lat);
							if (s2_lat < r_min[m])
								r_min[m] <= s2_lat;
							if (s2_lat > r_max[m])
								r_max[m] <= s2_lat;
						end
				end
			assign o_lat_sum = r_sum[(i_hist_metric ? 1 : 0)];
			assign o_lat_min = r_min[(i_hist_metric ? 1 : 0)];
			assign o_lat_max = r_max[(i_hist_metric ? 1 : 0)];
		end
		else begin : g_no_exact
			assign o_lat_sum = 1'sb0;
			assign o_lat_min = 1'sb0;
			assign o_lat_max = 1'sb0;
		end
	endgenerate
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
module axi4_master_rd_monlite (
	aclk,
	aresetn,
	fub_axi_arid,
	fub_axi_araddr,
	fub_axi_arlen,
	fub_axi_arsize,
	fub_axi_arburst,
	fub_axi_arlock,
	fub_axi_arcache,
	fub_axi_arprot,
	fub_axi_arqos,
	fub_axi_arregion,
	fub_axi_aruser,
	fub_axi_arvalid,
	fub_axi_arready,
	fub_axi_rid,
	fub_axi_rdata,
	fub_axi_rresp,
	fub_axi_rlast,
	fub_axi_ruser,
	fub_axi_rvalid,
	fub_axi_rready,
	m_axi_arid,
	m_axi_araddr,
	m_axi_arlen,
	m_axi_arsize,
	m_axi_arburst,
	m_axi_arlock,
	m_axi_arcache,
	m_axi_arprot,
	m_axi_arqos,
	m_axi_arregion,
	m_axi_aruser,
	m_axi_arvalid,
	m_axi_arready,
	m_axi_rid,
	m_axi_rdata,
	m_axi_rresp,
	m_axi_rlast,
	m_axi_ruser,
	m_axi_rvalid,
	m_axi_rready,
	busy,
	cam_clear,
	cfg_monitor_enable,
	cfg_error_enable,
	cfg_timeout_enable,
	cfg_compl_enable,
	cfg_threshold_enable,
	cfg_timeout_cycles,
	cfg_freq_sel,
	cfg_axi_pkt_mask,
	cfg_latency_threshold,
	cfg_addr_check_enable,
	cfg_addr_match_enable,
	cfg_addr_range_enable,
	cfg_addr_range_low,
	cfg_addr_range_high,
	i_mon_time,
	monbus_valid,
	monbus_ready,
	monbus_packet,
	monbus_timestamp,
	active_transactions,
	error_count,
	transaction_count,
	dropped_count,
	refused_count
);
	parameter [0:0] USE_MONITOR = 1'b1;
	parameter [7:0] UNIT_ID = 8'h01;
	parameter [15:0] AGENT_ID = 16'h000a;
	parameter signed [31:0] MAX_TRANSACTIONS = 8;
	parameter signed [31:0] ACTIVE_TRANS_THRESHOLD = MAX_TRANSACTIONS / 2;
	parameter signed [31:0] OUT_DEPTH = 16;
	parameter signed [31:0] N_ADDR_RANGES = 0;
	parameter [(N_ADDR_RANGES > 0 ? N_ADDR_RANGES : 1) - 1:0] ADDR_RANGE_IS_ERROR = 1'sb0;
	parameter signed [31:0] ACLK_MHZ = 100;
	parameter signed [31:0] CFI_MIN_FREQ_MHZ = ACLK_MHZ;
	parameter signed [31:0] CFI_MAX_FREQ_MHZ = ACLK_MHZ;
	parameter signed [31:0] SKID_DEPTH_AR = 2;
	parameter signed [31:0] SKID_DEPTH_R = 4;
	parameter signed [31:0] AXI_ID_WIDTH = 8;
	parameter signed [31:0] AXI_ADDR_WIDTH = 32;
	parameter signed [31:0] AXI_DATA_WIDTH = 32;
	parameter signed [31:0] AXI_USER_WIDTH = 1;
	parameter signed [31:0] AXI_WSTRB_WIDTH = AXI_DATA_WIDTH / 8;
	parameter signed [31:0] AW = AXI_ADDR_WIDTH;
	parameter signed [31:0] DW = AXI_DATA_WIDTH;
	parameter signed [31:0] IW = AXI_ID_WIDTH;
	parameter signed [31:0] SW = AXI_WSTRB_WIDTH;
	parameter signed [31:0] UW = AXI_USER_WIDTH;
	parameter signed [31:0] ARSize = ((IW + AW) + 29) + UW;
	parameter signed [31:0] RSize = ((IW + DW) + 3) + UW;
	input wire aclk;
	input wire aresetn;
	input wire [IW - 1:0] fub_axi_arid;
	input wire [AW - 1:0] fub_axi_araddr;
	input wire [7:0] fub_axi_arlen;
	input wire [2:0] fub_axi_arsize;
	input wire [1:0] fub_axi_arburst;
	input wire fub_axi_arlock;
	input wire [3:0] fub_axi_arcache;
	input wire [2:0] fub_axi_arprot;
	input wire [3:0] fub_axi_arqos;
	input wire [3:0] fub_axi_arregion;
	input wire [UW - 1:0] fub_axi_aruser;
	input wire fub_axi_arvalid;
	output wire fub_axi_arready;
	output wire [IW - 1:0] fub_axi_rid;
	output wire [DW - 1:0] fub_axi_rdata;
	output wire [1:0] fub_axi_rresp;
	output wire fub_axi_rlast;
	output wire [UW - 1:0] fub_axi_ruser;
	output wire fub_axi_rvalid;
	input wire fub_axi_rready;
	output wire [IW - 1:0] m_axi_arid;
	output wire [AW - 1:0] m_axi_araddr;
	output wire [7:0] m_axi_arlen;
	output wire [2:0] m_axi_arsize;
	output wire [1:0] m_axi_arburst;
	output wire m_axi_arlock;
	output wire [3:0] m_axi_arcache;
	output wire [2:0] m_axi_arprot;
	output wire [3:0] m_axi_arqos;
	output wire [3:0] m_axi_arregion;
	output wire [UW - 1:0] m_axi_aruser;
	output wire m_axi_arvalid;
	input wire m_axi_arready;
	input wire [IW - 1:0] m_axi_rid;
	input wire [DW - 1:0] m_axi_rdata;
	input wire [1:0] m_axi_rresp;
	input wire m_axi_rlast;
	input wire [UW - 1:0] m_axi_ruser;
	input wire m_axi_rvalid;
	output wire m_axi_rready;
	output wire busy;
	input wire cam_clear;
	input wire cfg_monitor_enable;
	input wire cfg_error_enable;
	input wire cfg_timeout_enable;
	input wire cfg_compl_enable;
	input wire cfg_threshold_enable;
	input wire [15:0] cfg_timeout_cycles;
	input wire [3:0] cfg_freq_sel;
	input wire [15:0] cfg_axi_pkt_mask;
	input wire [31:0] cfg_latency_threshold;
	input wire cfg_addr_check_enable;
	input wire cfg_addr_match_enable;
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
	output wire [7:0] active_transactions;
	output wire [15:0] error_count;
	output wire [31:0] transaction_count;
	output wire [15:0] dropped_count;
	output wire [15:0] refused_count;
	axi4_master_rd #(
		.SKID_DEPTH_AR(SKID_DEPTH_AR),
		.SKID_DEPTH_R(SKID_DEPTH_R),
		.AXI_ID_WIDTH(AXI_ID_WIDTH),
		.AXI_ADDR_WIDTH(AXI_ADDR_WIDTH),
		.AXI_DATA_WIDTH(AXI_DATA_WIDTH),
		.AXI_USER_WIDTH(AXI_USER_WIDTH),
		.AXI_WSTRB_WIDTH(AXI_WSTRB_WIDTH),
		.AW(AW),
		.DW(DW),
		.IW(IW),
		.SW(SW),
		.UW(UW),
		.ARSize(ARSize),
		.RSize(RSize)
	) u_core(
		.aclk(aclk),
		.aresetn(aresetn),
		.fub_axi_arid(fub_axi_arid),
		.fub_axi_araddr(fub_axi_araddr),
		.fub_axi_arlen(fub_axi_arlen),
		.fub_axi_arsize(fub_axi_arsize),
		.fub_axi_arburst(fub_axi_arburst),
		.fub_axi_arlock(fub_axi_arlock),
		.fub_axi_arcache(fub_axi_arcache),
		.fub_axi_arprot(fub_axi_arprot),
		.fub_axi_arqos(fub_axi_arqos),
		.fub_axi_arregion(fub_axi_arregion),
		.fub_axi_aruser(fub_axi_aruser),
		.fub_axi_arvalid(fub_axi_arvalid),
		.fub_axi_arready(fub_axi_arready),
		.fub_axi_rid(fub_axi_rid),
		.fub_axi_rdata(fub_axi_rdata),
		.fub_axi_rresp(fub_axi_rresp),
		.fub_axi_rlast(fub_axi_rlast),
		.fub_axi_ruser(fub_axi_ruser),
		.fub_axi_rvalid(fub_axi_rvalid),
		.fub_axi_rready(fub_axi_rready),
		.m_axi_arid(m_axi_arid),
		.m_axi_araddr(m_axi_araddr),
		.m_axi_arlen(m_axi_arlen),
		.m_axi_arsize(m_axi_arsize),
		.m_axi_arburst(m_axi_arburst),
		.m_axi_arlock(m_axi_arlock),
		.m_axi_arcache(m_axi_arcache),
		.m_axi_arprot(m_axi_arprot),
		.m_axi_arqos(m_axi_arqos),
		.m_axi_arregion(m_axi_arregion),
		.m_axi_aruser(m_axi_aruser),
		.m_axi_arvalid(m_axi_arvalid),
		.m_axi_arready(m_axi_arready),
		.m_axi_rid(m_axi_rid),
		.m_axi_rdata(m_axi_rdata),
		.m_axi_rresp(m_axi_rresp),
		.m_axi_rlast(m_axi_rlast),
		.m_axi_ruser(m_axi_ruser),
		.m_axi_rvalid(m_axi_rvalid),
		.m_axi_rready(m_axi_rready),
		.busy(busy)
	);
	wire w_mon_cmd_valid;
	wire w_mon_data_valid;
	wire w_mon_resp_valid;
	wire [15:0] w_timeout_cnt;
	wire [15:0] w_perf_completed_count;
	wire [15:0] w_perf_error_count;
	assign w_mon_cmd_valid = fub_axi_arvalid & cfg_monitor_enable;
	assign w_mon_data_valid = fub_axi_rvalid & cfg_monitor_enable;
	assign w_mon_resp_valid = (fub_axi_rvalid && fub_axi_rlast) & cfg_monitor_enable;
	assign w_timeout_cnt = (cfg_timeout_cycles == 16'h0000 ? 16'hffff : cfg_timeout_cycles);
	function automatic signed [15:0] sv2v_cast_16_signed;
		input reg signed [15:0] inp;
		sv2v_cast_16_signed = inp;
	endfunction
	generate
		if (USE_MONITOR) begin : gen_monitor_lite
			axi_monitor_lite #(
				.UNIT_ID(UNIT_ID),
				.AGENT_ID(AGENT_ID),
				.MAX_TRANSACTIONS(MAX_TRANSACTIONS),
				.OUT_DEPTH(OUT_DEPTH),
				.N_ADDR_RANGES(N_ADDR_RANGES),
				.ADDR_RANGE_IS_ERROR(ADDR_RANGE_IS_ERROR),
				.ADDR_WIDTH(AW),
				.ID_WIDTH(IW),
				.IS_READ(1'b1),
				.IS_AXI(1'b1),
				.CFI_MIN_FREQ_MHZ(CFI_MIN_FREQ_MHZ),
				.CFI_MAX_FREQ_MHZ(CFI_MAX_FREQ_MHZ)
			) axi_monitor_lite_inst(
				.aclk(aclk),
				.aresetn(aresetn),
				.clear(cam_clear | ~cfg_monitor_enable),
				.i_mon_time(i_mon_time),
				.cmd_addr(fub_axi_araddr),
				.cmd_id(fub_axi_arid),
				.cmd_len(fub_axi_arlen),
				.cmd_valid(w_mon_cmd_valid),
				.cmd_ready(fub_axi_arready),
				.data_id(fub_axi_rid),
				.data_last(fub_axi_rlast),
				.data_resp(fub_axi_rresp),
				.data_valid(w_mon_data_valid),
				.data_ready(fub_axi_rready),
				.resp_id(fub_axi_rid),
				.resp_code(fub_axi_rresp),
				.resp_valid(w_mon_resp_valid),
				.resp_ready(fub_axi_rready),
				.cfg_freq_sel(cfg_freq_sel),
				.cfg_timeout_cnt(w_timeout_cnt),
				.cfg_error_enable(cfg_error_enable),
				.cfg_compl_enable(cfg_compl_enable),
				.cfg_timeout_enable(cfg_timeout_enable),
				.cfg_threshold_enable(cfg_threshold_enable),
				.cfg_active_trans_threshold(sv2v_cast_16_signed(ACTIVE_TRANS_THRESHOLD)),
				.cfg_axi_pkt_mask(cfg_axi_pkt_mask),
				.cfg_latency_threshold(cfg_latency_threshold),
				.cfg_addr_check_enable(cfg_addr_check_enable),
				.cfg_addr_match_enable(cfg_addr_match_enable),
				.cfg_addr_range_enable(cfg_addr_range_enable),
				.cfg_addr_range_low(cfg_addr_range_low),
				.cfg_addr_range_high(cfg_addr_range_high),
				.monbus_valid(monbus_valid),
				.monbus_ready(monbus_ready),
				.monbus_packet(monbus_packet),
				.monbus_timestamp(monbus_timestamp),
				.active_count(active_transactions),
				.busy(),
				.dropped_count(dropped_count),
				.refused_count(refused_count),
				.perf_completed_count(w_perf_completed_count),
				.perf_error_count(w_perf_error_count)
			);
		end
		else begin : gen_no_monitor
			assign monbus_valid = 1'b0;
			assign monbus_packet = 1'sb0;
			assign monbus_timestamp = 1'sb0;
			assign active_transactions = 8'h00;
			assign dropped_count = 16'h0000;
			assign refused_count = 16'h0000;
			assign w_perf_completed_count = 16'h0000;
			assign w_perf_error_count = 16'h0000;
		end
	endgenerate
	assign error_count = w_perf_error_count;
	assign transaction_count = {16'h0000, w_perf_completed_count};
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
		$display("Fatal [%0t] .flat_build/prep/descriptor_engine.sv:153:13 - descriptor_engine.<unnamed_block>.<unnamed_block>\n msg: ", $time, "AXI_ID_WIDTH (%0d) must be >= CHAN_WIDTH (%0d)", AXI_ID_WIDTH, CHAN_WIDTH);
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
module descriptor_engine_shared (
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
	parameter signed [31:0] NUM_CHANNELS = 8;
	parameter signed [31:0] CHAN_WIDTH = (NUM_CHANNELS > 1 ? $clog2(NUM_CHANNELS) : 1);
	parameter signed [31:0] ADDR_WIDTH = 64;
	parameter signed [31:0] AXI_ID_WIDTH = 8;
	parameter signed [31:0] FIFO_DEPTH = 8;
	parameter signed [31:0] USE_ROW_COL_MAJOR_ADDRESSING = 1;
	parameter [15:0] MON_AGENT_BASE = 16'h0010;
	parameter [7:0] MON_UNIT_ID = 8'h01;
	parameter signed [31:0] MON_FIFO_DEPTH = 4;
	parameter [0:0] GEN_MON = 1'b1;
	parameter signed [31:0] NC = NUM_CHANNELS;
	parameter signed [31:0] CW = CHAN_WIDTH;
	input wire clk;
	input wire rst_n;
	input wire [NC - 1:0] apb_valid;
	output wire [NC - 1:0] apb_ready;
	input wire [(NC * ADDR_WIDTH) - 1:0] apb_addr;
	input wire [NC - 1:0] channel_idle;
	output wire [NC - 1:0] descriptor_valid;
	input wire [NC - 1:0] descriptor_ready;
	output wire [(NC * 256) - 1:0] descriptor_packet;
	output wire [(NC * 256) - 1:0] descriptor_ext_packet;
	output wire [NC - 1:0] descriptor_error;
	output wire [NC - 1:0] descriptor_eos;
	output wire [NC - 1:0] descriptor_eol;
	output wire [NC - 1:0] descriptor_eod;
	output wire [(NC * 2) - 1:0] descriptor_type;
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
	input wire [NC - 1:0] cfg_channel_reset;
	output wire [NC - 1:0] descriptor_engine_idle;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	output wire mon_valid;
	input wire mon_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] mon_packet;
	output wire [63:0] mon_timestamp;
	localparam [0:0] EXT_EN = USE_ROW_COL_MAJOR_ADDRESSING != 0;
	localparam signed [31:0] DFC_W = $clog2(FIFO_DEPTH) + 1;
	localparam signed [31:0] FW = 261;
	initial if (AXI_ID_WIDTH < CW) begin
		$display("Fatal [%0t] .flat_build/prep/descriptor_engine_shared.sv:135:13 - descriptor_engine_shared.<unnamed_block>.<unnamed_block>\n msg: ", $time, "AXI_ID_WIDTH (%0d) must be >= CHAN_WIDTH (%0d)", AXI_ID_WIDTH, CW);
		$finish(1);
	end
	reg [2:0] r_st [0:NC - 1];
	reg [ADDR_WIDTH - 1:0] r_pend_addr [0:NC - 1];
	reg [NC - 1:0] r_apb_ip;
	reg [NC - 1:0] r_idle_prev;
	reg [NC - 1:0] r_reset;
	reg [NC - 1:0] r_err;
	reg [NC - 1:0] r_owe;
	wire [NC - 1:0] w_fifo_wr_valid;
	wire [NC - 1:0] w_fifo_wr_ready;
	wire [NC - 1:0] w_fifo_rd_valid;
	wire [NC - 1:0] w_fifo_rd_ready;
	wire [DFC_W - 1:0] w_fifo_count [0:NC - 1];
	wire [260:0] w_fifo_rd_data [0:NC - 1];
	wire [260:0] w_fifo_wr_data;
	wire [255:0] w_ext_wr_data;
	function automatic in_range;
		input reg [ADDR_WIDTH - 1:0] a;
		input reg [ADDR_WIDTH - 1:0] b0;
		input reg [ADDR_WIDTH - 1:0] l0;
		input reg [ADDR_WIDTH - 1:0] b1;
		input reg [ADDR_WIDTH - 1:0] l1;
		in_range = ((a >= b0) && (a <= l0)) || ((a >= b1) && (a <= l1));
	endfunction
	reg [DFC_W - 1:0] w_prefetch_limit;
	function automatic signed [DFC_W - 1:0] sv2v_cast_E6249_signed;
		input reg signed [DFC_W - 1:0] inp;
		sv2v_cast_E6249_signed = inp;
	endfunction
	function automatic [DFC_W - 1:0] sv2v_cast_E6249;
		input reg [DFC_W - 1:0] inp;
		sv2v_cast_E6249 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		if (!cfg_prefetch_enable || (cfg_fifo_threshold == 4'h0))
			w_prefetch_limit = sv2v_cast_E6249_signed(1);
		else
			w_prefetch_limit = sv2v_cast_E6249(cfg_fifo_threshold);
	end
	reg [NC - 1:0] w_req;
	reg w_pick_valid;
	reg [CW - 1:0] w_pick;
	reg [CW - 1:0] r_rr_ptr;
	reg [NC - 1:0] w_allows;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_1
			reg signed [31:0] c;
			for (c = 0; c < NC; c = c + 1)
				begin
					w_allows[c] = (w_fifo_count[c] <= w_prefetch_limit) && (w_fifo_count[c] < sv2v_cast_E6249_signed(FIFO_DEPTH));
					w_req[c] = !r_reset[c] && (((r_st[c] == 3'd1) && w_allows[c]) || (r_st[c] == 3'd3));
				end
		end
	end
	function automatic signed [CW - 1:0] sv2v_cast_3D2D3_signed;
		input reg signed [CW - 1:0] inp;
		sv2v_cast_3D2D3_signed = inp;
	endfunction
	function automatic signed [31:0] sv2v_cast_32_signed;
		input reg signed [31:0] inp;
		sv2v_cast_32_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_pick_valid = 1'b0;
		w_pick = r_rr_ptr;
		begin : sv2v_autoblock_2
			reg signed [31:0] k;
			for (k = 1; k <= NC; k = k + 1)
				begin : sv2v_autoblock_3
					reg signed [31:0] idx;
					idx = (sv2v_cast_32_signed(r_rr_ptr) + k) % NC;
					if (!w_pick_valid && w_req[idx]) begin
						w_pick_valid = 1'b1;
						w_pick = sv2v_cast_3D2D3_signed(idx);
					end
				end
		end
	end
	reg r_slot_v;
	reg [CW - 1:0] r_slot_ch;
	reg [ADDR_WIDTH - 1:0] r_slot_addr;
	reg r_slot_c1;
	wire w_slot_range_ok;
	wire w_range_refuse;
	wire w_ar_fire;
	wire w_slot_free;
	wire w_load;
	assign w_slot_range_ok = in_range(r_slot_addr, cfg_addr0_base, cfg_addr0_limit, cfg_addr1_base, cfg_addr1_limit);
	assign w_range_refuse = (r_slot_v && !r_slot_c1) && !w_slot_range_ok;
	assign ar_valid = r_slot_v && !w_range_refuse;
	assign w_ar_fire = ar_valid && ar_ready;
	assign w_slot_free = (!r_slot_v || w_ar_fire) || w_range_refuse;
	assign w_load = w_pick_valid && w_slot_free;
	assign ar_addr = r_slot_addr;
	assign ar_len = 8'h00;
	assign ar_size = 3'b101;
	assign ar_burst = 2'b01;
	function automatic [AXI_ID_WIDTH - 1:0] sv2v_cast_14482;
		input reg [AXI_ID_WIDTH - 1:0] inp;
		sv2v_cast_14482 = inp;
	endfunction
	assign ar_id = sv2v_cast_14482(r_slot_ch);
	assign ar_lock = 1'b0;
	assign ar_cache = 4'b0010;
	assign ar_prot = 3'b000;
	assign ar_qos = 4'h0;
	assign ar_region = 4'h0;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_rr_ptr <= 1'sb0;
			r_slot_v <= 1'b0;
			r_slot_ch <= 1'sb0;
			r_slot_addr <= 1'sb0;
			r_slot_c1 <= 1'b0;
		end
		else if (w_load) begin
			r_slot_v <= 1'b1;
			r_slot_ch <= w_pick;
			r_slot_c1 <= r_st[w_pick] == 3'd3;
			r_slot_addr <= r_pend_addr[w_pick];
			r_rr_ptr <= w_pick;
		end
		else if (w_ar_fire || w_range_refuse)
			r_slot_v <= 1'b0;
	wire [CW - 1:0] w_rc;
	wire w_rc_ok;
	wire w_rc_waiting;
	wire w_rc_chunk1;
	wire w_r_fire;
	wire w_resp_ok;
	wire w_want_ext;
	wire [255:0] w_chunk0;
	wire w_push;
	wire w_r_error;
	assign w_rc = r_id[CW - 1:0];
	assign w_rc_ok = sv2v_cast_32_signed(w_rc) < NC;
	assign w_rc_waiting = w_rc_ok && ((r_st[w_rc] == 3'd2) || (r_st[w_rc] == 3'd4));
	assign w_rc_chunk1 = w_rc_ok && (r_st[w_rc] == 3'd4);
	assign r_ready = (w_rc_waiting ? w_fifo_wr_ready[w_rc] : 1'b1);
	assign w_r_fire = ((r_valid && r_ready) && w_rc_waiting) && !r_reset[w_rc];
	assign w_resp_ok = r_resp == 2'b00;
	assign w_want_ext = (EXT_EN && !w_rc_chunk1) && (r_data[210:208] == 3'd1);
	assign w_r_error = w_r_fire && !w_resp_ok;
	assign w_push = (w_r_fire && w_resp_ok) && !w_want_ext;
	wire [255:0] w_hold_rc;
	generate
		if (EXT_EN) begin : g_hold
			reg [255:0] r_hold [0:NC - 1];
			always @(posedge clk or negedge rst_n)
				if (!rst_n) begin : sv2v_autoblock_4
					reg signed [31:0] c;
					for (c = 0; c < NC; c = c + 1)
						r_hold[c] <= 1'sb0;
				end
				else if ((w_r_fire && w_resp_ok) && w_want_ext)
					r_hold[w_rc] <= r_data;
			assign w_hold_rc = r_hold[w_rc];
		end
		else begin : g_no_hold
			assign w_hold_rc = 1'sb0;
		end
	endgenerate
	assign w_chunk0 = (w_rc_chunk1 ? w_hold_rc : r_data);
	wire [ADDR_WIDTH - 1:0] w_rc_pend;
	wire [ADDR_WIDTH - 1:0] w_rc_pend_p32;
	wire [ADDR_WIDTH - 1:0] w_rc_desc_addr;
	assign w_rc_pend = r_pend_addr[w_rc];
	function automatic signed [ADDR_WIDTH - 1:0] sv2v_cast_A5DC5_signed;
		input reg signed [ADDR_WIDTH - 1:0] inp;
		sv2v_cast_A5DC5_signed = inp;
	endfunction
	assign w_rc_pend_p32 = w_rc_pend + sv2v_cast_A5DC5_signed(32);
	assign w_rc_desc_addr = (w_rc_chunk1 ? w_rc_pend - sv2v_cast_A5DC5_signed(32) : w_rc_pend);
	assign w_ext_wr_data = r_data;
	assign w_fifo_wr_data = {w_chunk0, 5'b00000};
	wire [31:0] w_next_ptr;
	wire [ADDR_WIDTH - 1:0] w_next_addr;
	wire w_chunk0_valid;
	wire w_chain;
	assign w_next_ptr = w_chunk0[191:160];
	assign w_next_addr = {{ADDR_WIDTH - 32 {1'b0}}, w_next_ptr};
	assign w_chunk0_valid = w_chunk0[192];
	assign w_chain = (((w_next_ptr != {32 {1'sb0}}) && !w_chunk0[194]) && w_chunk0_valid) && in_range(w_next_addr, cfg_addr0_base, cfg_addr0_limit, cfg_addr1_base, cfg_addr1_limit);
	genvar _gv_c_1;
	generate
		for (_gv_c_1 = 0; _gv_c_1 < NC; _gv_c_1 = _gv_c_1 + 1) begin : g_ch
			localparam c = _gv_c_1;
			wire w_kick;
			wire w_load_here;
			wire w_issue_here;
			wire w_refuse_here;
			wire w_slot_refuses;
			wire w_r_here;
			wire w_err_event;
			assign apb_ready[c] = ((((r_st[c] == 3'd0) && !r_reset[c]) && channel_idle[c]) && !r_apb_ip[c]) && !r_owe[c];
			assign w_kick = apb_valid[c] && apb_ready[c];
			assign w_load_here = w_load && (w_pick == sv2v_cast_3D2D3_signed(c));
			assign w_issue_here = w_ar_fire && (r_slot_ch == sv2v_cast_3D2D3_signed(c));
			assign w_refuse_here = w_range_refuse && (r_slot_ch == sv2v_cast_3D2D3_signed(c));
			assign w_slot_refuses = ((r_slot_v && (r_slot_ch == sv2v_cast_3D2D3_signed(c))) && !r_slot_c1) && !w_slot_range_ok;
			assign w_r_here = w_r_fire && (w_rc == sv2v_cast_3D2D3_signed(c));
			assign w_err_event = (w_refuse_here || (w_r_here && !w_resp_ok)) || ((w_r_here && w_push) && !w_chunk0_valid);
			always @(posedge clk or negedge rst_n)
				if (!rst_n) begin
					r_st[c] <= 3'd0;
					r_pend_addr[c] <= 1'sb0;
					r_apb_ip[c] <= 1'b0;
					r_idle_prev[c] <= 1'b1;
					r_reset[c] <= 1'b0;
					r_err[c] <= 1'b0;
					r_owe[c] <= 1'b0;
				end
				else begin
					r_reset[c] <= cfg_channel_reset[c];
					if ((((r_owe[c] && r_valid) && r_ready) && w_rc_ok) && (w_rc == sv2v_cast_3D2D3_signed(c)))
						r_owe[c] <= 1'b0;
					if (r_reset[c] && ((((r_st[c] == 3'd2) || (r_st[c] == 3'd4)) || (r_st[c] == 3'd6)) || ((r_st[c] == 3'd5) && !w_slot_refuses)))
						r_owe[c] <= 1'b1;
					r_idle_prev[c] <= channel_idle[c];
					r_err[c] <= w_err_event || (apb_valid[c] && (apb_addr[c * ADDR_WIDTH+:ADDR_WIDTH] == {ADDR_WIDTH * 1 {1'sb0}}));
					if (r_reset[c]) begin
						r_st[c] <= 3'd0;
						r_apb_ip[c] <= 1'b0;
						r_err[c] <= 1'b0;
					end
					else begin
						if (w_kick)
							r_apb_ip[c] <= 1'b1;
						else if ((!r_idle_prev[c] && channel_idle[c]) && r_apb_ip[c])
							r_apb_ip[c] <= 1'b0;
						case (r_st[c])
							3'd0:
								if (w_kick) begin
									r_st[c] <= 3'd1;
									r_pend_addr[c] <= apb_addr[c * ADDR_WIDTH+:ADDR_WIDTH];
								end
							3'd1:
								if (w_load_here)
									r_st[c] <= 3'd5;
							3'd5:
								if (w_refuse_here)
									r_st[c] <= 3'd0;
								else if (w_issue_here)
									r_st[c] <= 3'd2;
							3'd2:
								if (w_r_here) begin
									if (!w_resp_ok)
										r_st[c] <= 3'd0;
									else if (w_want_ext) begin
										r_st[c] <= 3'd3;
										r_pend_addr[c] <= w_rc_pend_p32;
									end
									else if (w_chain) begin
										r_st[c] <= 3'd1;
										r_pend_addr[c] <= w_next_addr;
									end
									else
										r_st[c] <= 3'd0;
								end
							3'd3:
								if (w_load_here)
									r_st[c] <= 3'd6;
							3'd6:
								if (w_issue_here)
									r_st[c] <= 3'd4;
							3'd4:
								if (w_r_here) begin
									if (!w_resp_ok)
										r_st[c] <= 3'd0;
									else if (w_chain) begin
										r_st[c] <= 3'd1;
										r_pend_addr[c] <= w_next_addr;
									end
									else
										r_st[c] <= 3'd0;
								end
							default: r_st[c] <= 3'd0;
						endcase
					end
				end
			assign w_fifo_wr_valid[c] = w_push && (w_rc == sv2v_cast_3D2D3_signed(c));
			assign w_fifo_rd_ready[c] = (r_reset[c] ? 1'b1 : descriptor_ready[c]);
			gaxi_fifo_sync #(
				.DATA_WIDTH(FW),
				.DEPTH(FIFO_DEPTH)
			) u_desc_fifo(
				.axi_aclk(clk),
				.axi_aresetn(rst_n),
				.wr_valid(w_fifo_wr_valid[c]),
				.wr_ready(w_fifo_wr_ready[c]),
				.wr_data(w_fifo_wr_data),
				.rd_valid(w_fifo_rd_valid[c]),
				.rd_ready(w_fifo_rd_ready[c]),
				.rd_data(w_fifo_rd_data[c]),
				.count(w_fifo_count[c])
			);
			if (EXT_EN) begin : g_ext
				gaxi_fifo_sync #(
					.DATA_WIDTH(256),
					.DEPTH(FIFO_DEPTH)
				) u_ext_fifo(
					.axi_aclk(clk),
					.axi_aresetn(rst_n),
					.wr_valid(w_fifo_wr_valid[c]),
					.wr_ready(),
					.wr_data(w_ext_wr_data),
					.rd_valid(),
					.rd_ready(w_fifo_rd_ready[c]),
					.rd_data(descriptor_ext_packet[c * 256+:256]),
					.count()
				);
			end
			else begin : g_no_ext
				assign descriptor_ext_packet[c * 256+:256] = 1'sb0;
			end
			assign descriptor_valid[c] = (w_fifo_rd_valid[c] && !r_err[c]) && !r_reset[c];
			assign descriptor_packet[c * 256+:256] = w_fifo_rd_data[c][260:5];
			assign descriptor_eos[c] = w_fifo_rd_data[c][4];
			assign descriptor_eol[c] = w_fifo_rd_data[c][3];
			assign descriptor_eod[c] = w_fifo_rd_data[c][2];
			assign descriptor_type[c * 2+:2] = w_fifo_rd_data[c][1:0];
			assign descriptor_error[c] = r_err[c];
			assign descriptor_engine_idle[c] = ((r_st[c] == 3'd0) && !r_reset[c]) && !w_fifo_rd_valid[c];
		end
	endgenerate
	localparam signed [31:0] MPW = ocelus_common_pkg_MONBUS_PKT_WIDTH + ocelus_common_pkg_MONBUS_TS_WIDTH;
	wire w_ev_r;
	wire [127:0] w_pkt_r;
	wire [127:0] w_pkt_i;
	reg r_mv_i;
	reg r_mv_r;
	reg [MPW - 1:0] r_md_i;
	reg [MPW - 1:0] r_md_r;
	assign w_ev_r = w_r_fire && (!w_resp_ok || w_push);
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
	function automatic [8:0] sv2v_cast_9;
		input reg [8:0] inp;
		sv2v_cast_9 = inp;
	endfunction
	function automatic [15:0] sv2v_cast_16;
		input reg [15:0] inp;
		sv2v_cast_16 = inp;
	endfunction
	function automatic [63:0] sv2v_cast_64;
		input reg [63:0] inp;
		sv2v_cast_64 = inp;
	endfunction
	assign w_pkt_r = (w_resp_ok ? ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeCompletion, 4'h4, 8'h00, sv2v_cast_9(w_rc), MON_UNIT_ID, MON_AGENT_BASE + sv2v_cast_16(w_rc), sv2v_cast_64(w_rc_desc_addr)) : ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeError, 4'h4, 8'h06, sv2v_cast_9(w_rc), MON_UNIT_ID, MON_AGENT_BASE + sv2v_cast_16(w_rc), {46'h000000000000, r_resp, 16'h0000}));
	assign w_pkt_i = ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeError, 4'h4, 8'h06, sv2v_cast_9(r_slot_ch), MON_UNIT_ID, MON_AGENT_BASE + sv2v_cast_16(r_slot_ch), 64'h0000000000000000);
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_mv_i <= 1'b0;
			r_md_i <= 1'sb0;
			r_mv_r <= 1'b0;
			r_md_r <= 1'sb0;
		end
		else begin
			r_mv_i <= w_range_refuse;
			r_md_i <= {w_pkt_i, i_mon_time};
			r_mv_r <= w_ev_r;
			r_md_r <= {w_pkt_r, i_mon_time};
		end
	reg r_hold_i_valid;
	reg [MPW - 1:0] r_hold_i_data;
	reg w_mf_wr_valid;
	wire w_mf_wr_ready;
	reg [MPW - 1:0] w_mf_wr_data;
	wire [MPW - 1:0] w_mf_rd_data;
	wire w_mf_rd_valid;
	wire w_mf_rd_ready;
	always @(*) begin
		if (_sv2v_0)
			;
		if (r_mv_r) begin
			w_mf_wr_valid = 1'b1;
			w_mf_wr_data = r_md_r;
		end
		else if (r_hold_i_valid) begin
			w_mf_wr_valid = 1'b1;
			w_mf_wr_data = r_hold_i_data;
		end
		else begin
			w_mf_wr_valid = r_mv_i;
			w_mf_wr_data = r_md_i;
		end
	end
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_hold_i_valid <= 1'b0;
			r_hold_i_data <= 1'sb0;
		end
		else if (r_mv_r && r_mv_i) begin
			r_hold_i_valid <= 1'b1;
			r_hold_i_data <= r_md_i;
		end
		else if (!r_mv_r && r_hold_i_valid) begin
			r_hold_i_valid <= r_mv_i;
			r_hold_i_data <= r_md_i;
		end
	gaxi_fifo_sync #(
		.DATA_WIDTH(MPW),
		.DEPTH(MON_FIFO_DEPTH)
	) u_mon_fifo(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(w_mf_wr_valid),
		.wr_ready(w_mf_wr_ready),
		.wr_data(w_mf_wr_data),
		.rd_valid(w_mf_rd_valid),
		.rd_ready(w_mf_rd_ready),
		.rd_data(w_mf_rd_data),
		.count()
	);
	assign mon_valid = GEN_MON && w_mf_rd_valid;
	assign w_mf_rd_ready = (GEN_MON ? mon_ready : 1'b1);
	assign mon_packet = (GEN_MON ? w_mf_rd_data[MPW - 1-:ocelus_common_pkg_MONBUS_PKT_WIDTH] : {128 {1'sb0}});
	assign mon_timestamp = (GEN_MON ? w_mf_rd_data[63:0] : {64 {1'sb0}});
	wire unused_ok;
	assign unused_ok = &{1'b0, r_last};
	initial _sv2v_0 = 0;
endmodule
module scheduler_group_array (
	clk,
	rst_n,
	cam_clear,
	apb_valid,
	apb_ready,
	apb_addr,
	cfg_channel_enable,
	cfg_channel_reset,
	cfg_sched_enable,
	cfg_sched_timeout_cycles,
	cfg_sched_timeout_limit,
	cfg_sched_timeout_enable,
	cfg_sched_err_enable,
	cfg_sched_compl_enable,
	cfg_sched_perf_enable,
	cfg_desceng_enable,
	cfg_desceng_prefetch,
	cfg_rd_prefetch_enable,
	cfg_desceng_fifo_thresh,
	cfg_desceng_addr0_base,
	cfg_desceng_addr0_limit,
	cfg_desceng_addr1_base,
	cfg_desceng_addr1_limit,
	cfg_desc_mon_enable,
	cfg_desc_mon_err_enable,
	cfg_desc_mon_perf_enable,
	cfg_desc_mon_compl_enable,
	cfg_desc_mon_thresh_enable,
	cfg_desc_mon_timeout_enable,
	cfg_desc_mon_timeout_cycles,
	cfg_desc_mon_latency_thresh,
	cfg_desc_mon_pkt_mask,
	cfg_desc_mon_err_select,
	cfg_desc_mon_err_mask,
	cfg_desc_mon_timeout_mask,
	cfg_desc_mon_compl_mask,
	cfg_desc_mon_thresh_mask,
	cfg_desc_mon_perf_mask,
	cfg_desc_mon_addr_mask,
	cfg_desc_mon_debug_mask,
	cfg_desc_mon_perf_run,
	descriptor_engine_idle,
	scheduler_idle,
	scheduler_state,
	sched_error,
	dbg_descriptor_error,
	dbg_read_error_sticky,
	dbg_write_error_sticky,
	dbg_timeout_expired,
	cfg_sts_desc_mon_busy,
	cfg_sts_desc_mon_active_txns,
	cfg_sts_desc_mon_error_count,
	cfg_sts_desc_mon_txn_count,
	cfg_sts_desc_mon_conflict_error,
	perf_window_active,
	perf_window_cycles,
	perf_prod_cycles,
	perf_bp_cycles,
	perf_starv_cycles,
	perf_idle_cycles,
	perf_beat_count,
	perf_byte_count,
	perf_burst_count,
	desc_axi_arvalid,
	desc_axi_arready,
	desc_axi_araddr,
	desc_axi_arlen,
	desc_axi_arsize,
	desc_axi_arburst,
	desc_axi_arid,
	desc_axi_arlock,
	desc_axi_arcache,
	desc_axi_arprot,
	desc_axi_arqos,
	desc_axi_arregion,
	desc_axi_rvalid,
	desc_axi_rready,
	desc_axi_rdata,
	desc_axi_rresp,
	desc_axi_rlast,
	desc_axi_rid,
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
	reg _sv2v_0;
	parameter [0:0] GEN_MON = 1'b1;
	parameter signed [31:0] USE_AXI_MONITORS = 1;
	parameter [0:0] USE_DESC_AXI_MONITOR = 1'b0;
	parameter signed [31:0] NUM_CHANNELS = 8;
	parameter signed [31:0] CHAN_WIDTH = (NUM_CHANNELS > 1 ? $clog2(NUM_CHANNELS) : 1);
	parameter signed [31:0] SHARED_ENGINES = 1;
	parameter signed [31:0] ADDR_WIDTH = 64;
	parameter signed [31:0] DATA_WIDTH = 512;
	parameter signed [31:0] USE_ROW_COL_MAJOR_ADDRESSING = 1;
	parameter signed [31:0] AXI_ID_WIDTH = 8;
	parameter signed [31:0] DESC_MON_BASE_AGENT_ID = 16;
	parameter signed [31:0] SCHED_MON_BASE_AGENT_ID = 48;
	parameter signed [31:0] DESC_AXI_MON_AGENT_ID = 8;
	parameter signed [31:0] MON_UNIT_ID = 1;
	parameter signed [31:0] MON_MAX_TRANSACTIONS = 16;
	parameter [0:0] DESC_MON_ENABLE_ERROR_LOGIC = 1'b0;
	parameter [0:0] DESC_MON_ENABLE_TIMEOUT_LOGIC = 1'b0;
	parameter [0:0] DESC_MON_ENABLE_COMPL_LOGIC = 1'b0;
	parameter [0:0] DESC_MON_ENABLE_THRESHOLD_LOGIC = 1'b0;
	parameter [0:0] DESC_MON_ENABLE_PERF_LOGIC = 1'b1;
	parameter [0:0] DESC_MON_ENABLE_DEBUG_LOGIC = 1'b0;
	input wire clk;
	input wire rst_n;
	input wire cam_clear;
	input wire [NUM_CHANNELS - 1:0] apb_valid;
	output wire [NUM_CHANNELS - 1:0] apb_ready;
	input wire [(NUM_CHANNELS * ADDR_WIDTH) - 1:0] apb_addr;
	input wire [NUM_CHANNELS - 1:0] cfg_channel_enable;
	input wire [NUM_CHANNELS - 1:0] cfg_channel_reset;
	input wire cfg_sched_enable;
	input wire [31:0] cfg_sched_timeout_cycles;
	input wire [7:0] cfg_sched_timeout_limit;
	input wire cfg_sched_timeout_enable;
	input wire cfg_sched_err_enable;
	input wire cfg_sched_compl_enable;
	input wire cfg_sched_perf_enable;
	input wire cfg_desceng_enable;
	input wire cfg_desceng_prefetch;
	input wire cfg_rd_prefetch_enable;
	input wire [3:0] cfg_desceng_fifo_thresh;
	input wire [ADDR_WIDTH - 1:0] cfg_desceng_addr0_base;
	input wire [ADDR_WIDTH - 1:0] cfg_desceng_addr0_limit;
	input wire [ADDR_WIDTH - 1:0] cfg_desceng_addr1_base;
	input wire [ADDR_WIDTH - 1:0] cfg_desceng_addr1_limit;
	input wire cfg_desc_mon_enable;
	input wire cfg_desc_mon_err_enable;
	input wire cfg_desc_mon_perf_enable;
	input wire cfg_desc_mon_compl_enable;
	input wire cfg_desc_mon_thresh_enable;
	input wire cfg_desc_mon_timeout_enable;
	input wire [31:0] cfg_desc_mon_timeout_cycles;
	input wire [31:0] cfg_desc_mon_latency_thresh;
	input wire [15:0] cfg_desc_mon_pkt_mask;
	input wire [15:0] cfg_desc_mon_err_select;
	input wire [15:0] cfg_desc_mon_err_mask;
	input wire [15:0] cfg_desc_mon_timeout_mask;
	input wire [15:0] cfg_desc_mon_compl_mask;
	input wire [15:0] cfg_desc_mon_thresh_mask;
	input wire [15:0] cfg_desc_mon_perf_mask;
	input wire [15:0] cfg_desc_mon_addr_mask;
	input wire [15:0] cfg_desc_mon_debug_mask;
	input wire cfg_desc_mon_perf_run;
	output wire [NUM_CHANNELS - 1:0] descriptor_engine_idle;
	output wire [NUM_CHANNELS - 1:0] scheduler_idle;
	output wire [(NUM_CHANNELS * 7) - 1:0] scheduler_state;
	output wire [NUM_CHANNELS - 1:0] sched_error;
	output wire [NUM_CHANNELS - 1:0] dbg_descriptor_error;
	output wire [NUM_CHANNELS - 1:0] dbg_read_error_sticky;
	output wire [NUM_CHANNELS - 1:0] dbg_write_error_sticky;
	output wire [NUM_CHANNELS - 1:0] dbg_timeout_expired;
	output wire cfg_sts_desc_mon_busy;
	output wire [7:0] cfg_sts_desc_mon_active_txns;
	output wire [15:0] cfg_sts_desc_mon_error_count;
	output wire [31:0] cfg_sts_desc_mon_txn_count;
	output wire cfg_sts_desc_mon_conflict_error;
	output wire perf_window_active;
	output wire [31:0] perf_window_cycles;
	output wire [31:0] perf_prod_cycles;
	output wire [31:0] perf_bp_cycles;
	output wire [31:0] perf_starv_cycles;
	output wire [31:0] perf_idle_cycles;
	output wire [31:0] perf_beat_count;
	output wire [63:0] perf_byte_count;
	output wire [31:0] perf_burst_count;
	output wire desc_axi_arvalid;
	input wire desc_axi_arready;
	output wire [ADDR_WIDTH - 1:0] desc_axi_araddr;
	output wire [7:0] desc_axi_arlen;
	output wire [2:0] desc_axi_arsize;
	output wire [1:0] desc_axi_arburst;
	output wire [AXI_ID_WIDTH - 1:0] desc_axi_arid;
	output wire desc_axi_arlock;
	output wire [3:0] desc_axi_arcache;
	output wire [2:0] desc_axi_arprot;
	output wire [3:0] desc_axi_arqos;
	output wire [3:0] desc_axi_arregion;
	input wire desc_axi_rvalid;
	output wire desc_axi_rready;
	input wire [255:0] desc_axi_rdata;
	input wire [1:0] desc_axi_rresp;
	input wire desc_axi_rlast;
	input wire [AXI_ID_WIDTH - 1:0] desc_axi_rid;
	output wire [NUM_CHANNELS - 1:0] sched_rd_valid;
	output wire [(NUM_CHANNELS * ADDR_WIDTH) - 1:0] sched_rd_addr;
	output wire [(NUM_CHANNELS * 32) - 1:0] sched_rd_beats;
	output wire [NUM_CHANNELS - 1:0] sched_wr_valid;
	input wire [NUM_CHANNELS - 1:0] sched_wr_ready;
	output wire [(NUM_CHANNELS * ADDR_WIDTH) - 1:0] sched_wr_addr;
	output wire [(NUM_CHANNELS * 32) - 1:0] sched_wr_beats;
	input wire [NUM_CHANNELS - 1:0] sched_rd_done_strobe;
	input wire [(NUM_CHANNELS * 32) - 1:0] sched_rd_beats_done;
	input wire [NUM_CHANNELS - 1:0] sched_wr_done_strobe;
	input wire [(NUM_CHANNELS * 32) - 1:0] sched_wr_beats_done;
	input wire [NUM_CHANNELS - 1:0] sched_wr_commit_strobe;
	input wire [(NUM_CHANNELS * 32) - 1:0] sched_wr_commit_beats;
	input wire [NUM_CHANNELS - 1:0] sched_rd_error;
	input wire [NUM_CHANNELS - 1:0] sched_wr_error;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	output wire mon_valid;
	input wire mon_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] mon_packet;
	output wire [63:0] mon_timestamp;
	wire [NUM_CHANNELS - 1:0] mon_valid_ch;
	reg [NUM_CHANNELS - 1:0] mon_ready_ch;
	wire [127:0] mon_packet_ch [0:NUM_CHANNELS - 1];
	wire [63:0] mon_timestamp_ch [0:NUM_CHANNELS - 1];
	reg desc_axi_int_arvalid;
	wire desc_axi_int_arready;
	reg [ADDR_WIDTH - 1:0] desc_axi_int_araddr;
	reg [7:0] desc_axi_int_arlen;
	reg [2:0] desc_axi_int_arsize;
	reg [1:0] desc_axi_int_arburst;
	reg [AXI_ID_WIDTH - 1:0] desc_axi_int_arid;
	reg desc_axi_int_arlock;
	reg [3:0] desc_axi_int_arcache;
	reg [2:0] desc_axi_int_arprot;
	reg [3:0] desc_axi_int_arqos;
	reg [3:0] desc_axi_int_arregion;
	wire desc_axi_int_rvalid;
	wire desc_axi_int_rready;
	wire [255:0] desc_axi_int_rdata;
	wire [1:0] desc_axi_int_rresp;
	wire desc_axi_int_rlast;
	wire [AXI_ID_WIDTH - 1:0] desc_axi_int_rid;
	wire desc_axi_mon_valid;
	reg desc_axi_mon_ready;
	wire [127:0] desc_axi_mon_packet;
	wire [63:0] desc_axi_mon_timestamp;
	localparam signed [31:0] MONBUS_SOURCES = (SHARED_ENGINES != 0 ? NUM_CHANNELS + 2 : NUM_CHANNELS + 1);
	wire sh_desc_mon_valid;
	reg sh_desc_mon_ready;
	wire [127:0] sh_desc_mon_packet;
	wire [63:0] sh_desc_mon_timestamp;
	reg [0:MONBUS_SOURCES - 1] monbus_valid_all;
	wire [0:MONBUS_SOURCES - 1] monbus_ready_all;
	reg [(MONBUS_SOURCES * ocelus_common_pkg_MONBUS_PKT_WIDTH) - 1:0] monbus_packet_all;
	reg [(MONBUS_SOURCES * ocelus_common_pkg_MONBUS_TS_WIDTH) - 1:0] monbus_timestamp_all;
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
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	generate
		if (SHARED_ENGINES == 0) begin : g_per_channel
			wire [NUM_CHANNELS - 1:0] desc_ar_valid;
			reg [NUM_CHANNELS - 1:0] desc_ar_ready;
			wire [(NUM_CHANNELS * ADDR_WIDTH) - 1:0] desc_ar_addr;
			wire [(NUM_CHANNELS * 8) - 1:0] desc_ar_len;
			wire [(NUM_CHANNELS * 3) - 1:0] desc_ar_size;
			wire [(NUM_CHANNELS * 2) - 1:0] desc_ar_burst;
			wire [(NUM_CHANNELS * AXI_ID_WIDTH) - 1:0] desc_ar_id;
			wire [NUM_CHANNELS - 1:0] desc_ar_lock;
			wire [(NUM_CHANNELS * 4) - 1:0] desc_ar_cache;
			wire [(NUM_CHANNELS * 3) - 1:0] desc_ar_prot;
			wire [(NUM_CHANNELS * 4) - 1:0] desc_ar_qos;
			wire [(NUM_CHANNELS * 4) - 1:0] desc_ar_region;
			reg [NUM_CHANNELS - 1:0] desc_r_valid;
			wire [NUM_CHANNELS - 1:0] desc_r_ready;
			reg [(NUM_CHANNELS * 256) - 1:0] desc_r_data;
			reg [(NUM_CHANNELS * 2) - 1:0] desc_r_resp;
			reg [NUM_CHANNELS - 1:0] desc_r_last;
			reg [(NUM_CHANNELS * AXI_ID_WIDTH) - 1:0] desc_r_id;
			wire desc_ar_grant_valid;
			wire [NUM_CHANNELS - 1:0] desc_ar_grant;
			reg [NUM_CHANNELS - 1:0] desc_ar_grant_ack;
			wire [CHAN_WIDTH - 1:0] desc_ar_grant_id;
			genvar _gv_ch_1;
			for (_gv_ch_1 = 0; _gv_ch_1 < NUM_CHANNELS; _gv_ch_1 = _gv_ch_1 + 1) begin : gen_scheduler_groups
				localparam ch = _gv_ch_1;
				scheduler_group #(
					.USE_ROW_COL_MAJOR_ADDRESSING(USE_ROW_COL_MAJOR_ADDRESSING),
					.CHANNEL_ID(ch),
					.GEN_MON(GEN_MON),
					.NUM_CHANNELS(NUM_CHANNELS),
					.CHAN_WIDTH(CHAN_WIDTH),
					.ADDR_WIDTH(ADDR_WIDTH),
					.DATA_WIDTH(DATA_WIDTH),
					.AXI_ID_WIDTH(AXI_ID_WIDTH),
					.DESC_MON_AGENT_ID(DESC_MON_BASE_AGENT_ID + ch),
					.SCHED_MON_AGENT_ID(SCHED_MON_BASE_AGENT_ID + ch),
					.MON_UNIT_ID(MON_UNIT_ID),
					.MON_CHANNEL_ID(ch)
				) u_scheduler_group(
					.clk(clk),
					.rst_n(rst_n),
					.apb_valid(apb_valid[ch]),
					.apb_ready(apb_ready[ch]),
					.apb_addr(apb_addr[ch * ADDR_WIDTH+:ADDR_WIDTH]),
					.cfg_channel_enable(cfg_channel_enable[ch]),
					.cfg_channel_reset(cfg_channel_reset[ch]),
					.cfg_sched_timeout_cycles(cfg_sched_timeout_cycles),
					.cfg_sched_timeout_limit(cfg_sched_timeout_limit),
					.cfg_sched_timeout_enable(cfg_sched_timeout_enable),
					.cfg_sched_err_enable(cfg_sched_err_enable),
					.cfg_sched_compl_enable(cfg_sched_compl_enable),
					.cfg_sched_perf_enable(cfg_sched_perf_enable),
					.cfg_desceng_prefetch(cfg_desceng_prefetch),
					.cfg_rd_prefetch_enable(cfg_rd_prefetch_enable),
					.cfg_desceng_fifo_thresh(cfg_desceng_fifo_thresh),
					.cfg_desceng_addr0_base(cfg_desceng_addr0_base),
					.cfg_desceng_addr0_limit(cfg_desceng_addr0_limit),
					.cfg_desceng_addr1_base(cfg_desceng_addr1_base),
					.cfg_desceng_addr1_limit(cfg_desceng_addr1_limit),
					.descriptor_engine_idle(descriptor_engine_idle[ch]),
					.scheduler_idle(scheduler_idle[ch]),
					.scheduler_state(scheduler_state[ch * 7+:7]),
					.sched_error(sched_error[ch]),
					.dbg_descriptor_error(dbg_descriptor_error[ch]),
					.dbg_read_error_sticky(dbg_read_error_sticky[ch]),
					.dbg_write_error_sticky(dbg_write_error_sticky[ch]),
					.dbg_timeout_expired(dbg_timeout_expired[ch]),
					.desc_ar_valid(desc_ar_valid[ch]),
					.desc_ar_ready(desc_ar_ready[ch]),
					.desc_ar_addr(desc_ar_addr[ch * ADDR_WIDTH+:ADDR_WIDTH]),
					.desc_ar_len(desc_ar_len[ch * 8+:8]),
					.desc_ar_size(desc_ar_size[ch * 3+:3]),
					.desc_ar_burst(desc_ar_burst[ch * 2+:2]),
					.desc_ar_id(desc_ar_id[ch * AXI_ID_WIDTH+:AXI_ID_WIDTH]),
					.desc_ar_lock(desc_ar_lock[ch]),
					.desc_ar_cache(desc_ar_cache[ch * 4+:4]),
					.desc_ar_prot(desc_ar_prot[ch * 3+:3]),
					.desc_ar_qos(desc_ar_qos[ch * 4+:4]),
					.desc_ar_region(desc_ar_region[ch * 4+:4]),
					.desc_r_valid(desc_r_valid[ch]),
					.desc_r_ready(desc_r_ready[ch]),
					.desc_r_data(desc_r_data[ch * 256+:256]),
					.desc_r_resp(desc_r_resp[ch * 2+:2]),
					.desc_r_last(desc_r_last[ch]),
					.desc_r_id(desc_r_id[ch * AXI_ID_WIDTH+:AXI_ID_WIDTH]),
					.sched_rd_valid(sched_rd_valid[ch]),
					.sched_rd_addr(sched_rd_addr[ch * ADDR_WIDTH+:ADDR_WIDTH]),
					.sched_rd_beats(sched_rd_beats[ch * 32+:32]),
					.sched_wr_valid(sched_wr_valid[ch]),
					.sched_wr_ready(sched_wr_ready[ch]),
					.sched_wr_addr(sched_wr_addr[ch * ADDR_WIDTH+:ADDR_WIDTH]),
					.sched_wr_beats(sched_wr_beats[ch * 32+:32]),
					.sched_rd_done_strobe(sched_rd_done_strobe[ch]),
					.sched_rd_beats_done(sched_rd_beats_done[ch * 32+:32]),
					.sched_wr_done_strobe(sched_wr_done_strobe[ch]),
					.sched_wr_beats_done(sched_wr_beats_done[ch * 32+:32]),
					.sched_wr_commit_strobe(sched_wr_commit_strobe[ch]),
					.sched_wr_commit_beats(sched_wr_commit_beats[ch * 32+:32]),
					.sched_rd_error(sched_rd_error[ch]),
					.sched_wr_error(sched_wr_error[ch]),
					.i_mon_time(i_mon_time),
					.mon_valid(mon_valid_ch[ch]),
					.mon_ready(mon_ready_ch[ch]),
					.mon_packet(mon_packet_ch[ch]),
					.mon_timestamp(mon_timestamp_ch[ch])
				);
			end
			if (NUM_CHANNELS == 1) begin : gen_single_channel
				arbiter_single_client #(.WAIT_GNT_ACK(1)) u_desc_ar_arbiter_single(
					.clk(clk),
					.rst_n(rst_n),
					.block_arb(1'b0),
					.request(desc_ar_valid[0]),
					.grant_ack(desc_ar_grant_ack[0]),
					.grant_valid(desc_ar_grant_valid),
					.grant(desc_ar_grant[0]),
					.grant_id(desc_ar_grant_id[0])
				);
			end
			else begin : gen_multi_channel
				arbiter_round_robin #(
					.CLIENTS(NUM_CHANNELS),
					.WAIT_GNT_ACK(1)
				) u_desc_ar_arbiter(
					.clk(clk),
					.rst_n(rst_n),
					.block_arb(1'b0),
					.request(desc_ar_valid),
					.grant_ack(desc_ar_grant_ack),
					.grant_valid(desc_ar_grant_valid),
					.grant(desc_ar_grant),
					.grant_id(desc_ar_grant_id),
					.last_grant()
				);
			end
			always @(*) begin
				if (_sv2v_0)
					;
				begin : sv2v_autoblock_1
					reg signed [31:0] ch;
					for (ch = 0; ch < NUM_CHANNELS; ch = ch + 1)
						desc_ar_grant_ack[ch] = ((desc_ar_grant_valid && desc_ar_grant[ch]) && desc_ar_valid[ch]) && desc_axi_int_arready;
				end
			end
			always @(*) begin
				if (_sv2v_0)
					;
				begin : sv2v_autoblock_2
					reg signed [31:0] ch;
					for (ch = 0; ch < NUM_CHANNELS; ch = ch + 1)
						desc_ar_ready[ch] = (desc_ar_grant_valid && desc_ar_grant[ch]) && desc_axi_int_arready;
				end
			end
			always @(*) begin
				if (_sv2v_0)
					;
				desc_axi_int_arvalid = 1'sb0;
				desc_axi_int_araddr = 1'sb0;
				desc_axi_int_arlen = 1'sb0;
				desc_axi_int_arsize = 1'sb0;
				desc_axi_int_arburst = 1'sb0;
				desc_axi_int_arid = 1'sb0;
				desc_axi_int_arlock = 1'sb0;
				desc_axi_int_arcache = 1'sb0;
				desc_axi_int_arprot = 1'sb0;
				desc_axi_int_arqos = 1'sb0;
				desc_axi_int_arregion = 1'sb0;
				begin : sv2v_autoblock_3
					reg signed [31:0] ch;
					for (ch = 0; ch < NUM_CHANNELS; ch = ch + 1)
						if (desc_ar_grant[ch]) begin
							desc_axi_int_arvalid = desc_ar_valid[ch];
							desc_axi_int_araddr = desc_ar_addr[ch * ADDR_WIDTH+:ADDR_WIDTH];
							desc_axi_int_arlen = desc_ar_len[ch * 8+:8];
							desc_axi_int_arsize = desc_ar_size[ch * 3+:3];
							desc_axi_int_arburst = desc_ar_burst[ch * 2+:2];
							desc_axi_int_arid = {{AXI_ID_WIDTH - CHAN_WIDTH {1'b0}}, ch[CHAN_WIDTH - 1:0]};
							desc_axi_int_arlock = desc_ar_lock[ch];
							desc_axi_int_arcache = desc_ar_cache[ch * 4+:4];
							desc_axi_int_arprot = desc_ar_prot[ch * 3+:3];
							desc_axi_int_arqos = desc_ar_qos[ch * 4+:4];
							desc_axi_int_arregion = desc_ar_region[ch * 4+:4];
						end
				end
			end
			wire [CHAN_WIDTH - 1:0] desc_r_channel_id;
			assign desc_r_channel_id = desc_axi_int_rid[CHAN_WIDTH - 1:0];
			always @(*) begin
				if (_sv2v_0)
					;
				desc_r_valid = 1'sb0;
				begin : sv2v_autoblock_4
					reg signed [31:0] ch;
					for (ch = 0; ch < NUM_CHANNELS; ch = ch + 1)
						begin
							desc_r_data[ch * 256+:256] = desc_axi_int_rdata;
							desc_r_resp[ch * 2+:2] = desc_axi_int_rresp;
							desc_r_last[ch] = desc_axi_int_rlast;
							desc_r_id[ch * AXI_ID_WIDTH+:AXI_ID_WIDTH] = desc_axi_int_rid;
						end
				end
				if (desc_axi_int_rvalid && (sv2v_cast_32(desc_r_channel_id) < NUM_CHANNELS))
					desc_r_valid[desc_r_channel_id] = 1'b1;
			end
			assign desc_axi_int_rready = |desc_r_ready;
			assign sh_desc_mon_valid = 1'b0;
			assign sh_desc_mon_packet = 1'sb0;
			assign sh_desc_mon_timestamp = 1'sb0;
			wire unused_sh_mon;
			assign unused_sh_mon = sh_desc_mon_ready;
		end
		else begin : g_shared
			wire [NUM_CHANNELS - 1:0] s_desc_valid;
			wire [NUM_CHANNELS - 1:0] s_desc_ready;
			wire [NUM_CHANNELS - 1:0] s_desc_error;
			wire [(NUM_CHANNELS * 256) - 1:0] s_desc_packet;
			wire [(NUM_CHANNELS * 256) - 1:0] s_desc_ext;
			genvar _gv_ch_2;
			for (_gv_ch_2 = 0; _gv_ch_2 < NUM_CHANNELS; _gv_ch_2 = _gv_ch_2 + 1) begin : gen_schedulers
				localparam ch = _gv_ch_2;
				scheduler #(
					.CHANNEL_ID(ch),
					.GEN_MON(GEN_MON),
					.NUM_CHANNELS(NUM_CHANNELS),
					.CHAN_WIDTH(CHAN_WIDTH),
					.ADDR_WIDTH(ADDR_WIDTH),
					.DATA_WIDTH(DATA_WIDTH),
					.USE_ROW_COL_MAJOR_ADDRESSING(USE_ROW_COL_MAJOR_ADDRESSING),
					.MON_AGENT_ID(sv2v_cast_16_signed(SCHED_MON_BASE_AGENT_ID + ch)),
					.MON_UNIT_ID(sv2v_cast_8_signed(MON_UNIT_ID)),
					.MON_CHANNEL_ID(sv2v_cast_9_signed(ch))
				) u_scheduler(
					.clk(clk),
					.rst_n(rst_n),
					.cfg_channel_enable(cfg_channel_enable[ch]),
					.cfg_channel_reset(cfg_channel_reset[ch]),
					.cfg_sched_timeout_cycles(cfg_sched_timeout_cycles),
					.cfg_sched_timeout_limit(cfg_sched_timeout_limit),
					.cfg_sched_timeout_enable(cfg_sched_timeout_enable),
					.cfg_rd_prefetch_enable(cfg_rd_prefetch_enable),
					.scheduler_idle(scheduler_idle[ch]),
					.scheduler_state(scheduler_state[ch * 7+:7]),
					.sched_error(sched_error[ch]),
					.dbg_descriptor_error(dbg_descriptor_error[ch]),
					.dbg_read_error_sticky(dbg_read_error_sticky[ch]),
					.dbg_write_error_sticky(dbg_write_error_sticky[ch]),
					.dbg_timeout_expired(dbg_timeout_expired[ch]),
					.descriptor_valid(s_desc_valid[ch]),
					.descriptor_ready(s_desc_ready[ch]),
					.descriptor_packet(s_desc_packet[ch * 256+:256]),
					.descriptor_ext_packet(s_desc_ext[ch * 256+:256]),
					.descriptor_error(s_desc_error[ch]),
					.sched_rd_valid(sched_rd_valid[ch]),
					.sched_rd_addr(sched_rd_addr[ch * ADDR_WIDTH+:ADDR_WIDTH]),
					.sched_rd_beats(sched_rd_beats[ch * 32+:32]),
					.sched_wr_valid(sched_wr_valid[ch]),
					.sched_wr_ready(sched_wr_ready[ch]),
					.sched_wr_addr(sched_wr_addr[ch * ADDR_WIDTH+:ADDR_WIDTH]),
					.sched_wr_beats(sched_wr_beats[ch * 32+:32]),
					.sched_rd_done_strobe(sched_rd_done_strobe[ch]),
					.sched_rd_beats_done(sched_rd_beats_done[ch * 32+:32]),
					.sched_wr_done_strobe(sched_wr_done_strobe[ch]),
					.sched_wr_beats_done(sched_wr_beats_done[ch * 32+:32]),
					.sched_wr_commit_strobe(sched_wr_commit_strobe[ch]),
					.sched_wr_commit_beats(sched_wr_commit_beats[ch * 32+:32]),
					.sched_rd_error(sched_rd_error[ch]),
					.sched_wr_error(sched_wr_error[ch]),
					.i_mon_time(i_mon_time),
					.mon_valid(mon_valid_ch[ch]),
					.mon_ready(mon_ready_ch[ch]),
					.mon_packet(mon_packet_ch[ch]),
					.mon_timestamp(mon_timestamp_ch[ch])
				);
			end
			wire [1:1] sv2v_tmp_u_desc_engine_ar_valid;
			always @(*) desc_axi_int_arvalid = sv2v_tmp_u_desc_engine_ar_valid;
			wire [ADDR_WIDTH:1] sv2v_tmp_u_desc_engine_ar_addr;
			always @(*) desc_axi_int_araddr = sv2v_tmp_u_desc_engine_ar_addr;
			wire [8:1] sv2v_tmp_u_desc_engine_ar_len;
			always @(*) desc_axi_int_arlen = sv2v_tmp_u_desc_engine_ar_len;
			wire [3:1] sv2v_tmp_u_desc_engine_ar_size;
			always @(*) desc_axi_int_arsize = sv2v_tmp_u_desc_engine_ar_size;
			wire [2:1] sv2v_tmp_u_desc_engine_ar_burst;
			always @(*) desc_axi_int_arburst = sv2v_tmp_u_desc_engine_ar_burst;
			wire [AXI_ID_WIDTH:1] sv2v_tmp_u_desc_engine_ar_id;
			always @(*) desc_axi_int_arid = sv2v_tmp_u_desc_engine_ar_id;
			wire [1:1] sv2v_tmp_u_desc_engine_ar_lock;
			always @(*) desc_axi_int_arlock = sv2v_tmp_u_desc_engine_ar_lock;
			wire [4:1] sv2v_tmp_u_desc_engine_ar_cache;
			always @(*) desc_axi_int_arcache = sv2v_tmp_u_desc_engine_ar_cache;
			wire [3:1] sv2v_tmp_u_desc_engine_ar_prot;
			always @(*) desc_axi_int_arprot = sv2v_tmp_u_desc_engine_ar_prot;
			wire [4:1] sv2v_tmp_u_desc_engine_ar_qos;
			always @(*) desc_axi_int_arqos = sv2v_tmp_u_desc_engine_ar_qos;
			wire [4:1] sv2v_tmp_u_desc_engine_ar_region;
			always @(*) desc_axi_int_arregion = sv2v_tmp_u_desc_engine_ar_region;
			descriptor_engine_shared #(
				.NUM_CHANNELS(NUM_CHANNELS),
				.CHAN_WIDTH(CHAN_WIDTH),
				.ADDR_WIDTH(ADDR_WIDTH),
				.AXI_ID_WIDTH(AXI_ID_WIDTH),
				.USE_ROW_COL_MAJOR_ADDRESSING(USE_ROW_COL_MAJOR_ADDRESSING),
				.MON_AGENT_BASE(sv2v_cast_16_signed(DESC_MON_BASE_AGENT_ID)),
				.MON_UNIT_ID(sv2v_cast_8_signed(MON_UNIT_ID)),
				.GEN_MON(GEN_MON)
			) u_desc_engine(
				.clk(clk),
				.rst_n(rst_n),
				.apb_valid(apb_valid),
				.apb_ready(apb_ready),
				.apb_addr(apb_addr),
				.channel_idle(scheduler_idle),
				.descriptor_valid(s_desc_valid),
				.descriptor_ready(s_desc_ready),
				.descriptor_packet(s_desc_packet),
				.descriptor_ext_packet(s_desc_ext),
				.descriptor_error(s_desc_error),
				.descriptor_eos(),
				.descriptor_eol(),
				.descriptor_eod(),
				.descriptor_type(),
				.ar_valid(sv2v_tmp_u_desc_engine_ar_valid),
				.ar_ready(desc_axi_int_arready),
				.ar_addr(sv2v_tmp_u_desc_engine_ar_addr),
				.ar_len(sv2v_tmp_u_desc_engine_ar_len),
				.ar_size(sv2v_tmp_u_desc_engine_ar_size),
				.ar_burst(sv2v_tmp_u_desc_engine_ar_burst),
				.ar_id(sv2v_tmp_u_desc_engine_ar_id),
				.ar_lock(sv2v_tmp_u_desc_engine_ar_lock),
				.ar_cache(sv2v_tmp_u_desc_engine_ar_cache),
				.ar_prot(sv2v_tmp_u_desc_engine_ar_prot),
				.ar_qos(sv2v_tmp_u_desc_engine_ar_qos),
				.ar_region(sv2v_tmp_u_desc_engine_ar_region),
				.r_valid(desc_axi_int_rvalid),
				.r_ready(desc_axi_int_rready),
				.r_data(desc_axi_int_rdata),
				.r_resp(desc_axi_int_rresp),
				.r_last(desc_axi_int_rlast),
				.r_id(desc_axi_int_rid),
				.cfg_prefetch_enable(cfg_desceng_prefetch),
				.cfg_fifo_threshold(cfg_desceng_fifo_thresh),
				.cfg_addr0_base(cfg_desceng_addr0_base),
				.cfg_addr0_limit(cfg_desceng_addr0_limit),
				.cfg_addr1_base(cfg_desceng_addr1_base),
				.cfg_addr1_limit(cfg_desceng_addr1_limit),
				.cfg_channel_reset(cfg_channel_reset),
				.descriptor_engine_idle(descriptor_engine_idle),
				.i_mon_time(i_mon_time),
				.mon_valid(sh_desc_mon_valid),
				.mon_ready(sh_desc_mon_ready),
				.mon_packet(sh_desc_mon_packet),
				.mon_timestamp(sh_desc_mon_timestamp)
			);
		end
	endgenerate
	assign perf_window_active = 1'b0;
	assign perf_window_cycles = 1'sb0;
	assign perf_prod_cycles = 1'sb0;
	assign perf_bp_cycles = 1'sb0;
	assign perf_starv_cycles = 1'sb0;
	assign perf_idle_cycles = 1'sb0;
	assign perf_beat_count = 1'sb0;
	assign perf_byte_count = 1'sb0;
	assign perf_burst_count = 1'sb0;
	assign cfg_sts_desc_mon_conflict_error = 1'b0;
	function automatic [15:0] sv2v_cast_16;
		input reg [15:0] inp;
		sv2v_cast_16 = inp;
	endfunction
	localparam signed [31:0] sv2v_uu_u_desc_axi_monitor_N_ADDR_RANGES = 0;
	localparam [0:0] sv2v_uu_u_desc_axi_monitor_ext_cfg_addr_range_enable_0 = 1'sb0;
	localparam signed [31:0] sv2v_uu_u_desc_axi_monitor_AXI_ADDR_WIDTH = ADDR_WIDTH;
	localparam signed [31:0] sv2v_uu_u_desc_axi_monitor_AW = sv2v_uu_u_desc_axi_monitor_AXI_ADDR_WIDTH;
	localparam [(1 * sv2v_uu_u_desc_axi_monitor_AW) - 1:0] sv2v_uu_u_desc_axi_monitor_ext_cfg_addr_range_low_0 = 1'sb0;
	localparam [(1 * sv2v_uu_u_desc_axi_monitor_AW) - 1:0] sv2v_uu_u_desc_axi_monitor_ext_cfg_addr_range_high_0 = 1'sb0;
	axi4_master_rd_monlite #(
		.USE_MONITOR((USE_AXI_MONITORS == 1) && USE_DESC_AXI_MONITOR),
		.AXI_ID_WIDTH(AXI_ID_WIDTH),
		.AXI_ADDR_WIDTH(ADDR_WIDTH),
		.AXI_DATA_WIDTH(256),
		.AXI_USER_WIDTH(1),
		.UNIT_ID(MON_UNIT_ID),
		.AGENT_ID(DESC_AXI_MON_AGENT_ID),
		.MAX_TRANSACTIONS(MON_MAX_TRANSACTIONS)
	) u_desc_axi_monitor(
		.aclk(clk),
		.aresetn(rst_n),
		.cam_clear(cam_clear),
		.fub_axi_arid(desc_axi_int_arid),
		.fub_axi_araddr(desc_axi_int_araddr),
		.fub_axi_arlen(desc_axi_int_arlen),
		.fub_axi_arsize(desc_axi_int_arsize),
		.fub_axi_arburst(desc_axi_int_arburst),
		.fub_axi_arlock(desc_axi_int_arlock),
		.fub_axi_arcache(desc_axi_int_arcache),
		.fub_axi_arprot(desc_axi_int_arprot),
		.fub_axi_arqos(desc_axi_int_arqos),
		.fub_axi_arregion(desc_axi_int_arregion),
		.fub_axi_aruser(1'b0),
		.fub_axi_arvalid(desc_axi_int_arvalid),
		.fub_axi_arready(desc_axi_int_arready),
		.fub_axi_rid(desc_axi_int_rid),
		.fub_axi_rdata(desc_axi_int_rdata),
		.fub_axi_rresp(desc_axi_int_rresp),
		.fub_axi_rlast(desc_axi_int_rlast),
		.fub_axi_ruser(),
		.fub_axi_rvalid(desc_axi_int_rvalid),
		.fub_axi_rready(desc_axi_int_rready),
		.m_axi_arid(desc_axi_arid),
		.m_axi_araddr(desc_axi_araddr),
		.m_axi_arlen(desc_axi_arlen),
		.m_axi_arsize(desc_axi_arsize),
		.m_axi_arburst(desc_axi_arburst),
		.m_axi_arlock(desc_axi_arlock),
		.m_axi_arcache(desc_axi_arcache),
		.m_axi_arprot(desc_axi_arprot),
		.m_axi_arqos(desc_axi_arqos),
		.m_axi_arregion(desc_axi_arregion),
		.m_axi_aruser(),
		.m_axi_arvalid(desc_axi_arvalid),
		.m_axi_arready(desc_axi_arready),
		.m_axi_rid(desc_axi_rid),
		.m_axi_rdata(desc_axi_rdata),
		.m_axi_rresp(desc_axi_rresp),
		.m_axi_rlast(desc_axi_rlast),
		.m_axi_ruser(1'b0),
		.m_axi_rvalid(desc_axi_rvalid),
		.m_axi_rready(desc_axi_rready),
		.cfg_monitor_enable(cfg_desc_mon_enable),
		.cfg_error_enable(cfg_desc_mon_err_enable),
		.cfg_compl_enable(cfg_desc_mon_compl_enable),
		.cfg_threshold_enable(cfg_desc_mon_thresh_enable),
		.cfg_timeout_enable(cfg_desc_mon_timeout_enable),
		.cfg_timeout_cycles(sv2v_cast_16(cfg_desc_mon_timeout_cycles)),
		.cfg_freq_sel(4'b0000),
		.cfg_axi_pkt_mask(cfg_desc_mon_pkt_mask),
		.cfg_latency_threshold(cfg_desc_mon_latency_thresh),
		.cfg_addr_check_enable(1'b0),
		.cfg_addr_match_enable(1'b0),
		.cfg_addr_range_enable(sv2v_uu_u_desc_axi_monitor_ext_cfg_addr_range_enable_0),
		.cfg_addr_range_low(sv2v_uu_u_desc_axi_monitor_ext_cfg_addr_range_low_0),
		.cfg_addr_range_high(sv2v_uu_u_desc_axi_monitor_ext_cfg_addr_range_high_0),
		.i_mon_time(i_mon_time),
		.monbus_valid(desc_axi_mon_valid),
		.monbus_ready(desc_axi_mon_ready),
		.monbus_packet(desc_axi_mon_packet),
		.monbus_timestamp(desc_axi_mon_timestamp),
		.busy(cfg_sts_desc_mon_busy),
		.active_transactions(cfg_sts_desc_mon_active_txns),
		.error_count(cfg_sts_desc_mon_error_count),
		.transaction_count(cfg_sts_desc_mon_txn_count),
		.dropped_count(),
		.refused_count()
	);
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_5
			reg signed [31:0] ch;
			for (ch = 0; ch < NUM_CHANNELS; ch = ch + 1)
				begin
					monbus_valid_all[ch] = mon_valid_ch[ch];
					mon_ready_ch[ch] = monbus_ready_all[ch];
					monbus_packet_all[((MONBUS_SOURCES - 1) - ch) * ocelus_common_pkg_MONBUS_PKT_WIDTH+:ocelus_common_pkg_MONBUS_PKT_WIDTH] = mon_packet_ch[ch];
					monbus_timestamp_all[((MONBUS_SOURCES - 1) - ch) * ocelus_common_pkg_MONBUS_TS_WIDTH+:ocelus_common_pkg_MONBUS_TS_WIDTH] = mon_timestamp_ch[ch];
				end
		end
		monbus_valid_all[NUM_CHANNELS] = desc_axi_mon_valid;
		desc_axi_mon_ready = monbus_ready_all[NUM_CHANNELS];
		monbus_packet_all[((MONBUS_SOURCES - 1) - NUM_CHANNELS) * ocelus_common_pkg_MONBUS_PKT_WIDTH+:ocelus_common_pkg_MONBUS_PKT_WIDTH] = desc_axi_mon_packet;
		monbus_timestamp_all[((MONBUS_SOURCES - 1) - NUM_CHANNELS) * ocelus_common_pkg_MONBUS_TS_WIDTH+:ocelus_common_pkg_MONBUS_TS_WIDTH] = desc_axi_mon_timestamp;
		sh_desc_mon_ready = 1'b1;
		if (SHARED_ENGINES != 0) begin
			monbus_valid_all[MONBUS_SOURCES - 1] = sh_desc_mon_valid;
			sh_desc_mon_ready = monbus_ready_all[MONBUS_SOURCES - 1];
			monbus_packet_all[((MONBUS_SOURCES - 1) - (MONBUS_SOURCES - 1)) * ocelus_common_pkg_MONBUS_PKT_WIDTH+:ocelus_common_pkg_MONBUS_PKT_WIDTH] = sh_desc_mon_packet;
			monbus_timestamp_all[((MONBUS_SOURCES - 1) - (MONBUS_SOURCES - 1)) * ocelus_common_pkg_MONBUS_TS_WIDTH+:ocelus_common_pkg_MONBUS_TS_WIDTH] = sh_desc_mon_timestamp;
		end
	end
	monbus_arbiter #(
		.CLIENTS(MONBUS_SOURCES),
		.INPUT_SKID_ENABLE(1),
		.OUTPUT_SKID_ENABLE(1),
		.INPUT_SKID_DEPTH(2),
		.OUTPUT_SKID_DEPTH(2)
	) u_monbus_aggregator(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.block_arb(1'b0),
		.monbus_valid_in(monbus_valid_all),
		.monbus_ready_in(monbus_ready_all),
		.monbus_packet_in(monbus_packet_all),
		.monbus_timestamp_in(monbus_timestamp_all),
		.monbus_valid(mon_valid),
		.monbus_ready(mon_ready),
		.monbus_packet(mon_packet),
		.monbus_timestamp(mon_timestamp),
		.grant_valid(),
		.grant(),
		.grant_id(),
		.last_grant()
	);
	initial _sv2v_0 = 0;
endmodule
module axi_read_engine (
	clk,
	rst_n,
	cfg_axi_rd_xfer_beats,
	sched_rd_valid,
	sched_rd_addr,
	sched_rd_beats,
	sched_rd_done_strobe,
	sched_rd_beats_done,
	axi_rd_alloc_req,
	axi_rd_alloc_size,
	axi_rd_alloc_id,
	axi_rd_alloc_space_free,
	axi_rd_sram_valid,
	axi_rd_sram_ready,
	axi_rd_sram_id,
	axi_rd_sram_data,
	m_axi_arvalid,
	m_axi_arready,
	m_axi_arid,
	m_axi_araddr,
	m_axi_arlen,
	m_axi_arsize,
	m_axi_arburst,
	m_axi_rvalid,
	m_axi_rready,
	m_axi_rid,
	m_axi_rdata,
	m_axi_rresp,
	m_axi_rlast,
	sched_rd_error,
	dbg_rd_all_complete,
	dbg_r_beats_rcvd,
	dbg_sram_writes,
	dbg_arb_request
);
	reg _sv2v_0;
	parameter signed [31:0] NUM_CHANNELS = 8;
	parameter signed [31:0] ADDR_WIDTH = 64;
	parameter signed [31:0] DATA_WIDTH = 512;
	parameter signed [31:0] ID_WIDTH = 8;
	parameter signed [31:0] SEG_COUNT_WIDTH = 8;
	parameter signed [31:0] PIPELINE = 1;
	parameter signed [31:0] AR_MAX_OUTSTANDING = 8;
	parameter signed [31:0] STROBE_EVERY_BEAT = 0;
	parameter signed [31:0] NC = NUM_CHANNELS;
	parameter signed [31:0] AW = ADDR_WIDTH;
	parameter signed [31:0] DW = DATA_WIDTH;
	parameter signed [31:0] IW = ID_WIDTH;
	parameter signed [31:0] SCW = SEG_COUNT_WIDTH;
	parameter signed [31:0] CIW = (NC > 1 ? $clog2(NC) : 1);
	input wire clk;
	input wire rst_n;
	input wire [7:0] cfg_axi_rd_xfer_beats;
	input wire [NC - 1:0] sched_rd_valid;
	input wire [(NC * AW) - 1:0] sched_rd_addr;
	input wire [(NC * 32) - 1:0] sched_rd_beats;
	output wire [NC - 1:0] sched_rd_done_strobe;
	output wire [(NC * 32) - 1:0] sched_rd_beats_done;
	output wire axi_rd_alloc_req;
	output wire [7:0] axi_rd_alloc_size;
	output wire [IW - 1:0] axi_rd_alloc_id;
	input wire [(NC * SCW) - 1:0] axi_rd_alloc_space_free;
	output wire axi_rd_sram_valid;
	input wire axi_rd_sram_ready;
	output wire [IW - 1:0] axi_rd_sram_id;
	output wire [DW - 1:0] axi_rd_sram_data;
	output wire m_axi_arvalid;
	input wire m_axi_arready;
	output wire [IW - 1:0] m_axi_arid;
	output wire [AW - 1:0] m_axi_araddr;
	output wire [7:0] m_axi_arlen;
	output wire [2:0] m_axi_arsize;
	output wire [1:0] m_axi_arburst;
	input wire m_axi_rvalid;
	output wire m_axi_rready;
	input wire [IW - 1:0] m_axi_rid;
	input wire [DW - 1:0] m_axi_rdata;
	input wire [1:0] m_axi_rresp;
	input wire m_axi_rlast;
	output wire [NC - 1:0] sched_rd_error;
	output wire [NC - 1:0] dbg_rd_all_complete;
	output wire [31:0] dbg_r_beats_rcvd;
	output wire [31:0] dbg_sram_writes;
	output wire [NC - 1:0] dbg_arb_request;
	localparam signed [31:0] CW = (NC > 1 ? $clog2(NC) : 1);
	localparam signed [31:0] BYTES_PER_BEAT = DW / 8;
	localparam signed [31:0] AXSIZE = $clog2(BYTES_PER_BEAT);
	localparam signed [31:0] MOW = $clog2(AR_MAX_OUTSTANDING + 1);
	localparam signed [31:0] SD_BEATS = 1 << (SCW - 1);
	localparam signed [31:0] XFER_MAX = (SD_BEATS < 256 ? SD_BEATS - 1 : 254);
	wire [7:0] w_xfer_cfg;
	function automatic signed [7:0] sv2v_cast_8_signed;
		input reg signed [7:0] inp;
		sv2v_cast_8_signed = inp;
	endfunction
	assign w_xfer_cfg = (cfg_axi_rd_xfer_beats > sv2v_cast_8_signed(XFER_MAX) ? sv2v_cast_8_signed(XFER_MAX) : cfg_axi_rd_xfer_beats);
	reg [NC - 1:0] r_outstanding_limit;
	reg [(NC * MOW) - 1:0] r_outstanding_count;
	wire w_arb_grant_valid;
	wire [NC - 1:0] w_arb_grant;
	wire [CW - 1:0] w_arb_grant_id;
	wire [NC - 1:0] w_arb_grant_ack;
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
							if ((m_axi_arvalid && m_axi_arready) && (w_arb_grant_id == i[CW - 1:0]))
								r_outstanding_limit[i] <= 1'b1;
							if (((m_axi_rvalid && m_axi_rready) && m_axi_rlast) && (m_axi_rid[CW - 1:0] == i[CW - 1:0]))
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
							w_incr[i] = (m_axi_arvalid && m_axi_arready) && (w_arb_grant_id == i[CW - 1:0]);
							w_decr[i] = ((m_axi_rvalid && m_axi_rready) && m_axi_rlast) && (m_axi_rid[CW - 1:0] == i[CW - 1:0]);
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
						r_outstanding_limit[i] = r_outstanding_count[i * MOW+:MOW] >= sv2v_cast_04DDF_signed(AR_MAX_OUTSTANDING);
				end
			end
		end
	endgenerate
	reg [NC - 1:0] r_all_complete;
	reg [NC - 1:0] r_all_complete_prev;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_all_complete <= 1'sb1;
			r_all_complete_prev <= 1'sb1;
		end
		else begin
			r_all_complete_prev <= r_all_complete;
			begin : sv2v_autoblock_5
				reg signed [31:0] i;
				for (i = 0; i < NC; i = i + 1)
					if (r_outstanding_count[i * MOW+:MOW] == {MOW * 1 {1'sb0}})
						r_all_complete[i] <= 1'b1;
					else if (r_all_complete_prev[i] && (r_outstanding_count[i * MOW+:MOW] != {MOW * 1 {1'sb0}}))
						r_all_complete[i] <= 1'b0;
			end
		end
	assign dbg_rd_all_complete = r_all_complete;
	reg [NC - 1:0] w_space_ok;
	reg [NC - 1:0] w_below_outstanding_limit;
	reg [NC - 1:0] w_arb_request;
	reg [(NC * 8) - 1:0] w_transfer_size;
	reg [(NC * SCW) - 1:0] w_alloc_t;
	reg [(NC * SCW) - 1:0] r_alloc_tminus1;
	reg [(NC * SCW) - 1:0] r_alloc_tminus2;
	reg [(NC * SCW) - 1:0] w_pending_alloc;
	reg [(NC * SCW) - 1:0] w_effective_space;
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
		w_alloc_t = {NC {sv2v_cast_14961(0)}};
		if (m_axi_arvalid && m_axi_arready)
			w_alloc_t[w_arb_grant_id * SCW+:SCW] = sv2v_cast_14961(m_axi_arlen) + sv2v_cast_14961_signed(1);
	end
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_alloc_tminus1 <= {NC {sv2v_cast_14961(0)}};
			r_alloc_tminus2 <= {NC {sv2v_cast_14961(0)}};
		end
		else begin
			r_alloc_tminus1 <= w_alloc_t;
			r_alloc_tminus2 <= r_alloc_tminus1;
		end
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_6
			reg signed [31:0] i;
			for (i = 0; i < NC; i = i + 1)
				begin
					w_pending_alloc[i * SCW+:SCW] = r_alloc_tminus1[i * SCW+:SCW] + r_alloc_tminus2[i * SCW+:SCW];
					w_effective_space[i * SCW+:SCW] = (sv2v_cast_14961(axi_rd_alloc_space_free[i * SCW+:SCW]) >= w_pending_alloc[i * SCW+:SCW] ? sv2v_cast_14961(axi_rd_alloc_space_free[i * SCW+:SCW]) - w_pending_alloc[i * SCW+:SCW] : {SCW * 1 {1'sb0}});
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
		begin : sv2v_autoblock_7
			reg signed [31:0] i;
			for (i = 0; i < NC; i = i + 1)
				begin
					w_transfer_size[i * 8+:8] = sv2v_cast_8((sched_rd_beats[i * 32+:32] <= (sv2v_cast_32(w_xfer_cfg) + 32'd1) ? sched_rd_beats[i * 32+:32] - 32'd1 : sv2v_cast_32(w_xfer_cfg)));
					w_space_ok[i] = w_effective_space[i * SCW+:SCW] >= sv2v_cast_14961(w_transfer_size[i * 8+:8] + 8'd1);
					w_below_outstanding_limit[i] = !r_outstanding_limit[i];
					w_arb_request[i] = (sched_rd_valid[i] && w_space_ok[i]) && w_below_outstanding_limit[i];
				end
		end
	end
	reg [NC - 1:0] r_arb_request;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_arb_request <= 1'sb0;
		else
			r_arb_request <= w_arb_request;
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
	assign m_axi_arvalid = w_arb_grant_valid && w_arb_request[w_arb_grant_id];
	assign m_axi_arid = {{IW - CW {1'b0}}, w_arb_grant_id};
	assign m_axi_araddr = sched_rd_addr[w_arb_grant_id * AW+:AW];
	assign m_axi_arlen = w_transfer_size[w_arb_grant_id * 8+:8];
	function automatic signed [2:0] sv2v_cast_3_signed;
		input reg signed [2:0] inp;
		sv2v_cast_3_signed = inp;
	endfunction
	assign m_axi_arsize = sv2v_cast_3_signed(AXSIZE);
	assign m_axi_arburst = 2'b01;
	wire [NC - 1:0] w_stale_grant;
	assign w_stale_grant = w_arb_grant & ~w_arb_request;
	assign w_arb_grant_ack = (w_arb_grant & {NC {m_axi_arvalid && m_axi_arready}}) | w_stale_grant;
	reg r_alloc_req;
	reg [7:0] r_alloc_size;
	reg [IW - 1:0] r_alloc_id;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_alloc_req <= 1'b0;
			r_alloc_size <= 1'sb0;
			r_alloc_id <= 1'sb0;
		end
		else begin
			r_alloc_req <= 1'b0;
			if (m_axi_arvalid && m_axi_arready) begin
				r_alloc_req <= 1'b1;
				r_alloc_size <= w_transfer_size[w_arb_grant_id * 8+:8] + 8'd1;
				r_alloc_id <= {{IW - CW {1'b0}}, w_arb_grant_id};
			end
		end
	assign axi_rd_alloc_req = r_alloc_req;
	assign axi_rd_alloc_size = r_alloc_size;
	assign axi_rd_alloc_id = r_alloc_id;
	assign axi_rd_sram_valid = m_axi_rvalid;
	assign axi_rd_sram_id = m_axi_rid;
	assign axi_rd_sram_data = m_axi_rdata;
	assign m_axi_rready = axi_rd_sram_ready;
	reg [NC - 1:0] r_done_strobe;
	reg [(NC * 32) - 1:0] r_beats_done;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_done_strobe <= {NC {1'd0}};
			r_beats_done <= {NC {32'd0}};
		end
		else begin
			r_done_strobe <= {NC {1'd0}};
			if (m_axi_arvalid && m_axi_arready) begin
				r_done_strobe[w_arb_grant_id] <= 1'b1;
				r_beats_done[w_arb_grant_id * 32+:32] <= {24'd0, w_transfer_size[w_arb_grant_id * 8+:8] + 8'd1};
			end
		end
	assign sched_rd_done_strobe = r_done_strobe;
	assign sched_rd_beats_done = r_beats_done;
	reg [NC - 1:0] r_rd_error;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_rd_error <= 1'sb0;
		else if ((m_axi_rvalid && m_axi_rready) && (m_axi_rresp != 2'b00)) begin : sv2v_autoblock_8
			reg [CW - 1:0] ch_id;
			ch_id = m_axi_rid[CW - 1:0];
			r_rd_error[ch_id] <= 1'b1;
		end
	assign sched_rd_error = r_rd_error;
	reg [31:0] r_r_beats_rcvd;
	reg [31:0] r_sram_writes;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_r_beats_rcvd <= 1'sb0;
			r_sram_writes <= 1'sb0;
		end
		else begin
			if (m_axi_rvalid && m_axi_rready)
				r_r_beats_rcvd <= r_r_beats_rcvd + 1'b1;
			if (axi_rd_sram_valid && axi_rd_sram_ready)
				r_sram_writes <= r_sram_writes + 1'b1;
		end
	assign dbg_r_beats_rcvd = r_r_beats_rcvd;
	assign dbg_sram_writes = r_sram_writes;
	assign dbg_arb_request = w_arb_request;
	initial _sv2v_0 = 0;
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
	genvar _gv_i_3;
	generate
		for (_gv_i_3 = 0; _gv_i_3 < NC; _gv_i_3 = _gv_i_3 + 1) begin : gen_channel_units
			localparam i = _gv_i_3;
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
module perf_profiler (
	clk,
	rst_n,
	channel_idle,
	cfg_enable,
	cfg_mode,
	cfg_clear,
	perf_fifo_rd,
	perf_fifo_data_low,
	perf_fifo_data_high,
	perf_fifo_empty,
	perf_fifo_full,
	perf_fifo_count
);
	reg _sv2v_0;
	parameter signed [31:0] NUM_CHANNELS = 8;
	parameter signed [31:0] CHANNEL_WIDTH = (NUM_CHANNELS > 1 ? $clog2(NUM_CHANNELS) : 1);
	parameter signed [31:0] TIMESTAMP_WIDTH = 32;
	parameter signed [31:0] FIFO_DEPTH = 256;
	parameter signed [31:0] FIFO_ADDR_WIDTH = $clog2(FIFO_DEPTH);
	parameter signed [31:0] CHID_W = (CHANNEL_WIDTH > 3 ? CHANNEL_WIDTH : 3);
	parameter signed [31:0] ENTRY_W = 33 + CHID_W;
	input wire clk;
	input wire rst_n;
	input wire [NUM_CHANNELS - 1:0] channel_idle;
	input wire cfg_enable;
	input wire cfg_mode;
	input wire cfg_clear;
	input wire perf_fifo_rd;
	output wire [31:0] perf_fifo_data_low;
	output wire [31:0] perf_fifo_data_high;
	output wire perf_fifo_empty;
	output wire perf_fifo_full;
	output wire [15:0] perf_fifo_count;
	localparam [0:0] MODE_TIMESTAMP = 1'b0;
	localparam [0:0] MODE_ELAPSED = 1'b1;
	localparam [0:0] EVENT_START = 1'b0;
	localparam [0:0] EVENT_END = 1'b1;
	reg [TIMESTAMP_WIDTH - 1:0] r_timestamp_counter;
	reg [NUM_CHANNELS - 1:0] r_idle_prev;
	wire [NUM_CHANNELS - 1:0] w_idle_rising;
	wire [NUM_CHANNELS - 1:0] w_idle_falling;
	reg [TIMESTAMP_WIDTH - 1:0] r_start_time [0:NUM_CHANNELS - 1];
	reg [NUM_CHANNELS - 1:0] r_channel_active;
	reg w_fifo_wr;
	reg [ENTRY_W - 1:0] w_fifo_wr_data;
	wire w_fifo_wr_ready_internal;
	wire w_fifo_full_internal;
	wire w_fifo_rd_valid_internal;
	wire [ENTRY_W - 1:0] w_fifo_rd_data;
	wire [FIFO_ADDR_WIDTH:0] w_fifo_count_internal;
	reg [CHANNEL_WIDTH - 1:0] w_active_channel;
	reg w_channel_event;
	wire [TIMESTAMP_WIDTH - 1:0] w_elapsed_time;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_timestamp_counter <= 1'sb0;
		else if (cfg_clear)
			r_timestamp_counter <= 1'sb0;
		else if (cfg_enable)
			r_timestamp_counter <= r_timestamp_counter + 1'b1;
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_idle_prev <= 1'sb1;
		else if (cfg_enable)
			r_idle_prev <= channel_idle;
	assign w_idle_rising = channel_idle & ~r_idle_prev;
	assign w_idle_falling = ~channel_idle & r_idle_prev;
	genvar _gv_ch_3;
	generate
		for (_gv_ch_3 = 0; _gv_ch_3 < NUM_CHANNELS; _gv_ch_3 = _gv_ch_3 + 1) begin : gen_channel_tracking
			localparam ch = _gv_ch_3;
			always @(posedge clk or negedge rst_n)
				if (!rst_n) begin
					r_start_time[ch] <= 1'sb0;
					r_channel_active[ch] <= 1'b0;
				end
				else if (cfg_clear) begin
					r_start_time[ch] <= 1'sb0;
					r_channel_active[ch] <= 1'b0;
				end
				else if (cfg_enable && (cfg_mode == MODE_ELAPSED)) begin
					if (w_idle_falling[ch]) begin
						r_start_time[ch] <= r_timestamp_counter;
						r_channel_active[ch] <= 1'b1;
					end
					else if (w_idle_rising[ch])
						r_channel_active[ch] <= 1'b0;
				end
		end
	endgenerate
	always @(*) begin : sv2v_autoblock_1
		reg [0:1] _sv2v_jump;
		_sv2v_jump = 2'b00;
		if (_sv2v_0)
			;
		w_active_channel = 1'sb0;
		w_channel_event = 1'b0;
		if (cfg_mode == MODE_TIMESTAMP) begin : sv2v_autoblock_2
			reg signed [31:0] i;
			begin : sv2v_autoblock_3
				reg signed [31:0] _sv2v_value_on_break;
				for (i = 0; i < NUM_CHANNELS; i = i + 1)
					if (_sv2v_jump < 2'b10) begin
						_sv2v_jump = 2'b00;
						if (w_idle_rising[i] || w_idle_falling[i]) begin
							w_active_channel = i[CHANNEL_WIDTH - 1:0];
							w_channel_event = 1'b1;
							_sv2v_jump = 2'b10;
						end
						_sv2v_value_on_break = i;
					end
				if (!(_sv2v_jump < 2'b10))
					i = _sv2v_value_on_break;
				if (_sv2v_jump != 2'b11)
					_sv2v_jump = 2'b00;
			end
		end
		else begin : sv2v_autoblock_4
			reg signed [31:0] i;
			begin : sv2v_autoblock_5
				reg signed [31:0] _sv2v_value_on_break;
				for (i = 0; i < NUM_CHANNELS; i = i + 1)
					if (_sv2v_jump < 2'b10) begin
						_sv2v_jump = 2'b00;
						if (w_idle_rising[i]) begin
							w_active_channel = i[CHANNEL_WIDTH - 1:0];
							w_channel_event = 1'b1;
							_sv2v_jump = 2'b10;
						end
						_sv2v_value_on_break = i;
					end
				if (!(_sv2v_jump < 2'b10))
					i = _sv2v_value_on_break;
				if (_sv2v_jump != 2'b11)
					_sv2v_jump = 2'b00;
			end
		end
	end
	assign w_elapsed_time = r_timestamp_counter - r_start_time[w_active_channel];
	function automatic [CHID_W - 1:0] sv2v_cast_E7F4D;
		input reg [CHID_W - 1:0] inp;
		sv2v_cast_E7F4D = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_fifo_wr = 1'b0;
		w_fifo_wr_data = 1'sb0;
		if ((cfg_enable && w_channel_event) && !w_fifo_full_internal) begin
			w_fifo_wr = 1'b1;
			if (cfg_mode == MODE_TIMESTAMP)
				w_fifo_wr_data = {(w_idle_rising[w_active_channel] ? EVENT_END : EVENT_START), sv2v_cast_E7F4D(w_active_channel), r_timestamp_counter};
			else
				w_fifo_wr_data = {EVENT_END, sv2v_cast_E7F4D(w_active_channel), w_elapsed_time};
		end
	end
	gaxi_fifo_sync #(
		.DATA_WIDTH(ENTRY_W),
		.DEPTH(FIFO_DEPTH)
	) u_perf_fifo(
		.axi_aclk(clk),
		.axi_aresetn(rst_n && !cfg_clear),
		.wr_valid(w_fifo_wr),
		.wr_data(w_fifo_wr_data),
		.wr_ready(w_fifo_wr_ready_internal),
		.rd_valid(w_fifo_rd_valid_internal),
		.rd_data(w_fifo_rd_data),
		.rd_ready(perf_fifo_rd),
		.count(w_fifo_count_internal)
	);
	assign w_fifo_full_internal = !w_fifo_wr_ready_internal;
	assign perf_fifo_empty = !w_fifo_rd_valid_internal;
	assign perf_fifo_full = w_fifo_full_internal;
	assign perf_fifo_count = {{(16 - FIFO_ADDR_WIDTH) - 1 {1'b0}}, w_fifo_count_internal};
	assign perf_fifo_data_low = (perf_fifo_empty ? 32'h00000000 : w_fifo_rd_data[31:0]);
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	assign perf_fifo_data_high = (perf_fifo_empty ? 32'h00000000 : sv2v_cast_32(w_fifo_rd_data[ENTRY_W - 1:32]));
	initial _sv2v_0 = 0;
endmodule
module stream_core (
	clk,
	rst_n,
	cam_clear,
	apb_valid,
	apb_ready,
	apb_addr,
	cfg_channel_enable,
	cfg_channel_reset,
	cfg_sched_enable,
	cfg_sched_timeout_cycles,
	cfg_sched_timeout_limit,
	cfg_sched_timeout_enable,
	cfg_sched_err_enable,
	cfg_sched_compl_enable,
	cfg_sched_perf_enable,
	cfg_desceng_enable,
	cfg_desceng_prefetch,
	cfg_rd_prefetch_enable,
	cfg_desceng_fifo_thresh,
	cfg_desceng_addr0_base,
	cfg_desceng_addr0_limit,
	cfg_desceng_addr1_base,
	cfg_desceng_addr1_limit,
	cfg_desc_mon_enable,
	cfg_desc_mon_err_enable,
	cfg_desc_mon_perf_enable,
	cfg_desc_mon_compl_enable,
	cfg_desc_mon_thresh_enable,
	cfg_desc_mon_timeout_enable,
	cfg_desc_mon_timeout_cycles,
	cfg_desc_mon_latency_thresh,
	cfg_desc_mon_pkt_mask,
	cfg_desc_mon_err_select,
	cfg_desc_mon_err_mask,
	cfg_desc_mon_timeout_mask,
	cfg_desc_mon_compl_mask,
	cfg_desc_mon_thresh_mask,
	cfg_desc_mon_perf_mask,
	cfg_desc_mon_addr_mask,
	cfg_desc_mon_debug_mask,
	cfg_desc_mon_perf_run,
	cfg_rdeng_mon_enable,
	cfg_rdeng_mon_err_enable,
	cfg_rdeng_mon_perf_enable,
	cfg_rdeng_mon_compl_enable,
	cfg_rdeng_mon_thresh_enable,
	cfg_rdeng_mon_timeout_enable,
	cfg_rdeng_mon_timeout_cycles,
	cfg_rdeng_mon_latency_thresh,
	cfg_rdeng_mon_pkt_mask,
	cfg_rdeng_mon_err_select,
	cfg_rdeng_mon_err_mask,
	cfg_rdeng_mon_timeout_mask,
	cfg_rdeng_mon_compl_mask,
	cfg_rdeng_mon_thresh_mask,
	cfg_rdeng_mon_perf_mask,
	cfg_rdeng_mon_addr_mask,
	cfg_rdeng_mon_debug_mask,
	cfg_wreng_mon_enable,
	cfg_wreng_mon_err_enable,
	cfg_wreng_mon_perf_enable,
	cfg_wreng_mon_compl_enable,
	cfg_wreng_mon_thresh_enable,
	cfg_wreng_mon_timeout_enable,
	cfg_wreng_mon_timeout_cycles,
	cfg_wreng_mon_latency_thresh,
	cfg_wreng_mon_pkt_mask,
	cfg_wreng_mon_err_select,
	cfg_wreng_mon_err_mask,
	cfg_wreng_mon_timeout_mask,
	cfg_wreng_mon_compl_mask,
	cfg_wreng_mon_thresh_mask,
	cfg_wreng_mon_perf_mask,
	cfg_wreng_mon_addr_mask,
	cfg_wreng_mon_debug_mask,
	cfg_rdeng_mon_perf_run,
	cfg_wreng_mon_perf_run,
	cfg_rdeng_mon_addr_range_low,
	cfg_rdeng_mon_addr_range_high,
	cfg_rdeng_mon_addr_range_en,
	cfg_rdeng_mon_addr_check_en,
	cfg_rdeng_mon_addr_match_en,
	cfg_rdeng_mon_addr_miss_en,
	cfg_wreng_mon_addr_range_low,
	cfg_wreng_mon_addr_range_high,
	cfg_wreng_mon_addr_range_en,
	cfg_wreng_mon_addr_check_en,
	cfg_wreng_mon_addr_match_en,
	cfg_wreng_mon_addr_miss_en,
	cfg_perf_ch_sel,
	cfg_perf_hist_bus,
	cfg_perf_hist_metric,
	cfg_perf_hist_bin,
	perf_hist_data,
	perf_hist_total,
	cfg_axi_rd_xfer_beats,
	cfg_axi_wr_xfer_beats,
	cfg_perf_enable,
	cfg_perf_mode,
	cfg_perf_clear,
	system_idle,
	descriptor_engine_idle,
	scheduler_idle,
	scheduler_state,
	sched_error,
	axi_rd_all_complete,
	axi_wr_all_complete,
	perf_fifo_empty,
	perf_fifo_full,
	perf_fifo_count,
	perf_fifo_rd,
	perf_fifo_data_low,
	perf_fifo_data_high,
	cfg_obs_ch_sel,
	cfg_obs_cat_sel,
	obs_flags,
	obs_data0,
	obs_data1,
	m_axi_desc_arid,
	m_axi_desc_araddr,
	m_axi_desc_arlen,
	m_axi_desc_arsize,
	m_axi_desc_arburst,
	m_axi_desc_arlock,
	m_axi_desc_arcache,
	m_axi_desc_arprot,
	m_axi_desc_arqos,
	m_axi_desc_arregion,
	m_axi_desc_aruser,
	m_axi_desc_arvalid,
	m_axi_desc_arready,
	m_axi_desc_rid,
	m_axi_desc_rdata,
	m_axi_desc_rresp,
	m_axi_desc_rlast,
	m_axi_desc_ruser,
	m_axi_desc_rvalid,
	m_axi_desc_rready,
	m_axi_rd_arid,
	m_axi_rd_araddr,
	m_axi_rd_arlen,
	m_axi_rd_arsize,
	m_axi_rd_arburst,
	m_axi_rd_arlock,
	m_axi_rd_arcache,
	m_axi_rd_arprot,
	m_axi_rd_arqos,
	m_axi_rd_arregion,
	m_axi_rd_aruser,
	m_axi_rd_arvalid,
	m_axi_rd_arready,
	m_axi_rd_rid,
	m_axi_rd_rdata,
	m_axi_rd_rresp,
	m_axi_rd_rlast,
	m_axi_rd_ruser,
	m_axi_rd_rvalid,
	m_axi_rd_rready,
	m_axi_wr_awid,
	m_axi_wr_awaddr,
	m_axi_wr_awlen,
	m_axi_wr_awsize,
	m_axi_wr_awburst,
	m_axi_wr_awlock,
	m_axi_wr_awcache,
	m_axi_wr_awprot,
	m_axi_wr_awqos,
	m_axi_wr_awregion,
	m_axi_wr_awuser,
	m_axi_wr_awvalid,
	m_axi_wr_awready,
	m_axi_wr_wdata,
	m_axi_wr_wstrb,
	m_axi_wr_wlast,
	m_axi_wr_wuser,
	m_axi_wr_wvalid,
	m_axi_wr_wready,
	m_axi_wr_bid,
	m_axi_wr_bresp,
	m_axi_wr_buser,
	m_axi_wr_bvalid,
	m_axi_wr_bready,
	cfg_sts_desc_mon_busy,
	cfg_sts_desc_mon_active_txns,
	cfg_sts_desc_mon_error_count,
	cfg_sts_desc_mon_txn_count,
	cfg_sts_desc_mon_conflict_error,
	perf_window_active,
	perf_window_cycles,
	perf_prod_cycles,
	perf_bp_cycles,
	perf_starv_cycles,
	perf_idle_cycles,
	perf_beat_count,
	perf_byte_count,
	perf_burst_count,
	cfg_sts_rdeng_skid_busy,
	cfg_sts_rdeng_mon_active_txns,
	cfg_sts_rdeng_mon_error_count,
	cfg_sts_rdeng_mon_txn_count,
	cfg_sts_rdeng_mon_conflict_error,
	rdmon_perf_window_active,
	rdmon_perf_window_cycles,
	rdmon_perf_prod_cycles,
	rdmon_perf_bp_cycles,
	rdmon_perf_starv_cycles,
	rdmon_perf_idle_cycles,
	rdmon_perf_beat_count,
	rdmon_perf_byte_count,
	rdmon_perf_burst_count,
	cfg_sts_wreng_skid_busy,
	cfg_sts_wreng_mon_active_txns,
	cfg_sts_wreng_mon_error_count,
	cfg_sts_wreng_mon_txn_count,
	cfg_sts_wreng_mon_conflict_error,
	wrmon_perf_window_active,
	wrmon_perf_window_cycles,
	wrmon_perf_prod_cycles,
	wrmon_perf_bp_cycles,
	wrmon_perf_starv_cycles,
	wrmon_perf_idle_cycles,
	wrmon_perf_beat_count,
	wrmon_perf_byte_count,
	wrmon_perf_burst_count,
	rdmon_ch_prod_cycles,
	rdmon_ch_bp_cycles,
	rdmon_ch_starv_cycles,
	rdmon_ch_idle_cycles,
	rdmon_ch_overflow,
	wrmon_ch_prod_cycles,
	wrmon_ch_bp_cycles,
	wrmon_ch_starv_cycles,
	wrmon_ch_idle_cycles,
	wrmon_ch_overflow,
	i_mon_time,
	mon_valid,
	mon_ready,
	mon_packet,
	mon_timestamp
);
	reg _sv2v_0;
	parameter signed [31:0] NUM_CHANNELS = 8;
	parameter signed [31:0] SHARED_ENGINES = 1;
	parameter signed [31:0] CHAN_WIDTH = (NUM_CHANNELS > 1 ? $clog2(NUM_CHANNELS) : 1);
	parameter signed [31:0] ADDR_WIDTH = 64;
	parameter signed [31:0] DATA_WIDTH = 512;
	parameter signed [31:0] USE_ROW_COL_MAJOR_ADDRESSING = 1;
	parameter signed [31:0] AXI_ID_WIDTH = 8;
	parameter signed [31:0] FIFO_DEPTH = 512;
	parameter signed [31:0] AR_MAX_OUTSTANDING = 8;
	parameter signed [31:0] AW_MAX_OUTSTANDING = 8;
	parameter signed [31:0] MON_TRANS_MARGIN = 8;
	parameter signed [31:0] RD_MON_MAX_TRANS = (((NUM_CHANNELS * AR_MAX_OUTSTANDING) + MON_TRANS_MARGIN) < 16 ? 16 : (NUM_CHANNELS * AR_MAX_OUTSTANDING) + MON_TRANS_MARGIN);
	parameter signed [31:0] WR_MON_MAX_TRANS = (((NUM_CHANNELS * AW_MAX_OUTSTANDING) + MON_TRANS_MARGIN) < 16 ? 16 : (NUM_CHANNELS * AW_MAX_OUTSTANDING) + MON_TRANS_MARGIN);
	parameter signed [31:0] MON_NUM_BANKS = 1;
	parameter [0:0] MON_USE_WDATA_ORDER_Q = MON_NUM_BANKS > 1;
	parameter signed [31:0] USE_AXI_MONITORS = 1;
	parameter [0:0] GEN_MON = 1'b1;
	parameter signed [31:0] SKID_DEPTH_AR = 2;
	parameter signed [31:0] SKID_DEPTH_R = 4;
	parameter signed [31:0] SKID_DEPTH_AW = 2;
	parameter signed [31:0] SKID_DEPTH_W = 4;
	parameter signed [31:0] SKID_DEPTH_B = 2;
	parameter signed [31:0] DESC_MON_BASE_AGENT_ID = 16;
	parameter signed [31:0] SCHED_MON_BASE_AGENT_ID = 48;
	parameter signed [31:0] DESC_AXI_MON_AGENT_ID = 8;
	parameter signed [31:0] RD_AXI_MON_AGENT_ID = 9;
	parameter signed [31:0] WR_AXI_MON_AGENT_ID = 10;
	parameter signed [31:0] MON_UNIT_ID = 1;
	parameter [0:0] DESC_MON_ENABLE_ERROR_LOGIC = 1'b0;
	parameter [0:0] DESC_MON_ENABLE_TIMEOUT_LOGIC = 1'b0;
	parameter [0:0] DESC_MON_ENABLE_COMPL_LOGIC = 1'b0;
	parameter [0:0] DESC_MON_ENABLE_THRESHOLD_LOGIC = 1'b0;
	parameter [0:0] DESC_MON_ENABLE_PERF_LOGIC = 1'b1;
	parameter [0:0] DESC_MON_ENABLE_DEBUG_LOGIC = 1'b0;
	parameter [0:0] DATA_MON_ENABLE_ERROR_LOGIC = 1'b0;
	parameter [0:0] DATA_MON_ENABLE_TIMEOUT_LOGIC = 1'b0;
	parameter [0:0] DATA_MON_ENABLE_COMPL_LOGIC = 1'b0;
	parameter [0:0] DATA_MON_ENABLE_THRESHOLD_LOGIC = 1'b0;
	parameter [0:0] DATA_MON_ENABLE_PERF_LOGIC = 1'b1;
	parameter [0:0] DATA_MON_ENABLE_DEBUG_LOGIC = 1'b0;
	parameter signed [31:0] N_ADDR_RANGES = 0;
	parameter [(N_ADDR_RANGES > 0 ? N_ADDR_RANGES : 1) - 1:0] MON_ADDR_RANGE_IS_ERROR = 1'sb0;
	parameter signed [31:0] NC = NUM_CHANNELS;
	parameter signed [31:0] AW = ADDR_WIDTH;
	parameter signed [31:0] DW = DATA_WIDTH;
	parameter signed [31:0] IW = AXI_ID_WIDTH;
	parameter signed [31:0] UW = (NUM_CHANNELS > 1 ? $clog2(NUM_CHANNELS) : 1);
	input wire clk;
	input wire rst_n;
	input wire cam_clear;
	input wire [NC - 1:0] apb_valid;
	output wire [NC - 1:0] apb_ready;
	input wire [(NC * AW) - 1:0] apb_addr;
	input wire [NC - 1:0] cfg_channel_enable;
	input wire [NC - 1:0] cfg_channel_reset;
	input wire cfg_sched_enable;
	input wire [31:0] cfg_sched_timeout_cycles;
	input wire [7:0] cfg_sched_timeout_limit;
	input wire cfg_sched_timeout_enable;
	input wire cfg_sched_err_enable;
	input wire cfg_sched_compl_enable;
	input wire cfg_sched_perf_enable;
	input wire cfg_desceng_enable;
	input wire cfg_desceng_prefetch;
	input wire cfg_rd_prefetch_enable;
	input wire [3:0] cfg_desceng_fifo_thresh;
	input wire [AW - 1:0] cfg_desceng_addr0_base;
	input wire [AW - 1:0] cfg_desceng_addr0_limit;
	input wire [AW - 1:0] cfg_desceng_addr1_base;
	input wire [AW - 1:0] cfg_desceng_addr1_limit;
	input wire cfg_desc_mon_enable;
	input wire cfg_desc_mon_err_enable;
	input wire cfg_desc_mon_perf_enable;
	input wire cfg_desc_mon_compl_enable;
	input wire cfg_desc_mon_thresh_enable;
	input wire cfg_desc_mon_timeout_enable;
	input wire [31:0] cfg_desc_mon_timeout_cycles;
	input wire [31:0] cfg_desc_mon_latency_thresh;
	input wire [15:0] cfg_desc_mon_pkt_mask;
	input wire [15:0] cfg_desc_mon_err_select;
	input wire [15:0] cfg_desc_mon_err_mask;
	input wire [15:0] cfg_desc_mon_timeout_mask;
	input wire [15:0] cfg_desc_mon_compl_mask;
	input wire [15:0] cfg_desc_mon_thresh_mask;
	input wire [15:0] cfg_desc_mon_perf_mask;
	input wire [15:0] cfg_desc_mon_addr_mask;
	input wire [15:0] cfg_desc_mon_debug_mask;
	input wire cfg_desc_mon_perf_run;
	input wire cfg_rdeng_mon_enable;
	input wire cfg_rdeng_mon_err_enable;
	input wire cfg_rdeng_mon_perf_enable;
	input wire cfg_rdeng_mon_compl_enable;
	input wire cfg_rdeng_mon_thresh_enable;
	input wire cfg_rdeng_mon_timeout_enable;
	input wire [31:0] cfg_rdeng_mon_timeout_cycles;
	input wire [31:0] cfg_rdeng_mon_latency_thresh;
	input wire [15:0] cfg_rdeng_mon_pkt_mask;
	input wire [15:0] cfg_rdeng_mon_err_select;
	input wire [15:0] cfg_rdeng_mon_err_mask;
	input wire [15:0] cfg_rdeng_mon_timeout_mask;
	input wire [15:0] cfg_rdeng_mon_compl_mask;
	input wire [15:0] cfg_rdeng_mon_thresh_mask;
	input wire [15:0] cfg_rdeng_mon_perf_mask;
	input wire [15:0] cfg_rdeng_mon_addr_mask;
	input wire [15:0] cfg_rdeng_mon_debug_mask;
	input wire cfg_wreng_mon_enable;
	input wire cfg_wreng_mon_err_enable;
	input wire cfg_wreng_mon_perf_enable;
	input wire cfg_wreng_mon_compl_enable;
	input wire cfg_wreng_mon_thresh_enable;
	input wire cfg_wreng_mon_timeout_enable;
	input wire [31:0] cfg_wreng_mon_timeout_cycles;
	input wire [31:0] cfg_wreng_mon_latency_thresh;
	input wire [15:0] cfg_wreng_mon_pkt_mask;
	input wire [15:0] cfg_wreng_mon_err_select;
	input wire [15:0] cfg_wreng_mon_err_mask;
	input wire [15:0] cfg_wreng_mon_timeout_mask;
	input wire [15:0] cfg_wreng_mon_compl_mask;
	input wire [15:0] cfg_wreng_mon_thresh_mask;
	input wire [15:0] cfg_wreng_mon_perf_mask;
	input wire [15:0] cfg_wreng_mon_addr_mask;
	input wire [15:0] cfg_wreng_mon_debug_mask;
	input wire cfg_rdeng_mon_perf_run;
	input wire cfg_wreng_mon_perf_run;
	input wire [127:0] cfg_rdeng_mon_addr_range_low;
	input wire [127:0] cfg_rdeng_mon_addr_range_high;
	input wire [3:0] cfg_rdeng_mon_addr_range_en;
	input wire cfg_rdeng_mon_addr_check_en;
	input wire cfg_rdeng_mon_addr_match_en;
	input wire cfg_rdeng_mon_addr_miss_en;
	input wire [127:0] cfg_wreng_mon_addr_range_low;
	input wire [127:0] cfg_wreng_mon_addr_range_high;
	input wire [3:0] cfg_wreng_mon_addr_range_en;
	input wire cfg_wreng_mon_addr_check_en;
	input wire cfg_wreng_mon_addr_match_en;
	input wire cfg_wreng_mon_addr_miss_en;
	input wire [CHAN_WIDTH - 1:0] cfg_perf_ch_sel;
	input wire cfg_perf_hist_bus;
	input wire cfg_perf_hist_metric;
	input wire [3:0] cfg_perf_hist_bin;
	output wire [31:0] perf_hist_data;
	output wire [31:0] perf_hist_total;
	input wire [7:0] cfg_axi_rd_xfer_beats;
	input wire [7:0] cfg_axi_wr_xfer_beats;
	input wire cfg_perf_enable;
	input wire cfg_perf_mode;
	input wire cfg_perf_clear;
	output wire system_idle;
	output wire [NC - 1:0] descriptor_engine_idle;
	output wire [NC - 1:0] scheduler_idle;
	output wire [(NC * 7) - 1:0] scheduler_state;
	output wire [NC - 1:0] sched_error;
	output wire [NC - 1:0] axi_rd_all_complete;
	output wire [NC - 1:0] axi_wr_all_complete;
	output wire perf_fifo_empty;
	output wire perf_fifo_full;
	output wire [15:0] perf_fifo_count;
	input wire perf_fifo_rd;
	output wire [31:0] perf_fifo_data_low;
	output wire [31:0] perf_fifo_data_high;
	input wire [(NUM_CHANNELS > 8 ? 4 : 3) - 1:0] cfg_obs_ch_sel;
	input wire [1:0] cfg_obs_cat_sel;
	output reg [31:0] obs_flags;
	output reg [31:0] obs_data0;
	output reg [31:0] obs_data1;
	output wire [IW - 1:0] m_axi_desc_arid;
	output wire [AW - 1:0] m_axi_desc_araddr;
	output wire [7:0] m_axi_desc_arlen;
	output wire [2:0] m_axi_desc_arsize;
	output wire [1:0] m_axi_desc_arburst;
	output wire m_axi_desc_arlock;
	output wire [3:0] m_axi_desc_arcache;
	output wire [2:0] m_axi_desc_arprot;
	output wire [3:0] m_axi_desc_arqos;
	output wire [3:0] m_axi_desc_arregion;
	output wire [UW - 1:0] m_axi_desc_aruser;
	output wire m_axi_desc_arvalid;
	input wire m_axi_desc_arready;
	input wire [IW - 1:0] m_axi_desc_rid;
	input wire [255:0] m_axi_desc_rdata;
	input wire [1:0] m_axi_desc_rresp;
	input wire m_axi_desc_rlast;
	input wire [UW - 1:0] m_axi_desc_ruser;
	input wire m_axi_desc_rvalid;
	output wire m_axi_desc_rready;
	output wire [IW - 1:0] m_axi_rd_arid;
	output wire [AW - 1:0] m_axi_rd_araddr;
	output wire [7:0] m_axi_rd_arlen;
	output wire [2:0] m_axi_rd_arsize;
	output wire [1:0] m_axi_rd_arburst;
	output wire m_axi_rd_arlock;
	output wire [3:0] m_axi_rd_arcache;
	output wire [2:0] m_axi_rd_arprot;
	output wire [3:0] m_axi_rd_arqos;
	output wire [3:0] m_axi_rd_arregion;
	output wire [UW - 1:0] m_axi_rd_aruser;
	output wire m_axi_rd_arvalid;
	input wire m_axi_rd_arready;
	input wire [IW - 1:0] m_axi_rd_rid;
	input wire [DW - 1:0] m_axi_rd_rdata;
	input wire [1:0] m_axi_rd_rresp;
	input wire m_axi_rd_rlast;
	input wire [UW - 1:0] m_axi_rd_ruser;
	input wire m_axi_rd_rvalid;
	output wire m_axi_rd_rready;
	output wire [IW - 1:0] m_axi_wr_awid;
	output wire [AW - 1:0] m_axi_wr_awaddr;
	output wire [7:0] m_axi_wr_awlen;
	output wire [2:0] m_axi_wr_awsize;
	output wire [1:0] m_axi_wr_awburst;
	output wire m_axi_wr_awlock;
	output wire [3:0] m_axi_wr_awcache;
	output wire [2:0] m_axi_wr_awprot;
	output wire [3:0] m_axi_wr_awqos;
	output wire [3:0] m_axi_wr_awregion;
	output wire [UW - 1:0] m_axi_wr_awuser;
	output wire m_axi_wr_awvalid;
	input wire m_axi_wr_awready;
	output wire [DW - 1:0] m_axi_wr_wdata;
	output wire [(DW / 8) - 1:0] m_axi_wr_wstrb;
	output wire m_axi_wr_wlast;
	output wire [UW - 1:0] m_axi_wr_wuser;
	output wire m_axi_wr_wvalid;
	input wire m_axi_wr_wready;
	input wire [IW - 1:0] m_axi_wr_bid;
	input wire [1:0] m_axi_wr_bresp;
	input wire [UW - 1:0] m_axi_wr_buser;
	input wire m_axi_wr_bvalid;
	output wire m_axi_wr_bready;
	output wire cfg_sts_desc_mon_busy;
	output wire [7:0] cfg_sts_desc_mon_active_txns;
	output wire [15:0] cfg_sts_desc_mon_error_count;
	output wire [31:0] cfg_sts_desc_mon_txn_count;
	output wire cfg_sts_desc_mon_conflict_error;
	output wire perf_window_active;
	output wire [31:0] perf_window_cycles;
	output wire [31:0] perf_prod_cycles;
	output wire [31:0] perf_bp_cycles;
	output wire [31:0] perf_starv_cycles;
	output wire [31:0] perf_idle_cycles;
	output wire [31:0] perf_beat_count;
	output wire [63:0] perf_byte_count;
	output wire [31:0] perf_burst_count;
	output wire cfg_sts_rdeng_skid_busy;
	output wire [7:0] cfg_sts_rdeng_mon_active_txns;
	output wire [15:0] cfg_sts_rdeng_mon_error_count;
	output wire [31:0] cfg_sts_rdeng_mon_txn_count;
	output wire cfg_sts_rdeng_mon_conflict_error;
	output wire rdmon_perf_window_active;
	output wire [31:0] rdmon_perf_window_cycles;
	output wire [31:0] rdmon_perf_prod_cycles;
	output wire [31:0] rdmon_perf_bp_cycles;
	output wire [31:0] rdmon_perf_starv_cycles;
	output wire [31:0] rdmon_perf_idle_cycles;
	output wire [31:0] rdmon_perf_beat_count;
	output wire [63:0] rdmon_perf_byte_count;
	output wire [31:0] rdmon_perf_burst_count;
	output wire cfg_sts_wreng_skid_busy;
	output wire [7:0] cfg_sts_wreng_mon_active_txns;
	output wire [15:0] cfg_sts_wreng_mon_error_count;
	output wire [31:0] cfg_sts_wreng_mon_txn_count;
	output wire cfg_sts_wreng_mon_conflict_error;
	output wire wrmon_perf_window_active;
	output wire [31:0] wrmon_perf_window_cycles;
	output wire [31:0] wrmon_perf_prod_cycles;
	output wire [31:0] wrmon_perf_bp_cycles;
	output wire [31:0] wrmon_perf_starv_cycles;
	output wire [31:0] wrmon_perf_idle_cycles;
	output wire [31:0] wrmon_perf_beat_count;
	output wire [63:0] wrmon_perf_byte_count;
	output wire [31:0] wrmon_perf_burst_count;
	output reg [15:0] rdmon_ch_prod_cycles;
	output reg [15:0] rdmon_ch_bp_cycles;
	output reg [15:0] rdmon_ch_starv_cycles;
	output reg [15:0] rdmon_ch_idle_cycles;
	output wire [(NC * 4) - 1:0] rdmon_ch_overflow;
	output reg [15:0] wrmon_ch_prod_cycles;
	output reg [15:0] wrmon_ch_bp_cycles;
	output reg [15:0] wrmon_ch_starv_cycles;
	output reg [15:0] wrmon_ch_idle_cycles;
	output wire [(NC * 4) - 1:0] wrmon_ch_overflow;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	output wire mon_valid;
	input wire mon_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] mon_packet;
	output wire [63:0] mon_timestamp;
	wire [IW - 1:0] fub_rd_axi_arid;
	wire [AW - 1:0] fub_rd_axi_araddr;
	wire [7:0] fub_rd_axi_arlen;
	wire [2:0] fub_rd_axi_arsize;
	wire [1:0] fub_rd_axi_arburst;
	wire fub_rd_axi_arlock;
	wire [3:0] fub_rd_axi_arcache;
	wire [2:0] fub_rd_axi_arprot;
	wire [3:0] fub_rd_axi_arqos;
	wire [3:0] fub_rd_axi_arregion;
	wire [UW - 1:0] fub_rd_axi_aruser;
	wire fub_rd_axi_arvalid;
	wire fub_rd_axi_arready;
	wire [IW - 1:0] fub_rd_axi_rid;
	wire [DW - 1:0] fub_rd_axi_rdata;
	wire [1:0] fub_rd_axi_rresp;
	wire fub_rd_axi_rlast;
	wire [UW - 1:0] fub_rd_axi_ruser;
	wire fub_rd_axi_rvalid;
	wire fub_rd_axi_rready;
	wire [IW - 1:0] fub_wr_axi_awid;
	wire [AW - 1:0] fub_wr_axi_awaddr;
	wire [7:0] fub_wr_axi_awlen;
	wire [2:0] fub_wr_axi_awsize;
	wire [1:0] fub_wr_axi_awburst;
	wire fub_wr_axi_awlock;
	wire [3:0] fub_wr_axi_awcache;
	wire [2:0] fub_wr_axi_awprot;
	wire [3:0] fub_wr_axi_awqos;
	wire [3:0] fub_wr_axi_awregion;
	wire [UW - 1:0] fub_wr_axi_awuser;
	wire fub_wr_axi_awvalid;
	wire fub_wr_axi_awready;
	wire [DW - 1:0] fub_wr_axi_wdata;
	wire [(DW / 8) - 1:0] fub_wr_axi_wstrb;
	wire fub_wr_axi_wlast;
	wire [UW - 1:0] fub_wr_axi_wuser;
	wire fub_wr_axi_wvalid;
	wire fub_wr_axi_wready;
	wire [IW - 1:0] fub_wr_axi_bid;
	wire [1:0] fub_wr_axi_bresp;
	wire [UW - 1:0] fub_wr_axi_buser;
	wire fub_wr_axi_bvalid;
	wire fub_wr_axi_bready;
	wire [CHAN_WIDTH - 1:0] wr_active_channel_id;
	wire wr_active_channel_valid;
	wire [NC - 1:0] sched_rd_valid;
	wire [(NC * AW) - 1:0] sched_rd_addr;
	wire [(NC * 32) - 1:0] sched_rd_beats;
	wire [NC - 1:0] sched_wr_valid;
	wire [NC - 1:0] sched_wr_ready;
	wire [(NC * AW) - 1:0] sched_wr_addr;
	wire [(NC * 32) - 1:0] sched_wr_beats;
	wire [NC - 1:0] sched_rd_done_strobe;
	wire [(NC * 32) - 1:0] sched_rd_beats_done;
	wire [NC - 1:0] sched_wr_done_strobe;
	wire [(NC * 32) - 1:0] sched_wr_beats_done;
	wire [NC - 1:0] sched_wr_commit_strobe;
	wire [(NC * 32) - 1:0] sched_wr_commit_beats;
	wire [NC - 1:0] sched_rd_error;
	wire [NC - 1:0] dbg_sched_desc_error;
	wire [NC - 1:0] dbg_sched_rd_sticky;
	wire [NC - 1:0] dbg_sched_wr_sticky;
	wire [NC - 1:0] dbg_sched_timeout;
	wire [NC - 1:0] sched_wr_error;
	wire axi_rd_alloc_req;
	wire [7:0] axi_rd_alloc_size;
	wire [IW - 1:0] axi_rd_alloc_id;
	wire [(($clog2(FIFO_DEPTH) + 0) >= 0 ? (NC * ($clog2(FIFO_DEPTH) + 1)) - 1 : (NC * (1 - ($clog2(FIFO_DEPTH) + 0))) + ($clog2(FIFO_DEPTH) - 1)):(($clog2(FIFO_DEPTH) + 0) >= 0 ? 0 : $clog2(FIFO_DEPTH) + 0)] axi_rd_space_free;
	wire axi_rd_sram_valid;
	wire axi_rd_sram_ready;
	wire [IW - 1:0] axi_rd_sram_id;
	wire [DW - 1:0] axi_rd_sram_data;
	wire [NC - 1:0] axi_wr_drain_req;
	wire [(NC * 8) - 1:0] axi_wr_drain_size;
	wire [(($clog2(FIFO_DEPTH) + 0) >= 0 ? (NC * ($clog2(FIFO_DEPTH) + 1)) - 1 : (NC * (1 - ($clog2(FIFO_DEPTH) + 0))) + ($clog2(FIFO_DEPTH) - 1)):(($clog2(FIFO_DEPTH) + 0) >= 0 ? 0 : $clog2(FIFO_DEPTH) + 0)] axi_wr_drain_data_avail;
	wire [NC - 1:0] axi_wr_sram_valid;
	wire [NC - 1:0] axi_wr_sram_valid_comb;
	wire axi_wr_sram_drain;
	wire [CHAN_WIDTH - 1:0] axi_wr_sram_id;
	wire [DW - 1:0] axi_wr_sram_data;
	wire schedgrp_mon_valid;
	wire schedgrp_mon_ready;
	wire [127:0] schedgrp_mon_packet;
	wire [63:0] schedgrp_mon_timestamp;
	wire rdmon_mon_valid;
	wire rdmon_mon_ready;
	wire [127:0] rdmon_mon_packet;
	wire [63:0] rdmon_mon_timestamp;
	wire wrmon_mon_valid;
	wire wrmon_mon_ready;
	wire [127:0] wrmon_mon_packet;
	wire [63:0] wrmon_mon_timestamp;
	wire int_cfg_desc_mon_enable;
	wire int_cfg_desc_mon_err_enable;
	wire int_cfg_desc_mon_perf_enable;
	wire int_cfg_desc_mon_compl_enable;
	wire int_cfg_desc_mon_thresh_enable;
	wire int_cfg_desc_mon_timeout_enable;
	wire [31:0] int_cfg_desc_mon_timeout_cycles;
	wire [31:0] int_cfg_desc_mon_latency_thresh;
	wire [15:0] int_cfg_desc_mon_pkt_mask;
	wire [15:0] int_cfg_desc_mon_err_select;
	wire [15:0] int_cfg_desc_mon_err_mask;
	wire [15:0] int_cfg_desc_mon_timeout_mask;
	wire [15:0] int_cfg_desc_mon_compl_mask;
	wire [15:0] int_cfg_desc_mon_thresh_mask;
	wire [15:0] int_cfg_desc_mon_perf_mask;
	wire [15:0] int_cfg_desc_mon_addr_mask;
	wire [15:0] int_cfg_desc_mon_debug_mask;
	wire int_cfg_desc_mon_perf_run;
	wire int_cfg_rdeng_mon_enable;
	wire int_cfg_rdeng_mon_err_enable;
	wire int_cfg_rdeng_mon_perf_enable;
	wire int_cfg_rdeng_mon_compl_enable;
	wire int_cfg_rdeng_mon_thresh_enable;
	wire int_cfg_rdeng_mon_timeout_enable;
	wire [31:0] int_cfg_rdeng_mon_timeout_cycles;
	wire [31:0] int_cfg_rdeng_mon_latency_thresh;
	wire [15:0] int_cfg_rdeng_mon_pkt_mask;
	wire [15:0] int_cfg_rdeng_mon_err_select;
	wire [15:0] int_cfg_rdeng_mon_err_mask;
	wire [15:0] int_cfg_rdeng_mon_timeout_mask;
	wire [15:0] int_cfg_rdeng_mon_compl_mask;
	wire [15:0] int_cfg_rdeng_mon_thresh_mask;
	wire [15:0] int_cfg_rdeng_mon_perf_mask;
	wire [15:0] int_cfg_rdeng_mon_addr_mask;
	wire [15:0] int_cfg_rdeng_mon_debug_mask;
	wire int_cfg_rdeng_mon_perf_run;
	wire int_cfg_wreng_mon_enable;
	wire int_cfg_wreng_mon_err_enable;
	wire int_cfg_wreng_mon_perf_enable;
	wire int_cfg_wreng_mon_compl_enable;
	wire int_cfg_wreng_mon_thresh_enable;
	wire int_cfg_wreng_mon_timeout_enable;
	wire [31:0] int_cfg_wreng_mon_timeout_cycles;
	wire [31:0] int_cfg_wreng_mon_latency_thresh;
	wire [15:0] int_cfg_wreng_mon_pkt_mask;
	wire [15:0] int_cfg_wreng_mon_err_select;
	wire [15:0] int_cfg_wreng_mon_err_mask;
	wire [15:0] int_cfg_wreng_mon_timeout_mask;
	wire [15:0] int_cfg_wreng_mon_compl_mask;
	wire [15:0] int_cfg_wreng_mon_thresh_mask;
	wire [15:0] int_cfg_wreng_mon_perf_mask;
	wire [15:0] int_cfg_wreng_mon_addr_mask;
	wire [15:0] int_cfg_wreng_mon_debug_mask;
	wire int_cfg_wreng_mon_perf_run;
	generate
		if (USE_AXI_MONITORS == 1) begin : g_monitors_enabled
			assign int_cfg_desc_mon_enable = cfg_desc_mon_enable;
			assign int_cfg_desc_mon_err_enable = cfg_desc_mon_err_enable;
			assign int_cfg_desc_mon_perf_enable = cfg_desc_mon_perf_enable;
			assign int_cfg_desc_mon_compl_enable = cfg_desc_mon_compl_enable;
			assign int_cfg_desc_mon_thresh_enable = cfg_desc_mon_thresh_enable;
			assign int_cfg_desc_mon_timeout_enable = cfg_desc_mon_timeout_enable;
			assign int_cfg_desc_mon_timeout_cycles = cfg_desc_mon_timeout_cycles;
			assign int_cfg_desc_mon_latency_thresh = cfg_desc_mon_latency_thresh;
			assign int_cfg_desc_mon_pkt_mask = cfg_desc_mon_pkt_mask;
			assign int_cfg_desc_mon_err_select = cfg_desc_mon_err_select;
			assign int_cfg_desc_mon_err_mask = cfg_desc_mon_err_mask;
			assign int_cfg_desc_mon_timeout_mask = cfg_desc_mon_timeout_mask;
			assign int_cfg_desc_mon_compl_mask = cfg_desc_mon_compl_mask;
			assign int_cfg_desc_mon_thresh_mask = cfg_desc_mon_thresh_mask;
			assign int_cfg_desc_mon_perf_mask = cfg_desc_mon_perf_mask;
			assign int_cfg_desc_mon_addr_mask = cfg_desc_mon_addr_mask;
			assign int_cfg_desc_mon_debug_mask = cfg_desc_mon_debug_mask;
			assign int_cfg_desc_mon_perf_run = cfg_desc_mon_perf_run;
			assign int_cfg_rdeng_mon_enable = cfg_rdeng_mon_enable;
			assign int_cfg_rdeng_mon_err_enable = cfg_rdeng_mon_err_enable;
			assign int_cfg_rdeng_mon_perf_enable = cfg_rdeng_mon_perf_enable;
			assign int_cfg_rdeng_mon_compl_enable = cfg_rdeng_mon_compl_enable;
			assign int_cfg_rdeng_mon_thresh_enable = cfg_rdeng_mon_thresh_enable;
			assign int_cfg_rdeng_mon_timeout_enable = cfg_rdeng_mon_timeout_enable;
			assign int_cfg_rdeng_mon_timeout_cycles = cfg_rdeng_mon_timeout_cycles;
			assign int_cfg_rdeng_mon_latency_thresh = cfg_rdeng_mon_latency_thresh;
			assign int_cfg_rdeng_mon_pkt_mask = cfg_rdeng_mon_pkt_mask;
			assign int_cfg_rdeng_mon_err_select = cfg_rdeng_mon_err_select;
			assign int_cfg_rdeng_mon_err_mask = cfg_rdeng_mon_err_mask;
			assign int_cfg_rdeng_mon_timeout_mask = cfg_rdeng_mon_timeout_mask;
			assign int_cfg_rdeng_mon_compl_mask = cfg_rdeng_mon_compl_mask;
			assign int_cfg_rdeng_mon_thresh_mask = cfg_rdeng_mon_thresh_mask;
			assign int_cfg_rdeng_mon_perf_mask = cfg_rdeng_mon_perf_mask;
			assign int_cfg_rdeng_mon_addr_mask = cfg_rdeng_mon_addr_mask;
			assign int_cfg_rdeng_mon_debug_mask = cfg_rdeng_mon_debug_mask;
			assign int_cfg_rdeng_mon_perf_run = cfg_rdeng_mon_perf_run;
			assign int_cfg_wreng_mon_enable = cfg_wreng_mon_enable;
			assign int_cfg_wreng_mon_err_enable = cfg_wreng_mon_err_enable;
			assign int_cfg_wreng_mon_perf_enable = cfg_wreng_mon_perf_enable;
			assign int_cfg_wreng_mon_compl_enable = cfg_wreng_mon_compl_enable;
			assign int_cfg_wreng_mon_thresh_enable = cfg_wreng_mon_thresh_enable;
			assign int_cfg_wreng_mon_timeout_enable = cfg_wreng_mon_timeout_enable;
			assign int_cfg_wreng_mon_timeout_cycles = cfg_wreng_mon_timeout_cycles;
			assign int_cfg_wreng_mon_latency_thresh = cfg_wreng_mon_latency_thresh;
			assign int_cfg_wreng_mon_pkt_mask = cfg_wreng_mon_pkt_mask;
			assign int_cfg_wreng_mon_err_select = cfg_wreng_mon_err_select;
			assign int_cfg_wreng_mon_err_mask = cfg_wreng_mon_err_mask;
			assign int_cfg_wreng_mon_timeout_mask = cfg_wreng_mon_timeout_mask;
			assign int_cfg_wreng_mon_compl_mask = cfg_wreng_mon_compl_mask;
			assign int_cfg_wreng_mon_thresh_mask = cfg_wreng_mon_thresh_mask;
			assign int_cfg_wreng_mon_perf_mask = cfg_wreng_mon_perf_mask;
			assign int_cfg_wreng_mon_addr_mask = cfg_wreng_mon_addr_mask;
			assign int_cfg_wreng_mon_debug_mask = cfg_wreng_mon_debug_mask;
			assign int_cfg_wreng_mon_perf_run = cfg_wreng_mon_perf_run;
		end
		else begin : g_monitors_disabled
			assign int_cfg_desc_mon_enable = 1'b0;
			assign int_cfg_desc_mon_err_enable = 1'b0;
			assign int_cfg_desc_mon_perf_enable = 1'b0;
			assign int_cfg_desc_mon_compl_enable = 1'b0;
			assign int_cfg_desc_mon_thresh_enable = 1'b0;
			assign int_cfg_desc_mon_timeout_enable = 1'b0;
			assign int_cfg_desc_mon_timeout_cycles = 32'h00000000;
			assign int_cfg_desc_mon_latency_thresh = 32'h00000000;
			assign int_cfg_desc_mon_pkt_mask = 16'h0000;
			assign int_cfg_desc_mon_err_select = 16'h0000;
			assign int_cfg_desc_mon_err_mask = 16'h0000;
			assign int_cfg_desc_mon_timeout_mask = 16'h0000;
			assign int_cfg_desc_mon_compl_mask = 16'h0000;
			assign int_cfg_desc_mon_thresh_mask = 16'h0000;
			assign int_cfg_desc_mon_perf_mask = 16'h0000;
			assign int_cfg_desc_mon_addr_mask = 16'h0000;
			assign int_cfg_desc_mon_debug_mask = 16'h0000;
			assign int_cfg_desc_mon_perf_run = cfg_desc_mon_perf_run;
			assign int_cfg_rdeng_mon_enable = 1'b0;
			assign int_cfg_rdeng_mon_err_enable = 1'b0;
			assign int_cfg_rdeng_mon_perf_enable = 1'b0;
			assign int_cfg_rdeng_mon_compl_enable = 1'b0;
			assign int_cfg_rdeng_mon_thresh_enable = 1'b0;
			assign int_cfg_rdeng_mon_timeout_enable = 1'b0;
			assign int_cfg_rdeng_mon_timeout_cycles = 32'h00000000;
			assign int_cfg_rdeng_mon_latency_thresh = 32'h00000000;
			assign int_cfg_rdeng_mon_pkt_mask = 16'h0000;
			assign int_cfg_rdeng_mon_err_select = 16'h0000;
			assign int_cfg_rdeng_mon_err_mask = 16'h0000;
			assign int_cfg_rdeng_mon_timeout_mask = 16'h0000;
			assign int_cfg_rdeng_mon_compl_mask = 16'h0000;
			assign int_cfg_rdeng_mon_thresh_mask = 16'h0000;
			assign int_cfg_rdeng_mon_perf_mask = 16'h0000;
			assign int_cfg_rdeng_mon_addr_mask = 16'h0000;
			assign int_cfg_rdeng_mon_debug_mask = 16'h0000;
			assign int_cfg_rdeng_mon_perf_run = cfg_rdeng_mon_perf_run;
			assign int_cfg_wreng_mon_enable = 1'b0;
			assign int_cfg_wreng_mon_err_enable = 1'b0;
			assign int_cfg_wreng_mon_perf_enable = 1'b0;
			assign int_cfg_wreng_mon_compl_enable = 1'b0;
			assign int_cfg_wreng_mon_thresh_enable = 1'b0;
			assign int_cfg_wreng_mon_timeout_enable = 1'b0;
			assign int_cfg_wreng_mon_timeout_cycles = 32'h00000000;
			assign int_cfg_wreng_mon_latency_thresh = 32'h00000000;
			assign int_cfg_wreng_mon_pkt_mask = 16'h0000;
			assign int_cfg_wreng_mon_err_select = 16'h0000;
			assign int_cfg_wreng_mon_err_mask = 16'h0000;
			assign int_cfg_wreng_mon_timeout_mask = 16'h0000;
			assign int_cfg_wreng_mon_compl_mask = 16'h0000;
			assign int_cfg_wreng_mon_thresh_mask = 16'h0000;
			assign int_cfg_wreng_mon_perf_mask = 16'h0000;
			assign int_cfg_wreng_mon_addr_mask = 16'h0000;
			assign int_cfg_wreng_mon_debug_mask = 16'h0000;
			assign int_cfg_wreng_mon_perf_run = cfg_wreng_mon_perf_run;
		end
	endgenerate
	scheduler_group_array #(
		.GEN_MON(GEN_MON),
		.USE_AXI_MONITORS(USE_AXI_MONITORS),
		.SHARED_ENGINES(SHARED_ENGINES),
		.NUM_CHANNELS(NC),
		.CHAN_WIDTH(CHAN_WIDTH),
		.ADDR_WIDTH(AW),
		.DATA_WIDTH(DW),
		.USE_ROW_COL_MAJOR_ADDRESSING(USE_ROW_COL_MAJOR_ADDRESSING),
		.AXI_ID_WIDTH(IW),
		.DESC_MON_BASE_AGENT_ID(DESC_MON_BASE_AGENT_ID),
		.SCHED_MON_BASE_AGENT_ID(SCHED_MON_BASE_AGENT_ID),
		.DESC_AXI_MON_AGENT_ID(DESC_AXI_MON_AGENT_ID),
		.MON_UNIT_ID(MON_UNIT_ID),
		.DESC_MON_ENABLE_ERROR_LOGIC(DESC_MON_ENABLE_ERROR_LOGIC),
		.DESC_MON_ENABLE_TIMEOUT_LOGIC(DESC_MON_ENABLE_TIMEOUT_LOGIC),
		.DESC_MON_ENABLE_COMPL_LOGIC(DESC_MON_ENABLE_COMPL_LOGIC),
		.DESC_MON_ENABLE_THRESHOLD_LOGIC(DESC_MON_ENABLE_THRESHOLD_LOGIC),
		.DESC_MON_ENABLE_PERF_LOGIC(DESC_MON_ENABLE_PERF_LOGIC),
		.DESC_MON_ENABLE_DEBUG_LOGIC(DESC_MON_ENABLE_DEBUG_LOGIC)
	) u_scheduler_group_array(
		.clk(clk),
		.rst_n(rst_n),
		.cam_clear(cam_clear),
		.apb_valid(apb_valid),
		.apb_ready(apb_ready),
		.apb_addr(apb_addr),
		.cfg_channel_enable(cfg_channel_enable),
		.cfg_channel_reset(cfg_channel_reset),
		.cfg_sched_enable(cfg_sched_enable),
		.cfg_sched_timeout_cycles(cfg_sched_timeout_cycles),
		.cfg_sched_timeout_limit(cfg_sched_timeout_limit),
		.cfg_sched_timeout_enable(cfg_sched_timeout_enable),
		.cfg_sched_err_enable(cfg_sched_err_enable),
		.cfg_sched_compl_enable(cfg_sched_compl_enable),
		.cfg_sched_perf_enable(cfg_sched_perf_enable),
		.cfg_desceng_enable(cfg_desceng_enable),
		.cfg_desceng_prefetch(cfg_desceng_prefetch),
		.cfg_rd_prefetch_enable(cfg_rd_prefetch_enable),
		.cfg_desceng_fifo_thresh(cfg_desceng_fifo_thresh),
		.cfg_desceng_addr0_base(cfg_desceng_addr0_base),
		.cfg_desceng_addr0_limit(cfg_desceng_addr0_limit),
		.cfg_desceng_addr1_base(cfg_desceng_addr1_base),
		.cfg_desceng_addr1_limit(cfg_desceng_addr1_limit),
		.cfg_desc_mon_enable(int_cfg_desc_mon_enable),
		.cfg_desc_mon_err_enable(int_cfg_desc_mon_err_enable),
		.cfg_desc_mon_perf_enable(int_cfg_desc_mon_perf_enable),
		.cfg_desc_mon_compl_enable(int_cfg_desc_mon_compl_enable),
		.cfg_desc_mon_thresh_enable(int_cfg_desc_mon_thresh_enable),
		.cfg_desc_mon_timeout_enable(int_cfg_desc_mon_timeout_enable),
		.cfg_desc_mon_timeout_cycles(int_cfg_desc_mon_timeout_cycles),
		.cfg_desc_mon_latency_thresh(int_cfg_desc_mon_latency_thresh),
		.cfg_desc_mon_pkt_mask(int_cfg_desc_mon_pkt_mask),
		.cfg_desc_mon_err_select(int_cfg_desc_mon_err_select),
		.cfg_desc_mon_err_mask(int_cfg_desc_mon_err_mask),
		.cfg_desc_mon_timeout_mask(int_cfg_desc_mon_timeout_mask),
		.cfg_desc_mon_compl_mask(int_cfg_desc_mon_compl_mask),
		.cfg_desc_mon_thresh_mask(int_cfg_desc_mon_thresh_mask),
		.cfg_desc_mon_perf_mask(int_cfg_desc_mon_perf_mask),
		.cfg_desc_mon_addr_mask(int_cfg_desc_mon_addr_mask),
		.cfg_desc_mon_debug_mask(int_cfg_desc_mon_debug_mask),
		.cfg_desc_mon_perf_run(int_cfg_desc_mon_perf_run),
		.descriptor_engine_idle(descriptor_engine_idle),
		.scheduler_idle(scheduler_idle),
		.scheduler_state(scheduler_state),
		.sched_error(sched_error),
		.dbg_descriptor_error(dbg_sched_desc_error),
		.dbg_read_error_sticky(dbg_sched_rd_sticky),
		.dbg_write_error_sticky(dbg_sched_wr_sticky),
		.dbg_timeout_expired(dbg_sched_timeout),
		.cfg_sts_desc_mon_busy(cfg_sts_desc_mon_busy),
		.cfg_sts_desc_mon_active_txns(cfg_sts_desc_mon_active_txns),
		.cfg_sts_desc_mon_error_count(cfg_sts_desc_mon_error_count),
		.cfg_sts_desc_mon_txn_count(cfg_sts_desc_mon_txn_count),
		.cfg_sts_desc_mon_conflict_error(cfg_sts_desc_mon_conflict_error),
		.perf_window_active(perf_window_active),
		.perf_window_cycles(perf_window_cycles),
		.perf_prod_cycles(perf_prod_cycles),
		.perf_bp_cycles(perf_bp_cycles),
		.perf_starv_cycles(perf_starv_cycles),
		.perf_idle_cycles(perf_idle_cycles),
		.perf_beat_count(perf_beat_count),
		.perf_byte_count(perf_byte_count),
		.perf_burst_count(perf_burst_count),
		.desc_axi_arvalid(m_axi_desc_arvalid),
		.desc_axi_arready(m_axi_desc_arready),
		.desc_axi_araddr(m_axi_desc_araddr),
		.desc_axi_arlen(m_axi_desc_arlen),
		.desc_axi_arsize(m_axi_desc_arsize),
		.desc_axi_arburst(m_axi_desc_arburst),
		.desc_axi_arid(m_axi_desc_arid),
		.desc_axi_arlock(m_axi_desc_arlock),
		.desc_axi_arcache(m_axi_desc_arcache),
		.desc_axi_arprot(m_axi_desc_arprot),
		.desc_axi_arqos(m_axi_desc_arqos),
		.desc_axi_arregion(m_axi_desc_arregion),
		.desc_axi_rvalid(m_axi_desc_rvalid),
		.desc_axi_rready(m_axi_desc_rready),
		.desc_axi_rdata(m_axi_desc_rdata),
		.desc_axi_rresp(m_axi_desc_rresp),
		.desc_axi_rlast(m_axi_desc_rlast),
		.desc_axi_rid(m_axi_desc_rid),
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
		.mon_valid(schedgrp_mon_valid),
		.mon_ready(schedgrp_mon_ready),
		.mon_packet(schedgrp_mon_packet),
		.mon_timestamp(schedgrp_mon_timestamp)
	);
	localparam signed [31:0] MON_CLIENTS = 3;
	wire [0:2] mon_arb_valid_in;
	wire [0:2] mon_arb_ready_in;
	wire [(MON_CLIENTS * ocelus_common_pkg_MONBUS_PKT_WIDTH) - 1:0] mon_arb_packet_in;
	wire [(MON_CLIENTS * ocelus_common_pkg_MONBUS_TS_WIDTH) - 1:0] mon_arb_ts_in;
	assign mon_arb_valid_in[0] = schedgrp_mon_valid;
	assign mon_arb_packet_in[256+:ocelus_common_pkg_MONBUS_PKT_WIDTH] = schedgrp_mon_packet;
	assign mon_arb_ts_in[128+:ocelus_common_pkg_MONBUS_TS_WIDTH] = schedgrp_mon_timestamp;
	assign schedgrp_mon_ready = mon_arb_ready_in[0];
	assign mon_arb_valid_in[1] = rdmon_mon_valid;
	assign mon_arb_packet_in[128+:ocelus_common_pkg_MONBUS_PKT_WIDTH] = rdmon_mon_packet;
	assign mon_arb_ts_in[64+:ocelus_common_pkg_MONBUS_TS_WIDTH] = rdmon_mon_timestamp;
	assign rdmon_mon_ready = mon_arb_ready_in[1];
	assign mon_arb_valid_in[2] = wrmon_mon_valid;
	assign mon_arb_packet_in[0+:ocelus_common_pkg_MONBUS_PKT_WIDTH] = wrmon_mon_packet;
	assign mon_arb_ts_in[0+:ocelus_common_pkg_MONBUS_TS_WIDTH] = wrmon_mon_timestamp;
	assign wrmon_mon_ready = mon_arb_ready_in[2];
	monbus_arbiter #(
		.CLIENTS(MON_CLIENTS),
		.INPUT_SKID_ENABLE(1),
		.OUTPUT_SKID_ENABLE(1),
		.INPUT_SKID_DEPTH(2),
		.OUTPUT_SKID_DEPTH(2)
	) u_mon_arbiter(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.block_arb(1'b0),
		.monbus_valid_in(mon_arb_valid_in),
		.monbus_ready_in(mon_arb_ready_in),
		.monbus_packet_in(mon_arb_packet_in),
		.monbus_timestamp_in(mon_arb_ts_in),
		.monbus_valid(mon_valid),
		.monbus_ready(mon_ready),
		.monbus_packet(mon_packet),
		.monbus_timestamp(mon_timestamp),
		.grant_valid(),
		.grant(),
		.grant_id(),
		.last_grant()
	);
	wire w_rd_data_beat = m_axi_rd_rvalid & m_axi_rd_rready;
	wire w_wr_data_beat = m_axi_wr_wvalid & m_axi_wr_wready;
	wire w_rd_outstanding = |(~axi_rd_all_complete & cfg_channel_enable);
	wire w_wr_outstanding = |(~axi_wr_all_complete & cfg_channel_enable);
	localparam [31:0] PERF_SETTLE = 16;
	wire w_perf_run_any;
	wire w_perf_dma_busy;
	reg r_perf_armed;
	reg r_perf_started;
	reg r_perf_win_active;
	wire w_perf_begin;
	reg [4:0] r_perf_settle;
	wire w_perf_close;
	wire w_perf_clear;
	assign w_perf_run_any = int_cfg_rdeng_mon_perf_run | int_cfg_wreng_mon_perf_run;
	assign w_perf_dma_busy = (((|(~scheduler_idle & cfg_channel_enable) | w_rd_outstanding) | w_wr_outstanding) | w_rd_data_beat) | w_wr_data_beat;
	assign w_perf_begin = ((w_perf_run_any & w_perf_dma_busy) & ~r_perf_win_active) & ~r_perf_started;
	assign w_perf_clear = w_perf_begin;
	assign w_perf_close = r_perf_win_active & ((~w_perf_dma_busy & (r_perf_settle == PERF_SETTLE[4:0])) | ~w_perf_run_any);
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_perf_armed <= 1'b0;
			r_perf_started <= 1'b0;
			r_perf_win_active <= 1'b0;
			r_perf_settle <= 5'd0;
		end
		else begin
			r_perf_armed <= w_perf_run_any;
			if (!w_perf_run_any) begin
				r_perf_started <= 1'b0;
				r_perf_win_active <= 1'b0;
				r_perf_settle <= 5'd0;
			end
			else if (w_perf_begin) begin
				r_perf_win_active <= 1'b1;
				r_perf_started <= 1'b1;
				r_perf_settle <= 5'd0;
			end
			else if (r_perf_win_active) begin
				if (w_perf_dma_busy)
					r_perf_settle <= 5'd0;
				else if (r_perf_settle != PERF_SETTLE[4:0])
					r_perf_settle <= r_perf_settle + 5'd1;
				if (w_perf_close)
					r_perf_win_active <= 1'b0;
			end
		end
	reg r_rd_beat_seen;
	reg r_wr_beat_seen;
	wire w_rd_bucket_en = (r_perf_win_active & (r_rd_beat_seen | w_rd_data_beat)) & (w_rd_outstanding | w_rd_data_beat);
	wire w_wr_bucket_en = (r_perf_win_active & (r_wr_beat_seen | w_wr_data_beat)) & (w_wr_outstanding | w_wr_data_beat);
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_rd_beat_seen <= 1'b0;
			r_wr_beat_seen <= 1'b0;
		end
		else if (!r_perf_win_active) begin
			r_rd_beat_seen <= 1'b0;
			r_wr_beat_seen <= 1'b0;
		end
		else begin
			if (w_rd_data_beat)
				r_rd_beat_seen <= 1'b1;
			if (w_wr_data_beat)
				r_wr_beat_seen <= 1'b1;
		end
	axi_read_engine #(
		.NUM_CHANNELS(NC),
		.ADDR_WIDTH(AW),
		.DATA_WIDTH(DW),
		.ID_WIDTH(IW),
		.SEG_COUNT_WIDTH($clog2(FIFO_DEPTH) + 1),
		.PIPELINE(1),
		.AR_MAX_OUTSTANDING(AR_MAX_OUTSTANDING),
		.STROBE_EVERY_BEAT(0)
	) u_axi_read_engine(
		.clk(clk),
		.rst_n(rst_n),
		.cfg_axi_rd_xfer_beats(cfg_axi_rd_xfer_beats),
		.sched_rd_valid(sched_rd_valid),
		.sched_rd_addr(sched_rd_addr),
		.sched_rd_beats(sched_rd_beats),
		.m_axi_arid(fub_rd_axi_arid),
		.m_axi_araddr(fub_rd_axi_araddr),
		.m_axi_arlen(fub_rd_axi_arlen),
		.m_axi_arsize(fub_rd_axi_arsize),
		.m_axi_arburst(fub_rd_axi_arburst),
		.m_axi_arvalid(fub_rd_axi_arvalid),
		.m_axi_arready(fub_rd_axi_arready),
		.m_axi_rid(fub_rd_axi_rid),
		.m_axi_rdata(fub_rd_axi_rdata),
		.m_axi_rresp(fub_rd_axi_rresp),
		.m_axi_rlast(fub_rd_axi_rlast),
		.m_axi_rvalid(fub_rd_axi_rvalid),
		.m_axi_rready(fub_rd_axi_rready),
		.axi_rd_alloc_req(axi_rd_alloc_req),
		.axi_rd_alloc_size(axi_rd_alloc_size),
		.axi_rd_alloc_id(axi_rd_alloc_id),
		.axi_rd_alloc_space_free(axi_rd_space_free),
		.axi_rd_sram_valid(axi_rd_sram_valid),
		.axi_rd_sram_ready(axi_rd_sram_ready),
		.axi_rd_sram_id(axi_rd_sram_id),
		.axi_rd_sram_data(axi_rd_sram_data),
		.sched_rd_done_strobe(sched_rd_done_strobe),
		.sched_rd_beats_done(sched_rd_beats_done),
		.dbg_rd_all_complete(axi_rd_all_complete),
		.sched_rd_error(sched_rd_error),
		.dbg_r_beats_rcvd(),
		.dbg_sram_writes(),
		.dbg_arb_request()
	);
	axi_write_engine #(
		.NUM_CHANNELS(NC),
		.ADDR_WIDTH(AW),
		.DATA_WIDTH(DW),
		.ID_WIDTH(IW),
		.USER_WIDTH(UW),
		.SEG_COUNT_WIDTH($clog2(FIFO_DEPTH) + 1),
		.PIPELINE(1),
		.AW_MAX_OUTSTANDING(AW_MAX_OUTSTANDING)
	) u_axi_write_engine(
		.clk(clk),
		.rst_n(rst_n),
		.cfg_axi_wr_xfer_beats(cfg_axi_wr_xfer_beats),
		.sched_wr_valid(sched_wr_valid),
		.sched_wr_ready(sched_wr_ready),
		.sched_wr_addr(sched_wr_addr),
		.sched_wr_beats(sched_wr_beats),
		.sched_wr_burst_len({NC {cfg_axi_wr_xfer_beats}}),
		.axi_wr_drain_req(axi_wr_drain_req),
		.axi_wr_drain_size(axi_wr_drain_size),
		.axi_wr_drain_data_avail(axi_wr_drain_data_avail),
		.m_axi_awid(fub_wr_axi_awid),
		.m_axi_awaddr(fub_wr_axi_awaddr),
		.m_axi_awlen(fub_wr_axi_awlen),
		.m_axi_awsize(fub_wr_axi_awsize),
		.m_axi_awburst(fub_wr_axi_awburst),
		.m_axi_awvalid(fub_wr_axi_awvalid),
		.m_axi_awready(fub_wr_axi_awready),
		.m_axi_wdata(fub_wr_axi_wdata),
		.m_axi_wstrb(fub_wr_axi_wstrb),
		.m_axi_wlast(fub_wr_axi_wlast),
		.m_axi_wuser(fub_wr_axi_wuser),
		.m_axi_wvalid(fub_wr_axi_wvalid),
		.m_axi_wready(fub_wr_axi_wready),
		.m_axi_bid(fub_wr_axi_bid),
		.m_axi_bresp(fub_wr_axi_bresp),
		.m_axi_bvalid(fub_wr_axi_bvalid),
		.m_axi_bready(fub_wr_axi_bready),
		.axi_wr_sram_valid(axi_wr_sram_valid),
		.axi_wr_sram_valid_comb(axi_wr_sram_valid_comb),
		.axi_wr_sram_drain(axi_wr_sram_drain),
		.axi_wr_sram_id(axi_wr_sram_id),
		.axi_wr_sram_data(axi_wr_sram_data),
		.sched_wr_done_strobe(sched_wr_done_strobe),
		.sched_wr_beats_done(sched_wr_beats_done),
		.sched_wr_commit_strobe(sched_wr_commit_strobe),
		.sched_wr_commit_beats(sched_wr_commit_beats),
		.dbg_wr_all_complete(axi_wr_all_complete),
		.sched_wr_error(sched_wr_error),
		.dbg_aw_transactions(),
		.dbg_w_beats(),
		.o_active_channel_id(wr_active_channel_id),
		.o_active_channel_valid(wr_active_channel_valid)
	);
	sram_controller #(
		.NUM_CHANNELS(NC),
		.DATA_WIDTH(DW),
		.SRAM_DEPTH(FIFO_DEPTH)
	) u_sram_controller(
		.clk(clk),
		.rst_n(rst_n),
		.axi_rd_sram_valid(axi_rd_sram_valid),
		.axi_rd_sram_id(axi_rd_sram_id[CHAN_WIDTH - 1:0]),
		.axi_rd_sram_ready(axi_rd_sram_ready),
		.axi_rd_sram_data(axi_rd_sram_data),
		.axi_rd_alloc_req(axi_rd_alloc_req),
		.axi_rd_alloc_size(axi_rd_alloc_size),
		.axi_rd_alloc_id(axi_rd_alloc_id[CHAN_WIDTH - 1:0]),
		.axi_rd_alloc_space_free(axi_rd_space_free),
		.axi_wr_drain_req(axi_wr_drain_req),
		.axi_wr_drain_size(axi_wr_drain_size),
		.axi_wr_drain_data_avail(axi_wr_drain_data_avail),
		.axi_wr_sram_valid(axi_wr_sram_valid),
		.axi_wr_sram_valid_comb(axi_wr_sram_valid_comb),
		.axi_wr_sram_drain(axi_wr_sram_drain),
		.axi_wr_sram_id(axi_wr_sram_id),
		.axi_wr_sram_data(axi_wr_sram_data),
		.dbg_bridge_pending(),
		.dbg_bridge_out_valid()
	);
	perf_profiler #(
		.NUM_CHANNELS(NC),
		.CHANNEL_WIDTH(CHAN_WIDTH),
		.TIMESTAMP_WIDTH(32),
		.FIFO_DEPTH(256)
	) u_perf_profiler(
		.clk(clk),
		.rst_n(rst_n),
		.channel_idle(scheduler_idle),
		.cfg_enable(cfg_perf_enable),
		.cfg_mode(cfg_perf_mode),
		.cfg_clear(cfg_perf_clear),
		.perf_fifo_rd(perf_fifo_rd),
		.perf_fifo_data_low(perf_fifo_data_low),
		.perf_fifo_data_high(perf_fifo_data_high),
		.perf_fifo_empty(perf_fifo_empty),
		.perf_fifo_full(perf_fifo_full),
		.perf_fifo_count(perf_fifo_count)
	);
	assign fub_rd_axi_arlock = 1'b0;
	assign fub_rd_axi_arcache = 4'h0;
	assign fub_rd_axi_arprot = 3'h0;
	assign fub_rd_axi_arqos = 4'h0;
	assign fub_rd_axi_arregion = 4'h0;
	function automatic [UW - 1:0] sv2v_cast_FDCE5;
		input reg [UW - 1:0] inp;
		sv2v_cast_FDCE5 = inp;
	endfunction
	assign fub_rd_axi_aruser = sv2v_cast_FDCE5(fub_rd_axi_arid);
	localparam signed [31:0] NAR = (N_ADDR_RANGES > 0 ? N_ADDR_RANGES : 1);
	reg [(NAR * AW) - 1:0] w_rdmon_range_low;
	reg [(NAR * AW) - 1:0] w_rdmon_range_high;
	reg [(NAR * AW) - 1:0] w_wrmon_range_low;
	reg [(NAR * AW) - 1:0] w_wrmon_range_high;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_1
			reg signed [31:0] gi;
			for (gi = 0; gi < NAR; gi = gi + 1)
				begin
					w_rdmon_range_low[gi * AW+:AW] = {{AW - 32 {1'b0}}, cfg_rdeng_mon_addr_range_low[gi * 32+:32]};
					w_rdmon_range_high[gi * AW+:AW] = {{AW - 32 {1'b0}}, cfg_rdeng_mon_addr_range_high[gi * 32+:32]};
					w_wrmon_range_low[gi * AW+:AW] = {{AW - 32 {1'b0}}, cfg_wreng_mon_addr_range_low[gi * 32+:32]};
					w_wrmon_range_high[gi * AW+:AW] = {{AW - 32 {1'b0}}, cfg_wreng_mon_addr_range_high[gi * 32+:32]};
				end
		end
	end
	assign cfg_sts_rdeng_mon_conflict_error = 1'b0;
	assign cfg_sts_wreng_mon_conflict_error = 1'b0;
	function automatic [15:0] sv2v_cast_16;
		input reg [15:0] inp;
		sv2v_cast_16 = inp;
	endfunction
	axi4_master_rd_monlite #(
		.SKID_DEPTH_AR(SKID_DEPTH_AR),
		.SKID_DEPTH_R(SKID_DEPTH_R),
		.AXI_ID_WIDTH(IW),
		.AXI_ADDR_WIDTH(AW),
		.AXI_DATA_WIDTH(DW),
		.AXI_USER_WIDTH(UW),
		.USE_MONITOR(USE_AXI_MONITORS == 1),
		.UNIT_ID(MON_UNIT_ID),
		.AGENT_ID(RD_AXI_MON_AGENT_ID),
		.MAX_TRANSACTIONS(RD_MON_MAX_TRANS),
		.N_ADDR_RANGES(N_ADDR_RANGES),
		.ADDR_RANGE_IS_ERROR(MON_ADDR_RANGE_IS_ERROR)
	) u_rd_axi_skid(
		.aclk(clk),
		.aresetn(rst_n),
		.cam_clear(cam_clear),
		.fub_axi_arid(fub_rd_axi_arid),
		.fub_axi_araddr(fub_rd_axi_araddr),
		.fub_axi_arlen(fub_rd_axi_arlen),
		.fub_axi_arsize(fub_rd_axi_arsize),
		.fub_axi_arburst(fub_rd_axi_arburst),
		.fub_axi_arlock(fub_rd_axi_arlock),
		.fub_axi_arcache(fub_rd_axi_arcache),
		.fub_axi_arprot(fub_rd_axi_arprot),
		.fub_axi_arqos(fub_rd_axi_arqos),
		.fub_axi_arregion(fub_rd_axi_arregion),
		.fub_axi_aruser(fub_rd_axi_aruser),
		.fub_axi_arvalid(fub_rd_axi_arvalid),
		.fub_axi_arready(fub_rd_axi_arready),
		.fub_axi_rid(fub_rd_axi_rid),
		.fub_axi_rdata(fub_rd_axi_rdata),
		.fub_axi_rresp(fub_rd_axi_rresp),
		.fub_axi_rlast(fub_rd_axi_rlast),
		.fub_axi_ruser(fub_rd_axi_ruser),
		.fub_axi_rvalid(fub_rd_axi_rvalid),
		.fub_axi_rready(fub_rd_axi_rready),
		.m_axi_arid(m_axi_rd_arid),
		.m_axi_araddr(m_axi_rd_araddr),
		.m_axi_arlen(m_axi_rd_arlen),
		.m_axi_arsize(m_axi_rd_arsize),
		.m_axi_arburst(m_axi_rd_arburst),
		.m_axi_arlock(m_axi_rd_arlock),
		.m_axi_arcache(m_axi_rd_arcache),
		.m_axi_arprot(m_axi_rd_arprot),
		.m_axi_arqos(m_axi_rd_arqos),
		.m_axi_arregion(m_axi_rd_arregion),
		.m_axi_aruser(m_axi_rd_aruser),
		.m_axi_arvalid(m_axi_rd_arvalid),
		.m_axi_arready(m_axi_rd_arready),
		.m_axi_rid(m_axi_rd_rid),
		.m_axi_rdata(m_axi_rd_rdata),
		.m_axi_rresp(m_axi_rd_rresp),
		.m_axi_rlast(m_axi_rd_rlast),
		.m_axi_ruser(m_axi_rd_ruser),
		.m_axi_rvalid(m_axi_rd_rvalid),
		.m_axi_rready(m_axi_rd_rready),
		.cfg_monitor_enable(int_cfg_rdeng_mon_enable),
		.cfg_error_enable(int_cfg_rdeng_mon_err_enable | cfg_rdeng_mon_addr_miss_en),
		.cfg_compl_enable(int_cfg_rdeng_mon_compl_enable),
		.cfg_threshold_enable(int_cfg_rdeng_mon_thresh_enable),
		.cfg_timeout_enable(int_cfg_rdeng_mon_timeout_enable),
		.cfg_timeout_cycles(sv2v_cast_16(int_cfg_rdeng_mon_timeout_cycles)),
		.cfg_freq_sel(4'b0000),
		.cfg_axi_pkt_mask(int_cfg_rdeng_mon_pkt_mask),
		.cfg_latency_threshold(int_cfg_rdeng_mon_latency_thresh),
		.cfg_addr_check_enable(cfg_rdeng_mon_addr_check_en),
		.cfg_addr_match_enable(cfg_rdeng_mon_addr_match_en),
		.cfg_addr_range_enable(cfg_rdeng_mon_addr_range_en[NAR - 1:0]),
		.cfg_addr_range_low(w_rdmon_range_low),
		.cfg_addr_range_high(w_rdmon_range_high),
		.i_mon_time(i_mon_time),
		.monbus_valid(rdmon_mon_valid),
		.monbus_packet(rdmon_mon_packet),
		.monbus_timestamp(rdmon_mon_timestamp),
		.monbus_ready(rdmon_mon_ready),
		.busy(cfg_sts_rdeng_skid_busy),
		.active_transactions(cfg_sts_rdeng_mon_active_txns),
		.error_count(cfg_sts_rdeng_mon_error_count),
		.transaction_count(cfg_sts_rdeng_mon_txn_count),
		.dropped_count(),
		.refused_count()
	);
	assign fub_wr_axi_awlock = 1'b0;
	assign fub_wr_axi_awcache = 4'h0;
	assign fub_wr_axi_awprot = 3'h0;
	assign fub_wr_axi_awqos = 4'h0;
	assign fub_wr_axi_awregion = 4'h0;
	assign fub_wr_axi_awuser = sv2v_cast_FDCE5(fub_wr_axi_awid);
	axi4_master_wr_monlite #(
		.SKID_DEPTH_AW(SKID_DEPTH_AW),
		.SKID_DEPTH_W(SKID_DEPTH_W),
		.SKID_DEPTH_B(SKID_DEPTH_B),
		.AXI_ID_WIDTH(IW),
		.AXI_ADDR_WIDTH(AW),
		.AXI_DATA_WIDTH(DW),
		.AXI_USER_WIDTH(UW),
		.USE_MONITOR(USE_AXI_MONITORS == 1),
		.UNIT_ID(MON_UNIT_ID),
		.AGENT_ID(WR_AXI_MON_AGENT_ID),
		.MAX_TRANSACTIONS(WR_MON_MAX_TRANS),
		.N_ADDR_RANGES(N_ADDR_RANGES),
		.ADDR_RANGE_IS_ERROR(MON_ADDR_RANGE_IS_ERROR)
	) u_wr_axi_skid(
		.aclk(clk),
		.aresetn(rst_n),
		.cam_clear(cam_clear),
		.fub_axi_awid(fub_wr_axi_awid),
		.fub_axi_awaddr(fub_wr_axi_awaddr),
		.fub_axi_awlen(fub_wr_axi_awlen),
		.fub_axi_awsize(fub_wr_axi_awsize),
		.fub_axi_awburst(fub_wr_axi_awburst),
		.fub_axi_awlock(fub_wr_axi_awlock),
		.fub_axi_awcache(fub_wr_axi_awcache),
		.fub_axi_awprot(fub_wr_axi_awprot),
		.fub_axi_awqos(fub_wr_axi_awqos),
		.fub_axi_awregion(fub_wr_axi_awregion),
		.fub_axi_awuser(fub_wr_axi_awuser),
		.fub_axi_awvalid(fub_wr_axi_awvalid),
		.fub_axi_awready(fub_wr_axi_awready),
		.fub_axi_wdata(fub_wr_axi_wdata),
		.fub_axi_wstrb(fub_wr_axi_wstrb),
		.fub_axi_wlast(fub_wr_axi_wlast),
		.fub_axi_wuser(fub_wr_axi_wuser),
		.fub_axi_wvalid(fub_wr_axi_wvalid),
		.fub_axi_wready(fub_wr_axi_wready),
		.fub_axi_bid(fub_wr_axi_bid),
		.fub_axi_bresp(fub_wr_axi_bresp),
		.fub_axi_buser(fub_wr_axi_buser),
		.fub_axi_bvalid(fub_wr_axi_bvalid),
		.fub_axi_bready(fub_wr_axi_bready),
		.m_axi_awid(m_axi_wr_awid),
		.m_axi_awaddr(m_axi_wr_awaddr),
		.m_axi_awlen(m_axi_wr_awlen),
		.m_axi_awsize(m_axi_wr_awsize),
		.m_axi_awburst(m_axi_wr_awburst),
		.m_axi_awlock(m_axi_wr_awlock),
		.m_axi_awcache(m_axi_wr_awcache),
		.m_axi_awprot(m_axi_wr_awprot),
		.m_axi_awqos(m_axi_wr_awqos),
		.m_axi_awregion(m_axi_wr_awregion),
		.m_axi_awuser(m_axi_wr_awuser),
		.m_axi_awvalid(m_axi_wr_awvalid),
		.m_axi_awready(m_axi_wr_awready),
		.m_axi_wdata(m_axi_wr_wdata),
		.m_axi_wstrb(m_axi_wr_wstrb),
		.m_axi_wlast(m_axi_wr_wlast),
		.m_axi_wuser(m_axi_wr_wuser),
		.m_axi_wvalid(m_axi_wr_wvalid),
		.m_axi_wready(m_axi_wr_wready),
		.m_axi_bid(m_axi_wr_bid),
		.m_axi_bresp(m_axi_wr_bresp),
		.m_axi_buser(m_axi_wr_buser),
		.m_axi_bvalid(m_axi_wr_bvalid),
		.m_axi_bready(m_axi_wr_bready),
		.cfg_monitor_enable(int_cfg_wreng_mon_enable),
		.cfg_error_enable(int_cfg_wreng_mon_err_enable | cfg_wreng_mon_addr_miss_en),
		.cfg_compl_enable(int_cfg_wreng_mon_compl_enable),
		.cfg_threshold_enable(int_cfg_wreng_mon_thresh_enable),
		.cfg_timeout_enable(int_cfg_wreng_mon_timeout_enable),
		.cfg_timeout_cycles(sv2v_cast_16(int_cfg_wreng_mon_timeout_cycles)),
		.cfg_freq_sel(4'b0000),
		.cfg_axi_pkt_mask(int_cfg_wreng_mon_pkt_mask),
		.cfg_latency_threshold(int_cfg_wreng_mon_latency_thresh),
		.cfg_addr_check_enable(cfg_wreng_mon_addr_check_en),
		.cfg_addr_match_enable(cfg_wreng_mon_addr_match_en),
		.cfg_addr_range_enable(cfg_wreng_mon_addr_range_en[NAR - 1:0]),
		.cfg_addr_range_low(w_wrmon_range_low),
		.cfg_addr_range_high(w_wrmon_range_high),
		.i_mon_time(i_mon_time),
		.monbus_valid(wrmon_mon_valid),
		.monbus_packet(wrmon_mon_packet),
		.monbus_timestamp(wrmon_mon_timestamp),
		.monbus_ready(wrmon_mon_ready),
		.busy(cfg_sts_wreng_skid_busy),
		.active_transactions(cfg_sts_wreng_mon_active_txns),
		.error_count(cfg_sts_wreng_mon_error_count),
		.transaction_count(cfg_sts_wreng_mon_txn_count),
		.dropped_count(),
		.refused_count()
	);
	wire [(NC * 16) - 1:0] rd_ch_prod;
	wire [(NC * 16) - 1:0] rd_ch_bp;
	wire [(NC * 16) - 1:0] rd_ch_starv;
	wire [(NC * 16) - 1:0] rd_ch_idle;
	wire [(NC * 16) - 1:0] wr_ch_prod;
	wire [(NC * 16) - 1:0] wr_ch_bp;
	wire [(NC * 16) - 1:0] wr_ch_starv;
	wire [(NC * 16) - 1:0] wr_ch_idle;
	axi_bus_meter #(.NUM_CHANNELS(NC)) u_rd_bus_meter(
		.aclk(clk),
		.aresetn(rst_n),
		.i_clear(w_perf_clear),
		.i_freeze(~w_rd_bucket_en),
		.i_valid(m_axi_rd_rvalid),
		.i_ready(m_axi_rd_rready),
		.i_channel_id(m_axi_rd_rid[CHAN_WIDTH - 1:0]),
		.i_channel_valid(m_axi_rd_rvalid),
		.o_agg_productive(rdmon_perf_prod_cycles),
		.o_agg_backpressure(rdmon_perf_bp_cycles),
		.o_agg_starvation(rdmon_perf_starv_cycles),
		.o_agg_idle(rdmon_perf_idle_cycles),
		.o_ch_productive(rd_ch_prod),
		.o_ch_backpressure(rd_ch_bp),
		.o_ch_starvation(rd_ch_starv),
		.o_ch_idle(rd_ch_idle),
		.o_ch_overflow(rdmon_ch_overflow)
	);
	axi_bus_meter #(.NUM_CHANNELS(NC)) u_wr_bus_meter(
		.aclk(clk),
		.aresetn(rst_n),
		.i_clear(w_perf_clear),
		.i_freeze(~w_wr_bucket_en),
		.i_valid(m_axi_wr_wvalid),
		.i_ready(m_axi_wr_wready),
		.i_channel_id(wr_active_channel_id),
		.i_channel_valid(wr_active_channel_valid),
		.o_agg_productive(wrmon_perf_prod_cycles),
		.o_agg_backpressure(wrmon_perf_bp_cycles),
		.o_agg_starvation(wrmon_perf_starv_cycles),
		.o_agg_idle(wrmon_perf_idle_cycles),
		.o_ch_productive(wr_ch_prod),
		.o_ch_backpressure(wr_ch_bp),
		.o_ch_starvation(wr_ch_starv),
		.o_ch_idle(wr_ch_idle),
		.o_ch_overflow(wrmon_ch_overflow)
	);
	always @(*) begin
		if (_sv2v_0)
			;
		rdmon_ch_prod_cycles = rd_ch_prod[((NC - 1) - cfg_perf_ch_sel) * 16+:16];
		rdmon_ch_bp_cycles = rd_ch_bp[((NC - 1) - cfg_perf_ch_sel) * 16+:16];
		rdmon_ch_starv_cycles = rd_ch_starv[((NC - 1) - cfg_perf_ch_sel) * 16+:16];
		rdmon_ch_idle_cycles = rd_ch_idle[((NC - 1) - cfg_perf_ch_sel) * 16+:16];
		wrmon_ch_prod_cycles = wr_ch_prod[((NC - 1) - cfg_perf_ch_sel) * 16+:16];
		wrmon_ch_bp_cycles = wr_ch_bp[((NC - 1) - cfg_perf_ch_sel) * 16+:16];
		wrmon_ch_starv_cycles = wr_ch_starv[((NC - 1) - cfg_perf_ch_sel) * 16+:16];
		wrmon_ch_idle_cycles = wr_ch_idle[((NC - 1) - cfg_perf_ch_sel) * 16+:16];
	end
	reg [31:0] r_rd_win_cycles;
	reg [31:0] r_wr_win_cycles;
	reg [31:0] r_rd_burst_cnt;
	reg [31:0] r_wr_burst_cnt;
	assign rdmon_perf_window_active = r_perf_win_active;
	assign wrmon_perf_window_active = r_perf_win_active;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_rd_win_cycles <= 32'h00000000;
			r_wr_win_cycles <= 32'h00000000;
			r_rd_burst_cnt <= 32'h00000000;
			r_wr_burst_cnt <= 32'h00000000;
		end
		else if (w_perf_clear) begin
			r_rd_win_cycles <= 32'h00000000;
			r_wr_win_cycles <= 32'h00000000;
			r_rd_burst_cnt <= 32'h00000000;
			r_wr_burst_cnt <= 32'h00000000;
		end
		else if (r_perf_win_active) begin
			r_rd_win_cycles <= r_rd_win_cycles + 32'h00000001;
			r_wr_win_cycles <= r_wr_win_cycles + 32'h00000001;
			if (m_axi_rd_arvalid & m_axi_rd_arready)
				r_rd_burst_cnt <= r_rd_burst_cnt + 32'h00000001;
			if (m_axi_wr_awvalid & m_axi_wr_awready)
				r_wr_burst_cnt <= r_wr_burst_cnt + 32'h00000001;
		end
	assign rdmon_perf_window_cycles = r_rd_win_cycles;
	assign wrmon_perf_window_cycles = r_wr_win_cycles;
	assign rdmon_perf_burst_count = r_rd_burst_cnt;
	assign wrmon_perf_burst_count = r_wr_burst_cnt;
	assign rdmon_perf_beat_count = rdmon_perf_prod_cycles;
	assign wrmon_perf_beat_count = wrmon_perf_prod_cycles;
	function automatic [63:0] sv2v_cast_64;
		input reg [63:0] inp;
		sv2v_cast_64 = inp;
	endfunction
	function automatic signed [63:0] sv2v_cast_64_signed;
		input reg signed [63:0] inp;
		sv2v_cast_64_signed = inp;
	endfunction
	assign rdmon_perf_byte_count = sv2v_cast_64(rdmon_perf_beat_count) * sv2v_cast_64_signed(DW / 8);
	assign wrmon_perf_byte_count = sv2v_cast_64(wrmon_perf_beat_count) * sv2v_cast_64_signed(DW / 8);
	generate
		if (USE_AXI_MONITORS == 1) begin : g_perf_hist
			wire [31:0] rd_hist_count;
			wire [31:0] rd_hist_total;
			wire [31:0] wr_hist_count;
			wire [31:0] wr_hist_total;
			localparam signed [31:0] sv2v_uu_u_rd_lat_hist_ID_WIDTH = IW;
			localparam [sv2v_uu_u_rd_lat_hist_ID_WIDTH - 1:0] sv2v_uu_u_rd_lat_hist_ext_resp_id_0 = 1'sb0;
			axi_perf_latency_hist #(
				.ID_WIDTH(IW),
				.NUM_CHANNELS(NC),
				.MAX_OUTSTANDING(AR_MAX_OUTSTANDING),
				.NUM_BINS(16),
				.IS_READ(1'b1)
			) u_rd_lat_hist(
				.aclk(clk),
				.aresetn(rst_n),
				.o_cmd_block(),
				.o_lat_sum(),
				.o_lat_min(),
				.o_lat_max(),
				.o_sample_lost(),
				.i_clear(w_perf_clear),
				.i_freeze(~r_perf_win_active),
				.cmd_valid(m_axi_rd_arvalid),
				.cmd_ready(m_axi_rd_arready),
				.cmd_id(m_axi_rd_arid),
				.data_valid(m_axi_rd_rvalid),
				.data_ready(m_axi_rd_rready),
				.data_last(m_axi_rd_rlast),
				.data_id(m_axi_rd_rid),
				.resp_valid(1'b0),
				.resp_ready(1'b0),
				.resp_id(sv2v_uu_u_rd_lat_hist_ext_resp_id_0),
				.i_hist_metric(cfg_perf_hist_metric),
				.i_hist_bin(cfg_perf_hist_bin),
				.o_hist_count(rd_hist_count),
				.o_hist_total(rd_hist_total)
			);
			localparam signed [31:0] sv2v_uu_u_wr_lat_hist_ID_WIDTH = IW;
			localparam [sv2v_uu_u_wr_lat_hist_ID_WIDTH - 1:0] sv2v_uu_u_wr_lat_hist_ext_data_id_0 = 1'sb0;
			axi_perf_latency_hist #(
				.ID_WIDTH(IW),
				.NUM_CHANNELS(NC),
				.MAX_OUTSTANDING(AW_MAX_OUTSTANDING),
				.NUM_BINS(16),
				.IS_READ(1'b0)
			) u_wr_lat_hist(
				.aclk(clk),
				.aresetn(rst_n),
				.o_cmd_block(),
				.o_lat_sum(),
				.o_lat_min(),
				.o_lat_max(),
				.o_sample_lost(),
				.i_clear(w_perf_clear),
				.i_freeze(~r_perf_win_active),
				.cmd_valid(m_axi_wr_awvalid),
				.cmd_ready(m_axi_wr_awready),
				.cmd_id(m_axi_wr_awid),
				.data_valid(1'b0),
				.data_ready(1'b0),
				.data_last(1'b0),
				.data_id(sv2v_uu_u_wr_lat_hist_ext_data_id_0),
				.resp_valid(m_axi_wr_bvalid),
				.resp_ready(m_axi_wr_bready),
				.resp_id(m_axi_wr_bid),
				.i_hist_metric(cfg_perf_hist_metric),
				.i_hist_bin(cfg_perf_hist_bin),
				.o_hist_count(wr_hist_count),
				.o_hist_total(wr_hist_total)
			);
			assign perf_hist_data = (cfg_perf_hist_bus ? wr_hist_count : rd_hist_count);
			assign perf_hist_total = (cfg_perf_hist_bus ? wr_hist_total : rd_hist_total);
		end
		else begin : g_no_perf_hist
			assign perf_hist_data = 32'h00000000;
			assign perf_hist_total = 32'h00000000;
		end
	endgenerate
	assign system_idle = &scheduler_idle;
	localparam signed [31:0] OBS_CW = (NC > 1 ? $clog2(NC) : 1);
	wire [OBS_CW - 1:0] w_obs_ch;
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	function automatic [OBS_CW - 1:0] sv2v_cast_F71C6;
		input reg [OBS_CW - 1:0] inp;
		sv2v_cast_F71C6 = inp;
	endfunction
	assign w_obs_ch = (sv2v_cast_32(cfg_obs_ch_sel) < NC ? sv2v_cast_F71C6(cfg_obs_ch_sel) : {OBS_CW {1'sb0}});
	always @(*) begin
		if (_sv2v_0)
			;
		obs_flags = 1'sb0;
		obs_flags[6:0] = scheduler_state[w_obs_ch * 7+:7];
		obs_flags[7] = sched_rd_valid[w_obs_ch];
		obs_flags[8] = sched_wr_valid[w_obs_ch];
		obs_flags[9] = sched_wr_ready[w_obs_ch];
		obs_flags[10] = sched_rd_error[w_obs_ch];
		obs_flags[11] = sched_wr_error[w_obs_ch];
		obs_flags[12] = sched_error[w_obs_ch];
		obs_flags[13] = descriptor_engine_idle[w_obs_ch];
		obs_flags[14] = scheduler_idle[w_obs_ch];
		obs_flags[15] = cfg_channel_enable[w_obs_ch];
		obs_flags[16] = axi_rd_all_complete[w_obs_ch];
		obs_flags[17] = axi_wr_all_complete[w_obs_ch];
		obs_flags[18] = dbg_sched_desc_error[w_obs_ch];
		obs_flags[19] = dbg_sched_rd_sticky[w_obs_ch];
		obs_flags[20] = dbg_sched_wr_sticky[w_obs_ch];
		obs_flags[21] = dbg_sched_timeout[w_obs_ch];
	end
	always @(*) begin
		if (_sv2v_0)
			;
		obs_data0 = 1'sb0;
		obs_data1 = 1'sb0;
		case (cfg_obs_cat_sel)
			2'd0: begin
				obs_data0 = sched_rd_beats[w_obs_ch * 32+:32];
				obs_data1 = sched_wr_beats[w_obs_ch * 32+:32];
			end
			2'd1: begin
				obs_data0 = sched_rd_addr[(w_obs_ch * AW) + 31-:32];
				obs_data1 = (AW > 32 ? sv2v_cast_32(sched_rd_addr[w_obs_ch * AW+:AW] >> 32) : 32'h00000000);
			end
			2'd2: begin
				obs_data0 = sched_wr_addr[(w_obs_ch * AW) + 31-:32];
				obs_data1 = (AW > 32 ? sv2v_cast_32(sched_wr_addr[w_obs_ch * AW+:AW] >> 32) : 32'h00000000);
			end
			2'd3: begin
				obs_data0 = {{32 - ($clog2(FIFO_DEPTH) + 1) {1'b0}}, axi_rd_space_free[(($clog2(FIFO_DEPTH) + 0) >= 0 ? 0 : $clog2(FIFO_DEPTH) + 0) + (w_obs_ch * (($clog2(FIFO_DEPTH) + 0) >= 0 ? $clog2(FIFO_DEPTH) + 1 : 1 - ($clog2(FIFO_DEPTH) + 0)))+:(($clog2(FIFO_DEPTH) + 0) >= 0 ? $clog2(FIFO_DEPTH) + 1 : 1 - ($clog2(FIFO_DEPTH) + 0))]};
				obs_data1 = {{32 - ($clog2(FIFO_DEPTH) + 1) {1'b0}}, axi_wr_drain_data_avail[(($clog2(FIFO_DEPTH) + 0) >= 0 ? 0 : $clog2(FIFO_DEPTH) + 0) + (w_obs_ch * (($clog2(FIFO_DEPTH) + 0) >= 0 ? $clog2(FIFO_DEPTH) + 1 : 1 - ($clog2(FIFO_DEPTH) + 0)))+:(($clog2(FIFO_DEPTH) + 0) >= 0 ? $clog2(FIFO_DEPTH) + 1 : 1 - ($clog2(FIFO_DEPTH) + 0))]};
			end
			default:
				;
		endcase
	end
	initial _sv2v_0 = 0;
endmodule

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
module wb4_master (
	clk,
	aresetn,
	m_wb_CYC,
	m_wb_STB,
	m_wb_WE,
	m_wb_ADR,
	m_wb_DAT_W,
	m_wb_SEL,
	m_wb_CTI,
	m_wb_BTE,
	m_wb_STALL,
	m_wb_ACK,
	m_wb_ERR,
	m_wb_RTY,
	m_wb_DAT_R,
	cmd_valid,
	cmd_ready,
	cmd_we,
	cmd_adr,
	cmd_dat,
	cmd_sel,
	cmd_cti,
	cmd_bte,
	rsp_valid,
	rsp_ready,
	rsp_status,
	rsp_dat
);
	parameter signed [31:0] ADDR_WIDTH = 32;
	parameter signed [31:0] DATA_WIDTH = 32;
	parameter signed [31:0] CMD_DEPTH = 4;
	parameter signed [31:0] RSP_DEPTH = 4;
	parameter signed [31:0] CLASSIC = 0;
	parameter signed [31:0] USE_BURST_HINTS = 0;
	parameter signed [31:0] SEL_WIDTH = DATA_WIDTH / 8;
	parameter signed [31:0] AW = ADDR_WIDTH;
	parameter signed [31:0] DW = DATA_WIDTH;
	parameter signed [31:0] SW = SEL_WIDTH;
	localparam signed [31:0] wb4_pkg_WB4_STATUS_WIDTH = 2;
	parameter signed [31:0] STW = wb4_pkg_WB4_STATUS_WIDTH;
	localparam signed [31:0] wb4_pkg_WB4_CTI_WIDTH = 3;
	parameter signed [31:0] CTW = wb4_pkg_WB4_CTI_WIDTH;
	localparam signed [31:0] wb4_pkg_WB4_BTE_WIDTH = 2;
	parameter signed [31:0] BTW = wb4_pkg_WB4_BTE_WIDTH;
	parameter signed [31:0] CPW = (((1 + AW) + DW) + SW) + (USE_BURST_HINTS != 0 ? CTW + BTW : 0);
	parameter signed [31:0] RPW = STW + DW;
	input wire clk;
	input wire aresetn;
	output wire m_wb_CYC;
	output wire m_wb_STB;
	output wire m_wb_WE;
	output wire [AW - 1:0] m_wb_ADR;
	output wire [DW - 1:0] m_wb_DAT_W;
	output wire [SW - 1:0] m_wb_SEL;
	output wire [CTW - 1:0] m_wb_CTI;
	output wire [BTW - 1:0] m_wb_BTE;
	input wire m_wb_STALL;
	input wire m_wb_ACK;
	input wire m_wb_ERR;
	input wire m_wb_RTY;
	input wire [DW - 1:0] m_wb_DAT_R;
	input wire cmd_valid;
	output wire cmd_ready;
	input wire cmd_we;
	input wire [AW - 1:0] cmd_adr;
	input wire [DW - 1:0] cmd_dat;
	input wire [SW - 1:0] cmd_sel;
	input wire [CTW - 1:0] cmd_cti;
	input wire [BTW - 1:0] cmd_bte;
	output wire rsp_valid;
	input wire rsp_ready;
	output wire [STW - 1:0] rsp_status;
	output wire [DW - 1:0] rsp_dat;
	wire r_cmd_valid;
	wire w_cmd_pop;
	wire [CPW - 1:0] w_cmd_data_in;
	wire [CPW - 1:0] r_cmd_data_out;
	function automatic [2:0] sv2v_cast_90DB4;
		input reg [2:0] inp;
		sv2v_cast_90DB4 = inp;
	endfunction
	function automatic [CTW - 1:0] sv2v_cast_E0906;
		input reg [CTW - 1:0] inp;
		sv2v_cast_E0906 = inp;
	endfunction
	function automatic [1:0] sv2v_cast_F1CE9;
		input reg [1:0] inp;
		sv2v_cast_F1CE9 = inp;
	endfunction
	function automatic [BTW - 1:0] sv2v_cast_85537;
		input reg [BTW - 1:0] inp;
		sv2v_cast_85537 = inp;
	endfunction
	generate
		if (USE_BURST_HINTS != 0) begin : g_hints
			assign w_cmd_data_in = {cmd_we, cmd_adr, cmd_dat, cmd_sel, cmd_cti, cmd_bte};
			assign {m_wb_WE, m_wb_ADR, m_wb_DAT_W, m_wb_SEL, m_wb_CTI, m_wb_BTE} = r_cmd_data_out;
		end
		else begin : g_no_hints
			assign w_cmd_data_in = {cmd_we, cmd_adr, cmd_dat, cmd_sel};
			assign {m_wb_WE, m_wb_ADR, m_wb_DAT_W, m_wb_SEL} = r_cmd_data_out;
			assign m_wb_CTI = sv2v_cast_E0906(sv2v_cast_90DB4(3'b000));
			assign m_wb_BTE = sv2v_cast_85537(sv2v_cast_F1CE9(2'b00));
			wire w_unused_hints;
			assign w_unused_hints = ^{cmd_cti, cmd_bte};
		end
	endgenerate
	gaxi_skid_buffer #(
		.DATA_WIDTH(CPW),
		.DEPTH(CMD_DEPTH)
	) u_cmd_skid(
		.axi_aclk(clk),
		.axi_aresetn(aresetn),
		.wr_valid(cmd_valid),
		.wr_ready(cmd_ready),
		.wr_data(w_cmd_data_in),
		.rd_valid(r_cmd_valid),
		.rd_ready(w_cmd_pop),
		.rd_data(r_cmd_data_out),
		.count(),
		.rd_count()
	);
	wire w_rsp_push;
	wire w_rsp_space;
	wire [STW - 1:0] w_status;
	wire [RPW - 1:0] w_rsp_data_in;
	function automatic [1:0] sv2v_cast_1AA03;
		input reg [1:0] inp;
		sv2v_cast_1AA03 = inp;
	endfunction
	assign w_status = (m_wb_ERR ? sv2v_cast_1AA03(2'b01) : (m_wb_RTY ? sv2v_cast_1AA03(2'b10) : sv2v_cast_1AA03(2'b00)));
	assign w_rsp_data_in = {w_status, m_wb_DAT_R};
	gaxi_skid_buffer #(
		.DATA_WIDTH(RPW),
		.DEPTH(RSP_DEPTH)
	) u_rsp_skid(
		.axi_aclk(clk),
		.axi_aresetn(aresetn),
		.wr_valid(w_rsp_push),
		.wr_ready(w_rsp_space),
		.wr_data(w_rsp_data_in),
		.rd_valid(rsp_valid),
		.rd_ready(rsp_ready),
		.rd_data({rsp_status, rsp_dat}),
		.count(),
		.rd_count()
	);
	localparam signed [31:0] CW = $clog2(RSP_DEPTH + 1);
	reg [CW - 1:0] r_inflight;
	reg [CW - 1:0] r_reserved;
	wire w_issue;
	wire w_term;
	wire w_rsp_pop;
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	assign w_issue = r_cmd_valid && (sv2v_cast_32(r_reserved) < RSP_DEPTH);
	assign m_wb_STB = w_issue;
	assign w_term = m_wb_CYC && ((m_wb_ACK || m_wb_ERR) || m_wb_RTY);
	generate
		if (CLASSIC != 0) begin : g_classic
			assign w_cmd_pop = m_wb_STB && w_term;
			assign m_wb_CYC = m_wb_STB;
			wire w_stall_unused;
			assign w_stall_unused = m_wb_STALL;
		end
		else begin : g_pipelined
			assign w_cmd_pop = m_wb_STB && !m_wb_STALL;
			assign m_wb_CYC = w_issue || (r_inflight != {CW {1'sb0}});
		end
	endgenerate
	assign w_rsp_push = w_term;
	assign w_rsp_pop = rsp_valid && rsp_ready;
	function automatic [CW - 1:0] sv2v_cast_3D2D3;
		input reg [CW - 1:0] inp;
		sv2v_cast_3D2D3 = inp;
	endfunction
	always @(posedge clk or negedge aresetn)
		if (!aresetn) begin
			r_inflight <= 1'sb0;
			r_reserved <= 1'sb0;
		end
		else begin
			r_inflight <= (r_inflight + sv2v_cast_3D2D3(w_cmd_pop)) - sv2v_cast_3D2D3(w_term);
			r_reserved <= (r_reserved + sv2v_cast_3D2D3(w_cmd_pop)) - sv2v_cast_3D2D3(w_rsp_pop);
		end
	reg f_past_valid;
	initial f_past_valid = 1'b0;
	always @(posedge clk) f_past_valid <= 1'b1;
	always @(posedge clk)
		if ((f_past_valid && aresetn) && $past(aresetn)) begin
			assert ((r_inflight == {CW {1'sb0}}) || m_wb_CYC) ;
			assert (!m_wb_STB || m_wb_CYC) ;
			if (CLASSIC == 0) begin
				if (($past(m_wb_STB) && $past(m_wb_STALL)) && $past(m_wb_CYC)) begin
					assert (m_wb_STB) ;
					assert ((($stable(m_wb_ADR) && $stable(m_wb_DAT_W)) && $stable(m_wb_SEL)) && $stable(m_wb_WE)) ;
				end
			end
			else begin
				if ($past(m_wb_STB) && !$past(w_term)) begin
					assert (m_wb_STB) ;
					assert ((($stable(m_wb_ADR) && $stable(m_wb_DAT_W)) && $stable(m_wb_SEL)) && $stable(m_wb_WE)) ;
				end
				assert (r_inflight == 0) ;
			end
			assert (sv2v_cast_32(r_reserved) <= RSP_DEPTH) ;
			if (USE_BURST_HINTS == 0) begin
				assert (m_wb_CTI == sv2v_cast_E0906(sv2v_cast_90DB4(3'b000))) ;
				assert (m_wb_BTE == sv2v_cast_85537(sv2v_cast_F1CE9(2'b00))) ;
			end
			assert (r_inflight <= r_reserved) ;
			assert (!w_rsp_push || w_rsp_space) ;
		end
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
module clock_gate_ctrl (
	clk_in,
	aresetn,
	cfg_cg_enable,
	cfg_cg_idle_count,
	wakeup,
	clk_out,
	gating
);
	parameter signed [31:0] IDLE_CNTR_WIDTH = 4;
	input wire clk_in;
	input wire aresetn;
	input wire cfg_cg_enable;
	input wire [IDLE_CNTR_WIDTH - 1:0] cfg_cg_idle_count;
	input wire wakeup;
	output wire clk_out;
	output wire gating;
	localparam signed [31:0] N = IDLE_CNTR_WIDTH;
	reg [N - 1:0] r_idle_counter;
	always @(posedge clk_in or negedge aresetn)
		if (!aresetn)
			r_idle_counter <= cfg_cg_idle_count;
		else if (wakeup || !cfg_cg_enable)
			r_idle_counter <= cfg_cg_idle_count;
		else if (r_idle_counter != 'h0)
			r_idle_counter <= r_idle_counter - 1'b1;
	wire w_gate_enable = (cfg_cg_enable && !wakeup) && (r_idle_counter == 'h0);
	icg u_icg(
		.clk(clk_in),
		.en(~w_gate_enable),
		.gclk(clk_out)
	);
	assign gating = w_gate_enable;
endmodule
module amba_clock_gate_ctrl (
	clk_in,
	aresetn,
	cfg_cg_enable,
	cfg_cg_idle_count,
	user_valid,
	axi_valid,
	clk_out,
	gating,
	idle
);
	parameter signed [31:0] CG_IDLE_COUNT_WIDTH = 4;
	parameter signed [31:0] ICW = CG_IDLE_COUNT_WIDTH;
	input wire clk_in;
	input wire aresetn;
	input wire cfg_cg_enable;
	input wire [ICW - 1:0] cfg_cg_idle_count;
	input wire user_valid;
	input wire axi_valid;
	output wire clk_out;
	output wire gating;
	output wire idle;
	wire w_aresetn;
	reset_sync #(
		.N(3),
		.KEEP_ATTRS(1'b1),
		.IN_ACTIVE_LOW(1'b1),
		.OUT_ACTIVE_LOW(1'b1),
		.ASYNC_ASSERT(1'b1)
	) u_reset_sync(
		.clk(clk_in),
		.rst_n(aresetn),
		.sync_rst_n(w_aresetn)
	);
	reg r_wakeup;
	always @(posedge clk_in or negedge w_aresetn)
		if (!w_aresetn)
			r_wakeup <= 'h1;
		else
			r_wakeup <= user_valid || axi_valid;
	assign idle = ~r_wakeup;
	clock_gate_ctrl #(.IDLE_CNTR_WIDTH(ICW)) u_clock_gate_ctrl(
		.clk_in(clk_in),
		.aresetn(w_aresetn),
		.cfg_cg_enable(cfg_cg_enable),
		.cfg_cg_idle_count(cfg_cg_idle_count),
		.wakeup(r_wakeup),
		.clk_out(clk_out),
		.gating(gating)
	);
endmodule
module wb4_master_cg (
	clk,
	aresetn,
	cfg_cg_enable,
	cfg_cg_idle_count,
	m_wb_CYC,
	m_wb_STB,
	m_wb_WE,
	m_wb_ADR,
	m_wb_DAT_W,
	m_wb_SEL,
	m_wb_CTI,
	m_wb_BTE,
	m_wb_STALL,
	m_wb_ACK,
	m_wb_ERR,
	m_wb_RTY,
	m_wb_DAT_R,
	cmd_valid,
	cmd_ready,
	cmd_we,
	cmd_adr,
	cmd_dat,
	cmd_sel,
	cmd_cti,
	cmd_bte,
	rsp_valid,
	rsp_ready,
	rsp_status,
	rsp_dat,
	cg_gating,
	cg_idle
);
	parameter signed [31:0] ADDR_WIDTH = 32;
	parameter signed [31:0] DATA_WIDTH = 32;
	parameter signed [31:0] CMD_DEPTH = 4;
	parameter signed [31:0] RSP_DEPTH = 4;
	parameter signed [31:0] USE_BURST_HINTS = 0;
	parameter signed [31:0] CLASSIC = 0;
	parameter signed [31:0] CG_IDLE_COUNT_WIDTH = 4;
	parameter signed [31:0] SEL_WIDTH = DATA_WIDTH / 8;
	parameter signed [31:0] AW = ADDR_WIDTH;
	parameter signed [31:0] DW = DATA_WIDTH;
	parameter signed [31:0] SW = SEL_WIDTH;
	localparam signed [31:0] wb4_pkg_WB4_STATUS_WIDTH = 2;
	parameter signed [31:0] STW = wb4_pkg_WB4_STATUS_WIDTH;
	localparam signed [31:0] wb4_pkg_WB4_CTI_WIDTH = 3;
	parameter signed [31:0] CTW = wb4_pkg_WB4_CTI_WIDTH;
	localparam signed [31:0] wb4_pkg_WB4_BTE_WIDTH = 2;
	parameter signed [31:0] BTW = wb4_pkg_WB4_BTE_WIDTH;
	parameter signed [31:0] ICW = CG_IDLE_COUNT_WIDTH;
	input wire clk;
	input wire aresetn;
	input wire cfg_cg_enable;
	input wire [ICW - 1:0] cfg_cg_idle_count;
	output wire m_wb_CYC;
	output wire m_wb_STB;
	output wire m_wb_WE;
	output wire [AW - 1:0] m_wb_ADR;
	output wire [DW - 1:0] m_wb_DAT_W;
	output wire [SW - 1:0] m_wb_SEL;
	output wire [CTW - 1:0] m_wb_CTI;
	output wire [BTW - 1:0] m_wb_BTE;
	input wire m_wb_STALL;
	input wire m_wb_ACK;
	input wire m_wb_ERR;
	input wire m_wb_RTY;
	input wire [DW - 1:0] m_wb_DAT_R;
	input wire cmd_valid;
	output wire cmd_ready;
	input wire cmd_we;
	input wire [AW - 1:0] cmd_adr;
	input wire [DW - 1:0] cmd_dat;
	input wire [SW - 1:0] cmd_sel;
	input wire [CTW - 1:0] cmd_cti;
	input wire [BTW - 1:0] cmd_bte;
	output wire rsp_valid;
	input wire rsp_ready;
	output wire [STW - 1:0] rsp_status;
	output wire [DW - 1:0] rsp_dat;
	output wire cg_gating;
	output wire cg_idle;
	wire w_wakeup;
	wire gated_clk;
	wire w_rsp_valid;
	wire w_cmd_ready;
	assign w_wakeup = (cmd_valid || w_rsp_valid) || m_wb_CYC;
	amba_clock_gate_ctrl #(.CG_IDLE_COUNT_WIDTH(CG_IDLE_COUNT_WIDTH)) u_clock_gate_ctrl(
		.clk_in(clk),
		.aresetn(aresetn),
		.cfg_cg_enable(cfg_cg_enable),
		.cfg_cg_idle_count(cfg_cg_idle_count),
		.user_valid(w_wakeup),
		.axi_valid(1'b0),
		.clk_out(gated_clk),
		.gating(cg_gating),
		.idle(cg_idle)
	);
	wb4_master #(
		.ADDR_WIDTH(ADDR_WIDTH),
		.DATA_WIDTH(DATA_WIDTH),
		.CMD_DEPTH(CMD_DEPTH),
		.RSP_DEPTH(RSP_DEPTH),
		.CLASSIC(CLASSIC),
		.USE_BURST_HINTS(USE_BURST_HINTS),
		.SEL_WIDTH(SEL_WIDTH)
	) u_wb4_master(
		.clk(gated_clk),
		.aresetn(aresetn),
		.m_wb_CYC(m_wb_CYC),
		.m_wb_STB(m_wb_STB),
		.m_wb_WE(m_wb_WE),
		.m_wb_ADR(m_wb_ADR),
		.m_wb_DAT_W(m_wb_DAT_W),
		.m_wb_SEL(m_wb_SEL),
		.m_wb_CTI(m_wb_CTI),
		.m_wb_BTE(m_wb_BTE),
		.m_wb_STALL(m_wb_STALL),
		.m_wb_ACK(m_wb_ACK),
		.m_wb_ERR(m_wb_ERR),
		.m_wb_RTY(m_wb_RTY),
		.m_wb_DAT_R(m_wb_DAT_R),
		.cmd_valid(cmd_valid),
		.cmd_ready(w_cmd_ready),
		.cmd_we(cmd_we),
		.cmd_adr(cmd_adr),
		.cmd_dat(cmd_dat),
		.cmd_sel(cmd_sel),
		.cmd_cti(cmd_cti),
		.cmd_bte(cmd_bte),
		.rsp_valid(w_rsp_valid),
		.rsp_ready(rsp_ready),
		.rsp_status(rsp_status),
		.rsp_dat(rsp_dat)
	);
	assign rsp_valid = w_rsp_valid && !cg_gating;
	assign cmd_ready = w_cmd_ready && !cg_gating;
endmodule

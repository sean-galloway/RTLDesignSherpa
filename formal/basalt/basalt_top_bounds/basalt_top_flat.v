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
module basalt_rtab (
	clk,
	rst_n,
	s_axi_arid,
	s_axi_araddr,
	s_axi_arlen,
	s_axi_arsize,
	s_axi_arburst,
	s_axi_arlock,
	s_axi_arcache,
	s_axi_arprot,
	s_axi_arqos,
	s_axi_arregion,
	s_axi_aruser,
	s_axi_arvalid,
	s_axi_arready,
	s_axi_rid,
	s_axi_rdata,
	s_axi_rresp,
	s_axi_rlast,
	s_axi_ruser,
	s_axi_rvalid,
	s_axi_rready,
	en_i,
	busy_i,
	elig_o,
	e_addr_o,
	e_len_o,
	e_size_o,
	e_burst_o,
	e_cache_o,
	e_prot_o,
	e_qos_o,
	e_region_o,
	e_user_o,
	e_cls_o,
	e_lo_o,
	e_hi_o,
	vd_valid,
	vd_entry,
	vd_kind,
	vd_wv,
	vd_set,
	vd_way,
	hq_o,
	hset_o,
	hway_o,
	a_addr,
	a_way,
	a_rdata,
	mw_valid,
	mw_entry,
	mw_data,
	mw_resp,
	pass_space_o,
	ev_r_last_o
);
	reg _sv2v_0;
	parameter signed [31:0] NR = 12;
	parameter signed [31:0] NB = 13;
	parameter signed [31:0] AW = 32;
	parameter signed [31:0] IW = 8;
	parameter signed [31:0] UW = 1;
	parameter signed [31:0] DW = 64;
	parameter signed [31:0] SET_W = 8;
	parameter signed [31:0] WAY_W = 3;
	localparam signed [31:0] EW = (NR > 1 ? $clog2(NR) : 1);
	localparam signed [31:0] basalt_pkg_BASALT_OFF_W = 6;
	localparam signed [31:0] LINE_W = AW - basalt_pkg_BASALT_OFF_W;
	localparam signed [31:0] basalt_pkg_BASALT_BEAT_W = 3;
	localparam signed [31:0] BW = basalt_pkg_BASALT_BEAT_W;
	input wire clk;
	input wire rst_n;
	input wire [IW - 1:0] s_axi_arid;
	input wire [AW - 1:0] s_axi_araddr;
	input wire [7:0] s_axi_arlen;
	input wire [2:0] s_axi_arsize;
	input wire [1:0] s_axi_arburst;
	input wire s_axi_arlock;
	input wire [3:0] s_axi_arcache;
	input wire [2:0] s_axi_arprot;
	input wire [3:0] s_axi_arqos;
	input wire [3:0] s_axi_arregion;
	input wire [UW - 1:0] s_axi_aruser;
	input wire s_axi_arvalid;
	output wire s_axi_arready;
	output wire [IW - 1:0] s_axi_rid;
	output wire [DW - 1:0] s_axi_rdata;
	output wire [1:0] s_axi_rresp;
	output wire s_axi_rlast;
	output wire [UW - 1:0] s_axi_ruser;
	output wire s_axi_rvalid;
	input wire s_axi_rready;
	input wire en_i;
	input wire [NB - 1:0] busy_i;
	output reg [NR - 1:0] elig_o;
	output wire [(NR * AW) - 1:0] e_addr_o;
	output wire [(NR * 8) - 1:0] e_len_o;
	output wire [(NR * 3) - 1:0] e_size_o;
	output wire [(NR * 2) - 1:0] e_burst_o;
	output wire [(NR * 4) - 1:0] e_cache_o;
	output wire [(NR * 3) - 1:0] e_prot_o;
	output wire [(NR * 4) - 1:0] e_qos_o;
	output wire [(NR * 4) - 1:0] e_region_o;
	output wire [(NR * UW) - 1:0] e_user_o;
	output wire [(NR * 2) - 1:0] e_cls_o;
	output wire [(NR * LINE_W) - 1:0] e_lo_o;
	output wire [(NR * LINE_W) - 1:0] e_hi_o;
	input wire vd_valid;
	input wire [EW - 1:0] vd_entry;
	input wire [1:0] vd_kind;
	input wire [NB - 1:0] vd_wv;
	input wire [SET_W - 1:0] vd_set;
	input wire [WAY_W - 1:0] vd_way;
	output wire [NR - 1:0] hq_o;
	output wire [(NR * SET_W) - 1:0] hset_o;
	output wire [(NR * WAY_W) - 1:0] hway_o;
	output wire [(SET_W + BW) - 1:0] a_addr;
	output wire [WAY_W - 1:0] a_way;
	input wire [DW - 1:0] a_rdata;
	input wire mw_valid;
	input wire [EW - 1:0] mw_entry;
	input wire [DW - 1:0] mw_data;
	input wire [1:0] mw_resp;
	output wire [NR - 1:0] pass_space_o;
	output wire ev_r_last_o;
	localparam signed [31:0] ARW = ((IW + AW) + 29) + UW;
	wire [ARW - 1:0] w_ar_q;
	wire w_ar_vld;
	wire w_ar_pop;
	wire [IW - 1:0] q_id;
	wire [AW - 1:0] q_addr;
	wire [7:0] q_len;
	wire [2:0] q_size;
	wire [1:0] q_burst;
	wire q_lock;
	wire [3:0] q_cache;
	wire [3:0] q_qos;
	wire [3:0] q_region;
	wire [2:0] q_prot;
	wire [UW - 1:0] q_user;
	gaxi_skid_buffer #(
		.DATA_WIDTH(ARW),
		.DEPTH(2)
	) u_ar_skid(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(s_axi_arvalid),
		.wr_ready(s_axi_arready),
		.wr_data({s_axi_arid, s_axi_araddr, s_axi_arlen, s_axi_arsize, s_axi_arburst, s_axi_arlock, s_axi_arcache, s_axi_arprot, s_axi_arqos, s_axi_arregion, s_axi_aruser}),
		.count(),
		.rd_valid(w_ar_vld),
		.rd_ready(w_ar_pop),
		.rd_count(),
		.rd_data(w_ar_q)
	);
	assign {q_id, q_addr, q_len, q_size, q_burst, q_lock, q_cache, q_prot, q_qos, q_region, q_user} = w_ar_q;
	reg [NR - 1:0] r_vld;
	reg [NR - 1:0] r_act;
	reg [NR - 1:0] r_wt;
	reg [NR - 1:0] r_src_hit;
	reg [NR - 1:0] r_pass;
	reg [NR - 1:0] r_hq;
	reg [NR - 1:0] r_hs;
	reg [NR - 1:0] r_done;
	reg [NR - 1:0] r_wk;
	reg r_s2_v;
	reg [EW - 1:0] r_s2_e;
	reg [2:0] r_s2_slot;
	reg r_s2_hit;
	reg r_s2_last;
	reg [NB - 1:0] r_wv [0:NR - 1];
	reg [IW - 1:0] r_id [0:NR - 1];
	reg [AW - 1:0] r_addr [0:NR - 1];
	reg [7:0] r_len [0:NR - 1];
	reg [2:0] r_size [0:NR - 1];
	reg [1:0] r_burst [0:NR - 1];
	reg [3:0] r_cache [0:NR - 1];
	reg [2:0] r_prot [0:NR - 1];
	reg [3:0] r_qos [0:NR - 1];
	reg [3:0] r_region [0:NR - 1];
	reg [UW - 1:0] r_user [0:NR - 1];
	reg [1:0] r_cls [0:NR - 1];
	reg [LINE_W - 1:0] r_lo [0:NR - 1];
	reg [LINE_W - 1:0] r_hi [0:NR - 1];
	reg [SET_W - 1:0] r_hset [0:NR - 1];
	reg [WAY_W - 1:0] r_hway [0:NR - 1];
	reg [3:0] r_hcnt [0:NR - 1];
	reg [8:0] r_mcnt [0:NR - 1];
	reg [8:0] r_kout [0:NR - 1];
	reg [2:0] r_wd [0:NR - 1];
	reg [2:0] w_wd_nxt [0:NR - 1];
	localparam [1:0] basalt_pkg_BASALT_BURST_INCR = 2'b01;
	localparam [1:0] basalt_pkg_BASALT_BURST_WRAP = 2'b10;
	function automatic [8:0] sv2v_cast_9;
		input reg [8:0] inp;
		sv2v_cast_9 = inp;
	endfunction
	function automatic basalt_pkg_f_regular;
		input reg [5:0] off;
		input reg [7:0] len;
		input reg [2:0] size;
		input reg [1:0] burst;
		reg [8:0] last_word;
		reg [0:1] _sv2v_jump;
		begin
			_sv2v_jump = 2'b00;
			last_word = sv2v_cast_9(off[5-:basalt_pkg_BASALT_BEAT_W]) + sv2v_cast_9(len);
			if (size != 3'd3) begin
				basalt_pkg_f_regular = 1'b0;
				_sv2v_jump = 2'b11;
			end
			if (_sv2v_jump == 2'b00) begin
				if (burst == basalt_pkg_BASALT_BURST_INCR) begin
					basalt_pkg_f_regular = last_word <= 9'd7;
					_sv2v_jump = 2'b11;
				end
				if (_sv2v_jump == 2'b00) begin
					if (burst == basalt_pkg_BASALT_BURST_WRAP) begin
						basalt_pkg_f_regular = ((len == 8'd1) || (len == 8'd3)) || (len == 8'd7);
						_sv2v_jump = 2'b11;
					end
					if (_sv2v_jump == 2'b00) begin
						basalt_pkg_f_regular = 1'b0;
						_sv2v_jump = 2'b11;
					end
				end
			end
		end
	endfunction
	function automatic basalt_pkg_f_wb_alloc;
		input reg [3:0] cache;
		basalt_pkg_f_wb_alloc = (cache[1] && cache[0]) && (cache[3] || cache[2]);
	endfunction
	function automatic basalt_pkg_f_whole;
		input reg [5:0] off;
		input reg [7:0] len;
		input reg [2:0] size;
		input reg [1:0] burst;
		basalt_pkg_f_whole = basalt_pkg_f_regular(off, len, size, burst) && (len == 8'd7);
	endfunction
	function automatic [1:0] f_rd_cls;
		input reg [AW - 1:0] addr;
		input reg [7:0] len;
		input reg [2:0] size;
		input reg [1:0] burst;
		input reg [3:0] cache;
		reg [0:1] _sv2v_jump;
		begin
			_sv2v_jump = 2'b00;
			if (basalt_pkg_f_whole(addr[5:0], len, size, burst) && basalt_pkg_f_wb_alloc(cache)) begin
				f_rd_cls = 2'd0;
				_sv2v_jump = 2'b11;
			end
			if (_sv2v_jump == 2'b00) begin
				if (basalt_pkg_f_regular(addr[5:0], len, size, burst) && cache[1]) begin
					f_rd_cls = 2'd1;
					_sv2v_jump = 2'b11;
				end
				if (_sv2v_jump == 2'b00) begin
					f_rd_cls = 2'd2;
					_sv2v_jump = 2'b11;
				end
			end
		end
	endfunction
	reg w_free_any;
	reg w_id_hit;
	reg [EW - 1:0] w_free_idx;
	function automatic signed [EW - 1:0] sv2v_cast_CECD5_signed;
		input reg signed [EW - 1:0] inp;
		sv2v_cast_CECD5_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_free_any = 1'b0;
		w_free_idx = 1'sb0;
		w_id_hit = 1'b0;
		begin : sv2v_autoblock_1
			reg signed [31:0] e;
			for (e = NR - 1; e >= 0; e = e - 1)
				if (!r_vld[e]) begin
					w_free_any = 1'b1;
					w_free_idx = sv2v_cast_CECD5_signed(e);
				end
		end
		begin : sv2v_autoblock_2
			reg signed [31:0] e;
			for (e = 0; e < NR; e = e + 1)
				if (r_vld[e] && (r_id[e] == q_id))
					w_id_hit = 1'b1;
		end
	end
	assign w_ar_pop = ((w_ar_vld && w_free_any) && !w_id_hit) && en_i;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_3
			reg signed [31:0] e;
			for (e = 0; e < NR; e = e + 1)
				elig_o[e] = (r_vld[e] && !r_act[e]) && ((!r_wt[e] || r_wk[e]) || |(r_wv[e] & ~busy_i));
		end
	end
	genvar _gv_e_1;
	generate
		for (_gv_e_1 = 0; _gv_e_1 < NR; _gv_e_1 = _gv_e_1 + 1) begin : gen_out
			localparam e = _gv_e_1;
			assign e_addr_o[((NR - 1) - e) * AW+:AW] = r_addr[e];
			assign e_len_o[((NR - 1) - e) * 8+:8] = r_len[e];
			assign e_size_o[((NR - 1) - e) * 3+:3] = r_size[e];
			assign e_burst_o[((NR - 1) - e) * 2+:2] = r_burst[e];
			assign e_cache_o[((NR - 1) - e) * 4+:4] = r_cache[e];
			assign e_prot_o[((NR - 1) - e) * 3+:3] = r_prot[e];
			assign e_qos_o[((NR - 1) - e) * 4+:4] = r_qos[e];
			assign e_region_o[((NR - 1) - e) * 4+:4] = r_region[e];
			assign e_user_o[((NR - 1) - e) * UW+:UW] = r_user[e];
			assign e_cls_o[((NR - 1) - e) * 2+:2] = r_cls[e];
			assign e_lo_o[((NR - 1) - e) * LINE_W+:LINE_W] = r_lo[e];
			assign e_hi_o[((NR - 1) - e) * LINE_W+:LINE_W] = r_hi[e];
			assign hset_o[((NR - 1) - e) * SET_W+:SET_W] = r_hset[e];
			assign hway_o[((NR - 1) - e) * WAY_W+:WAY_W] = r_hway[e];
			assign pass_space_o[e] = ((r_mcnt[e] - r_kout[e]) + sv2v_cast_9(r_s2_v && (r_s2_e == sv2v_cast_CECD5_signed(e)))) < 9'd8;
		end
	endgenerate
	assign hq_o = r_hq;
	reg r_he_act;
	reg [EW - 1:0] r_he_e;
	reg [2:0] r_he_k;
	reg r_he_cap;
	reg [EW - 1:0] r_he_cap_e;
	reg [2:0] r_he_cap_k;
	reg r_he_cap_last;
	reg [EW - 1:0] r_he_ptr;
	reg w_hs_vld;
	reg [EW - 1:0] w_hs_e;
	always @(*) begin : sv2v_autoblock_4
		reg lo_v;
		reg hi_v;
		reg [EW - 1:0] lo_i;
		reg [EW - 1:0] hi_i;
		if (_sv2v_0)
			;
		lo_v = 1'b0;
		hi_v = 1'b0;
		lo_i = 1'sb0;
		hi_i = 1'sb0;
		begin : sv2v_autoblock_5
			reg signed [31:0] e;
			for (e = NR - 1; e >= 0; e = e - 1)
				if (r_hq[e] && !r_hs[e]) begin
					lo_v = 1'b1;
					lo_i = sv2v_cast_CECD5_signed(e);
					if (sv2v_cast_CECD5_signed(e) >= r_he_ptr) begin
						hi_v = 1'b1;
						hi_i = sv2v_cast_CECD5_signed(e);
					end
				end
		end
		w_hs_vld = lo_v && !r_he_act;
		w_hs_e = (hi_v ? hi_i : lo_i);
	end
	wire w_he_pres = r_he_act || w_hs_vld;
	wire [EW - 1:0] w_he_pe = (r_he_act ? r_he_e : w_hs_e);
	wire [2:0] w_he_pk = (r_he_act ? r_he_k : {3 {1'sb0}});
	function automatic [7:0] sv2v_cast_8;
		input reg [7:0] inp;
		sv2v_cast_8 = inp;
	endfunction
	wire w_he_plast = sv2v_cast_8(w_he_pk) == r_len[w_he_pe];
	function automatic [2:0] basalt_pkg_f_mask;
		input reg [7:0] len;
		input reg [1:0] burst;
		basalt_pkg_f_mask = (burst == basalt_pkg_BASALT_BURST_WRAP ? len[2:0] : 3'b111);
	endfunction
	function automatic [2:0] basalt_pkg_f_word;
		input reg [2:0] start;
		input reg [2:0] mask;
		input reg [2:0] k;
		reg [2:0] nxt;
		begin
			nxt = start + k;
			basalt_pkg_f_word = (start & ~mask) | (nxt & mask);
		end
	endfunction
	assign a_addr = {r_hset[w_he_pe], basalt_pkg_f_word(r_addr[w_he_pe][5-:BW], basalt_pkg_f_mask(r_len[w_he_pe], r_burst[w_he_pe]), w_he_pk)};
	assign a_way = r_hway[r_he_cap_e];
	localparam signed [31:0] BUFS = (1 << EW) * 8;
	reg [DW - 1:0] hram [0:BUFS - 1];
	reg [DW + 1:0] mram [0:BUFS - 1];
	always @(posedge clk) begin
		if (r_he_cap)
			hram[{r_he_cap_e, r_he_cap_k}] <= a_rdata;
		if (mw_valid)
			mram[{mw_entry, r_mcnt[mw_entry][2:0]}] <= {mw_resp, mw_data};
	end
	reg r_rp_act;
	reg [EW - 1:0] r_rp_e;
	reg [EW - 1:0] r_rp_ptr;
	function automatic f_rdy;
		input reg src_hit;
		input reg pass;
		input reg [8:0] hcnt;
		input reg [8:0] mcnt;
		input reg [8:0] k;
		input reg [2:0] wd;
		reg [0:1] _sv2v_jump;
		begin
			_sv2v_jump = 2'b00;
			if (src_hit) begin
				f_rdy = hcnt > k;
				_sv2v_jump = 2'b11;
			end
			if (_sv2v_jump == 2'b00) begin
				if (pass) begin
					f_rdy = mcnt > k;
					_sv2v_jump = 2'b11;
				end
				if (_sv2v_jump == 2'b00) begin
					f_rdy = mcnt > sv2v_cast_9(wd);
					_sv2v_jump = 2'b11;
				end
			end
		end
	endfunction
	reg [NR - 1:0] r_brdy;
	reg [NR - 1:0] w_brdy_n;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_6
			reg signed [31:0] e;
			for (e = 0; e < NR; e = e + 1)
				w_wd_nxt[e] = basalt_pkg_f_word(r_addr[e][5-:BW], basalt_pkg_f_mask(r_len[e], r_burst[e]), r_kout[e][2:0] + 3'sd1);
		end
	end
	reg w_rp_vld;
	reg [EW - 1:0] w_rp_e;
	always @(*) begin : sv2v_autoblock_7
		reg lo_v;
		reg hi_v;
		reg [EW - 1:0] lo_i;
		reg [EW - 1:0] hi_i;
		if (_sv2v_0)
			;
		lo_v = 1'b0;
		hi_v = 1'b0;
		lo_i = 1'sb0;
		hi_i = 1'sb0;
		begin : sv2v_autoblock_8
			reg signed [31:0] e;
			for (e = NR - 1; e >= 0; e = e - 1)
				if (((r_vld[e] && r_act[e]) && !r_done[e]) && r_brdy[e]) begin
					lo_v = 1'b1;
					lo_i = sv2v_cast_CECD5_signed(e);
					if (sv2v_cast_CECD5_signed(e) >= r_rp_ptr) begin
						hi_v = 1'b1;
						hi_i = sv2v_cast_CECD5_signed(e);
					end
				end
		end
		if (r_rp_act && r_brdy[r_rp_e]) begin
			w_rp_vld = 1'b1;
			w_rp_e = r_rp_e;
		end
		else begin
			w_rp_vld = lo_v;
			w_rp_e = (hi_v ? hi_i : lo_i);
		end
	end
	localparam signed [31:0] RW = (IW + DW) + 3;
	wire w_rs_ready;
	reg [8:0] w_k;
	wire w_s2_rdy;
	reg w_push;
	reg w_last;
	wire w_s2_out;
	reg [2:0] w_slot;
	reg [DW - 1:0] w_rdata;
	reg [1:0] w_rresp;
	assign w_s2_rdy = !r_s2_v || w_rs_ready;
	assign w_s2_out = r_s2_v && w_rs_ready;
	always @(*) begin
		if (_sv2v_0)
			;
		w_k = r_kout[w_rp_e];
		w_push = w_rp_vld && w_s2_rdy;
		w_last = w_k == sv2v_cast_9(r_len[w_rp_e]);
		if (r_src_hit[w_rp_e] || r_pass[w_rp_e])
			w_slot = w_k[2:0];
		else
			w_slot = r_wd[w_rp_e];
	end
	localparam [1:0] basalt_pkg_BASALT_RESP_OKAY = 2'b00;
	always @(*) begin
		if (_sv2v_0)
			;
		if (r_s2_hit) begin
			w_rdata = hram[{r_s2_e, r_s2_slot}];
			w_rresp = basalt_pkg_BASALT_RESP_OKAY;
		end
		else
			{w_rresp, w_rdata} = mram[{r_s2_e, r_s2_slot}];
	end
	assign ev_r_last_o = w_s2_out && r_s2_last;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_9
			reg signed [31:0] e;
			for (e = 0; e < NR; e = e + 1)
				begin : sv2v_autoblock_10
					reg pe;
					reg [8:0] hc_n;
					reg [8:0] mc_n;
					pe = w_push && (w_rp_e == sv2v_cast_CECD5_signed(e));
					hc_n = sv2v_cast_9(r_hcnt[e]) + sv2v_cast_9(r_he_cap && (r_he_cap_e == sv2v_cast_CECD5_signed(e)));
					mc_n = r_mcnt[e] + sv2v_cast_9(mw_valid && (mw_entry == sv2v_cast_CECD5_signed(e)));
					if (w_ar_pop && (w_free_idx == sv2v_cast_CECD5_signed(e)))
						w_brdy_n[e] = 1'b0;
					else if (pe)
						w_brdy_n[e] = f_rdy(r_src_hit[e], r_pass[e], hc_n, mc_n, r_kout[e] + 9'd1, w_wd_nxt[e]);
					else
						w_brdy_n[e] = f_rdy(r_src_hit[e], r_pass[e], hc_n, mc_n, r_kout[e], r_wd[e]);
				end
		end
	end
	wire [RW - 1:0] w_r_q;
	gaxi_skid_buffer #(
		.DATA_WIDTH(RW),
		.DEPTH(2)
	) u_r_skid(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(r_s2_v),
		.wr_ready(w_rs_ready),
		.wr_data({r_id[r_s2_e], w_rdata, w_rresp, r_s2_last}),
		.count(),
		.rd_valid(s_axi_rvalid),
		.rd_ready(s_axi_rready),
		.rd_count(),
		.rd_data(w_r_q)
	);
	assign {s_axi_rid, s_axi_rdata, s_axi_rresp, s_axi_rlast} = w_r_q;
	assign s_axi_ruser = 1'sb0;
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_vld <= 1'sb0;
			r_act <= 1'sb0;
			r_done <= 1'sb0;
			r_s2_v <= 1'b0;
			r_s2_e <= 1'sb0;
			r_s2_slot <= 1'sb0;
			r_s2_hit <= 1'b0;
			r_s2_last <= 1'b0;
			r_wt <= 1'sb0;
			r_wk <= 1'sb0;
			r_src_hit <= 1'sb0;
			r_pass <= 1'sb0;
			r_hq <= 1'sb0;
			r_hs <= 1'sb0;
			r_he_act <= 1'b0;
			r_he_e <= 1'sb0;
			r_he_k <= 1'sb0;
			r_he_cap <= 1'b0;
			r_he_cap_e <= 1'sb0;
			r_he_cap_k <= 1'sb0;
			r_he_cap_last <= 1'b0;
			r_he_ptr <= 1'sb0;
			r_rp_act <= 1'b0;
			r_rp_e <= 1'sb0;
			r_rp_ptr <= 1'sb0;
			r_brdy <= 1'sb0;
			begin : sv2v_autoblock_11
				reg signed [31:0] e;
				for (e = 0; e < NR; e = e + 1)
					begin
						r_wv[e] <= 1'sb0;
						r_hcnt[e] <= 1'sb0;
						r_mcnt[e] <= 1'sb0;
						r_kout[e] <= 1'sb0;
						r_wd[e] <= 1'sb0;
					end
			end
		end
		else begin
			begin : sv2v_autoblock_12
				reg signed [31:0] e;
				for (e = 0; e < NR; e = e + 1)
					if (r_wt[e] && |(r_wv[e] & ~busy_i))
						r_wk[e] <= 1'b1;
			end
			if (w_ar_pop) begin
				r_vld[w_free_idx] <= 1'b1;
				r_act[w_free_idx] <= 1'b0;
				r_done[w_free_idx] <= 1'b0;
				r_wt[w_free_idx] <= 1'b0;
				r_wk[w_free_idx] <= 1'b0;
				r_src_hit[w_free_idx] <= 1'b0;
				r_pass[w_free_idx] <= 1'b0;
				r_hq[w_free_idx] <= 1'b0;
				r_hs[w_free_idx] <= 1'b0;
				r_hcnt[w_free_idx] <= 1'sb0;
				r_mcnt[w_free_idx] <= 1'sb0;
				r_kout[w_free_idx] <= 1'sb0;
				r_wd[w_free_idx] <= q_addr[5-:BW];
			end
			if (vd_valid) begin
				r_wk[vd_entry] <= 1'b0;
				case (vd_kind)
					2'd0: begin
						r_wt[vd_entry] <= 1'b1;
						r_wv[vd_entry] <= vd_wv;
					end
					2'd1: begin
						r_act[vd_entry] <= 1'b1;
						r_src_hit[vd_entry] <= 1'b1;
						r_hq[vd_entry] <= 1'b1;
					end
					2'd2: r_act[vd_entry] <= 1'b1;
					default: begin
						r_act[vd_entry] <= 1'b1;
						r_pass[vd_entry] <= 1'b1;
					end
				endcase
			end
			r_he_cap <= w_he_pres;
			r_he_cap_e <= w_he_pe;
			r_he_cap_k <= w_he_pk;
			r_he_cap_last <= w_he_pres && w_he_plast;
			if (w_hs_vld) begin
				r_hs[w_hs_e] <= 1'b1;
				r_he_ptr <= (sv2v_cast_32(w_hs_e) == (NR - 1) ? {EW {1'sb0}} : w_hs_e + sv2v_cast_CECD5_signed(1));
			end
			if (w_he_pres) begin
				r_he_act <= !w_he_plast;
				r_he_e <= w_he_pe;
				r_he_k <= w_he_pk + 3'sd1;
			end
			if (r_he_cap) begin
				r_hcnt[r_he_cap_e] <= r_hcnt[r_he_cap_e] + 4'd1;
				if (r_he_cap_last) begin
					r_hq[r_he_cap_e] <= 1'b0;
					r_hs[r_he_cap_e] <= 1'b0;
				end
			end
			r_brdy <= w_brdy_n;
			if (mw_valid)
				r_mcnt[mw_entry] <= r_mcnt[mw_entry] + 9'd1;
			begin : sv2v_autoblock_13
				reg signed [31:0] e;
				for (e = 0; e < NR; e = e + 1)
					if (w_push && (w_rp_e == sv2v_cast_CECD5_signed(e)))
						r_wd[e] <= w_wd_nxt[e];
			end
			if (w_s2_out && r_s2_last) begin
				r_vld[r_s2_e] <= 1'b0;
				r_act[r_s2_e] <= 1'b0;
				r_done[r_s2_e] <= 1'b0;
			end
			if (w_s2_rdy)
				r_s2_v <= w_rp_vld;
			if (w_push) begin
				r_s2_e <= w_rp_e;
				r_s2_slot <= w_slot;
				r_s2_hit <= r_src_hit[w_rp_e];
				r_s2_last <= w_last;
			end
			if (w_push) begin
				r_kout[w_rp_e] <= w_k + 9'd1;
				if (w_last) begin
					r_rp_act <= 1'b0;
					r_done[w_rp_e] <= 1'b1;
					r_rp_ptr <= (sv2v_cast_32(w_rp_e) == (NR - 1) ? {EW {1'sb0}} : w_rp_e + sv2v_cast_CECD5_signed(1));
				end
				else begin
					r_rp_act <= 1'b1;
					r_rp_e <= w_rp_e;
				end
			end
		end
	localparam signed [31:0] basalt_pkg_BASALT_AW = 32;
	localparam [1:0] basalt_pkg_BASALT_BURST_FIXED = 2'b00;
	localparam signed [31:0] basalt_pkg_BASALT_LINE_W = basalt_pkg_BASALT_AW - basalt_pkg_BASALT_OFF_W;
	function automatic [(2 * basalt_pkg_BASALT_LINE_W) - 1:0] basalt_pkg_f_span;
		input reg [31:0] addr;
		input reg [7:0] len;
		input reg [2:0] size;
		input reg [1:0] burst;
		reg [31:0] blk;
		reg [31:0] base;
		reg [31:0] last;
		begin
			blk = (sv2v_cast_32(len) + 32'd1) << size;
			if (burst == basalt_pkg_BASALT_BURST_FIXED) begin
				base = addr;
				last = addr;
			end
			else if (burst == basalt_pkg_BASALT_BURST_WRAP) begin
				base = addr & ~(blk - 32'sd1);
				last = (base + blk) - 32'sd1;
			end
			else begin
				base = addr & ~((32'sd1 << size) - 32'sd1);
				last = (base + blk) - 32'sd1;
			end
			basalt_pkg_f_span = {base[31:basalt_pkg_BASALT_OFF_W], last[31:basalt_pkg_BASALT_OFF_W]};
		end
	endfunction
	always @(posedge clk) begin
		if (w_ar_pop) begin
			r_id[w_free_idx] <= q_id;
			r_addr[w_free_idx] <= q_addr;
			r_len[w_free_idx] <= q_len;
			r_size[w_free_idx] <= q_size;
			r_burst[w_free_idx] <= q_burst;
			r_cache[w_free_idx] <= q_cache;
			r_prot[w_free_idx] <= q_prot;
			r_qos[w_free_idx] <= q_qos;
			r_region[w_free_idx] <= q_region;
			r_user[w_free_idx] <= q_user;
			r_cls[w_free_idx] <= f_rd_cls(q_addr, q_len, q_size, q_burst, q_cache);
			{r_lo[w_free_idx], r_hi[w_free_idx]} <= basalt_pkg_f_span(q_addr, q_len, q_size, q_burst);
		end
		if (vd_valid && (vd_kind == 2'd1)) begin
			r_hset[vd_entry] <= vd_set;
			r_hway[vd_entry] <= vd_way;
		end
	end
	wire w_unused = q_lock;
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
module basalt_ctrl (
	clk,
	rst_n,
	s_axi_awid,
	s_axi_awaddr,
	s_axi_awlen,
	s_axi_awsize,
	s_axi_awburst,
	s_axi_awlock,
	s_axi_awcache,
	s_axi_awprot,
	s_axi_awqos,
	s_axi_awregion,
	s_axi_awuser,
	s_axi_awvalid,
	s_axi_awready,
	s_axi_wdata,
	s_axi_wstrb,
	s_axi_wlast,
	s_axi_wuser,
	s_axi_wvalid,
	s_axi_wready,
	s_axi_bid,
	s_axi_bresp,
	s_axi_buser,
	s_axi_bvalid,
	s_axi_bready,
	en_o,
	busy_o,
	elig_i,
	e_addr_i,
	e_len_i,
	e_size_i,
	e_burst_i,
	e_cache_i,
	e_prot_i,
	e_qos_i,
	e_region_i,
	e_user_i,
	e_cls_i,
	e_lo_i,
	e_hi_i,
	vd_valid,
	vd_entry,
	vd_kind,
	vd_wv,
	vd_set,
	vd_way,
	hq_i,
	hset_i,
	hway_i,
	mw_valid,
	mw_entry,
	mw_data,
	mw_resp,
	pass_space_i,
	tg_rd_set,
	tg_rd_valid,
	tg_rd_dirty,
	tg_rd_tag,
	tg_wr_mask,
	tg_wr_set,
	tg_wr_valid,
	tg_wr_dirty,
	tg_wr_tag,
	repl_req,
	repl_set,
	repl_victim_way,
	repl_hit,
	repl_update,
	repl_hit_way,
	da_wr_en,
	da_wr_way_onehot,
	da_wr_addr,
	da_wr_wdata,
	da_wr_be,
	rsv_valid,
	rsv_idx,
	rsv_line,
	rsv_set,
	rsv_way,
	vic_busy_i,
	vic_copied_i,
	vic_rd_e_i,
	vic_rd_n_i,
	vic_cp_idle_i,
	vic_line_i,
	vic_set_i,
	vic_way_i,
	pw_valid,
	pw_addr,
	pw_len,
	pw_size,
	pw_burst,
	pw_cache,
	pw_prot,
	pw_qos,
	pw_region,
	pw_user,
	pw_take,
	pw_wvalid,
	pw_wdata,
	pw_wstrb,
	pw_wlast,
	pw_wready,
	pw_bvalid,
	pw_bresp,
	m_arid,
	m_araddr,
	m_arlen,
	m_arsize,
	m_arburst,
	m_arlock,
	m_arcache,
	m_arprot,
	m_arqos,
	m_arregion,
	m_aruser,
	m_arvalid,
	m_arready,
	m_rid,
	m_rdata,
	m_rresp,
	m_rlast,
	m_rvalid,
	m_rready,
	ev_rd_hit_o,
	ev_rd_miss_o,
	ev_wr_alloc_o,
	ev_wr_hit_o,
	ev_wr_merge_o,
	ev_pass_rd_o,
	ev_pass_wr_o,
	ev_evict_o,
	ev_mshr_full_o,
	ev_vict_full_o,
	ev_fallback_o,
	ev_mem_rd_o,
	ev_line_o,
	ev_aux_o,
	ev_whole_o,
	ev_write_o,
	ev_ep_o,
	ev_dirty_o,
	ev_fill_o,
	ev_fill_line_o,
	ev_fill_id_o,
	mshr_busy_o,
	cfg_spec_mode_i
);
	reg _sv2v_0;
	parameter signed [31:0] AW = 32;
	parameter signed [31:0] IW = 8;
	parameter signed [31:0] UW = 1;
	parameter signed [31:0] DW = 64;
	parameter signed [31:0] SETS = 256;
	parameter signed [31:0] WAYS = 8;
	parameter signed [31:0] M = 8;
	parameter signed [31:0] V = 2;
	parameter signed [31:0] WS = 2;
	parameter signed [31:0] NR = 12;
	parameter signed [31:0] SLOT_PICK_T = 64;
	parameter signed [31:0] SPEC_EN = 1;
	localparam signed [31:0] SET_W = $clog2(SETS);
	localparam signed [31:0] WAY_W = $clog2(WAYS);
	localparam signed [31:0] basalt_pkg_BASALT_OFF_W = 6;
	localparam signed [31:0] LINE_W = AW - basalt_pkg_BASALT_OFF_W;
	localparam signed [31:0] TAG_W = LINE_W - SET_W;
	localparam signed [31:0] EW = (NR > 1 ? $clog2(NR) : 1);
	localparam signed [31:0] MW = (M > 1 ? $clog2(M) : 1);
	localparam signed [31:0] VW = (V > 1 ? $clog2(V) : 1);
	localparam signed [31:0] WSW = (WS > 1 ? $clog2(WS) : 1);
	localparam signed [31:0] NB = ((M + V) + (2 * WS)) + 1;
	localparam signed [31:0] basalt_pkg_BASALT_BEAT_W = 3;
	localparam signed [31:0] BW = basalt_pkg_BASALT_BEAT_W;
	localparam signed [31:0] SW = DW / 8;
	input wire clk;
	input wire rst_n;
	input wire [IW - 1:0] s_axi_awid;
	input wire [AW - 1:0] s_axi_awaddr;
	input wire [7:0] s_axi_awlen;
	input wire [2:0] s_axi_awsize;
	input wire [1:0] s_axi_awburst;
	input wire s_axi_awlock;
	input wire [3:0] s_axi_awcache;
	input wire [2:0] s_axi_awprot;
	input wire [3:0] s_axi_awqos;
	input wire [3:0] s_axi_awregion;
	input wire [UW - 1:0] s_axi_awuser;
	input wire s_axi_awvalid;
	output wire s_axi_awready;
	input wire [DW - 1:0] s_axi_wdata;
	input wire [SW - 1:0] s_axi_wstrb;
	input wire s_axi_wlast;
	input wire [UW - 1:0] s_axi_wuser;
	input wire s_axi_wvalid;
	output wire s_axi_wready;
	output wire [IW - 1:0] s_axi_bid;
	output wire [1:0] s_axi_bresp;
	output wire [UW - 1:0] s_axi_buser;
	output wire s_axi_bvalid;
	input wire s_axi_bready;
	output wire en_o;
	output wire [NB - 1:0] busy_o;
	input wire [NR - 1:0] elig_i;
	input wire [(NR * AW) - 1:0] e_addr_i;
	input wire [(NR * 8) - 1:0] e_len_i;
	input wire [(NR * 3) - 1:0] e_size_i;
	input wire [(NR * 2) - 1:0] e_burst_i;
	input wire [(NR * 4) - 1:0] e_cache_i;
	input wire [(NR * 3) - 1:0] e_prot_i;
	input wire [(NR * 4) - 1:0] e_qos_i;
	input wire [(NR * 4) - 1:0] e_region_i;
	input wire [(NR * UW) - 1:0] e_user_i;
	input wire [(NR * 2) - 1:0] e_cls_i;
	input wire [(NR * LINE_W) - 1:0] e_lo_i;
	input wire [(NR * LINE_W) - 1:0] e_hi_i;
	output wire vd_valid;
	output wire [EW - 1:0] vd_entry;
	output reg [1:0] vd_kind;
	output wire [NB - 1:0] vd_wv;
	output wire [SET_W - 1:0] vd_set;
	output wire [WAY_W - 1:0] vd_way;
	input wire [NR - 1:0] hq_i;
	input wire [(NR * SET_W) - 1:0] hset_i;
	input wire [(NR * WAY_W) - 1:0] hway_i;
	output wire mw_valid;
	output wire [EW - 1:0] mw_entry;
	output wire [DW - 1:0] mw_data;
	output wire [1:0] mw_resp;
	input wire [NR - 1:0] pass_space_i;
	output wire [SET_W - 1:0] tg_rd_set;
	input wire [WAYS - 1:0] tg_rd_valid;
	input wire [WAYS - 1:0] tg_rd_dirty;
	input wire [(WAYS * TAG_W) - 1:0] tg_rd_tag;
	output reg [WAYS - 1:0] tg_wr_mask;
	output reg [SET_W - 1:0] tg_wr_set;
	output reg tg_wr_valid;
	output reg tg_wr_dirty;
	output reg [TAG_W - 1:0] tg_wr_tag;
	output wire repl_req;
	output wire [SET_W - 1:0] repl_set;
	input wire [WAY_W - 1:0] repl_victim_way;
	output wire repl_hit;
	output wire repl_update;
	output wire [WAY_W - 1:0] repl_hit_way;
	output wire da_wr_en;
	output wire [WAYS - 1:0] da_wr_way_onehot;
	output wire [(SET_W + BW) - 1:0] da_wr_addr;
	output wire [DW - 1:0] da_wr_wdata;
	output wire [SW - 1:0] da_wr_be;
	output wire rsv_valid;
	output wire [VW - 1:0] rsv_idx;
	output wire [LINE_W - 1:0] rsv_line;
	output wire [SET_W - 1:0] rsv_set;
	output wire [WAY_W - 1:0] rsv_way;
	input wire [V - 1:0] vic_busy_i;
	input wire [V - 1:0] vic_copied_i;
	input wire [VW - 1:0] vic_rd_e_i;
	input wire [BW:0] vic_rd_n_i;
	input wire vic_cp_idle_i;
	input wire [(V * LINE_W) - 1:0] vic_line_i;
	input wire [(V * SET_W) - 1:0] vic_set_i;
	input wire [(V * WAY_W) - 1:0] vic_way_i;
	output wire pw_valid;
	output wire [AW - 1:0] pw_addr;
	output wire [7:0] pw_len;
	output wire [2:0] pw_size;
	output wire [1:0] pw_burst;
	output wire [3:0] pw_cache;
	output wire [2:0] pw_prot;
	output wire [3:0] pw_qos;
	output wire [3:0] pw_region;
	output wire [UW - 1:0] pw_user;
	input wire pw_take;
	output wire pw_wvalid;
	output wire [DW - 1:0] pw_wdata;
	output wire [SW - 1:0] pw_wstrb;
	output wire pw_wlast;
	input wire pw_wready;
	input wire pw_bvalid;
	input wire [1:0] pw_bresp;
	output wire [IW - 1:0] m_arid;
	output wire [AW - 1:0] m_araddr;
	output wire [7:0] m_arlen;
	output wire [2:0] m_arsize;
	output wire [1:0] m_arburst;
	output wire m_arlock;
	output wire [3:0] m_arcache;
	output wire [2:0] m_arprot;
	output wire [3:0] m_arqos;
	output wire [3:0] m_arregion;
	output wire [UW - 1:0] m_aruser;
	output wire m_arvalid;
	input wire m_arready;
	input wire [IW - 1:0] m_rid;
	input wire [DW - 1:0] m_rdata;
	input wire [1:0] m_rresp;
	input wire m_rlast;
	input wire m_rvalid;
	output wire m_rready;
	output wire ev_rd_hit_o;
	output wire ev_rd_miss_o;
	output wire ev_wr_alloc_o;
	output wire ev_wr_hit_o;
	output wire ev_wr_merge_o;
	output wire ev_pass_rd_o;
	output wire ev_pass_wr_o;
	output wire ev_evict_o;
	output wire ev_mshr_full_o;
	output wire ev_vict_full_o;
	output wire ev_fallback_o;
	output wire ev_mem_rd_o;
	output wire [LINE_W - 1:0] ev_line_o;
	output wire [7:0] ev_aux_o;
	output wire ev_whole_o;
	output wire ev_write_o;
	output wire ev_ep_o;
	output wire ev_dirty_o;
	output wire ev_fill_o;
	output wire [LINE_W - 1:0] ev_fill_line_o;
	output wire [7:0] ev_fill_id_o;
	output wire [M - 1:0] mshr_busy_o;
	input wire [1:0] cfg_spec_mode_i;
	localparam signed [31:0] B_WS = M + V;
	localparam signed [31:0] B_RS = (M + V) + WS;
	localparam signed [31:0] B_WP = ((M + V) + WS) + 1;
	localparam signed [31:0] WBUF_DEPTH = 8 * (1 << $clog2(WS));
	localparam signed [31:0] OVTW = $clog2(SLOT_PICK_T + 1);
	localparam signed [31:0] basalt_pkg_BASALT_AW = 32;
	initial begin
		if (AW != basalt_pkg_BASALT_AW)
			$display("Error [%0t] .flat_build/prep/basalt_ctrl.sv:307:13 - basalt_ctrl.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_ctrl: ADDR_WIDTH is 32 (HAS Table 5.1)");
		if (((SETS & (SETS - 1)) != 0) || (SETS < 2))
			$display("Error [%0t] .flat_build/prep/basalt_ctrl.sv:309:13 - basalt_ctrl.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_ctrl: SETS must be a power of two >= 2");
		if (DW != 64)
			$display("Error [%0t] .flat_build/prep/basalt_ctrl.sv:311:13 - basalt_ctrl.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_ctrl: the bus is the family's 64 bits");
		if (((1 << IW) < (M + 1)) || ((1 << IW) < (V + 1)))
			$display("Error [%0t] .flat_build/prep/basalt_ctrl.sv:313:13 - basalt_ctrl.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_ctrl: AXI_ID_WIDTH must hold MSHR_COUNT + 1 and VICTIM_DEPTH + 1 IDs");
		if (SLOT_PICK_T < 1)
			$display("Error [%0t] .flat_build/prep/basalt_ctrl.sv:315:13 - basalt_ctrl.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_ctrl: SLOT_PICK_T must be >= 1");
		if ((WS < 2) || (WS > 4))
			$display("Error [%0t] .flat_build/prep/basalt_ctrl.sv:317:13 - basalt_ctrl.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_ctrl: WR_SLOTS is 2 to 4");
	end
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	function automatic signed [WSW - 1:0] sv2v_cast_D6ED5_signed;
		input reg signed [WSW - 1:0] inp;
		sv2v_cast_D6ED5_signed = inp;
	endfunction
	function automatic [WSW - 1:0] f_ws_inc;
		input reg [WSW - 1:0] p;
		f_ws_inc = (sv2v_cast_32(p) == (WS - 1) ? {WSW {1'sb0}} : p + sv2v_cast_D6ED5_signed(1));
	endfunction
	function automatic [WSW - 1:0] sv2v_cast_D6ED5;
		input reg [WSW - 1:0] inp;
		sv2v_cast_D6ED5 = inp;
	endfunction
	function automatic [WSW - 1:0] f_ws_age;
		input reg [WSW - 1:0] q;
		input reg [WSW - 1:0] b;
		f_ws_age = (q >= b ? q - b : sv2v_cast_D6ED5((sv2v_cast_32(q) + WS) - sv2v_cast_32(b)));
	endfunction
	function automatic f_overlap;
		input reg [LINE_W - 1:0] alo;
		input reg [LINE_W - 1:0] ahi;
		input reg [LINE_W - 1:0] blo;
		input reg [LINE_W - 1:0] bhi;
		f_overlap = !((ahi < blo) || (bhi < alo));
	endfunction
	reg r_init_done;
	reg [SET_W - 1:0] r_init_set;
	assign en_o = r_init_done;
	reg [M - 1:0] r_m_busy;
	reg [M - 1:0] r_m_vh;
	reg [M - 1:0] r_m_vd;
	reg [M - 1:0] r_m_ar;
	reg [M - 1:0] r_m_err;
	reg [M - 1:0] r_m_inv;
	reg [LINE_W - 1:0] r_m_line [0:M - 1];
	reg [SET_W - 1:0] r_m_set [0:M - 1];
	reg [WAY_W - 1:0] r_m_way [0:M - 1];
	reg [EW - 1:0] r_m_ent [0:M - 1];
	reg [VW - 1:0] r_m_vi [0:M - 1];
	reg [2:0] r_m_beat [0:M - 1];
	reg [M - 1:0] r_m_sp;
	reg [M - 1:0] r_m_drop;
	reg [M - 1:0] r_m_skip;
	reg [M - 1:0] r_m_own;
	wire [M - 1:0] w_m_sp = (SPEC_EN != 0 ? r_m_sp : {M {1'sb0}});
	wire [M - 1:0] w_m_drop = (SPEC_EN != 0 ? r_m_drop : {M {1'sb0}});
	wire [M - 1:0] w_m_skip = (SPEC_EN != 0 ? r_m_skip : {M {1'sb0}});
	wire [M - 1:0] w_m_own = (SPEC_EN != 0 ? r_m_own : r_m_busy);
	reg [2:0] r_ws_st [0:WS - 1];
	reg [IW - 1:0] r_ws_id [0:WS - 1];
	reg [AW - 1:0] r_ws_addr [0:WS - 1];
	reg [7:0] r_ws_len [0:WS - 1];
	reg [2:0] r_ws_size [0:WS - 1];
	reg [1:0] r_ws_burst [0:WS - 1];
	reg [3:0] r_ws_cache [0:WS - 1];
	reg [3:0] r_ws_qos [0:WS - 1];
	reg [3:0] r_ws_region [0:WS - 1];
	reg [2:0] r_ws_prot [0:WS - 1];
	reg [UW - 1:0] r_ws_user [0:WS - 1];
	reg [WS - 1:0] r_ws_ep;
	reg [WS - 1:0] r_ws_whole;
	reg [LINE_W - 1:0] r_ws_lo [0:WS - 1];
	reg [LINE_W - 1:0] r_ws_hi [0:WS - 1];
	reg [LINE_W - 1:0] r_ws_cur [0:WS - 1];
	reg [WS - 1:0] r_ws_wt;
	reg [WS - 1:0] r_ws_wk;
	reg [NB - 1:0] r_ws_wv [0:WS - 1];
	reg [SET_W - 1:0] r_ws_set [0:WS - 1];
	reg [WAY_W - 1:0] r_ws_way [0:WS - 1];
	reg [WS - 1:0] r_ws_vh;
	reg [WS - 1:0] r_ws_go;
	reg [VW - 1:0] r_ws_vi [0:WS - 1];
	reg [2:0] r_ws_k [0:WS - 1];
	reg [1:0] r_ws_resp [0:WS - 1];
	reg [WS - 1:0] r_w_lastin;
	reg [WS - 1:0] r_w_allstrb;
	reg [WS - 1:0] r_ws_try;
	reg [WS - 1:0] r_ws_hev;
	reg [WSW - 1:0] r_wa;
	reg [WSW - 1:0] r_ww;
	reg [WSW - 1:0] r_wd;
	reg [WSW - 1:0] r_wb;
	reg [1:0] r_rs_st;
	reg [EW - 1:0] r_rs_ent;
	reg [LINE_W - 1:0] r_rs_lo;
	reg [LINE_W - 1:0] r_rs_hi;
	reg [LINE_W - 1:0] r_rs_cur;
	reg r_rs_wt;
	reg r_rs_wk;
	reg [NB - 1:0] r_rs_wv;
	reg r_rs_vc;
	reg [WS - 1:0] w_ws_own;
	always @(*) begin : sv2v_autoblock_1
		reg signed [31:0] q;
		if (_sv2v_0)
			;
		for (q = 0; q < WS; q = q + 1)
			w_ws_own[q] = (((r_ws_st[q] == 3'd2) || (r_ws_st[q] == 3'd3)) || (r_ws_st[q] == 3'd4)) || (r_ws_st[q] == 3'd5);
	end
	wire w_rs_own = r_rs_st != 2'd0;
	reg [WS - 1:0] w_wpl;
	reg [WS - 1:0] w_wpw;
	wire [WS - 1:0] w_wp;
	always @(*) begin : sv2v_autoblock_2
		reg signed [31:0] q;
		if (_sv2v_0)
			;
		for (q = 0; q < WS; q = q + 1)
			begin
				w_wpl[q] = (((r_ws_st[q] == 3'd1) && r_ws_wt[q]) && !(|r_ws_wv[q][B_WS+:WS])) && !(|r_ws_wv[q][B_WP+:WS]);
				w_wpw[q] = ((((r_ws_st[q] == 3'd2) && r_ws_wt[q]) && |r_ws_wv[q][M+:V]) && !(|r_ws_wv[q][B_WS+:WS])) && !(|r_ws_wv[q][B_WP+:WS]);
			end
	end
	assign w_wp = w_wpl | w_wpw;
	wire [NB - 1:0] w_busy;
	assign w_busy = {w_wp, w_rs_own, w_ws_own, vic_busy_i, r_m_busy};
	assign busy_o = w_busy;
	assign mshr_busy_o = r_m_busy;
	function automatic f_fence;
		input reg [SET_W - 1:0] s;
		input reg [WAY_W - 1:0] w;
		reg f;
		begin
			f = 1'b0;
			begin : sv2v_autoblock_3
				reg signed [31:0] e;
				for (e = 0; e < NR; e = e + 1)
					if ((hq_i[e] && (hset_i[((NR - 1) - e) * SET_W+:SET_W] == s)) && (hway_i[((NR - 1) - e) * WAY_W+:WAY_W] == w))
						f = 1'b1;
			end
			f_fence = f;
		end
	endfunction
	wire w_wf_wready;
	wire w_wf_vld;
	wire w_wf_pop;
	wire [DW - 1:0] w_wf_data;
	wire [SW - 1:0] w_wf_strb;
	wire w_wf_last;
	wire w_ws_takes_w = ((r_ws_st[r_ww] != 3'd0) && (r_ws_st[r_ww] != 3'd6)) && !r_w_lastin[r_ww];
	assign s_axi_wready = w_wf_wready && w_ws_takes_w;
	wire w_w_hs = s_axi_wvalid && s_axi_wready;
	gaxi_fifo_sync #(
		.DATA_WIDTH((DW + SW) + 1),
		.DEPTH(WBUF_DEPTH)
	) u_wbuf(
		.axi_aclk(clk),
		.axi_aresetn(rst_n),
		.wr_valid(s_axi_wvalid && w_ws_takes_w),
		.wr_ready(w_wf_wready),
		.wr_data({s_axi_wdata, s_axi_wstrb, s_axi_wlast}),
		.rd_ready(w_wf_pop),
		.count(),
		.rd_valid(w_wf_vld),
		.rd_data({w_wf_data, w_wf_strb, w_wf_last})
	);
	assign s_axi_awready = (r_ws_st[r_wa] == 3'd0) && r_init_done;
	wire w_aw_hs = s_axi_awvalid && s_axi_awready;
	reg [1:0] w_ws_cls [0:WS - 1];
	function automatic basalt_pkg_f_wb_alloc;
		input reg [3:0] cache;
		basalt_pkg_f_wb_alloc = (cache[1] && cache[0]) && (cache[3] || cache[2]);
	endfunction
	always @(*) begin : sv2v_autoblock_4
		reg signed [31:0] q;
		if (_sv2v_0)
			;
		for (q = 0; q < WS; q = q + 1)
			if (r_ws_ep[q])
				w_ws_cls[q] = 2'd2;
			else if ((r_ws_whole[q] && basalt_pkg_f_wb_alloc(r_ws_cache[q])) && r_w_allstrb[q])
				w_ws_cls[q] = 2'd0;
			else
				w_ws_cls[q] = 2'd1;
	end
	reg [EW - 1:0] r_rt_ptr;
	reg [OVTW - 1:0] r_rt_ovt;
	reg w_rt_vld;
	reg w_rt_th;
	reg [EW - 1:0] w_rt_e;
	function automatic signed [EW - 1:0] sv2v_cast_CECD5_signed;
		input reg signed [EW - 1:0] inp;
		sv2v_cast_CECD5_signed = inp;
	endfunction
	function automatic signed [OVTW - 1:0] sv2v_cast_9A0BB_signed;
		input reg signed [OVTW - 1:0] inp;
		sv2v_cast_9A0BB_signed = inp;
	endfunction
	always @(*) begin : sv2v_autoblock_5
		reg lo_v;
		reg hi_v;
		reg [EW - 1:0] lo_i;
		reg [EW - 1:0] hi_i;
		reg [EW - 1:0] rr_i;
		if (_sv2v_0)
			;
		lo_v = 1'b0;
		hi_v = 1'b0;
		lo_i = 1'sb0;
		hi_i = 1'sb0;
		begin : sv2v_autoblock_6
			reg signed [31:0] e;
			for (e = NR - 1; e >= 0; e = e - 1)
				if (elig_i[e]) begin
					lo_v = 1'b1;
					lo_i = sv2v_cast_CECD5_signed(e);
					if (sv2v_cast_CECD5_signed(e) >= r_rt_ptr) begin
						hi_v = 1'b1;
						hi_i = sv2v_cast_CECD5_signed(e);
					end
				end
		end
		rr_i = (hi_v ? hi_i : lo_i);
		w_rt_vld = lo_v;
		w_rt_th = (r_rt_ovt == sv2v_cast_9A0BB_signed(SLOT_PICK_T)) || (lo_i == rr_i);
		w_rt_e = (r_rt_ovt == sv2v_cast_9A0BB_signed(SLOT_PICK_T) ? rr_i : lo_i);
	end
	reg [WS - 1:0] w_wsq_cand;
	always @(*) begin : sv2v_autoblock_7
		reg signed [31:0] q;
		if (_sv2v_0)
			;
		for (q = 0; q < WS; q = q + 1)
			begin : sv2v_autoblock_8
				reg older_look;
				older_look = 1'b0;
				begin : sv2v_autoblock_9
					reg signed [31:0] k;
					for (k = 0; k < WS; k = k + 1)
						if ((f_ws_age(sv2v_cast_D6ED5_signed(k), r_wb) < f_ws_age(sv2v_cast_D6ED5_signed(q), r_wb)) && (r_ws_st[k] == 3'd1))
							older_look = 1'b1;
				end
				w_wsq_cand[q] = ((((r_ws_st[q] == 3'd1) && ((r_ws_ep[q] || r_w_lastin[q]) || !r_ws_try[q])) || (r_ws_st[q] == 3'd2)) && ((!r_ws_wt[q] || r_ws_wk[q]) || |(r_ws_wv[q] & ~w_busy))) && !older_look;
			end
	end
	wire w_ws_cand = |w_wsq_cand;
	wire w_ws_pri = |(w_wsq_cand & w_wp);
	reg [WS - 1:0] w_ws_walk;
	always @(*) begin : sv2v_autoblock_10
		reg signed [31:0] q;
		if (_sv2v_0)
			;
		for (q = 0; q < WS; q = q + 1)
			w_ws_walk[q] = r_ws_st[q] == 3'd2;
	end
	reg [WSW - 1:0] w_ws_q;
	always @(*) begin
		if (_sv2v_0)
			;
		w_ws_q = f_ws_inc(r_wb);
		begin : sv2v_autoblock_11
			reg signed [31:0] i;
			for (i = WS - 1; i >= 0; i = i - 1)
				begin : sv2v_autoblock_12
					reg [WSW - 1:0] qi;
					qi = ((sv2v_cast_32(r_wb) + i) >= WS ? sv2v_cast_D6ED5((sv2v_cast_32(r_wb) + i) - WS) : sv2v_cast_D6ED5(sv2v_cast_32(r_wb) + i));
					if ((w_ws_pri ? w_wsq_cand[qi] && (w_wp[qi] || w_ws_walk[qi]) : w_wsq_cand[qi]))
						w_ws_q = qi;
				end
		end
	end
	function automatic [NB - 1:0] sv2v_cast_EFBBB;
		input reg [NB - 1:0] inp;
		sv2v_cast_EFBBB = inp;
	endfunction
	wire [NB - 1:0] W_NOWP = ~(sv2v_cast_EFBBB({WS {1'b1}}) << B_WP);
	wire w_rs_cand = (r_rs_st == 2'd1) && ((!r_rs_wt || r_rs_wk) || |((r_rs_wv & ~w_busy) & W_NOWP));
	wire w_rsc = ((r_rs_st == 2'd1) && r_rs_wt) && r_rs_vc;
	reg w_inv_vld;
	reg [MW - 1:0] w_inv_m;
	function automatic signed [MW - 1:0] sv2v_cast_73DDD_signed;
		input reg signed [MW - 1:0] inp;
		sv2v_cast_73DDD_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_inv_vld = 1'b0;
		w_inv_m = 1'sb0;
		begin : sv2v_autoblock_13
			reg signed [31:0] m;
			for (m = M - 1; m >= 0; m = m - 1)
				if (r_m_inv[m]) begin
					w_inv_vld = 1'b1;
					w_inv_m = sv2v_cast_73DDD_signed(m);
				end
		end
	end
	reg r_lk_b;
	reg r_lk_c;
	reg [1:0] r_lk_kind;
	reg [WSW - 1:0] r_lk_ws;
	reg [EW - 1:0] r_lk_e;
	reg [LINE_W - 1:0] r_lk_line;
	reg [1:0] r_lk_turn;
	reg r_lk_sp;
	reg [MW - 1:0] r_lk_sm;
	wire w_lk_sp = (SPEC_EN != 0) && r_lk_sp;
	wire w_tw_pend = |tg_wr_mask;
	wire w_pick_slot = ((r_init_done && !r_lk_b) && !r_lk_c) && !w_tw_pend;
	wire w_do_inv = w_pick_slot && w_inv_vld;
	reg w_pick;
	reg [1:0] w_pick_kind;
	reg [1:0] w_rr_kind;
	wire w_rs_first = w_rs_cand && (w_rsc || (r_lk_turn == 2'd2));
	function automatic [1:0] sv2v_cast_2;
		input reg [1:0] inp;
		sv2v_cast_2 = inp;
	endfunction
	function automatic signed [31:0] sv2v_cast_32_signed;
		input reg signed [31:0] inp;
		sv2v_cast_32_signed = inp;
	endfunction
	always @(*) begin : sv2v_autoblock_14
		reg [2:0] c;
		if (_sv2v_0)
			;
		c = {w_rs_cand, w_ws_cand, w_rt_vld};
		w_pick = (w_pick_slot && !w_inv_vld) && |c;
		w_rr_kind = 2'd0;
		begin : sv2v_autoblock_15
			reg signed [31:0] i;
			for (i = 2; i >= 0; i = i - 1)
				begin : sv2v_autoblock_16
					reg signed [31:0] k;
					k = (sv2v_cast_32_signed(r_lk_turn) + i) % 3;
					if (c[k])
						w_rr_kind = sv2v_cast_2(k);
				end
		end
		w_pick_kind = (w_rs_first ? 2'd2 : (w_ws_pri ? 2'd1 : w_rr_kind));
	end
	reg [LINE_W - 1:0] w_pick_line;
	always @(*) begin
		if (_sv2v_0)
			;
		case (w_pick_kind)
			2'd0: w_pick_line = e_lo_i[((NR - 1) - w_rt_e) * LINE_W+:LINE_W];
			2'd1: w_pick_line = (r_ws_st[w_ws_q] == 3'd2 ? r_ws_cur[w_ws_q] : r_ws_lo[w_ws_q]);
			default: w_pick_line = r_rs_cur;
		endcase
	end
	assign tg_rd_set = w_pick_line[SET_W - 1:0];
	wire [SET_W - 1:0] S = r_lk_line[SET_W - 1:0];
	wire [TAG_W - 1:0] T = r_lk_line[LINE_W - 1:SET_W];
	reg r_ru_req;
	reg r_ru_upd;
	reg r_ru_hit;
	reg [WAY_W - 1:0] r_ru_way;
	reg [SET_W - 1:0] r_ru_set;
	assign repl_set = (r_ru_upd || r_ru_hit ? r_ru_set : S);
	reg [WAY_W - 1:0] r_c_rvw;
	reg [M - 1:0] r_c_meq;
	reg [M - 1:0] r_c_mset;
	reg [V - 1:0] r_c_veq;
	reg [V - 1:0] r_c_vset;
	reg [WS - 1:0] r_c_inws;
	reg [WS - 1:0] r_c_wsset;
	reg [WS - 1:0] r_c_ovws_rt;
	reg [WS - 1:0] r_c_wpset;
	reg [WS - 1:0] r_c_ovws_ws;
	reg r_c_inrs;
	reg r_c_ovws_rs;
	reg [WAYS - 1:0] b_hv;
	reg [WAYS - 1:0] b_res;
	reg b_hit;
	reg [WAY_W - 1:0] b_hway;
	reg [NB - 1:0] b_own;
	reg [NB - 1:0] b_resown;
	reg b_m_free;
	reg b_v_free;
	reg [MW - 1:0] b_m_idx;
	reg [VW - 1:0] b_v_idx;
	reg b_noway;
	reg b_fb;
	reg [WAY_W - 1:0] b_vw;
	function automatic signed [WAY_W - 1:0] sv2v_cast_19C97_signed;
		input reg signed [WAY_W - 1:0] inp;
		sv2v_cast_19C97_signed = inp;
	endfunction
	function automatic signed [VW - 1:0] sv2v_cast_57546_signed;
		input reg signed [VW - 1:0] inp;
		sv2v_cast_57546_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		b_hv = 1'sb0;
		b_hit = 1'b0;
		b_hway = 1'sb0;
		begin : sv2v_autoblock_17
			reg signed [31:0] w;
			for (w = WAYS - 1; w >= 0; w = w - 1)
				if (tg_rd_valid[w] && (tg_rd_tag[((WAYS - 1) - w) * TAG_W+:TAG_W] == T)) begin
					b_hv[w] = 1'b1;
					b_hit = 1'b1;
					b_hway = sv2v_cast_19C97_signed(w);
				end
		end
		b_own = 1'sb0;
		b_resown = 1'sb0;
		b_res = 1'sb0;
		begin : sv2v_autoblock_18
			reg signed [31:0] m;
			for (m = 0; m < M; m = m + 1)
				begin
					b_own[m] = w_m_own[m] && r_c_meq[m];
					if (w_m_own[m] && r_c_mset[m]) begin
						b_resown[m] = 1'b1;
						b_res[r_m_way[m]] = 1'b1;
					end
				end
		end
		begin : sv2v_autoblock_19
			reg signed [31:0] v;
			for (v = 0; v < V; v = v + 1)
				begin
					b_own[M + v] = vic_busy_i[v] && r_c_veq[v];
					if ((vic_busy_i[v] && !vic_copied_i[v]) && r_c_vset[v]) begin
						b_resown[M + v] = 1'b1;
						b_res[vic_way_i[((V - 1) - v) * WAY_W+:WAY_W]] = 1'b1;
					end
				end
		end
		begin : sv2v_autoblock_20
			reg signed [31:0] q;
			for (q = 0; q < WS; q = q + 1)
				begin
					b_own[B_WS + q] = w_ws_own[q] && r_c_inws[q];
					if ((r_ws_st[q] == 3'd3) && r_c_wsset[q]) begin
						b_resown[B_WS + q] = 1'b1;
						b_res[r_ws_way[q]] = 1'b1;
					end
				end
		end
		b_own[B_RS] = w_rs_own && r_c_inrs;
		if (r_lk_kind == 2'd1)
			b_own[B_WS + sv2v_cast_32_signed(r_lk_ws)] = 1'b0;
		if (r_lk_kind == 2'd2)
			b_own[B_RS] = 1'b0;
		b_m_free = 1'b0;
		b_m_idx = 1'sb0;
		begin : sv2v_autoblock_21
			reg signed [31:0] m;
			for (m = M - 1; m >= 0; m = m - 1)
				if (!r_m_busy[m]) begin
					b_m_free = 1'b1;
					b_m_idx = sv2v_cast_73DDD_signed(m);
				end
		end
		b_v_free = 1'b0;
		b_v_idx = 1'sb0;
		begin : sv2v_autoblock_22
			reg signed [31:0] v;
			for (v = V - 1; v >= 0; v = v - 1)
				if (!vic_busy_i[v]) begin
					b_v_free = 1'b1;
					b_v_idx = sv2v_cast_57546_signed(v);
				end
		end
		b_noway = 1'b0;
		b_fb = 1'b0;
		b_vw = r_c_rvw;
		if (b_res[r_c_rvw]) begin
			b_noway = 1'b1;
			begin : sv2v_autoblock_23
				reg signed [31:0] w;
				for (w = WAYS - 1; w >= 0; w = w - 1)
					if (!b_res[w]) begin
						b_noway = 1'b0;
						b_fb = 1'b1;
						b_vw = sv2v_cast_19C97_signed(w);
					end
			end
		end
	end
	wire b_hdirty = tg_rd_dirty[b_hway];
	reg r_c_hit;
	reg r_c_hdirty;
	reg [WAY_W - 1:0] r_c_hway;
	reg [WAYS - 1:0] r_c_tv;
	reg [WAYS - 1:0] r_c_td;
	reg [(WAYS * TAG_W) - 1:0] r_c_tags;
	reg [1:0] r_c_cls;
	reg [LINE_W - 1:0] r_c_lo;
	reg [LINE_W - 1:0] r_c_hi;
	reg r_c_lastin;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_c_hit <= 1'b0;
			r_c_hdirty <= 1'b0;
			r_c_hway <= 1'sb0;
			r_c_rvw <= 1'sb0;
			r_c_tv <= 1'sb0;
			r_c_td <= 1'sb0;
			r_c_cls <= 2'd0;
			r_c_lo <= 1'sb0;
			r_c_hi <= 1'sb0;
			r_c_lastin <= 1'b0;
			r_c_meq <= 1'sb0;
			r_c_mset <= 1'sb0;
			r_c_veq <= 1'sb0;
			r_c_vset <= 1'sb0;
			r_c_inws <= 1'sb0;
			r_c_inrs <= 1'b0;
			r_c_wsset <= 1'sb0;
			r_c_wpset <= 1'sb0;
			r_c_ovws_rt <= 1'sb0;
			r_c_ovws_rs <= 1'b0;
			r_c_ovws_ws <= 1'sb0;
		end
		else if (r_lk_b) begin
			r_c_hit <= b_hit;
			r_c_hdirty <= b_hdirty;
			r_c_hway <= b_hway;
			r_c_rvw <= repl_victim_way;
			r_c_tv <= tg_rd_valid;
			r_c_td <= tg_rd_dirty;
			r_c_cls <= (r_lk_kind == 2'd0 ? e_cls_i[((NR - 1) - r_lk_e) * 2+:2] : w_ws_cls[r_lk_ws]);
			r_c_lo <= e_lo_i[((NR - 1) - r_lk_e) * LINE_W+:LINE_W];
			r_c_hi <= e_hi_i[((NR - 1) - r_lk_e) * LINE_W+:LINE_W];
			r_c_lastin <= r_w_lastin[r_lk_ws];
			begin : sv2v_autoblock_24
				reg signed [31:0] m;
				for (m = 0; m < M; m = m + 1)
					begin
						r_c_meq[m] <= r_m_line[m] == r_lk_line;
						r_c_mset[m] <= r_m_set[m] == S;
					end
			end
			begin : sv2v_autoblock_25
				reg signed [31:0] v;
				for (v = 0; v < V; v = v + 1)
					begin
						r_c_veq[v] <= vic_line_i[((V - 1) - v) * LINE_W+:LINE_W] == r_lk_line;
						r_c_vset[v] <= vic_set_i[((V - 1) - v) * SET_W+:SET_W] == S;
					end
			end
			begin : sv2v_autoblock_26
				reg signed [31:0] q;
				for (q = 0; q < WS; q = q + 1)
					begin
						r_c_inws[q] <= (r_lk_line >= r_ws_lo[q]) && (r_lk_line <= r_ws_hi[q]);
						r_c_wsset[q] <= r_ws_set[q] == S;
						r_c_wpset[q] <= r_ws_lo[q][SET_W - 1:0] == S;
						r_c_ovws_rt[q] <= f_overlap(e_lo_i[((NR - 1) - r_lk_e) * LINE_W+:LINE_W], e_hi_i[((NR - 1) - r_lk_e) * LINE_W+:LINE_W], r_ws_lo[q], r_ws_hi[q]);
						r_c_ovws_ws[q] <= (sv2v_cast_D6ED5_signed(q) != r_lk_ws) && f_overlap(r_ws_lo[r_lk_ws], r_ws_hi[r_lk_ws], r_ws_lo[q], r_ws_hi[q]);
					end
			end
			r_c_inrs <= (r_lk_line >= r_rs_lo) && (r_lk_line <= r_rs_hi);
			r_c_ovws_rs <= f_overlap(r_ws_lo[r_lk_ws], r_ws_hi[r_lk_ws], r_rs_lo, r_rs_hi);
		end
	always @(posedge clk)
		if (r_lk_b)
			r_c_tags <= tg_rd_tag;
	wire w_hit = r_c_hit;
	wire w_hdirty = r_c_hdirty;
	wire [WAY_W - 1:0] w_hway = r_c_hway;
	wire w_v_free = b_v_free;
	wire w_noway = b_noway;
	wire w_fb = b_fb;
	wire [WAY_W - 1:0] w_vw = b_vw;
	wire w_vdirty = r_c_tv[b_vw] && r_c_td[b_vw];
	wire [NB - 1:0] w_own = b_own;
	wire [NB - 1:0] w_resown = b_resown;
	wire w_m_vd0 = !w_vdirty && !f_fence(S, w_vw);
	wire w_m_vde = (!w_vdirty || vic_cp_idle_i) && !f_fence(S, w_vw);
	wire w_m_free = b_m_free || w_lk_sp;
	wire [MW - 1:0] w_m_idx = (w_lk_sp ? r_lk_sm : b_m_idx);
	wire [VW - 1:0] w_v_idx = b_v_idx;
	wire [NB - 1:0] W_MSHRS = sv2v_cast_EFBBB({M {1'b1}});
	wire [NB - 1:0] W_VICS = sv2v_cast_EFBBB({V {1'b1}}) << M;
	function automatic signed [NB - 1:0] sv2v_cast_EFBBB_signed;
		input reg signed [NB - 1:0] inp;
		sv2v_cast_EFBBB_signed = inp;
	endfunction
	wire [NB - 1:0] W_RSB = sv2v_cast_EFBBB_signed(1) << B_RS;
	wire w_lk_ws_walk = r_ws_st[r_lk_ws] == 3'd2;
	wire [WS - 1:0] w_ows_rt = w_ws_own & r_c_ovws_rt;
	wire [WS - 1:0] w_ows_ws = w_ws_own & r_c_ovws_ws;
	wire [NB - 1:0] W_OWS_RT = sv2v_cast_EFBBB(w_ows_rt) << B_WS;
	wire [NB - 1:0] W_OWS_WS = sv2v_cast_EFBBB(w_ows_ws) << B_WS;
	reg [WS - 1:0] w_wpb_vic;
	always @(*) begin : sv2v_autoblock_27
		reg signed [31:0] q;
		if (_sv2v_0)
			;
		for (q = 0; q < WS; q = q + 1)
			w_wpb_vic[q] = w_wp[q] && |(r_ws_wv[q] & W_VICS);
	end
	wire [WS - 1:0] w_wpb_set = w_wpl & r_c_wpset;
	reg [WS - 1:0] w_wpb_old;
	always @(*) begin : sv2v_autoblock_28
		reg signed [31:0] q;
		if (_sv2v_0)
			;
		for (q = 0; q < WS; q = q + 1)
			w_wpb_old[q] = w_wpb_vic[q] && (f_ws_age(sv2v_cast_D6ED5_signed(q), r_wb) < f_ws_age(r_lk_ws, r_wb));
	end
	wire w_ws_vblk = (r_lk_kind == 2'd1) && |w_wpb_old;
	wire w_rs_vblk = w_rsc && (r_lk_kind != 2'd2);
	wire [WS - 1:0] w_wpb_rt = w_wpb_set | (w_wpb_vic & {WS {w_vdirty}});
	wire [WS - 1:0] w_wpb_ovl = w_wpl & r_c_ovws_rt;
	wire [WS - 1:0] w_wpb_ep = w_wpb_ovl | w_wpb_vic;
	reg [3:0] w_act;
	reg [NB - 1:0] w_wv;
	reg [1:0] w_cls;
	reg w_why_mshr;
	reg w_why_vic;
	always @(*) begin
		if (_sv2v_0)
			;
		w_act = 4'd0;
		w_wv = 1'sb0;
		w_why_mshr = 1'b0;
		w_why_vic = 1'b0;
		w_cls = r_c_cls;
		if (r_lk_c) begin
			if (((r_lk_kind == 2'd1) && w_lk_ws_walk) || (r_lk_kind == 2'd2)) begin
				if (|w_own) begin
					w_act = 4'd1;
					w_wv = w_own;
				end
				else if (w_hit && w_hdirty) begin
					if ((w_v_free && !w_ws_vblk) && !w_rs_vblk) begin
						w_act = 4'd7;
						w_wv = sv2v_cast_EFBBB_signed(1) << (M + sv2v_cast_32_signed(w_v_idx));
					end
					else if (w_v_free && w_ws_vblk) begin
						w_act = 4'd1;
						w_wv = sv2v_cast_EFBBB(w_wpb_old) << B_WP;
					end
					else if (w_v_free) begin
						w_act = 4'd1;
						w_wv = W_VICS;
					end
					else begin
						w_act = 4'd1;
						w_wv = W_VICS;
						w_why_vic = 1'b1;
					end
				end
				else if (w_hit)
					w_act = 4'd6;
				else
					w_act = 4'd8;
			end
			else if (w_cls == 2'd2) begin
				if (r_lk_kind == 2'd0) begin
					if (w_rs_own) begin
						w_act = 4'd1;
						w_wv = W_RSB;
					end
					else if (|w_ows_rt) begin
						w_act = 4'd1;
						w_wv = W_OWS_RT;
					end
					else if (|w_wpb_ep) begin
						w_act = 4'd1;
						w_wv = sv2v_cast_EFBBB(w_wpb_ep) << B_WP;
					end
					else
						w_act = 4'd5;
				end
				else if (w_rs_own && r_c_ovws_rs) begin
					w_act = 4'd1;
					w_wv = W_RSB;
				end
				else if (|w_ows_ws) begin
					w_act = 4'd1;
					w_wv = W_OWS_WS;
				end
				else
					w_act = 4'd5;
			end
			else if (|w_own) begin
				w_act = 4'd1;
				w_wv = w_own;
			end
			else if (w_hit)
				w_act = 4'd2;
			else if ((r_lk_kind == 2'd1) && !r_c_lastin)
				w_act = 4'd9;
			else if (w_cls == 2'd0) begin
				if ((r_lk_kind == 2'd0) && !w_m_free) begin
					w_act = 4'd1;
					w_wv = W_MSHRS;
					w_why_mshr = 1'b1;
				end
				else if (w_noway) begin
					w_act = 4'd1;
					w_wv = w_resown;
				end
				else if (w_vdirty && !w_v_free) begin
					w_act = 4'd1;
					w_wv = W_VICS;
					w_why_vic = 1'b1;
				end
				else if (w_vdirty && w_rs_vblk) begin
					w_act = 4'd1;
					w_wv = W_VICS;
				end
				else if (w_vdirty && w_ws_vblk) begin
					w_act = 4'd1;
					w_wv = sv2v_cast_EFBBB(w_wpb_old) << B_WP;
				end
				else if ((r_lk_kind == 2'd0) && |w_wpb_rt) begin
					w_act = 4'd1;
					w_wv = sv2v_cast_EFBBB(w_wpb_rt) << B_WP;
				end
				else
					w_act = 4'd3;
			end
			else if ((r_lk_kind == 2'd0) && w_rs_own) begin
				w_act = 4'd1;
				w_wv = W_RSB;
			end
			else if ((r_lk_kind == 2'd0) && |w_wpb_ovl) begin
				w_act = 4'd1;
				w_wv = sv2v_cast_EFBBB(w_wpb_ovl) << B_WP;
			end
			else
				w_act = 4'd4;
		end
	end
	wire w_rt_b = r_lk_c && (r_lk_kind == 2'd0);
	wire w_ws_b = r_lk_c && (r_lk_kind == 2'd1);
	wire w_rs_b = r_lk_c && (r_lk_kind == 2'd2);
	wire w_walk_adv = (w_act == 4'd6) || (w_act == 4'd8);
	wire w_rt_alloc = w_rt_b && (w_act == 4'd3);
	wire w_ws_alloc = w_ws_b && (w_act == 4'd3);
	wire w_rsv = ((w_act == 4'd3) && w_vdirty) || (w_act == 4'd7);
	assign vd_valid = w_rt_b && (w_act != 4'd0);
	assign vd_entry = r_lk_e;
	assign vd_wv = w_wv;
	assign vd_set = S;
	assign vd_way = w_hway;
	always @(*) begin
		if (_sv2v_0)
			;
		case (w_act)
			4'd2: vd_kind = 2'd1;
			4'd3: vd_kind = 2'd2;
			4'd4, 4'd5: vd_kind = 2'd3;
			default: vd_kind = 2'd0;
		endcase
	end
	assign rsv_valid = w_rsv;
	assign rsv_idx = w_v_idx;
	assign rsv_line = (w_act == 4'd7 ? r_lk_line : {r_c_tags[((WAYS - 1) - w_vw) * TAG_W+:TAG_W], S});
	assign rsv_set = S;
	assign rsv_way = (w_act == 4'd7 ? w_hway : w_vw);
	reg [WAYS - 1:0] w_tw_mask;
	reg [SET_W - 1:0] w_tw_set;
	reg w_tw_valid;
	reg w_tw_dirty;
	function automatic signed [WAYS - 1:0] sv2v_cast_2566D_signed;
		input reg signed [WAYS - 1:0] inp;
		sv2v_cast_2566D_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_tw_mask = 1'sb0;
		w_tw_set = S;
		w_tw_valid = 1'b0;
		w_tw_dirty = 1'b0;
		if (!r_init_done) begin
			w_tw_mask = 1'sb1;
			w_tw_set = r_init_set;
		end
		else if (w_do_inv) begin
			w_tw_mask = sv2v_cast_2566D_signed(1) << r_m_way[w_inv_m];
			w_tw_set = r_m_set[w_inv_m];
		end
		else
			case (w_act)
				4'd2:
					if (w_ws_b) begin
						w_tw_mask = sv2v_cast_2566D_signed(1) << w_hway;
						w_tw_valid = 1'b1;
						w_tw_dirty = 1'b1;
					end
				4'd3: begin
					w_tw_mask = sv2v_cast_2566D_signed(1) << w_vw;
					w_tw_valid = 1'b1;
					w_tw_dirty = w_ws_b;
				end
				4'd6, 4'd7: w_tw_mask = sv2v_cast_2566D_signed(1) << w_hway;
				default:
					;
			endcase
	end
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			tg_wr_mask <= 1'sb0;
			tg_wr_set <= 1'sb0;
			tg_wr_valid <= 1'b0;
			tg_wr_dirty <= 1'b0;
			tg_wr_tag <= 1'sb0;
		end
		else begin
			tg_wr_mask <= w_tw_mask;
			tg_wr_set <= w_tw_set;
			tg_wr_valid <= w_tw_valid;
			tg_wr_dirty <= w_tw_dirty;
			tg_wr_tag <= T;
		end
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_ru_req <= 1'b0;
			r_ru_upd <= 1'b0;
			r_ru_hit <= 1'b0;
			r_ru_way <= 1'sb0;
			r_ru_set <= 1'sb0;
		end
		else begin
			r_ru_req <= w_act == 4'd3;
			r_ru_upd <= w_act == 4'd3;
			r_ru_hit <= w_act == 4'd2;
			r_ru_way <= (w_act == 4'd3 ? w_vw : w_hway);
			r_ru_set <= S;
		end
	assign repl_req = r_ru_req;
	assign repl_update = r_ru_upd;
	assign repl_hit = r_ru_hit;
	assign repl_hit_way = r_ru_way;
	reg r_ar_vld;
	reg r_ar_pass;
	reg [MW - 1:0] r_ar_m;
	reg [MW:0] r_ar_ptr;
	reg w_arc_vld;
	reg w_arc_pass;
	reg [MW - 1:0] w_arc_m;
	wire w_sp_go;
	wire [MW - 1:0] w_sp_m;
	wire w_sp_learn;
	generate
		if (SPEC_EN != 0) begin : g_spec
			reg w_gate;
			reg w_pk_free;
			reg [MW - 1:0] w_pk_m;
			reg [3:0] r_sp_hist;
			reg [3:0] r_sp_vhist;
			reg [NR - 1:0] r_sp_tried;
			always @(posedge clk or negedge rst_n)
				if (!rst_n) begin
					r_sp_hist <= 1'sb0;
					r_sp_vhist <= 1'sb0;
					r_sp_tried <= 1'sb0;
				end
				else begin
					if (w_sp_learn) begin
						r_sp_hist <= {r_sp_hist[2:0], w_act == 4'd3};
						r_sp_vhist <= {r_sp_vhist[2:0], (w_act == 4'd3) && !w_m_vd0};
					end
					if (w_rt_b)
						r_sp_tried[r_lk_e] <= (w_act == 4'd1) && (w_lk_sp || r_sp_tried[r_lk_e]);
				end
			always @(*) begin
				if (_sv2v_0)
					;
				w_gate = !(|vic_busy_i);
				begin : sv2v_autoblock_29
					reg signed [31:0] q;
					for (q = 0; q < WS; q = q + 1)
						if ((r_ws_st[q] == 3'd4) || (r_ws_st[q] == 3'd5))
							w_gate = 1'b0;
				end
				w_pk_free = 1'b0;
				w_pk_m = 1'sb0;
				begin : sv2v_autoblock_30
					reg signed [31:0] m;
					for (m = M - 1; m >= 0; m = m - 1)
						if (!r_m_busy[m]) begin
							w_pk_free = 1'b1;
							w_pk_m = sv2v_cast_73DDD_signed(m);
						end
				end
			end
			wire w_mode_on = (cfg_spec_mode_i == 2'd2) || (((cfg_spec_mode_i != 2'd0) && |r_sp_hist) && (cfg_spec_mode_i[1] || !(|r_sp_vhist)));
			assign w_sp_go = ((((((w_pick && (w_pick_kind == 2'd0)) && (e_cls_i[((NR - 1) - w_rt_e) * 2+:2] == 2'd0)) && !r_sp_tried[w_rt_e]) && w_mode_on) && w_gate) && w_pk_free) && !r_ar_vld;
			assign w_sp_m = w_pk_m;
		end
		else begin : g_nospec
			assign w_sp_go = 1'b0;
			assign w_sp_m = 1'sb0;
			wire w_unused_sp = |cfg_spec_mode_i ^ w_sp_learn;
		end
	endgenerate
	wire w_sp_res = w_rt_b && w_lk_sp;
	wire w_sp_adopt = w_rt_alloc && w_lk_sp;
	wire w_sp_drop = w_sp_res && !w_rt_alloc;
	assign w_sp_learn = (w_rt_b && (r_c_cls == 2'd0)) && ((w_act == 4'd2) || (w_act == 4'd3));
	function automatic signed [((MW + 0) >= 0 ? MW + 1 : 1 - (MW + 0)) - 1:0] sv2v_cast_5C329_signed;
		input reg signed [((MW + 0) >= 0 ? MW + 1 : 1 - (MW + 0)) - 1:0] inp;
		sv2v_cast_5C329_signed = inp;
	endfunction
	always @(*) begin : sv2v_autoblock_31
		reg lo_v;
		reg hi_v;
		reg [MW:0] lo_i;
		reg [MW:0] hi_i;
		reg [MW:0] sel;
		if (_sv2v_0)
			;
		lo_v = 1'b0;
		hi_v = 1'b0;
		lo_i = 1'sb0;
		hi_i = 1'sb0;
		begin : sv2v_autoblock_32
			reg signed [31:0] c;
			for (c = M; c >= 0; c = c - 1)
				begin : sv2v_autoblock_33
					reg el;
					el = (c == M ? r_rs_st == 2'd2 : ((((r_m_busy[c] && r_m_vd[c]) && !r_m_ar[c]) && !r_m_inv[c]) && !w_m_skip[c]) || (((w_rt_alloc && !w_sp_adopt) && (sv2v_cast_73DDD_signed(c) == w_m_idx)) && w_m_vde));
					if (el) begin
						lo_v = 1'b1;
						lo_i = sv2v_cast_5C329_signed(c);
						if (sv2v_cast_5C329_signed(c) >= r_ar_ptr) begin
							hi_v = 1'b1;
							hi_i = sv2v_cast_5C329_signed(c);
						end
					end
				end
		end
		sel = (hi_v ? hi_i : lo_i);
		w_arc_vld = (lo_v && !r_ar_vld) && !w_sp_go;
		w_arc_pass = sv2v_cast_32(sel) == M;
		w_arc_m = sel[MW - 1:0];
	end
	assign m_arvalid = r_ar_vld;
	function automatic signed [IW - 1:0] sv2v_cast_83959_signed;
		input reg signed [IW - 1:0] inp;
		sv2v_cast_83959_signed = inp;
	endfunction
	function automatic [IW - 1:0] sv2v_cast_83959;
		input reg [IW - 1:0] inp;
		sv2v_cast_83959 = inp;
	endfunction
	assign m_arid = (r_ar_pass ? sv2v_cast_83959_signed(M) : sv2v_cast_83959(r_ar_m));
	assign m_araddr = (r_ar_pass ? e_addr_i[((NR - 1) - r_rs_ent) * AW+:AW] : {r_m_line[r_ar_m], 6'sd0});
	assign m_arlen = (r_ar_pass ? e_len_i[((NR - 1) - r_rs_ent) * 8+:8] : 8'd7);
	assign m_arsize = (r_ar_pass ? e_size_i[((NR - 1) - r_rs_ent) * 3+:3] : 3'd3);
	localparam [1:0] basalt_pkg_BASALT_BURST_INCR = 2'b01;
	assign m_arburst = (r_ar_pass ? e_burst_i[((NR - 1) - r_rs_ent) * 2+:2] : basalt_pkg_BASALT_BURST_INCR);
	assign m_arlock = 1'b0;
	assign m_arcache = (r_ar_pass ? e_cache_i[((NR - 1) - r_rs_ent) * 4+:4] : 4'b1111);
	assign m_arprot = (r_ar_pass ? e_prot_i[((NR - 1) - r_rs_ent) * 3+:3] : 3'b000);
	assign m_arqos = (r_ar_pass ? e_qos_i[((NR - 1) - r_rs_ent) * 4+:4] : 4'b0000);
	assign m_arregion = (r_ar_pass ? e_region_i[((NR - 1) - r_rs_ent) * 4+:4] : 4'b0000);
	assign m_aruser = (r_ar_pass ? e_user_i[((NR - 1) - r_rs_ent) * UW+:UW] : {UW {1'sb0}});
	assign ev_mem_rd_o = m_arvalid && m_arready;
	wire w_r_fill = m_rvalid && (sv2v_cast_32(m_rid) < M);
	wire w_r_pass = m_rvalid && (sv2v_cast_32(m_rid) == M);
	wire [MW - 1:0] w_r_m = m_rid[MW - 1:0];
	localparam [1:0] basalt_pkg_BASALT_RESP_EXOKAY = 2'b01;
	localparam [1:0] basalt_pkg_BASALT_RESP_OKAY = 2'b00;
	wire [1:0] w_r_resp = (m_rresp == basalt_pkg_BASALT_RESP_EXOKAY ? basalt_pkg_BASALT_RESP_OKAY : m_rresp);
	reg r_wp_prio;
	reg [3:0] r_wp_cnt;
	localparam [1:0] basalt_pkg_BASALT_BURST_WRAP = 2'b10;
	function automatic [2:0] basalt_pkg_f_mask;
		input reg [7:0] len;
		input reg [1:0] burst;
		basalt_pkg_f_mask = (burst == basalt_pkg_BASALT_BURST_WRAP ? len[2:0] : 3'b111);
	endfunction
	function automatic [2:0] basalt_pkg_f_word;
		input reg [2:0] start;
		input reg [2:0] mask;
		input reg [2:0] k;
		reg [2:0] nxt;
		begin
			nxt = start + k;
			basalt_pkg_f_word = (start & ~mask) | (nxt & mask);
		end
	endfunction
	wire [2:0] w_ws_beat = basalt_pkg_f_word(r_ws_addr[r_wd][5-:BW], basalt_pkg_f_mask(r_ws_len[r_wd], r_ws_burst[r_wd]), r_ws_k[r_wd]);
	function automatic [3:0] sv2v_cast_4;
		input reg [3:0] inp;
		sv2v_cast_4 = inp;
	endfunction
	wire w_ws_vsafe = (!r_ws_vh[r_wd] || vic_copied_i[r_ws_vi[r_wd]]) || ((vic_rd_e_i == r_ws_vi[r_wd]) && (sv2v_cast_4(w_ws_beat) < vic_rd_n_i));
	wire w_ws_wreq = (((r_ws_st[r_wd] == 3'd3) && r_ws_go[r_wd]) && w_wf_vld) && w_ws_vsafe;
	wire w_r_drop = w_r_fill && w_m_drop[w_r_m];
	wire w_r_skip = w_r_fill && w_m_skip[w_r_m];
	wire w_r_fok = ((w_r_fill && !w_m_drop[w_r_m]) && !w_m_sp[w_r_m]) && !w_m_skip[w_r_m];
	wire w_gnt_ws = w_ws_wreq && (r_wp_prio || !w_r_fok);
	wire w_gnt_fill = w_r_fok && !w_gnt_ws;
	function automatic [7:0] sv2v_cast_8;
		input reg [7:0] inp;
		sv2v_cast_8 = inp;
	endfunction
	wire w_ws_wlast = w_gnt_ws && (sv2v_cast_8(r_ws_k[r_wd]) == r_ws_len[r_wd]);
	assign m_rready = (w_r_fill ? (w_gnt_fill || w_r_drop) || w_r_skip : (w_r_pass ? pass_space_i[r_rs_ent] : 1'b1));
	wire w_fill_hs = w_r_fill && w_gnt_fill;
	wire w_pass_hs = w_r_pass && pass_space_i[r_rs_ent];
	assign mw_valid = w_fill_hs || w_pass_hs;
	assign mw_entry = (w_fill_hs ? r_m_ent[w_r_m] : r_rs_ent);
	assign mw_data = m_rdata;
	assign mw_resp = w_r_resp;
	assign da_wr_en = w_gnt_ws || w_fill_hs;
	assign da_wr_way_onehot = sv2v_cast_2566D_signed(1) << (w_gnt_ws ? r_ws_way[r_wd] : r_m_way[w_r_m]);
	assign da_wr_addr = (w_gnt_ws ? {r_ws_set[r_wd], w_ws_beat} : {r_m_set[w_r_m], r_m_beat[w_r_m]});
	assign da_wr_wdata = (w_gnt_ws ? w_wf_data : m_rdata);
	assign da_wr_be = (w_gnt_ws ? w_wf_strb : {SW {1'sb1}});
	reg w_pw_free;
	reg [WSW - 1:0] w_pw_q;
	always @(*) begin
		if (_sv2v_0)
			;
		w_pw_free = 1'b1;
		w_pw_q = 1'sb0;
		begin : sv2v_autoblock_34
			reg signed [31:0] q;
			for (q = 0; q < WS; q = q + 1)
				if (r_ws_st[q] == 3'd5) begin
					if (sv2v_cast_D6ED5_signed(q) != r_wd)
						w_pw_free = 1'b0;
					w_pw_q = sv2v_cast_D6ED5_signed(q);
				end
		end
	end
	assign pw_valid = (r_ws_st[r_wd] == 3'd4) && w_pw_free;
	assign pw_addr = r_ws_addr[r_wd];
	assign pw_len = r_ws_len[r_wd];
	assign pw_size = r_ws_size[r_wd];
	assign pw_burst = r_ws_burst[r_wd];
	assign pw_cache = r_ws_cache[r_wd];
	assign pw_prot = r_ws_prot[r_wd];
	assign pw_qos = r_ws_qos[r_wd];
	assign pw_region = r_ws_region[r_wd];
	assign pw_user = r_ws_user[r_wd];
	assign pw_wvalid = (r_ws_st[r_wd] == 3'd5) && w_wf_vld;
	assign pw_wdata = w_wf_data;
	assign pw_wstrb = w_wf_strb;
	assign pw_wlast = w_wf_last;
	assign w_wf_pop = w_gnt_ws || (pw_wvalid && pw_wready);
	wire w_wd_done = w_ws_wlast || ((pw_wvalid && pw_wready) && w_wf_last);
	assign s_axi_bvalid = (r_ws_st[r_wb] == 3'd6) && !r_ws_hev[r_wb];
	assign s_axi_bid = r_ws_id[r_wb];
	assign s_axi_bresp = r_ws_resp[r_wb];
	assign s_axi_buser = 1'sb0;
	wire w_b_hs = s_axi_bvalid && s_axi_bready;
	assign ev_rd_hit_o = w_rt_b && (w_act == 4'd2);
	assign ev_rd_miss_o = w_rt_alloc;
	assign ev_wr_alloc_o = w_ws_alloc;
	wire w_ws_hit_now = (w_ws_b && (w_act == 4'd2)) && r_c_lastin;
	reg [WS - 1:0] w_hev_q;
	reg [WSW - 1:0] w_hev_s;
	always @(*) begin
		if (_sv2v_0)
			;
		begin : sv2v_autoblock_35
			reg signed [31:0] q;
			for (q = 0; q < WS; q = q + 1)
				w_hev_q[q] = (r_ws_hev[q] && r_w_lastin[q]) && !r_lk_c;
		end
		w_hev_s = f_ws_inc(r_wb);
		begin : sv2v_autoblock_36
			reg signed [31:0] i;
			for (i = WS - 1; i >= 0; i = i - 1)
				begin : sv2v_autoblock_37
					reg [WSW - 1:0] qi;
					qi = ((sv2v_cast_32(r_wb) + i) >= WS ? sv2v_cast_D6ED5((sv2v_cast_32(r_wb) + i) - WS) : sv2v_cast_D6ED5(sv2v_cast_32(r_wb) + i));
					if (w_hev_q[qi])
						w_hev_s = qi;
				end
		end
	end
	wire w_hev_fire = |w_hev_q;
	wire w_hev_line = w_ws_cls[w_hev_s] == 2'd0;
	assign ev_wr_hit_o = (w_ws_hit_now && (w_cls == 2'd0)) || (w_hev_fire && w_hev_line);
	assign ev_wr_merge_o = (w_ws_hit_now && (w_cls != 2'd0)) || (w_hev_fire && !w_hev_line);
	assign ev_pass_rd_o = w_rt_b && ((w_act == 4'd4) || (w_act == 4'd5));
	assign ev_pass_wr_o = w_ws_b && ((w_act == 4'd4) || (w_act == 4'd5));
	assign ev_evict_o = (w_act == 4'd6) || (w_act == 4'd7);
	assign ev_mshr_full_o = w_why_mshr;
	assign ev_vict_full_o = w_why_vic;
	assign ev_fallback_o = (w_act == 4'd3) && w_fb;
	assign ev_line_o = (w_hev_fire ? r_ws_lo[w_hev_s] : r_lk_line);
	assign ev_aux_o = (w_act == 4'd3 ? sv2v_cast_8(w_m_idx) : (w_ws_b ? r_ws_len[r_lk_ws] + 8'd1 : (w_hev_fire ? r_ws_len[w_hev_s] + 8'd1 : sv2v_cast_8(r_lk_e))));
	assign ev_whole_o = (w_hev_fire ? w_hev_line : w_cls == 2'd0);
	assign ev_write_o = w_ws_b || w_hev_fire;
	assign ev_ep_o = w_act == 4'd5;
	assign ev_dirty_o = w_act == 4'd7;
	assign ev_fill_o = (m_arvalid && m_arready) && !r_ar_pass;
	assign ev_fill_line_o = r_m_line[r_ar_m];
	assign ev_fill_id_o = sv2v_cast_8(r_ar_m);
	function automatic signed [LINE_W - 1:0] sv2v_cast_51585_signed;
		input reg signed [LINE_W - 1:0] inp;
		sv2v_cast_51585_signed = inp;
	endfunction
	task automatic ws_verdict;
		input reg signed [31:0] q;
		begin
			r_ws_wk[q] <= 1'b0;
			case (w_act)
				4'd1, 4'd7: begin
					r_ws_wt[q] <= 1'b1;
					r_ws_wv[q] <= w_wv;
				end
				4'd9: begin
					r_ws_try[q] <= 1'b1;
					r_ws_wt[q] <= 1'b0;
				end
				4'd2, 4'd3: begin
					r_ws_st[q] <= 3'd3;
					r_ws_hev[q] <= !r_c_lastin;
					r_ws_set[q] <= S;
					r_ws_way[q] <= (w_act == 4'd2 ? w_hway : w_vw);
					r_ws_vh[q] <= (w_act == 4'd3) && w_vdirty;
					r_ws_vi[q] <= w_v_idx;
					r_ws_go[q] <= !f_fence(S, (w_act == 4'd2 ? w_hway : w_vw));
					r_ws_k[q] <= 1'sb0;
				end
				4'd4: r_ws_st[q] <= 3'd4;
				4'd5: begin
					r_ws_st[q] <= 3'd2;
					r_ws_cur[q] <= r_ws_lo[q];
					r_ws_wt[q] <= 1'b0;
				end
				4'd6, 4'd8: begin
					r_ws_wt[q] <= 1'b0;
					if (r_ws_cur[q] == r_ws_hi[q])
						r_ws_st[q] <= 3'd4;
					else
						r_ws_cur[q] <= r_ws_cur[q] + sv2v_cast_51585_signed(1);
				end
				default:
					;
			endcase
		end
	endtask
	function automatic signed [SET_W - 1:0] sv2v_cast_DCA8A_signed;
		input reg signed [SET_W - 1:0] inp;
		sv2v_cast_DCA8A_signed = inp;
	endfunction
	function automatic [((MW + 0) >= 0 ? MW + 1 : 1 - (MW + 0)) - 1:0] sv2v_cast_5C329;
		input reg [((MW + 0) >= 0 ? MW + 1 : 1 - (MW + 0)) - 1:0] inp;
		sv2v_cast_5C329 = inp;
	endfunction
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_init_done <= 1'b0;
			r_init_set <= 1'sb0;
			r_m_busy <= 1'sb0;
			r_m_vh <= 1'sb0;
			r_m_vd <= 1'sb0;
			r_m_ar <= 1'sb0;
			r_m_err <= 1'sb0;
			r_m_inv <= 1'sb0;
			r_m_sp <= 1'sb0;
			r_m_drop <= 1'sb0;
			r_m_skip <= 1'sb0;
			r_m_own <= 1'sb0;
			r_lk_sp <= 1'b0;
			r_lk_sm <= 1'sb0;
			begin : sv2v_autoblock_38
				reg signed [31:0] m;
				for (m = 0; m < M; m = m + 1)
					r_m_beat[m] <= 1'sb0;
			end
			begin : sv2v_autoblock_39
				reg signed [31:0] q;
				for (q = 0; q < WS; q = q + 1)
					begin
						r_ws_st[q] <= 3'd0;
						r_ws_wv[q] <= 1'sb0;
						r_ws_k[q] <= 1'sb0;
						r_ws_resp[q] <= 1'sb0;
					end
			end
			r_ws_wt <= 1'sb0;
			r_ws_wk <= 1'sb0;
			r_ws_go <= 1'sb0;
			r_w_lastin <= 1'sb0;
			r_w_allstrb <= 1'sb1;
			r_ws_try <= 1'sb0;
			r_ws_hev <= 1'sb0;
			r_wa <= 1'sb0;
			r_ww <= 1'sb0;
			r_wd <= 1'sb0;
			r_wb <= 1'sb0;
			r_rs_st <= 2'd0;
			r_rs_wt <= 1'b0;
			r_rs_wk <= 1'b0;
			r_rs_wv <= 1'sb0;
			r_rs_vc <= 1'b0;
			r_rt_ptr <= 1'sb0;
			r_rt_ovt <= 1'sb0;
			r_lk_b <= 1'b0;
			r_lk_c <= 1'b0;
			r_lk_kind <= 2'd0;
			r_lk_ws <= 1'sb0;
			r_lk_e <= 1'sb0;
			r_lk_turn <= 1'sb0;
			r_ar_vld <= 1'b0;
			r_ar_pass <= 1'b0;
			r_ar_m <= 1'sb0;
			r_ar_ptr <= 1'sb0;
			r_wp_prio <= 1'b0;
			r_wp_cnt <= 1'sb0;
		end
		else begin
			if (!r_init_done) begin
				r_init_set <= r_init_set + sv2v_cast_DCA8A_signed(1);
				if (r_init_set == sv2v_cast_DCA8A_signed(SETS - 1))
					r_init_done <= 1'b1;
			end
			r_lk_b <= w_pick;
			r_lk_c <= r_lk_b;
			if (w_pick) begin
				r_lk_sp <= w_sp_go;
				r_lk_sm <= w_sp_m;
				r_lk_kind <= w_pick_kind;
				r_lk_ws <= w_ws_q;
				r_lk_e <= w_rt_e;
				r_lk_turn <= (w_pick_kind == 2'd2 ? 2'd0 : w_pick_kind + 2'd1);
				if (w_pick_kind == 2'd0) begin
					if (w_rt_th) begin
						r_rt_ptr <= (sv2v_cast_32(w_rt_e) == (NR - 1) ? {EW {1'sb0}} : w_rt_e + sv2v_cast_CECD5_signed(1));
						r_rt_ovt <= 1'sb0;
					end
					else if (r_rt_ovt != sv2v_cast_9A0BB_signed(SLOT_PICK_T))
						r_rt_ovt <= r_rt_ovt + sv2v_cast_9A0BB_signed(1);
				end
			end
			if (w_do_inv) begin
				r_m_inv[w_inv_m] <= 1'b0;
				r_m_busy[w_inv_m] <= 1'b0;
				r_m_own[w_inv_m] <= 1'b0;
			end
			begin : sv2v_autoblock_40
				reg signed [31:0] m;
				for (m = 0; m < M; m = m + 1)
					if (((w_m_own[m] && !r_m_vd[m]) && ((!r_m_vh[m] || vic_copied_i[r_m_vi[m]]) || ((vic_rd_e_i == r_m_vi[m]) && (vic_rd_n_i != {4 {1'sb0}})))) && !f_fence(r_m_set[m], r_m_way[m]))
						r_m_vd[m] <= 1'b1;
			end
			if (w_rt_alloc) begin
				r_m_busy[w_m_idx] <= 1'b1;
				r_m_vh[w_m_idx] <= w_vdirty;
				r_m_vd[w_m_idx] <= (w_sp_adopt ? w_m_vd0 : w_m_vde);
				r_m_ar[w_m_idx] <= w_sp_adopt && w_m_vd0;
				r_m_skip[w_m_idx] <= w_sp_adopt && !w_m_vd0;
				r_m_sp[w_m_idx] <= 1'b0;
				r_m_own[w_m_idx] <= 1'b1;
				r_m_err[w_m_idx] <= 1'b0;
				r_m_inv[w_m_idx] <= 1'b0;
				r_m_beat[w_m_idx] <= 1'sb0;
			end
			if (w_sp_drop) begin
				r_m_sp[r_lk_sm] <= 1'b0;
				r_m_drop[r_lk_sm] <= 1'b1;
			end
			if (w_sp_go) begin
				r_m_busy[w_sp_m] <= 1'b1;
				r_m_sp[w_sp_m] <= 1'b1;
				r_m_drop[w_sp_m] <= 1'b0;
				r_m_vh[w_sp_m] <= 1'b0;
				r_m_vd[w_sp_m] <= 1'b0;
				r_m_ar[w_sp_m] <= 1'b1;
				r_m_err[w_sp_m] <= 1'b0;
				r_m_inv[w_sp_m] <= 1'b0;
				r_m_beat[w_sp_m] <= 1'sb0;
				r_m_own[w_sp_m] <= 1'b0;
				r_m_skip[w_sp_m] <= 1'b0;
			end
			if (w_r_skip && m_rlast)
				r_m_skip[w_r_m] <= 1'b0;
			if (w_r_drop) begin
				r_m_beat[w_r_m] <= r_m_beat[w_r_m] + 3'sd1;
				if (m_rlast) begin
					r_m_busy[w_r_m] <= 1'b0;
					r_m_drop[w_r_m] <= 1'b0;
				end
			end
			if (r_ar_vld && m_arready)
				r_ar_vld <= 1'b0;
			if (w_sp_go) begin
				r_ar_vld <= 1'b1;
				r_ar_pass <= 1'b0;
				r_ar_m <= w_sp_m;
			end
			if (w_arc_vld) begin
				r_ar_vld <= 1'b1;
				r_ar_pass <= w_arc_pass;
				r_ar_m <= w_arc_m;
				r_ar_ptr <= (w_arc_pass ? {(MW >= 0 ? MW + 1 : 1 - MW) {1'sb0}} : sv2v_cast_5C329(w_arc_m) + sv2v_cast_5C329_signed(1));
				if (w_arc_pass)
					r_rs_st <= 2'd3;
				else
					r_m_ar[w_arc_m] <= 1'b1;
			end
			if (w_fill_hs) begin
				r_m_beat[w_r_m] <= r_m_beat[w_r_m] + 3'sd1;
				if (m_rlast) begin
					if (r_m_err[w_r_m] || w_r_resp[1])
						r_m_inv[w_r_m] <= 1'b1;
					else begin
						r_m_busy[w_r_m] <= 1'b0;
						r_m_own[w_r_m] <= 1'b0;
					end
				end
				else if (w_r_resp[1])
					r_m_err[w_r_m] <= 1'b1;
			end
			if (w_ws_wlast) begin
				r_wp_prio <= 1'b0;
				r_wp_cnt <= 1'sb0;
			end
			else if (w_ws_wreq && w_gnt_fill) begin
				if (sv2v_cast_32(r_wp_cnt) == 7)
					r_wp_prio <= 1'b1;
				else
					r_wp_cnt <= r_wp_cnt + 4'd1;
			end
			if (w_hev_fire)
				r_ws_hev[w_hev_s] <= 1'b0;
			if (w_w_hs) begin
				r_w_lastin[r_ww] <= s_axi_wlast;
				r_w_allstrb[r_ww] <= r_w_allstrb[r_ww] && &s_axi_wstrb;
				if (s_axi_wlast)
					r_ww <= f_ws_inc(r_ww);
			end
			if (w_aw_hs)
				r_wa <= f_ws_inc(r_wa);
			if (w_wd_done)
				r_wd <= f_ws_inc(r_wd);
			if (w_b_hs)
				r_wb <= f_ws_inc(r_wb);
			begin : sv2v_autoblock_41
				reg signed [31:0] q;
				for (q = 0; q < WS; q = q + 1)
					if (r_ws_wt[q] && |(r_ws_wv[q] & ~w_busy))
						r_ws_wk[q] <= 1'b1;
			end
			begin : sv2v_autoblock_42
				reg signed [31:0] q;
				for (q = 0; q < WS; q = q + 1)
					case (r_ws_st[q])
						3'd0:
							if (w_aw_hs && (r_wa == sv2v_cast_D6ED5_signed(q))) begin
								r_ws_st[q] <= 3'd1;
								r_ws_wt[q] <= 1'b0;
								r_ws_wk[q] <= 1'b0;
								r_ws_try[q] <= 1'b0;
								r_w_lastin[q] <= 1'b0;
								r_w_allstrb[q] <= 1'b1;
							end
						3'd1:
							if (w_ws_b && (r_lk_ws == sv2v_cast_D6ED5_signed(q)))
								ws_verdict(q);
						3'd2:
							if (w_ws_b && (r_lk_ws == sv2v_cast_D6ED5_signed(q)))
								ws_verdict(q);
						3'd3: begin
							if (!r_ws_go[q] && !f_fence(r_ws_set[q], r_ws_way[q]))
								r_ws_go[q] <= 1'b1;
							if (r_ws_vh[q] && vic_copied_i[r_ws_vi[q]])
								r_ws_vh[q] <= 1'b0;
							if (w_gnt_ws && (r_wd == sv2v_cast_D6ED5_signed(q))) begin
								r_ws_k[q] <= r_ws_k[q] + 3'sd1;
								if (w_ws_wlast) begin
									r_ws_st[q] <= 3'd6;
									r_ws_resp[q] <= basalt_pkg_BASALT_RESP_OKAY;
								end
							end
						end
						3'd4:
							if (pw_take && (r_wd == sv2v_cast_D6ED5_signed(q)))
								r_ws_st[q] <= 3'd5;
						3'd5:
							if (pw_bvalid && (w_pw_q == sv2v_cast_D6ED5_signed(q))) begin
								r_ws_st[q] <= 3'd6;
								r_ws_resp[q] <= pw_bresp;
							end
						default:
							if (w_b_hs && (r_wb == sv2v_cast_D6ED5_signed(q)))
								r_ws_st[q] <= 3'd0;
					endcase
			end
			if (r_rs_wt && |((r_rs_wv & ~w_busy) & W_NOWP))
				r_rs_wk <= 1'b1;
			if (w_rt_b && ((w_act == 4'd4) || (w_act == 4'd5))) begin
				r_rs_st <= (w_act == 4'd4 ? 2'd2 : 2'd1);
				r_rs_ent <= r_lk_e;
				r_rs_wt <= 1'b0;
				r_rs_wk <= 1'b0;
				r_rs_vc <= 1'b0;
				if (w_act == 4'd4) begin
					r_rs_lo <= r_lk_line;
					r_rs_hi <= r_lk_line;
				end
				else begin
					r_rs_lo <= e_lo_i[((NR - 1) - r_lk_e) * LINE_W+:LINE_W];
					r_rs_hi <= e_hi_i[((NR - 1) - r_lk_e) * LINE_W+:LINE_W];
					r_rs_cur <= e_lo_i[((NR - 1) - r_lk_e) * LINE_W+:LINE_W];
				end
			end
			if (w_rs_b) begin
				r_rs_wk <= 1'b0;
				r_rs_vc <= w_why_vic;
				if ((w_act == 4'd1) || (w_act == 4'd7)) begin
					r_rs_wt <= 1'b1;
					r_rs_wv <= w_wv;
				end
				else if (w_walk_adv) begin
					r_rs_wt <= 1'b0;
					if (r_rs_cur == r_rs_hi)
						r_rs_st <= 2'd2;
					else
						r_rs_cur <= r_rs_cur + sv2v_cast_51585_signed(1);
				end
			end
			if (w_pass_hs && m_rlast)
				r_rs_st <= 2'd0;
		end
	function automatic [8:0] sv2v_cast_9;
		input reg [8:0] inp;
		sv2v_cast_9 = inp;
	endfunction
	function automatic basalt_pkg_f_regular;
		input reg [5:0] off;
		input reg [7:0] len;
		input reg [2:0] size;
		input reg [1:0] burst;
		reg [8:0] last_word;
		reg [0:1] _sv2v_jump;
		begin
			_sv2v_jump = 2'b00;
			last_word = sv2v_cast_9(off[5-:basalt_pkg_BASALT_BEAT_W]) + sv2v_cast_9(len);
			if (size != 3'd3) begin
				basalt_pkg_f_regular = 1'b0;
				_sv2v_jump = 2'b11;
			end
			if (_sv2v_jump == 2'b00) begin
				if (burst == basalt_pkg_BASALT_BURST_INCR) begin
					basalt_pkg_f_regular = last_word <= 9'd7;
					_sv2v_jump = 2'b11;
				end
				if (_sv2v_jump == 2'b00) begin
					if (burst == basalt_pkg_BASALT_BURST_WRAP) begin
						basalt_pkg_f_regular = ((len == 8'd1) || (len == 8'd3)) || (len == 8'd7);
						_sv2v_jump = 2'b11;
					end
					if (_sv2v_jump == 2'b00) begin
						basalt_pkg_f_regular = 1'b0;
						_sv2v_jump = 2'b11;
					end
				end
			end
		end
	endfunction
	localparam [1:0] basalt_pkg_BASALT_BURST_FIXED = 2'b00;
	localparam signed [31:0] basalt_pkg_BASALT_LINE_W = basalt_pkg_BASALT_AW - basalt_pkg_BASALT_OFF_W;
	function automatic [(2 * basalt_pkg_BASALT_LINE_W) - 1:0] basalt_pkg_f_span;
		input reg [31:0] addr;
		input reg [7:0] len;
		input reg [2:0] size;
		input reg [1:0] burst;
		reg [31:0] blk;
		reg [31:0] base;
		reg [31:0] last;
		begin
			blk = (sv2v_cast_32(len) + 32'd1) << size;
			if (burst == basalt_pkg_BASALT_BURST_FIXED) begin
				base = addr;
				last = addr;
			end
			else if (burst == basalt_pkg_BASALT_BURST_WRAP) begin
				base = addr & ~(blk - 32'sd1);
				last = (base + blk) - 32'sd1;
			end
			else begin
				base = addr & ~((32'sd1 << size) - 32'sd1);
				last = (base + blk) - 32'sd1;
			end
			basalt_pkg_f_span = {base[31:basalt_pkg_BASALT_OFF_W], last[31:basalt_pkg_BASALT_OFF_W]};
		end
	endfunction
	function automatic basalt_pkg_f_whole;
		input reg [5:0] off;
		input reg [7:0] len;
		input reg [2:0] size;
		input reg [1:0] burst;
		basalt_pkg_f_whole = basalt_pkg_f_regular(off, len, size, burst) && (len == 8'd7);
	endfunction
	always @(posedge clk) begin
		if (w_pick)
			r_lk_line <= w_pick_line;
		if (w_sp_go)
			r_m_line[w_sp_m] <= w_pick_line;
		if (w_rt_alloc) begin
			r_m_line[w_m_idx] <= r_lk_line;
			r_m_set[w_m_idx] <= S;
			r_m_way[w_m_idx] <= w_vw;
			r_m_ent[w_m_idx] <= r_lk_e;
			r_m_vi[w_m_idx] <= w_v_idx;
		end
		if (w_aw_hs) begin
			r_ws_id[r_wa] <= s_axi_awid;
			r_ws_addr[r_wa] <= s_axi_awaddr;
			r_ws_len[r_wa] <= s_axi_awlen;
			r_ws_size[r_wa] <= s_axi_awsize;
			r_ws_burst[r_wa] <= s_axi_awburst;
			r_ws_cache[r_wa] <= s_axi_awcache;
			r_ws_prot[r_wa] <= s_axi_awprot;
			r_ws_qos[r_wa] <= s_axi_awqos;
			r_ws_region[r_wa] <= s_axi_awregion;
			r_ws_user[r_wa] <= s_axi_awuser;
			r_ws_ep[r_wa] <= !(basalt_pkg_f_regular(s_axi_awaddr[5:0], s_axi_awlen, s_axi_awsize, s_axi_awburst) && s_axi_awcache[1]);
			r_ws_whole[r_wa] <= basalt_pkg_f_whole(s_axi_awaddr[5:0], s_axi_awlen, s_axi_awsize, s_axi_awburst);
			{r_ws_lo[r_wa], r_ws_hi[r_wa]} <= basalt_pkg_f_span(s_axi_awaddr, s_axi_awlen, s_axi_awsize, s_axi_awburst);
		end
	end
	wire w_unused = ((s_axi_awlock ^ |s_axi_wuser) ^ |r_m_vh) ^ m_rlast;
	initial _sv2v_0 = 0;
endmodule
module basalt_tag_array (
	clk,
	rd_set,
	rd_valid,
	rd_dirty,
	rd_tag,
	wr_way_mask,
	wr_set,
	wr_valid,
	wr_dirty,
	wr_tag
);
	parameter signed [31:0] SETS = 256;
	parameter signed [31:0] WAYS = 8;
	parameter signed [31:0] TAG_W = 18;
	localparam signed [31:0] SET_W = $clog2(SETS);
	localparam signed [31:0] ENT_W = TAG_W + 2;
	input wire clk;
	input wire [SET_W - 1:0] rd_set;
	output wire [WAYS - 1:0] rd_valid;
	output wire [WAYS - 1:0] rd_dirty;
	output wire [(WAYS * TAG_W) - 1:0] rd_tag;
	input wire [WAYS - 1:0] wr_way_mask;
	input wire [SET_W - 1:0] wr_set;
	input wire wr_valid;
	input wire wr_dirty;
	input wire [TAG_W - 1:0] wr_tag;
	genvar _gv_w_1;
	generate
		for (_gv_w_1 = 0; _gv_w_1 < WAYS; _gv_w_1 = _gv_w_1 + 1) begin : gen_way
			localparam w = _gv_w_1;
			reg [ENT_W - 1:0] mem [0:SETS - 1];
			reg [ENT_W - 1:0] r_q;
			always @(posedge clk) begin
				if (wr_way_mask[w])
					mem[wr_set] <= {wr_valid, wr_dirty, wr_tag};
				r_q <= mem[rd_set];
			end
			assign rd_valid[w] = r_q[ENT_W - 1];
			assign rd_dirty[w] = r_q[ENT_W - 2];
			assign rd_tag[((WAYS - 1) - w) * TAG_W+:TAG_W] = r_q[TAG_W - 1:0];
		end
	endgenerate
endmodule
module basalt_victim (
	clk,
	rst_n,
	rsv_valid,
	rsv_idx,
	rsv_line,
	rsv_set,
	rsv_way,
	vic_busy_o,
	vic_copied_o,
	vic_rd_e_o,
	vic_rd_n_o,
	vic_cp_idle_o,
	vic_line_o,
	vic_set_o,
	vic_way_o,
	b_addr,
	b_way,
	b_rdata,
	pw_valid,
	pw_addr,
	pw_len,
	pw_size,
	pw_burst,
	pw_cache,
	pw_prot,
	pw_qos,
	pw_region,
	pw_user,
	pw_take,
	pw_wvalid,
	pw_wdata,
	pw_wstrb,
	pw_wlast,
	pw_wready,
	pw_bvalid,
	pw_bresp,
	m_awid,
	m_awaddr,
	m_awlen,
	m_awsize,
	m_awburst,
	m_awlock,
	m_awcache,
	m_awprot,
	m_awqos,
	m_awregion,
	m_awuser,
	m_awvalid,
	m_awready,
	m_wdata,
	m_wstrb,
	m_wlast,
	m_wuser,
	m_wvalid,
	m_wready,
	m_bid,
	m_bresp,
	m_bvalid,
	m_bready,
	ev_drain_o,
	ev_vict_err_o,
	ev_line_o,
	ev_bresp_o,
	ev_aw_o
);
	parameter signed [31:0] V = 2;
	parameter signed [31:0] AW = 32;
	parameter signed [31:0] IW = 8;
	parameter signed [31:0] UW = 1;
	parameter signed [31:0] DW = 64;
	parameter signed [31:0] SET_W = 8;
	parameter signed [31:0] WAY_W = 3;
	localparam signed [31:0] VW = (V > 1 ? $clog2(V) : 1);
	localparam signed [31:0] basalt_pkg_BASALT_OFF_W = 6;
	localparam signed [31:0] LINE_W = AW - basalt_pkg_BASALT_OFF_W;
	localparam signed [31:0] basalt_pkg_BASALT_BEAT_W = 3;
	localparam signed [31:0] BW = basalt_pkg_BASALT_BEAT_W;
	localparam signed [31:0] SW = DW / 8;
	input wire clk;
	input wire rst_n;
	input wire rsv_valid;
	input wire [VW - 1:0] rsv_idx;
	input wire [LINE_W - 1:0] rsv_line;
	input wire [SET_W - 1:0] rsv_set;
	input wire [WAY_W - 1:0] rsv_way;
	output wire [V - 1:0] vic_busy_o;
	output wire [V - 1:0] vic_copied_o;
	output wire [VW - 1:0] vic_rd_e_o;
	output wire [BW:0] vic_rd_n_o;
	output wire vic_cp_idle_o;
	output wire [(V * LINE_W) - 1:0] vic_line_o;
	output wire [(V * SET_W) - 1:0] vic_set_o;
	output wire [(V * WAY_W) - 1:0] vic_way_o;
	output wire [(SET_W + BW) - 1:0] b_addr;
	output wire [WAY_W - 1:0] b_way;
	input wire [DW - 1:0] b_rdata;
	input wire pw_valid;
	input wire [AW - 1:0] pw_addr;
	input wire [7:0] pw_len;
	input wire [2:0] pw_size;
	input wire [1:0] pw_burst;
	input wire [3:0] pw_cache;
	input wire [2:0] pw_prot;
	input wire [3:0] pw_qos;
	input wire [3:0] pw_region;
	input wire [UW - 1:0] pw_user;
	output wire pw_take;
	input wire pw_wvalid;
	input wire [DW - 1:0] pw_wdata;
	input wire [SW - 1:0] pw_wstrb;
	input wire pw_wlast;
	output wire pw_wready;
	output wire pw_bvalid;
	output wire [1:0] pw_bresp;
	output wire [IW - 1:0] m_awid;
	output wire [AW - 1:0] m_awaddr;
	output wire [7:0] m_awlen;
	output wire [2:0] m_awsize;
	output wire [1:0] m_awburst;
	output wire m_awlock;
	output wire [3:0] m_awcache;
	output wire [2:0] m_awprot;
	output wire [3:0] m_awqos;
	output wire [3:0] m_awregion;
	output wire [UW - 1:0] m_awuser;
	output wire m_awvalid;
	input wire m_awready;
	output wire [DW - 1:0] m_wdata;
	output wire [SW - 1:0] m_wstrb;
	output wire m_wlast;
	output wire [UW - 1:0] m_wuser;
	output wire m_wvalid;
	input wire m_wready;
	input wire [IW - 1:0] m_bid;
	input wire [1:0] m_bresp;
	input wire m_bvalid;
	output wire m_bready;
	output wire ev_drain_o;
	output wire ev_vict_err_o;
	output wire [LINE_W - 1:0] ev_line_o;
	output wire [1:0] ev_bresp_o;
	output wire ev_aw_o;
	reg [V - 1:0] r_busy;
	reg [V - 1:0] r_copied;
	reg [LINE_W - 1:0] r_line [0:V - 1];
	reg [SET_W - 1:0] r_set [0:V - 1];
	reg [WAY_W - 1:0] r_way [0:V - 1];
	localparam signed [31:0] PW = VW + 1;
	reg [VW - 1:0] r_ring [0:V - 1];
	reg [PW - 1:0] r_wr;
	reg [PW - 1:0] r_cp;
	reg [PW - 1:0] r_dr;
	reg [PW - 1:0] r_cpp;
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	function automatic signed [VW - 1:0] sv2v_cast_57546_signed;
		input reg signed [VW - 1:0] inp;
		sv2v_cast_57546_signed = inp;
	endfunction
	function automatic signed [PW - 1:0] sv2v_cast_D1740_signed;
		input reg signed [PW - 1:0] inp;
		sv2v_cast_D1740_signed = inp;
	endfunction
	function automatic [PW - 1:0] f_inc;
		input reg [PW - 1:0] p;
		f_inc = (sv2v_cast_32(p[VW - 1:0]) == (V - 1) ? {~p[PW - 1], sv2v_cast_57546_signed(0)} : p + sv2v_cast_D1740_signed(1));
	endfunction
	wire w_copy_pend = r_cpp != r_wr;
	wire w_drain_pend = r_dr != r_cp;
	wire [VW - 1:0] w_cp_e = r_ring[r_cpp[VW - 1:0]];
	wire [VW - 1:0] w_dr_e = r_ring[r_dr[VW - 1:0]];
	assign vic_busy_o = r_busy;
	assign vic_cp_idle_o = !w_copy_pend;
	assign vic_copied_o = r_copied;
	genvar _gv_v_1;
	generate
		for (_gv_v_1 = 0; _gv_v_1 < V; _gv_v_1 = _gv_v_1 + 1) begin : gen_line
			localparam v = _gv_v_1;
			assign vic_line_o[((V - 1) - v) * LINE_W+:LINE_W] = r_line[v];
			assign vic_set_o[((V - 1) - v) * SET_W+:SET_W] = r_set[v];
			assign vic_way_o[((V - 1) - v) * WAY_W+:WAY_W] = r_way[v];
		end
	endgenerate
	reg r_ce_act;
	reg [2:0] r_ce_k;
	reg r_ce_cap;
	reg [VW - 1:0] r_ce_cap_e;
	reg [2:0] r_ce_cap_k;
	wire w_ce_go = w_copy_pend;
	assign b_addr = {r_set[w_cp_e], (r_ce_act ? r_ce_k : 3'sd0)};
	assign b_way = r_way[r_ce_cap_e];
	assign vic_rd_e_o = (r_ce_act ? w_cp_e : r_ce_cap_e);
	assign vic_rd_n_o = (r_ce_act ? {1'b0, r_ce_k} : (r_ce_cap && (r_ce_cap_k == 3'sd7) ? 4'sd8 : {4 {1'sb0}}));
	reg [DW - 1:0] vram [0:((1 << VW) * 8) - 1];
	always @(posedge clk)
		if (r_ce_cap)
			vram[{r_ce_cap_e, r_ce_cap_k}] <= b_rdata;
	reg [1:0] r_sq;
	reg r_sq_pass;
	reg [VW - 1:0] r_sq_e;
	reg r_sq_turn;
	reg [1:0] r_wq_v;
	reg [1:0] r_wq_pass;
	reg [(2 * VW) - 1:0] r_wq_e;
	reg [2:0] r_w_k;
	wire w_pick_pass = pw_valid && (!w_drain_pend || r_sq_turn);
	wire w_pick_vic = w_drain_pend && !w_pick_pass;
	assign m_awvalid = (r_sq == 2'd1) && !r_wq_v[1];
	function automatic signed [IW - 1:0] sv2v_cast_83959_signed;
		input reg signed [IW - 1:0] inp;
		sv2v_cast_83959_signed = inp;
	endfunction
	function automatic [IW - 1:0] sv2v_cast_83959;
		input reg [IW - 1:0] inp;
		sv2v_cast_83959 = inp;
	endfunction
	assign m_awid = (r_sq_pass ? sv2v_cast_83959_signed(V) : sv2v_cast_83959(r_sq_e));
	assign m_awaddr = (r_sq_pass ? pw_addr : {r_line[r_sq_e], 6'sd0});
	assign m_awlen = (r_sq_pass ? pw_len : 8'd7);
	assign m_awsize = (r_sq_pass ? pw_size : 3'd3);
	localparam [1:0] basalt_pkg_BASALT_BURST_INCR = 2'b01;
	assign m_awburst = (r_sq_pass ? pw_burst : basalt_pkg_BASALT_BURST_INCR);
	assign m_awlock = 1'b0;
	assign m_awcache = (r_sq_pass ? pw_cache : 4'b1111);
	assign m_awprot = (r_sq_pass ? pw_prot : 3'b000);
	assign m_awqos = (r_sq_pass ? pw_qos : 4'b0000);
	assign m_awregion = (r_sq_pass ? pw_region : 4'b0000);
	assign m_awuser = (r_sq_pass ? pw_user : {UW {1'sb0}});
	wire w_aw_hs = m_awvalid && m_awready;
	assign pw_take = w_aw_hs && r_sq_pass;
	assign m_wvalid = r_wq_v[0] && (r_wq_pass[0] ? pw_wvalid : 1'b1);
	assign m_wdata = (r_wq_pass[0] ? pw_wdata : vram[{r_wq_e[VW+:VW], r_w_k}]);
	assign m_wstrb = (r_wq_pass[0] ? pw_wstrb : {SW {1'sb1}});
	assign m_wlast = (r_wq_pass[0] ? pw_wlast : r_w_k == 3'sd7);
	assign m_wuser = 1'sb0;
	assign pw_wready = (r_wq_v[0] && r_wq_pass[0]) && m_wready;
	wire w_w_hs = m_wvalid && m_wready;
	wire w_w_done = w_w_hs && m_wlast;
	assign m_bready = 1'b1;
	wire w_b_vic = m_bvalid && (sv2v_cast_32(m_bid) < V);
	assign pw_bvalid = m_bvalid && (m_bid == sv2v_cast_83959_signed(V));
	localparam [1:0] basalt_pkg_BASALT_RESP_EXOKAY = 2'b01;
	localparam [1:0] basalt_pkg_BASALT_RESP_OKAY = 2'b00;
	assign pw_bresp = (m_bresp == basalt_pkg_BASALT_RESP_EXOKAY ? basalt_pkg_BASALT_RESP_OKAY : m_bresp);
	assign ev_drain_o = w_b_vic;
	assign ev_vict_err_o = w_b_vic && (m_bresp != basalt_pkg_BASALT_RESP_OKAY);
	assign ev_line_o = r_line[m_bid[VW - 1:0]];
	assign ev_bresp_o = m_bresp;
	assign ev_aw_o = m_awvalid && m_awready;
	function automatic [VW - 1:0] sv2v_cast_98D00;
		input reg [VW - 1:0] inp;
		sv2v_cast_98D00 = inp;
	endfunction
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_busy <= 1'sb0;
			r_copied <= 1'sb0;
			r_wr <= 1'sb0;
			r_cp <= 1'sb0;
			r_cpp <= 1'sb0;
			r_dr <= 1'sb0;
			r_ce_act <= 1'b0;
			r_ce_k <= 1'sb0;
			r_ce_cap <= 1'b0;
			r_ce_cap_e <= 1'sb0;
			r_ce_cap_k <= 1'sb0;
			r_sq <= 2'd0;
			r_sq_pass <= 1'b0;
			r_sq_e <= 1'sb0;
			r_sq_turn <= 1'b0;
			r_wq_v <= 1'sb0;
			r_wq_pass <= 1'sb0;
			r_wq_e <= {2 {sv2v_cast_98D00(1'sb0)}};
			r_w_k <= 1'sb0;
		end
		else begin
			if (rsv_valid) begin
				r_busy[rsv_idx] <= 1'b1;
				r_copied[rsv_idx] <= 1'b0;
				r_wr <= f_inc(r_wr);
			end
			r_ce_cap <= w_ce_go;
			if (w_ce_go) begin
				r_ce_cap_e <= w_cp_e;
				r_ce_cap_k <= (r_ce_act ? r_ce_k : {3 {1'sb0}});
				r_ce_act <= !(r_ce_act && (r_ce_k == 3'sd7));
				r_ce_k <= (r_ce_act ? r_ce_k : {3 {1'sb0}}) + 3'sd1;
				if (r_ce_act && (r_ce_k == 3'sd7))
					r_cpp <= f_inc(r_cpp);
			end
			if (r_ce_cap && (r_ce_cap_k == 3'sd7)) begin
				r_copied[r_ce_cap_e] <= 1'b1;
				r_cp <= f_inc(r_cp);
			end
			if (r_sq == 2'd0) begin
				if (w_pick_pass || w_pick_vic) begin
					r_sq <= 2'd1;
					r_sq_pass <= w_pick_pass;
					r_sq_e <= w_dr_e;
					if (pw_valid && w_drain_pend)
						r_sq_turn <= !w_pick_pass;
					if (w_pick_vic)
						r_dr <= f_inc(r_dr);
				end
			end
			else if (w_aw_hs)
				r_sq <= 2'd0;
			if (w_w_hs)
				r_w_k <= (w_w_done ? {3 {1'sb0}} : r_w_k + 3'sd1);
			if (w_w_done) begin
				r_wq_v[0] <= r_wq_v[1] || w_aw_hs;
				r_wq_pass[0] <= (r_wq_v[1] ? r_wq_pass[1] : r_sq_pass);
				r_wq_e[VW+:VW] <= (r_wq_v[1] ? r_wq_e[0+:VW] : r_sq_e);
				r_wq_v[1] <= r_wq_v[1] && w_aw_hs;
				r_wq_pass[1] <= r_sq_pass;
				r_wq_e[0+:VW] <= r_sq_e;
			end
			else if (w_aw_hs) begin
				if (!r_wq_v[0]) begin
					r_wq_v[0] <= 1'b1;
					r_wq_pass[0] <= r_sq_pass;
					r_wq_e[VW+:VW] <= r_sq_e;
				end
				else begin
					r_wq_v[1] <= 1'b1;
					r_wq_pass[1] <= r_sq_pass;
					r_wq_e[0+:VW] <= r_sq_e;
				end
			end
			if (w_b_vic)
				r_busy[m_bid[VW - 1:0]] <= 1'b0;
		end
	always @(posedge clk)
		if (rsv_valid) begin
			r_line[rsv_idx] <= rsv_line;
			r_set[rsv_idx] <= rsv_set;
			r_way[rsv_idx] <= rsv_way;
			r_ring[r_wr[VW - 1:0]] <= rsv_idx;
		end
endmodule
module basalt_counters (
	clk,
	rst_n,
	clear_i,
	ev_rd_hit_i,
	ev_rd_miss_i,
	ev_wr_alloc_i,
	ev_wr_hit_i,
	ev_wr_merge_i,
	ev_pass_rd_i,
	ev_pass_wr_i,
	ev_evict_i,
	ev_mem_rd_i,
	ev_mem_wr_i,
	ev_mshr_full_i,
	ev_vict_full_i,
	ev_fallback_i,
	ev_vict_err_i,
	mshr_busy_i,
	cnt_rd_hit,
	cnt_rd_miss,
	cnt_wr_alloc,
	cnt_wr_hit,
	cnt_wr_merge,
	cnt_pass_rd,
	cnt_pass_wr,
	cnt_evict_dev,
	cnt_mem_rd,
	cnt_mem_wr,
	cnt_mshr_full,
	cnt_vict_full,
	cnt_repl_fallback,
	cnt_vict_err,
	cnt_mshr_occ_sum,
	cnt_mshr_occ_max
);
	reg _sv2v_0;
	parameter signed [31:0] M = 8;
	input wire clk;
	input wire rst_n;
	input wire clear_i;
	input wire ev_rd_hit_i;
	input wire ev_rd_miss_i;
	input wire ev_wr_alloc_i;
	input wire ev_wr_hit_i;
	input wire ev_wr_merge_i;
	input wire ev_pass_rd_i;
	input wire ev_pass_wr_i;
	input wire ev_evict_i;
	input wire ev_mem_rd_i;
	input wire ev_mem_wr_i;
	input wire ev_mshr_full_i;
	input wire ev_vict_full_i;
	input wire ev_fallback_i;
	input wire ev_vict_err_i;
	input wire [M - 1:0] mshr_busy_i;
	output wire [31:0] cnt_rd_hit;
	output wire [31:0] cnt_rd_miss;
	output wire [31:0] cnt_wr_alloc;
	output wire [31:0] cnt_wr_hit;
	output wire [31:0] cnt_wr_merge;
	output wire [31:0] cnt_pass_rd;
	output wire [31:0] cnt_pass_wr;
	output wire [31:0] cnt_evict_dev;
	output wire [31:0] cnt_mem_rd;
	output wire [31:0] cnt_mem_wr;
	output wire [31:0] cnt_mshr_full;
	output wire [31:0] cnt_vict_full;
	output wire [31:0] cnt_repl_fallback;
	output wire [31:0] cnt_vict_err;
	output wire [31:0] cnt_mshr_occ_sum;
	output wire [31:0] cnt_mshr_occ_max;
	localparam signed [31:0] NE = 14;
	wire [13:0] w_ev;
	reg [13:0] r_ev;
	assign w_ev = {ev_vict_err_i, ev_fallback_i, ev_vict_full_i, ev_mshr_full_i, ev_mem_wr_i, ev_mem_rd_i, ev_evict_i, ev_pass_wr_i, ev_pass_rd_i, ev_wr_merge_i, ev_wr_hit_i, ev_wr_alloc_i, ev_rd_miss_i, ev_rd_hit_i};
	always @(posedge clk or negedge rst_n)
		if (!rst_n)
			r_ev <= 1'sb0;
		else
			r_ev <= (clear_i ? {14 {1'sb0}} : w_ev);
	reg [31:0] r_cnt [0:13];
	reg [31:0] r_occ_sum;
	reg [31:0] r_occ_max;
	reg [31:0] w_occ;
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_occ = 1'sb0;
		begin : sv2v_autoblock_1
			reg signed [31:0] m;
			for (m = 0; m < M; m = m + 1)
				w_occ = w_occ + sv2v_cast_32(mshr_busy_i[m]);
		end
	end
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			begin : sv2v_autoblock_2
				reg signed [31:0] i;
				for (i = 0; i < NE; i = i + 1)
					r_cnt[i] <= 1'sb0;
			end
			r_occ_sum <= 1'sb0;
			r_occ_max <= 1'sb0;
		end
		else if (clear_i) begin
			begin : sv2v_autoblock_3
				reg signed [31:0] i;
				for (i = 0; i < NE; i = i + 1)
					r_cnt[i] <= 1'sb0;
			end
			r_occ_sum <= 1'sb0;
			r_occ_max <= 1'sb0;
		end
		else begin
			begin : sv2v_autoblock_4
				reg signed [31:0] i;
				for (i = 0; i < NE; i = i + 1)
					if (r_ev[i])
						r_cnt[i] <= r_cnt[i] + 32'd1;
			end
			r_occ_sum <= r_occ_sum + w_occ;
			if (w_occ > r_occ_max)
				r_occ_max <= w_occ;
		end
	assign cnt_rd_hit = r_cnt[0];
	assign cnt_rd_miss = r_cnt[1];
	assign cnt_wr_alloc = r_cnt[2];
	assign cnt_wr_hit = r_cnt[3];
	assign cnt_wr_merge = r_cnt[4];
	assign cnt_pass_rd = r_cnt[5];
	assign cnt_pass_wr = r_cnt[6];
	assign cnt_evict_dev = r_cnt[7];
	assign cnt_mem_rd = r_cnt[8];
	assign cnt_mem_wr = r_cnt[9];
	assign cnt_mshr_full = r_cnt[10];
	assign cnt_vict_full = r_cnt[11];
	assign cnt_repl_fallback = r_cnt[12];
	assign cnt_vict_err = r_cnt[13];
	assign cnt_mshr_occ_sum = r_occ_sum;
	assign cnt_mshr_occ_max = r_occ_max;
	initial _sv2v_0 = 0;
endmodule
module basalt_monlite (
	clk,
	rst_n,
	evt_rd_hit_i,
	evt_rd_miss_i,
	evt_wr_alloc_i,
	evt_wr_hit_i,
	evt_pass_i,
	evt_evict_i,
	evt_mshr_full_i,
	evt_vict_full_i,
	evt_line_i,
	evt_aux_i,
	evt_whole_i,
	evt_write_i,
	evt_ep_i,
	evt_dirty_i,
	evt_fill_i,
	evt_fill_line_i,
	evt_fill_id_i,
	evt_drain_i,
	evt_vict_err_i,
	evt_vic_line_i,
	evt_vic_bresp_i,
	cfg_mon_enable,
	cfg_perf_enable,
	cfg_error_enable,
	cfg_pkt_mask,
	cfg_perf_mask,
	cfg_error_mask,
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
	parameter signed [31:0] ADDR_WIDTH = 32;
	localparam [15:0] basalt_pkg_BASALT_AGENT_ID = 16'h00a4;
	parameter [15:0] AGENT_ID = basalt_pkg_BASALT_AGENT_ID;
	localparam [7:0] basalt_pkg_BASALT_UNIT_ID = 8'h01;
	parameter [7:0] UNIT_ID = basalt_pkg_BASALT_UNIT_ID;
	parameter [7:0] DROP_CODE = 8'h09;
	parameter [0:0] USE_MONITOR = 1'b1;
	parameter signed [31:0] OUT_DEPTH = 16;
	localparam signed [31:0] basalt_pkg_BASALT_OFF_W = 6;
	localparam signed [31:0] LINE_W = ADDR_WIDTH - basalt_pkg_BASALT_OFF_W;
	input wire clk;
	input wire rst_n;
	input wire evt_rd_hit_i;
	input wire evt_rd_miss_i;
	input wire evt_wr_alloc_i;
	input wire evt_wr_hit_i;
	input wire evt_pass_i;
	input wire evt_evict_i;
	input wire evt_mshr_full_i;
	input wire evt_vict_full_i;
	input wire [LINE_W - 1:0] evt_line_i;
	input wire [7:0] evt_aux_i;
	input wire evt_whole_i;
	input wire evt_write_i;
	input wire evt_ep_i;
	input wire evt_dirty_i;
	input wire evt_fill_i;
	input wire [LINE_W - 1:0] evt_fill_line_i;
	input wire [7:0] evt_fill_id_i;
	input wire evt_drain_i;
	input wire evt_vict_err_i;
	input wire [LINE_W - 1:0] evt_vic_line_i;
	input wire [1:0] evt_vic_bresp_i;
	input wire cfg_mon_enable;
	input wire cfg_perf_enable;
	input wire cfg_error_enable;
	input wire [15:0] cfg_pkt_mask;
	input wire [15:0] cfg_perf_mask;
	input wire [15:0] cfg_error_mask;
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
	initial if (((OUT_DEPTH & (OUT_DEPTH - 1)) != 0) || (OUT_DEPTH < 2))
		$display("Error [%0t] .flat_build/prep/basalt_monlite.sv:123:13 - basalt_monlite.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_monlite: OUT_DEPTH must be a power of two >= 2");
	reg r_rd_hit;
	reg r_rd_miss;
	reg r_wr_alloc;
	reg r_wr_hit;
	reg r_pass;
	reg r_evict;
	reg r_mshr_full;
	reg r_vict_full;
	reg r_fill;
	reg r_drain;
	reg r_vict_err;
	reg [LINE_W - 1:0] r_line;
	reg [LINE_W - 1:0] r_fill_line;
	reg [LINE_W - 1:0] r_vic_line;
	reg [7:0] r_aux;
	reg [7:0] r_fill_id;
	reg r_whole;
	reg r_write;
	reg r_ep;
	reg r_dirty;
	reg [1:0] r_vic_bresp;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_rd_hit <= 1'b0;
			r_rd_miss <= 1'b0;
			r_wr_alloc <= 1'b0;
			r_wr_hit <= 1'b0;
			r_pass <= 1'b0;
			r_evict <= 1'b0;
			r_mshr_full <= 1'b0;
			r_vict_full <= 1'b0;
			r_fill <= 1'b0;
			r_drain <= 1'b0;
			r_vict_err <= 1'b0;
		end
		else begin
			r_rd_hit <= evt_rd_hit_i;
			r_rd_miss <= evt_rd_miss_i;
			r_wr_alloc <= evt_wr_alloc_i;
			r_wr_hit <= evt_wr_hit_i;
			r_pass <= evt_pass_i;
			r_evict <= evt_evict_i;
			r_mshr_full <= evt_mshr_full_i;
			r_vict_full <= evt_vict_full_i;
			r_fill <= evt_fill_i;
			r_drain <= evt_drain_i;
			r_vict_err <= evt_vict_err_i;
		end
	always @(posedge clk) begin
		r_line <= evt_line_i;
		r_aux <= evt_aux_i;
		r_whole <= evt_whole_i;
		r_write <= evt_write_i;
		r_ep <= evt_ep_i;
		r_dirty <= evt_dirty_i;
		r_fill_line <= evt_fill_line_i;
		r_fill_id <= evt_fill_id_i;
		r_vic_line <= evt_vic_line_i;
		r_vic_bresp <= evt_vic_bresp_i;
	end
	function automatic in_win;
		input reg [LINE_W - 1:0] ln;
		reg [ADDR_WIDTH - 1:0] a;
		begin
			a = {ln, 6'sd0};
			in_win = !cfg_addr_win_enable || ((a >= cfg_addr_win_low) && (a <= cfg_addr_win_high));
		end
	endfunction
	localparam signed [31:0] N_CL = 11;
	localparam signed [31:0] CL_W = 4;
	reg [63:0] c_data [0:10];
	reg c_raw [0:10];
	reg c_win [0:10];
	reg c_fire [0:10];
	localparam [3:0] ocelus_common_pkg_PktTypePerf = 4'h4;
	wire w_perf_on = (cfg_mon_enable && cfg_perf_enable) && !cfg_pkt_mask[ocelus_common_pkg_PktTypePerf];
	localparam [3:0] ocelus_common_pkg_PktTypeError = 4'h0;
	wire w_err_on = ((cfg_mon_enable && cfg_error_enable) && !cfg_pkt_mask[ocelus_common_pkg_PktTypeError]) && !cfg_error_mask[DROP_CODE[3:0]];
	function automatic [63:0] sv2v_cast_64;
		input reg [63:0] inp;
		sv2v_cast_64 = inp;
	endfunction
	always @(*) begin : sv2v_autoblock_1
		reg [63:0] ln;
		reg [63:0] fl;
		reg [63:0] vl;
		if (_sv2v_0)
			;
		ln = sv2v_cast_64(r_line);
		fl = sv2v_cast_64(r_fill_line);
		vl = sv2v_cast_64(r_vic_line);
		c_data[0] = ln | (sv2v_cast_64(r_aux) << 32);
		c_data[1] = ln | (sv2v_cast_64(r_aux) << 32);
		c_data[2] = ln;
		c_data[3] = (ln | (sv2v_cast_64(r_aux) << 32)) | (sv2v_cast_64(r_whole) << 40);
		c_data[4] = (ln | (sv2v_cast_64(r_write) << 32)) | (sv2v_cast_64(r_ep) << 33);
		c_data[5] = (ln | (sv2v_cast_64(r_dirty) << 32)) | (sv2v_cast_64(r_write) << 33);
		c_data[6] = fl | (sv2v_cast_64(r_fill_id) << 32);
		c_data[7] = vl;
		c_data[8] = vl | (sv2v_cast_64(r_vic_bresp) << 32);
		c_data[9] = ln;
		c_data[10] = ln;
		c_raw[0] = r_rd_hit;
		c_raw[1] = r_rd_miss;
		c_raw[2] = r_wr_alloc;
		c_raw[3] = r_wr_hit;
		c_raw[4] = r_pass;
		c_raw[5] = r_evict;
		c_raw[6] = r_fill;
		c_raw[7] = r_drain;
		c_raw[8] = r_vict_err;
		c_raw[9] = r_mshr_full;
		c_raw[10] = r_vict_full;
		begin : sv2v_autoblock_2
			reg signed [31:0] c;
			for (c = 0; c < N_CL; c = c + 1)
				c_win[c] = in_win(r_line);
		end
		c_win[6] = in_win(r_fill_line);
		c_win[7] = in_win(r_vic_line);
		c_win[8] = in_win(r_vic_line);
		begin : sv2v_autoblock_3
			reg signed [31:0] c;
			for (c = 0; c < N_CL; c = c + 1)
				c_fire[c] = ((c_raw[c] && w_perf_on) && !cfg_perf_mask[c]) && c_win[c];
		end
	end
	reg [1:0] h_cnt [0:10];
	reg [63:0] h_d0 [0:10];
	reg [63:0] h_d1 [0:10];
	reg [3:0] r_pick_rr;
	reg w_pick_vld;
	reg [3:0] w_pick;
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	function automatic signed [3:0] sv2v_cast_16046_signed;
		input reg signed [3:0] inp;
		sv2v_cast_16046_signed = inp;
	endfunction
	always @(*) begin
		if (_sv2v_0)
			;
		w_pick_vld = 1'b0;
		w_pick = 1'sb0;
		begin : sv2v_autoblock_4
			reg signed [31:0] k;
			for (k = 10; k >= 0; k = k - 1)
				begin : sv2v_autoblock_5
					reg signed [31:0] c;
					c = (sv2v_cast_32(r_pick_rr) + k) % N_CL;
					if (h_cnt[c] != 2'd0) begin
						w_pick_vld = 1'b1;
						w_pick = sv2v_cast_16046_signed(c);
					end
				end
		end
	end
	wire w_take;
	reg [3:0] w_lost;
	always @(*) begin
		if (_sv2v_0)
			;
		w_lost = 1'sb0;
		begin : sv2v_autoblock_6
			reg signed [31:0] c;
			for (c = 0; c < N_CL; c = c + 1)
				if ((c_fire[c] && (h_cnt[c] == 2'd2)) && !(w_take && (w_pick == sv2v_cast_16046_signed(c))))
					w_lost = w_lost + 4'd1;
		end
	end
	function automatic [1:0] sv2v_cast_2;
		input reg [1:0] inp;
		sv2v_cast_2 = inp;
	endfunction
	function automatic [3:0] sv2v_cast_16046;
		input reg [3:0] inp;
		sv2v_cast_16046 = inp;
	endfunction
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_pick_rr <= 1'sb0;
			begin : sv2v_autoblock_7
				reg signed [31:0] c;
				for (c = 0; c < N_CL; c = c + 1)
					begin
						h_cnt[c] <= 1'sb0;
						h_d0[c] <= 1'sb0;
						h_d1[c] <= 1'sb0;
					end
			end
		end
		else begin
			begin : sv2v_autoblock_8
				reg signed [31:0] c;
				for (c = 0; c < N_CL; c = c + 1)
					begin : sv2v_autoblock_9
						reg pop;
						reg push;
						pop = w_take && (w_pick == sv2v_cast_16046_signed(c));
						push = c_fire[c] && ((h_cnt[c] != 2'd2) || pop);
						if (pop)
							h_d0[c] <= h_d1[c];
						if (push) begin
							if ((h_cnt[c] - sv2v_cast_2(pop)) == 2'd0)
								h_d0[c] <= c_data[c];
							else
								h_d1[c] <= c_data[c];
						end
						h_cnt[c] <= (h_cnt[c] + sv2v_cast_2(push)) - sv2v_cast_2(pop);
					end
			end
			if (w_take)
				r_pick_rr <= sv2v_cast_16046((sv2v_cast_32(w_pick) + 1) % N_CL);
		end
	localparam signed [31:0] QW = ocelus_common_pkg_MONBUS_PKT_WIDTH + ocelus_common_pkg_MONBUS_TS_WIDTH;
	localparam signed [31:0] OQW = $clog2(OUT_DEPTH);
	wire [QW - 1:0] fifo_wdata;
	wire [QW - 1:0] fifo_rdata;
	wire fifo_wr_valid;
	wire fifo_wr_ready;
	wire fifo_rd_valid;
	wire fifo_rd_ready;
	wire [OQW:0] fifo_count;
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
	reg [3:0] r_lost;
	function automatic [8:0] sv2v_cast_9;
		input reg [8:0] inp;
		sv2v_cast_9 = inp;
	endfunction
	wire [8:0] w_drop_sum = sv2v_cast_9(r_dropped) + sv2v_cast_9(r_lost);
	wire w_drop_rpt = ((((w_err_on && (r_dropped != 8'd0)) && (r_lost == 4'd0)) && !w_pick_vld) && w_q_empty) && fifo_wr_ready;
	always @(posedge clk or negedge rst_n)
		if (!rst_n) begin
			r_dropped <= 8'd0;
			r_lost <= 4'd0;
		end
		else begin
			r_lost <= w_lost;
			if (w_drop_rpt)
				r_dropped <= 8'd0;
			else if (w_drop_sum[8])
				r_dropped <= 8'hff;
			else
				r_dropped <= w_drop_sum[7:0];
		end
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
	function automatic [3:0] sv2v_cast_4;
		input reg [3:0] inp;
		sv2v_cast_4 = inp;
	endfunction
	assign w_out_pkt = (w_pick_vld ? ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypePerf, 4'h4, {4'h3, sv2v_cast_4(w_pick)}, 9'd0, UNIT_ID, AGENT_ID, h_d0[w_pick]) : ocelus_common_pkg_create_monitor_packet(ocelus_common_pkg_PktTypeError, 4'h4, DROP_CODE, 9'd0, UNIT_ID, AGENT_ID, sv2v_cast_64(r_dropped)));
	assign fifo_wr_valid = w_take || w_drop_rpt;
	assign fifo_wdata = {i_mon_time, w_out_pkt};
	wire w_unused = |fifo_count;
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
	initial _sv2v_0 = 0;
endmodule
module l1_data_array (
	clk,
	a_addr,
	a_way,
	a_rdata,
	b_addr,
	b_way,
	b_rdata,
	wr_en,
	wr_way_onehot,
	wr_addr,
	wr_wdata,
	wr_be
);
	reg _sv2v_0;
	localparam signed [31:0] l1_pkg_AMBER_SETS = 128;
	parameter signed [31:0] SETS = l1_pkg_AMBER_SETS;
	localparam signed [31:0] l1_pkg_AMBER_WAYS = 4;
	parameter signed [31:0] WAYS = l1_pkg_AMBER_WAYS;
	localparam signed [31:0] l1_pkg_AMBER_LINE_BYTES = 64;
	parameter signed [31:0] LINE_BYTES = l1_pkg_AMBER_LINE_BYTES;
	localparam signed [31:0] l1_pkg_AMBER_BUS_WIDTH = 64;
	parameter signed [31:0] BUS_WIDTH = l1_pkg_AMBER_BUS_WIDTH;
	parameter [0:0] SYNC_READ = 1'b0;
	localparam signed [31:0] STRB_W = BUS_WIDTH / 8;
	localparam signed [31:0] FILL_BEATS = LINE_BYTES / STRB_W;
	localparam signed [31:0] SET_INDEX_WIDTH = $clog2(SETS);
	localparam signed [31:0] BEAT_INDEX_WIDTH = $clog2(FILL_BEATS);
	localparam signed [31:0] WAY_INDEX_WIDTH = $clog2(WAYS);
	localparam signed [31:0] MEM_ADDR_WIDTH = SET_INDEX_WIDTH + BEAT_INDEX_WIDTH;
	input wire clk;
	input wire [MEM_ADDR_WIDTH - 1:0] a_addr;
	input wire [WAY_INDEX_WIDTH - 1:0] a_way;
	output reg [BUS_WIDTH - 1:0] a_rdata;
	input wire [MEM_ADDR_WIDTH - 1:0] b_addr;
	input wire [WAY_INDEX_WIDTH - 1:0] b_way;
	output reg [BUS_WIDTH - 1:0] b_rdata;
	input wire wr_en;
	input wire [WAYS - 1:0] wr_way_onehot;
	input wire [MEM_ADDR_WIDTH - 1:0] wr_addr;
	input wire [BUS_WIDTH - 1:0] wr_wdata;
	input wire [STRB_W - 1:0] wr_be;
	initial begin
		if ((SETS & (SETS - 1)) != 0)
			$display("Error [%0t] .flat_build/prep/l1_data_array.sv:140:13 - l1_data_array.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_data_array: SETS must be a power of two");
		if ((LINE_BYTES & (LINE_BYTES - 1)) != 0)
			$display("Error [%0t] .flat_build/prep/l1_data_array.sv:142:13 - l1_data_array.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_data_array: LINE_BYTES must be a power of two");
		if ((FILL_BEATS & (FILL_BEATS - 1)) != 0)
			$display("Error [%0t] .flat_build/prep/l1_data_array.sv:144:13 - l1_data_array.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_data_array: LINE_BYTES / BUS_WIDTH*8 must be a power of two");
		if ((BUS_WIDTH % 8) != 0)
			$display("Error [%0t] .flat_build/prep/l1_data_array.sv:146:13 - l1_data_array.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_data_array: BUS_WIDTH must be a multiple of 8");
		if (WAYS < 2)
			$display("Error [%0t] .flat_build/prep/l1_data_array.sv:148:13 - l1_data_array.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_data_array: WAYS must be >= 2");
	end
	reg [BUS_WIDTH - 1:0] a_rdata_per_way [0:WAYS - 1];
	reg [BUS_WIDTH - 1:0] b_rdata_per_way [0:WAYS - 1];
	genvar _gv_w_2;
	generate
		for (_gv_w_2 = 0; _gv_w_2 < WAYS; _gv_w_2 = _gv_w_2 + 1) begin : g_way
			localparam w = _gv_w_2;
			(* ram_style = "auto" *) reg [BUS_WIDTH - 1:0] mem [0:(SETS * FILL_BEATS) - 1];
			always @(posedge clk)
				if (wr_en && wr_way_onehot[w]) begin : sv2v_autoblock_1
					reg signed [31:0] b;
					for (b = 0; b < STRB_W; b = b + 1)
						if (wr_be[b])
							mem[wr_addr][8 * b+:8] <= wr_wdata[8 * b+:8];
				end
			if (SYNC_READ) begin : g_sync
				always @(posedge clk) begin
					a_rdata_per_way[w] <= mem[a_addr];
					b_rdata_per_way[w] <= mem[b_addr];
				end
			end
			else begin : g_comb
				always @(*) begin
					if (_sv2v_0)
						;
					a_rdata_per_way[w] = mem[a_addr];
					b_rdata_per_way[w] = mem[b_addr];
				end
			end
		end
	endgenerate
	always @(*) begin
		if (_sv2v_0)
			;
		a_rdata = a_rdata_per_way[a_way];
		b_rdata = b_rdata_per_way[b_way];
	end
	initial _sv2v_0 = 0;
endmodule
module l1_repl (
	clk,
	rst_n,
	repl_req,
	repl_set,
	repl_victim_way,
	repl_hit,
	repl_update,
	repl_hit_way
);
	reg _sv2v_0;
	localparam signed [31:0] l1_pkg_AMBER_SETS = 128;
	parameter signed [31:0] SETS = l1_pkg_AMBER_SETS;
	localparam signed [31:0] l1_pkg_AMBER_WAYS = 4;
	parameter signed [31:0] WAYS = l1_pkg_AMBER_WAYS;
	parameter signed [31:0] REPL_POLICY = 32'sb00000000000000000000000000000000;
	parameter signed [31:0] REPL_SEED = 32'h0000ace1;
	localparam signed [31:0] SET_INDEX_WIDTH = $clog2(SETS);
	localparam signed [31:0] WAY_INDEX_WIDTH = $clog2(WAYS);
	localparam signed [31:0] RANK_WIDTH = (WAYS <= 2 ? 1 : $clog2(WAYS));
	input wire clk;
	input wire rst_n;
	input wire repl_req;
	input wire [SET_INDEX_WIDTH - 1:0] repl_set;
	output reg [WAY_INDEX_WIDTH - 1:0] repl_victim_way;
	input wire repl_hit;
	input wire repl_update;
	input wire [WAY_INDEX_WIDTH - 1:0] repl_hit_way;
	wire w_access = repl_hit | repl_update;
	initial begin
		if ((SETS & (SETS - 1)) != 0)
			$display("Error [%0t] .flat_build/prep/l1_repl.sv:148:13 - l1_repl.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_repl: SETS must be a power of two");
		if (WAYS < 2)
			$display("Error [%0t] .flat_build/prep/l1_repl.sv:150:13 - l1_repl.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_repl: WAYS must be >= 2");
	end
	function automatic [WAY_INDEX_WIDTH - 1:0] sv2v_cast_1803D;
		input reg [WAY_INDEX_WIDTH - 1:0] inp;
		sv2v_cast_1803D = inp;
	endfunction
	function automatic [31:0] sv2v_cast_32;
		input reg [31:0] inp;
		sv2v_cast_32 = inp;
	endfunction
	function automatic signed [WAY_INDEX_WIDTH - 1:0] sv2v_cast_1803D_signed;
		input reg signed [WAY_INDEX_WIDTH - 1:0] inp;
		sv2v_cast_1803D_signed = inp;
	endfunction
	function automatic signed [RANK_WIDTH - 1:0] sv2v_cast_D3100_signed;
		input reg signed [RANK_WIDTH - 1:0] inp;
		sv2v_cast_D3100_signed = inp;
	endfunction
	generate
		if (REPL_POLICY == 32'sb00000000000000000000000000000000) begin : gen_lru
			localparam signed [31:0] RANK_WORD_W = WAYS * RANK_WIDTH;
			reg [RANK_WORD_W - 1:0] rank_init;
			always @(*) begin
				if (_sv2v_0)
					;
				rank_init = 1'sb0;
				begin : sv2v_autoblock_1
					reg signed [31:0] w;
					for (w = 0; w < WAYS; w = w + 1)
						rank_init[w * RANK_WIDTH+:RANK_WIDTH] = sv2v_cast_D3100_signed(w);
				end
			end
			(* ram_style = "distributed" *) reg [RANK_WORD_W - 1:0] rank_mem [0:SETS - 1];
			reg [SETS - 1:0] rank_vld;
			wire [RANK_WORD_W - 1:0] rank_cur = (rank_vld[repl_set] ? rank_mem[repl_set] : rank_init);
			wire [RANK_WIDTH - 1:0] old_rank = rank_cur[sv2v_cast_32(repl_hit_way) * RANK_WIDTH+:RANK_WIDTH];
			reg [RANK_WORD_W - 1:0] rank_nxt;
			always @(*) begin
				if (_sv2v_0)
					;
				repl_victim_way = 1'sb0;
				begin : sv2v_autoblock_2
					reg signed [31:0] w;
					for (w = 0; w < WAYS; w = w + 1)
						if (rank_cur[w * RANK_WIDTH+:RANK_WIDTH] == sv2v_cast_D3100_signed(WAYS - 1))
							repl_victim_way = sv2v_cast_1803D_signed(w);
				end
			end
			always @(*) begin
				if (_sv2v_0)
					;
				rank_nxt = rank_cur;
				begin : sv2v_autoblock_3
					reg signed [31:0] w;
					for (w = 0; w < WAYS; w = w + 1)
						if (sv2v_cast_1803D_signed(w) == repl_hit_way)
							rank_nxt[w * RANK_WIDTH+:RANK_WIDTH] = 1'sb0;
						else if (rank_cur[w * RANK_WIDTH+:RANK_WIDTH] < old_rank)
							rank_nxt[w * RANK_WIDTH+:RANK_WIDTH] = rank_cur[w * RANK_WIDTH+:RANK_WIDTH] + 1'b1;
				end
			end
			always @(posedge clk)
				if (w_access)
					rank_mem[repl_set] <= rank_nxt;
			always @(posedge clk or negedge rst_n)
				if (!rst_n)
					rank_vld <= 1'sb0;
				else if (w_access)
					rank_vld[repl_set] <= 1'b1;
		end
		else if (REPL_POLICY == 32'sb00000000000000000000000000000010) begin : gen_fifo
			reg [WAY_INDEX_WIDTH - 1:0] ring [0:(SETS * WAYS) - 1];
			reg [WAY_INDEX_WIDTH - 1:0] head [0:SETS - 1];
			always @(*) begin
				if (_sv2v_0)
					;
				repl_victim_way = ring[(sv2v_cast_32(repl_set) * WAYS) + sv2v_cast_32(head[repl_set])];
			end
			always @(posedge clk or negedge rst_n)
				if (!rst_n) begin : sv2v_autoblock_4
					reg signed [31:0] s;
					for (s = 0; s < SETS; s = s + 1)
						begin
							begin : sv2v_autoblock_5
								reg signed [31:0] w;
								for (w = 0; w < WAYS; w = w + 1)
									ring[(s * WAYS) + w] <= sv2v_cast_1803D_signed(w);
							end
							head[s] <= 1'sb0;
						end
				end
				else if (repl_update) begin
					ring[(sv2v_cast_32(repl_set) * WAYS) + sv2v_cast_32(head[repl_set])] <= repl_hit_way;
					head[repl_set] <= (head[repl_set] == sv2v_cast_1803D_signed(WAYS - 1) ? {WAY_INDEX_WIDTH {1'sb0}} : head[repl_set] + 1'b1);
				end
		end
		else if (REPL_POLICY == 32'sb00000000000000000000000000000011) begin : gen_random
			reg [31:0] lfsr [0:SETS - 1];
			initial if ((WAYS & (WAYS - 1)) != 0)
				$display("Error [%0t] .flat_build/prep/l1_repl.sv:258:17 - l1_repl.gen_random.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_repl: random policy requires power-of-two WAYS");
			wire fb = ^{lfsr[repl_set][31], lfsr[repl_set][21], lfsr[repl_set][1], lfsr[repl_set][0]};
			always @(*) begin
				if (_sv2v_0)
					;
				repl_victim_way = lfsr[repl_set][WAY_INDEX_WIDTH - 1:0];
			end
			always @(posedge clk or negedge rst_n)
				if (!rst_n) begin : sv2v_autoblock_6
					reg signed [31:0] s;
					for (s = 0; s < SETS; s = s + 1)
						lfsr[s] <= REPL_SEED;
				end
				else if (repl_req)
					lfsr[repl_set] <= {lfsr[repl_set][30:0], fb};
		end
		else if (REPL_POLICY == 32'sb00000000000000000000000000000001) begin : gen_tree_plru
			localparam signed [31:0] LEVELS = (WAYS <= 2 ? 1 : $clog2(WAYS));
			reg [WAYS - 1:0] tree [0:SETS - 1];
			initial if ((WAYS & (WAYS - 1)) != 0)
				$display("Error [%0t] .flat_build/prep/l1_repl.sv:289:17 - l1_repl.gen_tree_plru.<unnamed_block>.<unnamed_block>\n msg: ", $time, "l1_repl: tree_plru requires power-of-two WAYS");
			always @(*) begin : sv2v_autoblock_7
				reg signed [31:0] node;
				if (_sv2v_0)
					;
				repl_victim_way = 1'sb0;
				node = 0;
				begin : sv2v_autoblock_8
					reg signed [31:0] lvl;
					for (lvl = 0; lvl < LEVELS; lvl = lvl + 1)
						begin
							repl_victim_way = (repl_victim_way << 1) | sv2v_cast_1803D(tree[repl_set][node]);
							node = ((2 * node) + 1) + tree[repl_set][node];
						end
				end
			end
			always @(posedge clk or negedge rst_n)
				if (!rst_n) begin : sv2v_autoblock_9
					reg signed [31:0] s;
					for (s = 0; s < SETS; s = s + 1)
						tree[s] <= 1'sb0;
				end
				else if (w_access) begin : sv2v_autoblock_10
					reg [WAYS - 1:0] ntree;
					reg signed [31:0] node;
					ntree = tree[repl_set];
					node = 0;
					begin : sv2v_autoblock_11
						reg signed [31:0] lvl;
						for (lvl = 0; lvl < LEVELS; lvl = lvl + 1)
							begin
								ntree[node] = ~repl_hit_way[(LEVELS - 1) - lvl];
								node = ((2 * node) + 1) + repl_hit_way[(LEVELS - 1) - lvl];
							end
					end
					tree[repl_set] <= ntree;
				end
		end
		else begin : gen_unknown
			initial $display("Error [%0t] .flat_build/prep/l1_repl.sv:326:13 - l1_repl.gen_unknown.<unnamed_block>\n msg: ", $time, "l1_repl: unsupported REPL_POLICY");
			always @(*) begin
				if (_sv2v_0)
					;
				repl_victim_way = 1'sb0;
			end
		end
	endgenerate
	initial _sv2v_0 = 0;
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
module basalt_top (
	aclk,
	aresetn,
	s_axi_arid,
	s_axi_araddr,
	s_axi_arlen,
	s_axi_arsize,
	s_axi_arburst,
	s_axi_arlock,
	s_axi_arcache,
	s_axi_arprot,
	s_axi_arqos,
	s_axi_arregion,
	s_axi_aruser,
	s_axi_arvalid,
	s_axi_arready,
	s_axi_rid,
	s_axi_rdata,
	s_axi_rresp,
	s_axi_rlast,
	s_axi_ruser,
	s_axi_rvalid,
	s_axi_rready,
	s_axi_awid,
	s_axi_awaddr,
	s_axi_awlen,
	s_axi_awsize,
	s_axi_awburst,
	s_axi_awlock,
	s_axi_awcache,
	s_axi_awprot,
	s_axi_awqos,
	s_axi_awregion,
	s_axi_awuser,
	s_axi_awvalid,
	s_axi_awready,
	s_axi_wdata,
	s_axi_wstrb,
	s_axi_wlast,
	s_axi_wuser,
	s_axi_wvalid,
	s_axi_wready,
	s_axi_bid,
	s_axi_bresp,
	s_axi_buser,
	s_axi_bvalid,
	s_axi_bready,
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
	i_mon_time,
	mon_valid,
	mon_ready,
	mon_packet,
	mon_timestamp,
	mon_dropped,
	mon_cfg_enable,
	mon_cfg_perf_enable,
	mon_cfg_error_enable,
	mon_cfg_pkt_mask,
	mon_cfg_perf_mask,
	mon_cfg_error_mask,
	mon_cfg_addr_win_enable,
	mon_cfg_addr_win_low,
	mon_cfg_addr_win_high,
	cfg_spec_mode,
	cnt_clear,
	cnt_rd_hit,
	cnt_rd_miss,
	cnt_wr_alloc,
	cnt_wr_hit,
	cnt_wr_merge,
	cnt_pass_rd,
	cnt_pass_wr,
	cnt_evict_dev,
	cnt_mem_rd,
	cnt_mem_wr,
	cnt_mshr_full,
	cnt_vict_full,
	cnt_repl_fallback,
	cnt_vict_err,
	cnt_mshr_occ_sum,
	cnt_mshr_occ_max
);
	localparam signed [31:0] AW = 32;
	localparam signed [31:0] DW = 64;
	localparam signed [31:0] IW = 2;
	localparam signed [31:0] UW = 1;
	localparam signed [31:0] SW = DW / 8;
	localparam signed [31:0] SETS = (2 * 1024) / (64 * 2);
	localparam signed [31:0] SET_W = $clog2(SETS);
	localparam signed [31:0] WAY_W = $clog2(2);
	localparam signed [31:0] LINE_W = AW - 6;
	localparam signed [31:0] TAG_W = LINE_W - SET_W;
	localparam signed [31:0] NR = 3;
	localparam signed [31:0] M = 2;
	localparam signed [31:0] V = 1;
	localparam signed [31:0] EW = (NR > 1 ? $clog2(NR) : 1);
	localparam signed [31:0] VW = (V > 1 ? $clog2(V) : 1);
	localparam signed [31:0] NB = ((M + V) + (2 * 3)) + 1;
	input wire aclk;
	input wire aresetn;
	input wire [IW - 1:0] s_axi_arid;
	input wire [AW - 1:0] s_axi_araddr;
	input wire [7:0] s_axi_arlen;
	input wire [2:0] s_axi_arsize;
	input wire [1:0] s_axi_arburst;
	input wire s_axi_arlock;
	input wire [3:0] s_axi_arcache;
	input wire [2:0] s_axi_arprot;
	input wire [3:0] s_axi_arqos;
	input wire [3:0] s_axi_arregion;
	input wire [UW - 1:0] s_axi_aruser;
	input wire s_axi_arvalid;
	output wire s_axi_arready;
	output wire [IW - 1:0] s_axi_rid;
	output wire [DW - 1:0] s_axi_rdata;
	output wire [1:0] s_axi_rresp;
	output wire s_axi_rlast;
	output wire [UW - 1:0] s_axi_ruser;
	output wire s_axi_rvalid;
	input wire s_axi_rready;
	input wire [IW - 1:0] s_axi_awid;
	input wire [AW - 1:0] s_axi_awaddr;
	input wire [7:0] s_axi_awlen;
	input wire [2:0] s_axi_awsize;
	input wire [1:0] s_axi_awburst;
	input wire s_axi_awlock;
	input wire [3:0] s_axi_awcache;
	input wire [2:0] s_axi_awprot;
	input wire [3:0] s_axi_awqos;
	input wire [3:0] s_axi_awregion;
	input wire [UW - 1:0] s_axi_awuser;
	input wire s_axi_awvalid;
	output wire s_axi_awready;
	input wire [DW - 1:0] s_axi_wdata;
	input wire [SW - 1:0] s_axi_wstrb;
	input wire s_axi_wlast;
	input wire [UW - 1:0] s_axi_wuser;
	input wire s_axi_wvalid;
	output wire s_axi_wready;
	output wire [IW - 1:0] s_axi_bid;
	output wire [1:0] s_axi_bresp;
	output wire [UW - 1:0] s_axi_buser;
	output wire s_axi_bvalid;
	input wire s_axi_bready;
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
	localparam signed [31:0] ocelus_common_pkg_MONBUS_TS_WIDTH = 64;
	input wire [63:0] i_mon_time;
	output wire mon_valid;
	input wire mon_ready;
	localparam signed [31:0] ocelus_common_pkg_MONBUS_PKT_WIDTH = 128;
	output wire [127:0] mon_packet;
	output wire [63:0] mon_timestamp;
	output wire [7:0] mon_dropped;
	input wire mon_cfg_enable;
	input wire mon_cfg_perf_enable;
	input wire mon_cfg_error_enable;
	input wire [15:0] mon_cfg_pkt_mask;
	input wire [15:0] mon_cfg_perf_mask;
	input wire [15:0] mon_cfg_error_mask;
	input wire mon_cfg_addr_win_enable;
	input wire [AW - 1:0] mon_cfg_addr_win_low;
	input wire [AW - 1:0] mon_cfg_addr_win_high;
	input wire [1:0] cfg_spec_mode;
	input wire cnt_clear;
	output wire [31:0] cnt_rd_hit;
	output wire [31:0] cnt_rd_miss;
	output wire [31:0] cnt_wr_alloc;
	output wire [31:0] cnt_wr_hit;
	output wire [31:0] cnt_wr_merge;
	output wire [31:0] cnt_pass_rd;
	output wire [31:0] cnt_pass_wr;
	output wire [31:0] cnt_evict_dev;
	output wire [31:0] cnt_mem_rd;
	output wire [31:0] cnt_mem_wr;
	output wire [31:0] cnt_mshr_full;
	output wire [31:0] cnt_vict_full;
	output wire [31:0] cnt_repl_fallback;
	output wire [31:0] cnt_vict_err;
	output wire [31:0] cnt_mshr_occ_sum;
	output wire [31:0] cnt_mshr_occ_max;
	initial begin
		if (((32 != 32) || (64 != 64)) || (64 != 64))
			$display("Error [%0t] .flat_build/prep/basalt_top.sv:229:13 - basalt_top.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_top: 32 32, 64 64, 64 64 (HAS Table 5.1)");
		if (1 != 1)
			$display("Error [%0t] .flat_build/prep/basalt_top.sv:231:13 - basalt_top.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_top: 1 = 1 until banking is built (PRD D5)");
		if ((2 < 1) || (2 > 16))
			$display("Error [%0t] .flat_build/prep/basalt_top.sv:233:13 - basalt_top.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_top: 2 is 1 to 16");
		if ((1 < 1) || (1 > 8))
			$display("Error [%0t] .flat_build/prep/basalt_top.sv:235:13 - basalt_top.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_top: 1 is 1 to 8");
		if ((3 < 2) || (3 > 4))
			$display("Error [%0t] .flat_build/prep/basalt_top.sv:237:13 - basalt_top.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_top: 3 is 2 to 4");
		if (3 < 2)
			$display("Error [%0t] .flat_build/prep/basalt_top.sv:239:13 - basalt_top.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_top: 3 must be >= 2");
		if ((2 < 2) || ((2 & (2 - 1)) != 0))
			$display("Error [%0t] .flat_build/prep/basalt_top.sv:241:13 - basalt_top.<unnamed_block>.<unnamed_block>\n msg: ", $time, "basalt_top: 2 must be a power of two >= 2");
	end
	wire en;
	wire [NB - 1:0] busy;
	wire [NR - 1:0] elig;
	wire [(NR * AW) - 1:0] e_addr;
	wire [(NR * 8) - 1:0] e_len;
	wire [(NR * 3) - 1:0] e_size;
	wire [(NR * 2) - 1:0] e_burst;
	wire [(NR * 4) - 1:0] e_cache;
	wire [(NR * 3) - 1:0] e_prot;
	wire [(NR * 4) - 1:0] e_qos;
	wire [(NR * 4) - 1:0] e_region;
	wire [(NR * UW) - 1:0] e_user;
	wire [(NR * 2) - 1:0] e_cls;
	wire [(NR * LINE_W) - 1:0] e_lo;
	wire [(NR * LINE_W) - 1:0] e_hi;
	wire vd_valid;
	wire [EW - 1:0] vd_entry;
	wire [1:0] vd_kind;
	wire [NB - 1:0] vd_wv;
	wire [SET_W - 1:0] vd_set;
	wire [WAY_W - 1:0] vd_way;
	wire [NR - 1:0] hq;
	wire [(NR * SET_W) - 1:0] hset;
	wire [(NR * WAY_W) - 1:0] hway;
	wire mw_valid;
	wire [EW - 1:0] mw_entry;
	wire [DW - 1:0] mw_data;
	wire [1:0] mw_resp;
	wire [NR - 1:0] pass_space;
	wire [SET_W + 2:0] a_addr;
	wire [SET_W + 2:0] b_addr;
	wire [SET_W + 2:0] da_wr_addr;
	wire [WAY_W - 1:0] a_way;
	wire [WAY_W - 1:0] b_way;
	wire [DW - 1:0] a_rdata;
	wire [DW - 1:0] b_rdata;
	wire da_wr_en;
	wire [2 - 1:0] da_wr_way_onehot;
	wire [DW - 1:0] da_wr_wdata;
	wire [SW - 1:0] da_wr_be;
	wire [SET_W - 1:0] tg_rd_set;
	wire [SET_W - 1:0] tg_wr_set;
	wire [2 - 1:0] tg_rd_valid;
	wire [2 - 1:0] tg_rd_dirty;
	wire [2 - 1:0] tg_wr_mask;
	wire [(2 * TAG_W) - 1:0] tg_rd_tag;
	wire tg_wr_valid;
	wire tg_wr_dirty;
	wire [TAG_W - 1:0] tg_wr_tag;
	wire repl_req;
	wire repl_hit;
	wire repl_update;
	wire [SET_W - 1:0] repl_set;
	wire [WAY_W - 1:0] repl_victim_way;
	wire [WAY_W - 1:0] repl_hit_way;
	wire rsv_valid;
	wire [VW - 1:0] rsv_idx;
	wire [LINE_W - 1:0] rsv_line;
	wire [SET_W - 1:0] rsv_set;
	wire [WAY_W - 1:0] rsv_way;
	wire [V - 1:0] vic_busy;
	wire [V - 1:0] vic_copied;
	wire [VW - 1:0] vic_rd_e;
	localparam signed [31:0] basalt_pkg_BASALT_BEAT_W = 3;
	wire [basalt_pkg_BASALT_BEAT_W:0] vic_rd_n;
	wire vic_cp_idle;
	wire [(V * LINE_W) - 1:0] vic_line;
	wire [(V * SET_W) - 1:0] vic_set;
	wire [(V * WAY_W) - 1:0] vic_way;
	wire pw_valid;
	wire pw_take;
	wire pw_wvalid;
	wire pw_wlast;
	wire pw_wready;
	wire pw_bvalid;
	wire [AW - 1:0] pw_addr;
	wire [7:0] pw_len;
	wire [2:0] pw_size;
	wire [2:0] pw_prot;
	wire [1:0] pw_burst;
	wire [1:0] pw_bresp;
	wire [3:0] pw_cache;
	wire [3:0] pw_qos;
	wire [3:0] pw_region;
	wire [UW - 1:0] pw_user;
	wire [DW - 1:0] pw_wdata;
	wire [SW - 1:0] pw_wstrb;
	wire [IW - 1:0] f_arid;
	wire [IW - 1:0] f_rid;
	wire [IW - 1:0] f_awid;
	wire [IW - 1:0] f_bid;
	wire [AW - 1:0] f_araddr;
	wire [AW - 1:0] f_awaddr;
	wire [7:0] f_arlen;
	wire [7:0] f_awlen;
	wire [2:0] f_arsize;
	wire [2:0] f_arprot;
	wire [2:0] f_awsize;
	wire [2:0] f_awprot;
	wire [1:0] f_arburst;
	wire [1:0] f_awburst;
	wire [1:0] f_rresp;
	wire [1:0] f_bresp;
	wire f_arlock;
	wire f_awlock;
	wire [3:0] f_arcache;
	wire [3:0] f_arqos;
	wire [3:0] f_arregion;
	wire [3:0] f_awcache;
	wire [3:0] f_awqos;
	wire [3:0] f_awregion;
	wire [UW - 1:0] f_aruser;
	wire [UW - 1:0] f_awuser;
	wire [UW - 1:0] f_wuser;
	wire f_arvalid;
	wire f_arready;
	wire f_rlast;
	wire f_rvalid;
	wire f_rready;
	wire f_awvalid;
	wire f_awready;
	wire f_wlast;
	wire f_wvalid;
	wire f_wready;
	wire f_bvalid;
	wire f_bready;
	wire [DW - 1:0] f_rdata;
	wire [DW - 1:0] f_wdata;
	wire [SW - 1:0] f_wstrb;
	wire ev_rd_hit;
	wire ev_rd_miss;
	wire ev_wr_alloc;
	wire ev_wr_hit;
	wire ev_wr_merge;
	wire ev_pass_rd;
	wire ev_pass_wr;
	wire ev_evict;
	wire ev_mshr_full;
	wire ev_vict_full;
	wire ev_fallback;
	wire ev_mem_rd;
	wire ev_mem_wr;
	wire ev_vict_err;
	wire ev_drain;
	wire ev_r_last;
	wire [LINE_W - 1:0] ev_vic_line;
	wire [LINE_W - 1:0] ev_line;
	wire [LINE_W - 1:0] ev_fill_line;
	wire [7:0] ev_aux;
	wire [7:0] ev_fill_id;
	wire ev_whole;
	wire ev_write;
	wire ev_ep;
	wire ev_dirty;
	wire ev_fill;
	wire [1:0] ev_vic_bresp;
	wire [M - 1:0] mshr_busy;
	basalt_rtab #(
		.NR(NR),
		.NB(NB),
		.AW(AW),
		.IW(IW),
		.UW(UW),
		.DW(DW),
		.SET_W(SET_W),
		.WAY_W(WAY_W)
	) u_rtab(
		.clk(aclk),
		.rst_n(aresetn),
		.s_axi_arid(s_axi_arid),
		.s_axi_araddr(s_axi_araddr),
		.s_axi_arlen(s_axi_arlen),
		.s_axi_arsize(s_axi_arsize),
		.s_axi_arburst(s_axi_arburst),
		.s_axi_arlock(s_axi_arlock),
		.s_axi_arcache(s_axi_arcache),
		.s_axi_arprot(s_axi_arprot),
		.s_axi_arqos(s_axi_arqos),
		.s_axi_arregion(s_axi_arregion),
		.s_axi_aruser(s_axi_aruser),
		.s_axi_arvalid(s_axi_arvalid),
		.s_axi_arready(s_axi_arready),
		.s_axi_rid(s_axi_rid),
		.s_axi_rdata(s_axi_rdata),
		.s_axi_rresp(s_axi_rresp),
		.s_axi_rlast(s_axi_rlast),
		.s_axi_ruser(s_axi_ruser),
		.s_axi_rvalid(s_axi_rvalid),
		.s_axi_rready(s_axi_rready),
		.en_i(en),
		.busy_i(busy),
		.elig_o(elig),
		.e_addr_o(e_addr),
		.e_len_o(e_len),
		.e_size_o(e_size),
		.e_burst_o(e_burst),
		.e_cache_o(e_cache),
		.e_prot_o(e_prot),
		.e_qos_o(e_qos),
		.e_region_o(e_region),
		.e_user_o(e_user),
		.e_cls_o(e_cls),
		.e_lo_o(e_lo),
		.e_hi_o(e_hi),
		.vd_valid(vd_valid),
		.vd_entry(vd_entry),
		.vd_kind(vd_kind),
		.vd_wv(vd_wv),
		.vd_set(vd_set),
		.vd_way(vd_way),
		.hq_o(hq),
		.hset_o(hset),
		.hway_o(hway),
		.a_addr(a_addr),
		.a_way(a_way),
		.a_rdata(a_rdata),
		.mw_valid(mw_valid),
		.mw_entry(mw_entry),
		.mw_data(mw_data),
		.mw_resp(mw_resp),
		.pass_space_o(pass_space),
		.ev_r_last_o(ev_r_last)
	);
	basalt_ctrl #(
		.AW(AW),
		.IW(IW),
		.UW(UW),
		.DW(DW),
		.SETS(SETS),
		.WAYS(2),
		.M(M),
		.V(V),
		.WS(3),
		.NR(NR),
		.SLOT_PICK_T(2),
		.SPEC_EN(1)
	) u_ctrl(
		.clk(aclk),
		.rst_n(aresetn),
		.s_axi_awid(s_axi_awid),
		.s_axi_awaddr(s_axi_awaddr),
		.s_axi_awlen(s_axi_awlen),
		.s_axi_awsize(s_axi_awsize),
		.s_axi_awburst(s_axi_awburst),
		.s_axi_awlock(s_axi_awlock),
		.s_axi_awcache(s_axi_awcache),
		.s_axi_awprot(s_axi_awprot),
		.s_axi_awqos(s_axi_awqos),
		.s_axi_awregion(s_axi_awregion),
		.s_axi_awuser(s_axi_awuser),
		.s_axi_awvalid(s_axi_awvalid),
		.s_axi_awready(s_axi_awready),
		.s_axi_wdata(s_axi_wdata),
		.s_axi_wstrb(s_axi_wstrb),
		.s_axi_wlast(s_axi_wlast),
		.s_axi_wuser(s_axi_wuser),
		.s_axi_wvalid(s_axi_wvalid),
		.s_axi_wready(s_axi_wready),
		.s_axi_bid(s_axi_bid),
		.s_axi_bresp(s_axi_bresp),
		.s_axi_buser(s_axi_buser),
		.s_axi_bvalid(s_axi_bvalid),
		.s_axi_bready(s_axi_bready),
		.en_o(en),
		.busy_o(busy),
		.elig_i(elig),
		.e_addr_i(e_addr),
		.e_len_i(e_len),
		.e_size_i(e_size),
		.e_burst_i(e_burst),
		.e_cache_i(e_cache),
		.e_prot_i(e_prot),
		.e_qos_i(e_qos),
		.e_region_i(e_region),
		.e_user_i(e_user),
		.e_cls_i(e_cls),
		.e_lo_i(e_lo),
		.e_hi_i(e_hi),
		.vd_valid(vd_valid),
		.vd_entry(vd_entry),
		.vd_kind(vd_kind),
		.vd_wv(vd_wv),
		.vd_set(vd_set),
		.vd_way(vd_way),
		.hq_i(hq),
		.hset_i(hset),
		.hway_i(hway),
		.mw_valid(mw_valid),
		.mw_entry(mw_entry),
		.mw_data(mw_data),
		.mw_resp(mw_resp),
		.pass_space_i(pass_space),
		.tg_rd_set(tg_rd_set),
		.tg_rd_valid(tg_rd_valid),
		.tg_rd_dirty(tg_rd_dirty),
		.tg_rd_tag(tg_rd_tag),
		.tg_wr_mask(tg_wr_mask),
		.tg_wr_set(tg_wr_set),
		.tg_wr_valid(tg_wr_valid),
		.tg_wr_dirty(tg_wr_dirty),
		.tg_wr_tag(tg_wr_tag),
		.repl_req(repl_req),
		.repl_set(repl_set),
		.repl_victim_way(repl_victim_way),
		.repl_hit(repl_hit),
		.repl_update(repl_update),
		.repl_hit_way(repl_hit_way),
		.da_wr_en(da_wr_en),
		.da_wr_way_onehot(da_wr_way_onehot),
		.da_wr_addr(da_wr_addr),
		.da_wr_wdata(da_wr_wdata),
		.da_wr_be(da_wr_be),
		.rsv_valid(rsv_valid),
		.rsv_idx(rsv_idx),
		.rsv_line(rsv_line),
		.rsv_set(rsv_set),
		.rsv_way(rsv_way),
		.vic_busy_i(vic_busy),
		.vic_copied_i(vic_copied),
		.vic_rd_e_i(vic_rd_e),
		.vic_rd_n_i(vic_rd_n),
		.vic_cp_idle_i(vic_cp_idle),
		.vic_line_i(vic_line),
		.vic_set_i(vic_set),
		.vic_way_i(vic_way),
		.pw_valid(pw_valid),
		.pw_addr(pw_addr),
		.pw_len(pw_len),
		.pw_size(pw_size),
		.pw_burst(pw_burst),
		.pw_cache(pw_cache),
		.pw_prot(pw_prot),
		.pw_qos(pw_qos),
		.pw_region(pw_region),
		.pw_user(pw_user),
		.pw_take(pw_take),
		.pw_wvalid(pw_wvalid),
		.pw_wdata(pw_wdata),
		.pw_wstrb(pw_wstrb),
		.pw_wlast(pw_wlast),
		.pw_wready(pw_wready),
		.pw_bvalid(pw_bvalid),
		.pw_bresp(pw_bresp),
		.m_arid(f_arid),
		.m_araddr(f_araddr),
		.m_arlen(f_arlen),
		.m_arsize(f_arsize),
		.m_arburst(f_arburst),
		.m_arlock(f_arlock),
		.m_arcache(f_arcache),
		.m_arprot(f_arprot),
		.m_arqos(f_arqos),
		.m_arregion(f_arregion),
		.m_aruser(f_aruser),
		.m_arvalid(f_arvalid),
		.m_arready(f_arready),
		.m_rid(f_rid),
		.m_rdata(f_rdata),
		.m_rresp(f_rresp),
		.m_rlast(f_rlast),
		.m_rvalid(f_rvalid),
		.m_rready(f_rready),
		.ev_rd_hit_o(ev_rd_hit),
		.ev_rd_miss_o(ev_rd_miss),
		.ev_wr_alloc_o(ev_wr_alloc),
		.ev_wr_hit_o(ev_wr_hit),
		.ev_wr_merge_o(ev_wr_merge),
		.ev_pass_rd_o(ev_pass_rd),
		.ev_pass_wr_o(ev_pass_wr),
		.ev_evict_o(ev_evict),
		.ev_mshr_full_o(ev_mshr_full),
		.ev_vict_full_o(ev_vict_full),
		.ev_fallback_o(ev_fallback),
		.ev_mem_rd_o(ev_mem_rd),
		.mshr_busy_o(mshr_busy),
		.ev_line_o(ev_line),
		.ev_aux_o(ev_aux),
		.ev_whole_o(ev_whole),
		.ev_write_o(ev_write),
		.ev_ep_o(ev_ep),
		.ev_dirty_o(ev_dirty),
		.ev_fill_o(ev_fill),
		.ev_fill_line_o(ev_fill_line),
		.ev_fill_id_o(ev_fill_id),
		.cfg_spec_mode_i(cfg_spec_mode)
	);
	basalt_tag_array #(
		.SETS(SETS),
		.WAYS(2),
		.TAG_W(TAG_W)
	) u_tags(
		.clk(aclk),
		.rd_set(tg_rd_set),
		.rd_valid(tg_rd_valid),
		.rd_dirty(tg_rd_dirty),
		.rd_tag(tg_rd_tag),
		.wr_way_mask(tg_wr_mask),
		.wr_set(tg_wr_set),
		.wr_valid(tg_wr_valid),
		.wr_dirty(tg_wr_dirty),
		.wr_tag(tg_wr_tag)
	);
	l1_data_array #(
		.SETS(SETS),
		.WAYS(2),
		.LINE_BYTES(64),
		.BUS_WIDTH(64),
		.SYNC_READ(1'b1)
	) u_data(
		.clk(aclk),
		.a_addr(a_addr),
		.a_way(a_way),
		.a_rdata(a_rdata),
		.b_addr(b_addr),
		.b_way(b_way),
		.b_rdata(b_rdata),
		.wr_en(da_wr_en),
		.wr_way_onehot(da_wr_way_onehot),
		.wr_addr(da_wr_addr),
		.wr_wdata(da_wr_wdata),
		.wr_be(da_wr_be)
	);
	l1_repl #(
		.SETS(SETS),
		.WAYS(2),
		.REPL_POLICY(0)
	) u_repl(
		.clk(aclk),
		.rst_n(aresetn),
		.repl_req(repl_req),
		.repl_set(repl_set),
		.repl_victim_way(repl_victim_way),
		.repl_hit(repl_hit),
		.repl_update(repl_update),
		.repl_hit_way(repl_hit_way)
	);
	basalt_victim #(
		.V(V),
		.AW(AW),
		.IW(IW),
		.UW(UW),
		.DW(DW),
		.SET_W(SET_W),
		.WAY_W(WAY_W)
	) u_victim(
		.clk(aclk),
		.rst_n(aresetn),
		.rsv_valid(rsv_valid),
		.rsv_idx(rsv_idx),
		.rsv_line(rsv_line),
		.rsv_set(rsv_set),
		.rsv_way(rsv_way),
		.vic_busy_o(vic_busy),
		.vic_copied_o(vic_copied),
		.vic_rd_e_o(vic_rd_e),
		.vic_rd_n_o(vic_rd_n),
		.vic_cp_idle_o(vic_cp_idle),
		.vic_line_o(vic_line),
		.vic_set_o(vic_set),
		.vic_way_o(vic_way),
		.b_addr(b_addr),
		.b_way(b_way),
		.b_rdata(b_rdata),
		.pw_valid(pw_valid),
		.pw_addr(pw_addr),
		.pw_len(pw_len),
		.pw_size(pw_size),
		.pw_burst(pw_burst),
		.pw_cache(pw_cache),
		.pw_prot(pw_prot),
		.pw_qos(pw_qos),
		.pw_region(pw_region),
		.pw_user(pw_user),
		.pw_take(pw_take),
		.pw_wvalid(pw_wvalid),
		.pw_wdata(pw_wdata),
		.pw_wstrb(pw_wstrb),
		.pw_wlast(pw_wlast),
		.pw_wready(pw_wready),
		.pw_bvalid(pw_bvalid),
		.pw_bresp(pw_bresp),
		.m_awid(f_awid),
		.m_awaddr(f_awaddr),
		.m_awlen(f_awlen),
		.m_awsize(f_awsize),
		.m_awburst(f_awburst),
		.m_awlock(f_awlock),
		.m_awcache(f_awcache),
		.m_awprot(f_awprot),
		.m_awqos(f_awqos),
		.m_awregion(f_awregion),
		.m_awuser(f_awuser),
		.m_awvalid(f_awvalid),
		.m_awready(f_awready),
		.m_wdata(f_wdata),
		.m_wstrb(f_wstrb),
		.m_wlast(f_wlast),
		.m_wuser(f_wuser),
		.m_wvalid(f_wvalid),
		.m_wready(f_wready),
		.m_bid(f_bid),
		.m_bresp(f_bresp),
		.m_bvalid(f_bvalid),
		.m_bready(f_bready),
		.ev_drain_o(ev_drain),
		.ev_vict_err_o(ev_vict_err),
		.ev_line_o(ev_vic_line),
		.ev_bresp_o(ev_vic_bresp),
		.ev_aw_o(ev_mem_wr)
	);
	axi4_master_rd #(
		.AXI_ID_WIDTH(IW),
		.AXI_ADDR_WIDTH(AW),
		.AXI_DATA_WIDTH(DW),
		.AXI_USER_WIDTH(UW)
	) u_mrd(
		.aclk(aclk),
		.aresetn(aresetn),
		.fub_axi_arid(f_arid),
		.fub_axi_araddr(f_araddr),
		.fub_axi_arlen(f_arlen),
		.fub_axi_arsize(f_arsize),
		.fub_axi_arburst(f_arburst),
		.fub_axi_arlock(f_arlock),
		.fub_axi_arcache(f_arcache),
		.fub_axi_arprot(f_arprot),
		.fub_axi_arqos(f_arqos),
		.fub_axi_arregion(f_arregion),
		.fub_axi_aruser(f_aruser),
		.fub_axi_arvalid(f_arvalid),
		.fub_axi_arready(f_arready),
		.fub_axi_rid(f_rid),
		.fub_axi_rdata(f_rdata),
		.fub_axi_rresp(f_rresp),
		.fub_axi_rlast(f_rlast),
		.fub_axi_ruser(),
		.fub_axi_rvalid(f_rvalid),
		.fub_axi_rready(f_rready),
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
		.busy()
	);
	axi4_master_wr #(
		.AXI_ID_WIDTH(IW),
		.AXI_ADDR_WIDTH(AW),
		.AXI_DATA_WIDTH(DW),
		.AXI_USER_WIDTH(UW)
	) u_mwr(
		.aclk(aclk),
		.aresetn(aresetn),
		.fub_axi_awid(f_awid),
		.fub_axi_awaddr(f_awaddr),
		.fub_axi_awlen(f_awlen),
		.fub_axi_awsize(f_awsize),
		.fub_axi_awburst(f_awburst),
		.fub_axi_awlock(f_awlock),
		.fub_axi_awcache(f_awcache),
		.fub_axi_awprot(f_awprot),
		.fub_axi_awqos(f_awqos),
		.fub_axi_awregion(f_awregion),
		.fub_axi_awuser(f_awuser),
		.fub_axi_awvalid(f_awvalid),
		.fub_axi_awready(f_awready),
		.fub_axi_wdata(f_wdata),
		.fub_axi_wstrb(f_wstrb),
		.fub_axi_wlast(f_wlast),
		.fub_axi_wuser(f_wuser),
		.fub_axi_wvalid(f_wvalid),
		.fub_axi_wready(f_wready),
		.fub_axi_bid(f_bid),
		.fub_axi_bresp(f_bresp),
		.fub_axi_buser(),
		.fub_axi_bvalid(f_bvalid),
		.fub_axi_bready(f_bready),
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
		.busy()
	);
	basalt_counters #(.M(M)) u_cnt(
		.clk(aclk),
		.rst_n(aresetn),
		.clear_i(cnt_clear),
		.ev_rd_hit_i(ev_rd_hit),
		.ev_rd_miss_i(ev_rd_miss),
		.ev_wr_alloc_i(ev_wr_alloc),
		.ev_wr_hit_i(ev_wr_hit),
		.ev_wr_merge_i(ev_wr_merge),
		.ev_pass_rd_i(ev_pass_rd),
		.ev_pass_wr_i(ev_pass_wr),
		.ev_evict_i(ev_evict),
		.ev_mem_rd_i(ev_mem_rd),
		.ev_mem_wr_i(ev_mem_wr),
		.ev_mshr_full_i(ev_mshr_full),
		.ev_vict_full_i(ev_vict_full),
		.ev_fallback_i(ev_fallback),
		.ev_vict_err_i(ev_vict_err),
		.mshr_busy_i(mshr_busy),
		.cnt_rd_hit(cnt_rd_hit),
		.cnt_rd_miss(cnt_rd_miss),
		.cnt_wr_alloc(cnt_wr_alloc),
		.cnt_wr_hit(cnt_wr_hit),
		.cnt_wr_merge(cnt_wr_merge),
		.cnt_pass_rd(cnt_pass_rd),
		.cnt_pass_wr(cnt_pass_wr),
		.cnt_evict_dev(cnt_evict_dev),
		.cnt_mem_rd(cnt_mem_rd),
		.cnt_mem_wr(cnt_mem_wr),
		.cnt_mshr_full(cnt_mshr_full),
		.cnt_vict_full(cnt_vict_full),
		.cnt_repl_fallback(cnt_repl_fallback),
		.cnt_vict_err(cnt_vict_err),
		.cnt_mshr_occ_sum(cnt_mshr_occ_sum),
		.cnt_mshr_occ_max(cnt_mshr_occ_max)
	);
	basalt_monlite #(
		.ADDR_WIDTH(AW),
		.USE_MONITOR(0 != 0),
		.OUT_DEPTH(2)
	) u_mon(
		.clk(aclk),
		.rst_n(aresetn),
		.evt_rd_hit_i(ev_rd_hit),
		.evt_rd_miss_i(ev_rd_miss),
		.evt_wr_alloc_i(ev_wr_alloc),
		.evt_wr_hit_i(ev_wr_hit | ev_wr_merge),
		.evt_pass_i(ev_pass_rd | ev_pass_wr),
		.evt_evict_i(ev_evict),
		.evt_mshr_full_i(ev_mshr_full),
		.evt_vict_full_i(ev_vict_full),
		.evt_line_i(ev_line),
		.evt_aux_i(ev_aux),
		.evt_whole_i(ev_whole),
		.evt_write_i(ev_write),
		.evt_ep_i(ev_ep),
		.evt_dirty_i(ev_dirty),
		.evt_fill_i(ev_fill),
		.evt_fill_line_i(ev_fill_line),
		.evt_fill_id_i(ev_fill_id),
		.evt_drain_i(ev_drain),
		.evt_vict_err_i(ev_vict_err),
		.evt_vic_line_i(ev_vic_line),
		.evt_vic_bresp_i(ev_vic_bresp),
		.cfg_mon_enable(mon_cfg_enable),
		.cfg_perf_enable(mon_cfg_perf_enable),
		.cfg_error_enable(mon_cfg_error_enable),
		.cfg_pkt_mask(mon_cfg_pkt_mask),
		.cfg_perf_mask(mon_cfg_perf_mask),
		.cfg_error_mask(mon_cfg_error_mask),
		.cfg_addr_win_enable(mon_cfg_addr_win_enable),
		.cfg_addr_win_low(mon_cfg_addr_win_low),
		.cfg_addr_win_high(mon_cfg_addr_win_high),
		.i_mon_time(i_mon_time),
		.monbus_valid(mon_valid),
		.monbus_ready(mon_ready),
		.monbus_packet(mon_packet),
		.monbus_timestamp(mon_timestamp),
		.dropped_count(mon_dropped)
	);
	wire w_unused = ev_r_last;
endmodule
